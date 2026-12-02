import Txscript.Crypto.Secp.Taproot
import Txscript.Taproot.ControlBlock
import Txscript.Engine.Compare

/-!
  # `verifyTaprootLeafCommitmentFields` checks the BIP341 commitment

  `verifyTaprootLeafCommitmentFields(controlBlock, program, script)` computes
  the root `tapscriptRootHash(leafVersion, inclusionProof, script)`, then
  `scriptcrypto.TaprootOutputKey(internalKey, root)` (`Secp/Taproot.lean`). It
  maps the leaf's `ErrTapTweakOutOfRange` and `ErrTapTweakInfinity` to
  `ErrTaprootMerkleProofInvalid`, returns any other error unchanged, and
  then fails unless `bytes.Equal(outputKey[:], program)` and the control
  block's parity bit equals the derived one.

  The triple takes a control block as `parseControlBlockFields` returns it
  (`CbRel` to a Lean control block whose internal key lifts), so the leaf's
  error is one of the two package errors or nil. Their `==` comparisons step
  because both are pointers of one type (`TweakErrorShape`). The result is
  nil exactly when the Lean `tweakPubKey` of the internal key towards the
  recomputed root is the program with the advertised parity: the condition
  of `verifyScriptPath_eq_true_iff`.

  Snapshot bodies unfolded: `verifyTaprootLeafCommitmentFields`,
  `scriptError`; through their triples `tapscriptRootHash`, `tapLeafHash`,
  `tapBranchHash`. From `ScriptCryptoContracts`: `TaprootOutputKey`
  (`ScriptCryptoContracts.taprootOutputKey`, a theorem; the root is 32 bytes,
  which discharges its length bound). Trusted: `bytes.Equal`
  (`BytesEqualContract`).

  Checked claims:
  * `tweakPubKey_eq_none_of_outcome`: when the tweak contract reports an
    error for a lifting key, the Lean `tweakPubKey` fails.
  * `wpVerifyTaprootLeafCommitmentFields`: the error is nil exactly when
    `tweakPubKey` of the internal key towards `ControlBlock.merkleRoot` is
    `(parity, program)`.
  * `goScriptPath_iff`: the two Go functions together (parse, then verify)
    accept exactly the spends `verifyScriptPath` accepts, for a 32-byte
    program.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptTaproot

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Secp256k1
open _root_.BtcLean.Btcd.ScriptCrypto
open _root_.BtcLean.Script.Taproot (ControlBlock)

/-- When the tweak contract's outcome for a lifting internal key carries a
non-nil error, the Lean `tweakPubKey` of that key and root is `none`. -/
theorem tweakPubKey_eq_none_of_outcome [GooseExts] [GoGlobalContext]
    {internalKey merkleRoot : List UInt8} {P : Point}
    (hP : parseXOnly internalKey = some P) {tweakError infinityError : GoInterface}
    {key : GoArray w8 32} {odd : Bool} {err : GoInterface}
    (h : TweakOutcome P (natOfBytes (Script.Taproot.tapTweak internalKey merkleRoot))
      tweakError infinityError key odd err) (herr : err ≠ interface.nil) :
    Script.Taproot.tweakPubKey internalKey merkleRoot = none := by
  cases ht : Script.Taproot.tweakPubKey internalKey merkleRoot with
  | none => rfl
  | some r =>
    obtain ⟨o, k⟩ := r
    obtain ⟨P', hP', hlt, hQ, -⟩ := (tweakPubKey_eq_some_iff _ _ _ _).1 ht
    rw [hP] at hP'
    cases hP'
    unfold TweakOutcome at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
      ite_eq_right_of_eq_false _ _ (eq_false hQ)] at h
    exact absurd h.2.2 herr

/-- BIP341 script-path verification succeeds exactly when the Go pipeline
does: `parseControlBlockFields` accepts the control block (the Lean parse
followed by the key check, `parseFieldsSpec`) and
`verifyTaprootLeafCommitmentFields`'s condition holds, tweaking the internal
key towards the recomputed root gives the output key with the advertised
parity. -/
theorem goScriptPath_iff (outputKey controlBlock script : List UInt8) :
    Script.Taproot.verifyScriptPath outputKey controlBlock script = true ↔
      ∃ lcb, parseFieldsSpec controlBlock = some lcb ∧
        Script.Taproot.tweakPubKey lcb.internalKey (lcb.merkleRoot script) =
          some (lcb.outputKeyOddY, outputKey) := by
  rw [Script.Taproot.verifyScriptPath_eq_true_iff]
  constructor
  · rintro ⟨-, cb, hcb, htw⟩
    obtain ⟨P, hP, -⟩ := (tweakPubKey_eq_some_iff _ _ _ _).1 htw
    refine ⟨cb, ?_, htw⟩
    simp [parseFieldsSpec, hcb, hP]
  · rintro ⟨lcb, hspec, htw⟩
    refine ⟨Script.Taproot.tweakPubKey_outputKey_length htw, lcb, ?_, htw⟩
    unfold parseFieldsSpec at hspec
    split at hspec
    · rename_i cb hcb
      split_ifs at hspec
      cases hspec
      exact hcb
    · cases hspec

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]

/-- Given a control block related by `CbRel` to a Lean control block whose
internal key lifts, read access to its two slices, the program and the
script, and the initialized tag and tweak-error variables, the translated
`verifyTaprootLeafCommitmentFields` returns the nil error exactly when the
Lean `tweakPubKey` of the internal key towards the root the control block and
script commit to is the program with the control block's parity, and gives
everything back. -/
theorem wpVerifyTaprootLeafCommitmentFields
    [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
      txscript.v2.verifyTaprootLeafCommitmentFields.impl]
    [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
    [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
    [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (T : TaprootVerifyContracts GF) (beq : TxscriptEngine.BytesEqualContract (GF := GF))
    (pcb : Loc) (cb : txscript.v2.controlBlockFields) (lcb : ControlBlock) (proof : List w8)
    (hrel : CbRel T cb lcb proof) (hkey : (parseXOnly lcb.internalKey).isSome)
    (sprog sscript stagL stagB : GoSlice) (prog script : List w8)
    (q dqp dw ds : DFrac) :
    {{ (pcb ↦{q} cb ∗ cb.internalKey' ↦*□ ofU8 lcb.internalKey ∗
        cb.inclusionProof' ↦*{dqp} proof ∗ sprog ↦*{dw} prog ∗ sscript ↦*{ds} script ∗
        globalAddr chainhash.v2.TagTapLeaf ↦□ stagL ∗ stagL ↦*□ ofU8 tapLeafTag ∗
        globalAddr chainhash.v2.TagTapBranch ↦□ stagB ∗ stagB ↦*□ ofU8 tapBranchTag ∗
        globalAddr scriptcrypto.ErrTapTweakOutOfRange ↦□ T.tweakError ∗
        globalAddr scriptcrypto.ErrTapTweakInfinity ↦□ T.infinityError : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.verifyTaprootLeafCommitmentFields []))
        (Val #pcb)) (Val #sprog)) (Val #sscript))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil ↔
          Script.Taproot.tweakPubKey lcb.internalKey (lcb.merkleRoot (toU8 script)) =
            some (lcb.outputKeyOddY, toU8 prog)⌝ ∗
        pcb ↦{q} cb ∗ cb.inclusionProof' ↦*{dqp} proof ∗ sprog ↦*{dw} prog ∗
        sscript ↦*{ds} script }} := by
  wp_start as ⟨Hcb, #Hk, Hp, Hprog, Hs, #HgL, #HtagL, #HgB, #HtagB, #Hte, #Hie⟩
  obtain ⟨hlv, hodd, hpath, -⟩ := hrel
  wp_auto
  wp_apply (wpTapscriptRootHash C K T cb.leafVersion' cb.inclusionProof' sscript stagL stagB
    proof script dqp ds) $$ [Hp Hs] as %root ⟨Hroot, Hp, Hs⟩
  · iframe
    isplitr
    · iexact HgL
    isplitr
    · iexact HtagL
    isplitr
    · iexact HgB
    · iexact HtagB
  have hroot : Script.Taproot.merkleRootOfPath
      (Script.Taproot.tapLeafHash (UInt8.ofBitVec (T.leafByte cb.leafVersion')) (toU8 script))
      (proofNodes (toU8 proof)) = lcb.merkleRoot (toU8 script) := by
    rw [hlv, hpath]; rfl
  rw [hroot]
  imod ownSlice_persist $$ Hroot with #Hroot
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hkey
  have hml : (ofU8 (lcb.merkleRoot (toU8 script))).length = 32 := by
    simp only [ofU8, List.length_map]
    exact Script.Taproot.merkleRootOfPath_length_of_length _
      (Script.Taproot.tapLeafHash_length _ _)
  wp_apply (C.taprootOutputKey cb.internalKey' root (ofU8 lcb.internalKey)
    (ofU8 (lcb.merkleRoot (toU8 script))) DFrac.discard T.tweakError T.infinityError
    (by rw [hml]; decide))
    as %key %odd %err ⟨-, -, %Hout⟩
  · isplitr
    · iexact Hk
    isplitr
    · iexact Hroot
    isplitr
    · iexact Hte
    · iexact Hie
  simp only [toU8_ofU8, hP] at Hout
  obtain ⟨Tt, l1, l2, hne, hte, hie⟩ := T.tweakErrorShape
  have hOut := Hout
  unfold TweakOutcome at hOut
  split_ifs at hOut with ht hQ
  · -- the tweaked key is the point at infinity
    obtain ⟨rfl, rfl, rfl⟩ := hOut
    have hnone := tweakPubKey_eq_none_of_outcome hP Hout (by rw [hie]; simp [interface.mkOk])
    rw [hte, hie]
    simp only [interface.mkOk, ite_true]
    wp_auto
    rw [decide_eq_false (Ne.symm hne)]
    wp_auto
    simp only [txscript.v2.ErrTaprootMerkleProofInvalid]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [hnone]
    simp
  · -- success
    have htw := (tweakOutcome_iff_tweakPubKey hP (by rw [hte]; simp [interface.mkOk])
      (by rw [hie]; simp [interface.mkOk]) Hout).1 hOut.2.2
    obtain ⟨rfl, rfl, rfl⟩ := hOut
    rw [hte, hie]
    simp only [interface.mkOk]
    wp_auto
    simp only [txscript.v2.ErrTaprootMerkleProofInvalid,
      txscript.v2.ErrTaprootOutputKeyParityMismatch]
    generalize P.add (Point.smul (natOfBytes (Script.Taproot.tapTweak
      lcb.internalKey (lcb.merkleRoot (toU8 script)))) Point.generator) = Qpt at *
    have hklen : (outputKeyOfPoint Qpt).1.length = 32 := by
      cases Qpt <;> simp [outputKeyOfPoint]
    generalize outputKeyOfPoint Qpt = ok at *
    rw [toU8_ofU8] at htw
    rw [slice_arrayIndexRef_zero]
    ihave Hsl := slice_array (GF := GF) expectedWitnessProgram_ptr 32
      (array.mk 32 (ofU8 ok.1) : GoArray w8 32) (by simp [hklen]) $$ expectedWitnessProgram
    wp_apply (beq _ sprog (DFrac.own 1) dw (ofU8 ok.1) prog) $$ [Hsl Hprog] as ⟨-, Hprog⟩
    · iframe
    wp_if_destruct
    · -- the program is the derived output key
      wp_if_destruct
      · -- the parity bit matches
        iapply HΦ
        iframe
        ipureintro
        rw [htw, toU8_ofU8, ← hodd, Hif]
        simp
      · -- the parity bit differs
        wp_apply wpScriptError
        iapply HΦ
        iframe
        ipureintro
        rw [htw, toU8_ofU8]
        constructor
        · intro h; simp [interface.mkOk] at h
        · intro h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact absurd (by rw [hodd, h.1]) Hif
    · -- the program is not the derived output key
      wp_apply wpScriptError
      iapply HΦ
      iframe
      ipureintro
      rw [htw]
      constructor
      · intro h; simp [interface.mkOk] at h
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact absurd (by rw [h.2, ofU8_toU8]) Hif
  · -- the tweak is not below the group order
    obtain ⟨rfl, rfl, rfl⟩ := hOut
    have hnone := tweakPubKey_eq_none_of_outcome hP Hout (by rw [hte]; simp [interface.mkOk])
    rw [hte]
    simp only [interface.mkOk, ite_true]
    wp_auto
    simp only [txscript.v2.ErrTaprootMerkleProofInvalid]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    rw [hnone]
    simp

end

end TxscriptTaproot
end Perennial
