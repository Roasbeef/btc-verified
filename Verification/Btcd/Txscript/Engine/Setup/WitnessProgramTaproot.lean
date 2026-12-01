import Txscript.Engine.Setup.WitnessProgramV0
import Txscript.Taproot.Commitment

/-!
  # `verifyWitnessProgram` on Taproot programs

  An unwrapped 32-byte version 1 program (`engine.go`, fork commit `47c2e87`):
  with the TAPROOT flag off the method returns `nil`; otherwise an empty
  witness is rejected, the taproot context is allocated with the budget
  `50 + int32(witness.SerializeSize())`, and an annex
  (`isAnnexedWitness`) is stored in it and removed. One element left is a
  key-path signature (`verifyTaprootKeySpend`; then `mustSucceed`). Otherwise
  the last element is the control block (`parseControlBlockFields`), the one
  before it the leaf script, whose commitment is checked
  (`verifyTaprootLeafCommitmentFields`); a script with an OP_SUCCESSx
  (`ScriptHasOpSuccess`) or a leaf version other than `0xc0` succeeds
  (`mustSucceed`, with the DISCOURAGE flags off); otherwise the script must
  parse, its tapleaf hash is stored, it is appended to `vm.scripts`, the
  remaining elements become the stack, which may hold at most 1,000 elements
  of at most 520 bytes.

  Snapshot bodies unfolded: `Engine.verifyWitnessProgram`,
  `Engine.isWitnessVersionActive`, `Engine.hasFlag`, `newTaprootExecutionCtx`,
  `TxWitness.SerializeSize`, `Engine.SetStack`, `setStack`, `Engine.GetStack`,
  `checkScriptParses`, `ScriptHasOpSuccess`, `MakeScriptTokenizer`,
  `scriptError`; through their triples `verifyTaprootKeySpend`,
  `parseControlBlockFields`, `verifyTaprootLeafCommitmentFields`,
  `tapLeafHash`, `stack.Depth`; assumed: `WitnessProgramDeps` and what the
  Taproot and key-path triples assume.

  The proof is stated once, generic in the key path
  (`wpVerifyWitnessProgram_taproot_gen`): it takes the key-path resource on
  the hash cache, the verdict, and a triple of `verifyTaprootKeySpend` saying
  the call returns `nil` only when the verdict holds (and, for the exact
  statement, whenever it does).

  Checked claims:
  * `wpVerifyWitnessProgram_taproot_gen`: `VerifyWitnessProgramSpecWith`
    holds for an unwrapped 32-byte version 1 program, with the two Taproot
    DISCOURAGE flags off when `Exact` holds (with one set the method returns
    an error where the outcome succeeds), for a recorded program, a data stack of fewer than
    `2 ^ 31` items, the input's own witness (of fewer than `2 ^ 31` elements
    and a Go size below `2 ^ 31 - 50`), given such a key-path triple.
  * `wpVerifyWitnessProgram_taproot`: `VerifyWitnessProgramSpec` holds under
    those assumptions and the key path's index, input and previous output
    facts (`wpVerifyTaprootKeySpend`).
  * `wpVerifyWitnessProgram_taproot_any`: `VerifyWitnessProgramSpecAny` holds
    with a hash cache that may be `nil`, previous-output entries that need
    not be resolved (`wpVerifyTaprootKeySpend_any`) and the two DISCOURAGE
    bits free: a key-path signature the verdict accepts, an OP_SUCCESSx leaf
    (DISCOURAGE_OP_SUCCESS) and a leaf of another version
    (DISCOURAGE_UPGRADEABLE_TAPROOT_VERSION) may also give a non-`nil`
    error.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open _root_.BtcLean.Script (Token)
open TxscriptEngine.Sig TxscriptTaproot

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- A list whose reverse starts `c :: s :: rest` ends with `s` and then `c`,
and its first `length - 2` elements are `rest` reversed. -/
theorem reverse_cons_cons {A : Type} {l : List A} {c s : A} {rest : List A}
    (h : l.reverse = c :: s :: rest) :
    l.length = rest.length + 2 ∧ l[l.length - 1]? = some c ∧ l[l.length - 2]? = some s ∧
      l.take (l.length - 2) = rest.reverse := by
  have hl : l = rest.reverse ++ [s, c] := by
    rw [← List.reverse_reverse l, h]; simp
  subst hl
  have hlen : (rest.reverse ++ [s, c]).length = rest.length + 2 := by simp
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [hlen, List.getElem?_append_right (by simp)]; simp
  · rw [hlen, List.getElem?_append_right (by simp)]; simp
  · rw [hlen, show rest.length + 2 - 2 = rest.reverse.length by simp]
    exact List.take_left

/-- An element of a witness is no longer than the witness's Go size. -/
theorem length_le_goWitnessSize {wit : List (List UInt8)} {e : List UInt8} (h : e ∈ wit) :
    e.length ≤ goWitnessSize wit := by
  unfold goWitnessSize
  have : e.length ≤ (wit.map fun e => goVarIntSize e.length + e.length).sum := by
    have hm : goVarIntSize e.length + e.length ∈
        wit.map fun e => goVarIntSize e.length + e.length :=
      List.mem_map.mpr ⟨e, h, rfl⟩
    have := List.le_sum_of_mem hm
    omega
  omega

/-- The witness without its annex is a sub-list of the witness. -/
theorem mem_of_mem_stripAnnex {wit : List (List UInt8)} {e : List UInt8}
    (h : e ∈ _root_.BtcLean.Script.Taproot.stripAnnex wit) : e ∈ wit := by
  unfold _root_.BtcLean.Script.Taproot.stripAnnex at h
  split at h
  · exact List.mem_of_mem_dropLast h
  · exact h

/-- A slice of read-only elements has its length within its capacity. -/
theorem ownElements_wf (sl : GoSlice) (data : List (List w8)) :
    ownElements (GF := GF) sl data ⊢ ⌜0 ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap⌝ := by
  unfold ownElements
  iintro ⟨%ws, #Hws, -, -⟩
  iapply ownSlice_wf $$ Hws

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- **The Taproot case, generic in the key path.** For an unwrapped 32-byte
version 1 program, with the two Taproot DISCOURAGE flags off, a recorded
program, a data stack of fewer than `2 ^ 31` items, a witness of fewer than
`2 ^ 31` elements with Go size below `2 ^ 31 - 50`, a persistent key-path
resource `R` and a verdict `kv` such that `verifyTaprootKeySpend` on the
program and any signature slice returns `nil` only when `kv` holds of the
signature, and, when `Exact` holds, whenever it does,
`VerifyWitnessProgramSpecWith` holds with `R`, `kv` and `Exact`. -/
theorem wpVerifyWitnessProgram_taproot_gen (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (R : IProp GF) [Persistent R] (kv : List UInt8 → Bool) (Exact : Prop)
    (hv : wv = W64 1) (h32 : prog.length = 32) (hb : b16 = false)
    (hpolS : Exact → hasFlagBit fl flagDiscourageOpSuccess = false)
    (hpolV : Exact → hasFlagBit fl flagDiscourageUpgradeableTaprootVersion = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : goWitnessSize wit + 50 < 2 ^ 31)
    (KS : ∀ (sigSl : GoSlice) (raw : List w8),
      {{ (TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗ wp ↦*□ prog ∗
          sigSl ↦*□ raw ∗ R ∗ TxscriptSighash.ownPrevOuts po outs ∗
          ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
          ownTapGlobals GF TD.errType TD.errSingle TD.stag : IProp GF) }}
        (App (App (App (App (App (App (App
          (Val #(functions txscript.v2.verifyTaprootKeySpend [])) (Val #wp)) (Val #sigSl))
          (Val #(engineField go!"tx" vm))) (Val #idx)) (Val #po)) (Val #hc)) (Val #sigc))
      {{ (err : GoInterface), RET #err;
          ⌜(err = interface.nil → kv (toU8 raw) = true) ∧
            (Exact → kv (toU8 raw) = true → err = interface.nil)⌝ }}) :
    VerifyWitnessProgramSpecWith T D TD vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc R kv Exact := by
  subst hv hb
  unfold VerifyWitnessProgramSpecWith ownWitnessMode ownWitnessGlobals
  wp_start as ⟨⟨Hwp, #Hprog, Hwv, Hfl, Hver, Hb16⟩, Hss, #Hsl, Hcap, Htc, Hst, #Hwit,
    ⟨#Htbl, #Hsucc, #HgL, #HtagL, #HgB, #HtagB, #Hte, #Hie, #Hsg, #Htg⟩, #Hks⟩
  ihave %Hpl := ownSlice_len $$ Hprog
  have e2 : sint.nat wp.len = (sint.Z wp.len).toNat := rfl
  have hl32 : wp.len = W64 32 := by word
  have h32' : (toU8 prog).length = 32 := by simp [toU8, h32]
  ihave %Hwn := ownWitnessItems_len $$ Hwit
  ihave #Hel := ownElements_of_witnessItems $$ Hwit
  wp_auto
  wp_apply wpIsWitnessVersionActive vm wp (W64 1) (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  rw [show decide (wp ≠ slice.nil ∧ W64 1 = W64 0) = false by simp]
  wp_auto
  wp_apply wpIsWitnessVersionActive vm wp (W64 1) (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  rw [decide_eq_false hwp]
  wp_auto
  rw [decide_eq_true hl32]
  wp_auto
  wp_apply wpHasFlag vm fl (W32 65536) $$ [$Hfl] as Hfl
  have hmodel : ∀ tf, goWitnessOutcome tf (W64 1).toNat (toU8 prog) false wit (stack.map toU8)
      kv =
      if tf = false then .accept else if wit = [] then .reject else
      match (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse with
      | [] => .reject
      | [sig] => if kv sig then
          .succeed (_root_.BtcLean.Script.Taproot.annex? wit) else .reject
      | control :: script :: inputs =>
        match parseFieldsSpec control with
        | none => .reject
        | some cb =>
          if _root_.BtcLean.Script.Taproot.tweakPubKey cb.internalKey
              (cb.merkleRoot script) ≠ some (cb.outputKeyOddY, toU8 prog) then .reject
          else if cb.leafVersion = _root_.BtcLean.Script.tapscriptLeafVersion ∧
              _root_.BtcLean.Script.OpSuccessScan.scan script = .found then
            .succeed (_root_.BtcLean.Script.Taproot.annex? wit)
          else if cb.leafVersion ≠ _root_.BtcLean.Script.tapscriptLeafVersion then
            .succeed (_root_.BtcLean.Script.Taproot.annex? wit)
          else if (Token.tokenize script).isNone then .reject
          else if elementsOk 1 inputs then
            .run script inputs (some (_root_.BtcLean.Script.Taproot.annex? wit,
              _root_.BtcLean.Script.Taproot.tapLeafHash
                _root_.BtcLean.Script.tapscriptLeafVersion script,
              _root_.BtcLean.Script.witnessSerializedSize wit + 50))
          else .reject := by
    intro tf
    unfold goWitnessOutcome
    rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, h32', rfl⟩]
    rfl
  rw [hmodel]
  cases htf : hasFlagBit fl flagTaproot
  · rw [show hasFlagBit fl (W32 65536) = false from htf]
    wp_auto
    iapply HΦ
    isplitl [Hwp Hwv Hfl Hver Hb16]
    · iframe; try iexact Hprog
    ileft
    simp only [↓reduceIte]
    unfold witnessPost
    isplitr
    · ipureintro; rfl
    iframe
  · rw [show hasFlagBit fl (W32 65536) = true from htf]
    wp_auto
    simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hw0 : wit = []
    · have hz : wsl.len = W64 0 := by
        subst hw0
        apply BitVec.eq_of_toInt_eq
        simp only [List.length_nil, sint.Z] at Hwn
        simp; omega
      rw [decide_eq_true hz]
      wp_auto
      simp only [txscript.v2.ErrWitnessProgramEmpty]
      wp_apply wpScriptError
      have ho : (if wit = [] then WitnessOutcome.reject else
          WitnessOutcome.accept) = .reject := by simp [hw0]
      iapply HΦ
      isplitl [Hwp Hwv Hfl Hver Hb16]
      · iframe; try iexact Hprog
      ileft
      rw [ite_eq_left hw0]
      unfold witnessPost
      isplitr
      · ipureintro; simp [interface.mkOk]
      isplitl [Hss]
      · iexists _; iexact Hss
      isplitl [Htc]
      · iexists _; iexact Htc
      iexists _; iexact Hst
    · rw [ite_eq_right hw0]
      have hpos : 0 < wit.length := List.length_pos_of_ne_nil hw0
      have hz : wsl.len ≠ W64 0 := by
        intro h; rw [h] at Hwn; have := Hwn.1; simp at this; omega
      rw [decide_eq_false hz]
      wp_auto
      wp_apply wpSerializeSize W.varIntSize witness_ptr wsl wit $$ [$witness $Hwit] as witness
      wp_apply wpNewTaprootExecutionCtx (W32 (sint.Z (W64 (goWitnessSize wit : Int))))
        as %t ⟨%Htn, Hann, Hcsp, Hlh, Hbud, Hms⟩
      wp_apply W.isAnnexed wsl wit $$ [$Hwit]
      generalize hga : goIsAnnexed wit = ga
      wp_join (iprop(∃ (wsl' : GoSlice) (a : GoSlice) (ab : List w8),
          witness_ptr ↦ wsl' ∗ vm_ptr ↦ vm ∗ engineField go!"taprootCtx" vm ↦ t ∗
          tapField go!"annex" t ↦ a ∗ a ↦*□ ab ∗
          ownElements wsl' ((_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8) ∗
          ⌜(if a = slice.nil then none else some (toU8 ab)) =
              _root_.BtcLean.Script.Taproot.annex? wit ∧
            (sint.Z wsl'.len).toNat = (_root_.BtcLean.Script.Taproot.stripAnnex wit).length ∧
            0 ≤ sint.Z wsl'.len⌝))
        with [witness vm Htc Hann] as
          ⟨%wsl', %a, %ab, witness, vm, Htc, Hann, #Hab, #Hel', %Hann'⟩
      · have hnone : _root_.BtcLean.Script.Taproot.annex? wit = none := by
          have := goIsAnnexed_eq wit
          rw [hga] at this
          exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; decide)
        have hstrip : _root_.BtcLean.Script.Taproot.stripAnnex wit = wit := by
          simp [_root_.BtcLean.Script.Taproot.stripAnnex, hnone]
        ihave Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
        iexists wsl, slice.nil, []
        rw [hstrip, hnone]
        iframe
        isplitr
        · iexact Hnil
        isplitr
        · iexact Hel
        ipureintro
        exact ⟨by simp, Hwn.1, Hwn.2⟩
      · obtain ⟨a', ha'⟩ : ∃ a', _root_.BtcLean.Script.Taproot.annex? wit = some a' := by
          have := goIsAnnexed_eq wit
          rw [hga] at this
          exact Option.isSome_iff_exists.mp this.symm
        obtain ⟨h2, hlast, hhead⟩ :=
          (_root_.BtcLean.Script.Taproot.annex?_eq_some_iff _ a').mp ha'
        have hstrip : _root_.BtcLean.Script.Taproot.stripAnnex wit = wit.dropLast := by
          simp [_root_.BtcLean.Script.Taproot.stripAnnex, ha']
        wp_apply W.extractAnnex wsl wit a' hga hlast $$ [$Hwit] as %r #Hr
        ihave %Hrlen := ownSlice_len $$ Hr
        ihave %Hwf := ownElements_wf $$ Hel
        have hsub : sint.Z (wsl.len - W64 1) = sint.Z wsl.len - 1 := by
          have : (1 : Int) ≤ sint.Z wsl.len := by omega
          word
        have hk1 : 0 ≤ sint.Z (wsl.len - W64 1) ∧ sint.Z (wsl.len - W64 1) ≤ sint.Z wsl.len := by
          constructor <;> omega
        rw [ite_eq_left ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, by omega⟩]
        wp_auto
        have htake : (wit.map ofU8).take (sint.nat (wsl.len - W64 1)) =
            (_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8 := by
          rw [hstrip, List.dropLast_eq_take, List.map_take]
          congr 1
          have : sint.nat (wsl.len - W64 1) = (sint.Z (wsl.len - W64 1)).toNat := rfl
          omega
        isplitr
        · ipureintro; rfl
        iexists slice.slice wsl GoSlice (W64 0) (wsl.len - W64 1), r, ofU8 a'
        iframe
        isplitr
        · iexact Hr
        isplitr
        · rw [← htake]
          iapply ownElements_take wsl _ (wsl.len - W64 1) hk1
          iexact Hel
        ipureintro
        have hne : r ≠ slice.nil := by
          intro h
          rw [h] at Hrlen
          have : a' ≠ [] := by rintro rfl; simp at hhead
          have hz : sint.nat slice.nil.len = 0 := rfl
          simp only [TxscriptCrypto.ofU8, List.length_map, hz] at Hrlen
          exact this (List.eq_nil_of_length_eq_zero Hrlen.1)
        have hl' : sint.Z (wsl.len - W64 1 - W64 0) = sint.Z wsl.len - 1 := by
          rw [show wsl.len - W64 1 - W64 0 = wsl.len - W64 1 by word]; exact hsub
        refine ⟨by rw [ite_eq_right hne, ha', TxscriptCrypto.toU8_ofU8], ?_, ?_⟩
        · rw [hstrip, List.length_dropLast]
          simp only [slice.slice]
          omega
        · simp only [slice.slice]
          omega
      obtain ⟨hannE, hlen', hlen0'⟩ := Hann'
      have hsne : _root_.BtcLean.Script.Taproot.stripAnnex wit ≠ [] := by
        unfold _root_.BtcLean.Script.Taproot.stripAnnex
        split
        · rename_i h
          obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp h
          have := ((_root_.BtcLean.Script.Taproot.annex?_eq_some_iff _ a').mp ha').1
          intro h'
          have := congrArg List.length h'
          simp at this; omega
        · exact hw0
      by_cases h1 : (_root_.BtcLean.Script.Taproot.stripAnnex wit).length = 1
      · have hl1 : wsl'.len = W64 1 := by
          apply BitVec.eq_of_toInt_eq
          have : sint.Z wsl'.len = 1 := by omega
          simpa using this
        rw [decide_eq_true hl1]
        wp_auto
        obtain ⟨sig, hsig⟩ : ∃ sig, _root_.BtcLean.Script.Taproot.stripAnnex wit = [sig] :=
          List.length_eq_one_iff.mp h1
        have hsig0 : ((_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8)[0]? =
            some (ofU8 sig) := by rw [hsig]; rfl
        ihave ⟨%ws2, %w0, #Hws2, %Hw0, #Hs0⟩ := ownElements_lookup wsl' _ 0 _ hsig0 $$ Hel'
        rw [ite_eq_left ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩]
        wp_apply wp_load_slice_index wsl' (sint.Z (W64 0)) ws2 DFrac.discard w0 (by decide)
          $$ [] as -
        · iframe Hws2; ipureintro; simpa using Hw0
        have hkp : keyPathInputs prog (W64 1) fl false := ⟨rfl, h32, rfl, htf⟩
        unfold ownKeySpendInputsWith
        rw [ite_eq_left hkp]
        icases Hks with ⟨#Htx, #HtxIdx, #Hpo, #Hpos, #Hhc, #Hsigc, #Hsh⟩
        wp_auto
        wp_apply KS w0 (ofU8 sig) $$ [$Htx $Hprog $Hs0 $Hsh $Hpos $Hsg $Htg] as %err %Herr
        rw [TxscriptCrypto.toU8_ofU8] at Herr
        have hrev : (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse = [sig] := by
          rw [hsig]; rfl
        rw [hrev]
        simp only
        by_cases hk : kv sig = true
        · rw [ite_eq_left hk]
          by_cases he : err = interface.nil
          · subst he
            wp_auto
            iapply HΦ
            isplitl [Hwp Hwv Hfl Hver Hb16]
            · iframe; try iexact Hprog
            ileft
            unfold witnessPost
            isplitr
            · ipureintro; rfl
            iframe
            isplitr
            · ipureintro; exact Htn
            unfold ownTapAnnex
            iexists a, ab
            iframe
            isplitr
            · iexact Hab
            ipureintro; exact hannE
          · have hnex : ¬ Exact := fun hx => he (Herr.2 hx hk)
            cases err with
            | nil => exact absurd rfl he
            | ok i =>
              wp_auto
              iapply HΦ
              isplitl [Hwp Hwv Hfl Hver Hb16]
              · iframe; try iexact Hprog
              iright
              isplitr
              · ipureintro; exact hnex
              unfold witnessPost
              isplitr
              · ipureintro; simp
              isplitl [Hss]
              · iexists _; iexact Hss
              isplitl [Htc]
              · iexists _; iexact Htc
              iexists _; iexact Hst
        · have he : err ≠ interface.nil := fun h => hk (Herr.1 h)
          rw [ite_eq_right hk]
          cases err with
          | nil => exact absurd rfl he
          | ok i =>
            wp_auto
            iapply HΦ
            isplitl [Hwp Hwv Hfl Hver Hb16]
            · iframe; try iexact Hprog
            ileft
            unfold witnessPost
            isplitr
            · ipureintro; simp
            isplitl [Hss]
            · iexists _; iexact Hss
            isplitl [Htc]
            · iexists _; iexact Htc
            iexists _; iexact Hst
      · have hl1 : wsl'.len ≠ W64 1 := by
          intro h; apply h1; rw [h] at hlen'; rw [← hlen']; rfl
        rw [decide_eq_false hl1]
        wp_auto
        obtain ⟨control, script, inputs, hrev⟩ : ∃ control script inputs,
            (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse =
              control :: script :: inputs := by
          rcases hr : (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse with
            _ | ⟨c, _ | ⟨s, rest⟩⟩
          · exact absurd (List.reverse_eq_nil_iff.mp hr) hsne
          · have := congrArg List.length hr
            simp only [List.length_reverse, List.length_singleton] at this
            exact absurd this h1
          · exact ⟨c, s, rest, rfl⟩
        obtain ⟨hlen2, hgc, hgs, htk⟩ := reverse_cons_cons hrev
        rw [hrev]
        simp only
        have hsl1 : sint.Z (wsl'.len - W64 1) = (((_root_.BtcLean.Script.Taproot.stripAnnex
            wit).length - 1 : Nat) : Int) := by
          have : sint.Z wsl'.len = ((_root_.BtcLean.Script.Taproot.stripAnnex
              wit).length : Int) := by omega
          word
        have hgc' : ((_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8)[
            (_root_.BtcLean.Script.Taproot.stripAnnex wit).length - 1]? =
              some (ofU8 control) := by
          rw [List.getElem?_map, hgc]; rfl
        ihave ⟨%ws2, %wc, #Hws2, %Hwc, #Hc⟩ := ownElements_lookup wsl' _ _ _ hgc' $$ Hel'
        have hlt1 : (0 : Int) ≤ (((_root_.BtcLean.Script.Taproot.stripAnnex
            wit).length - 1 : Nat) : Int) ∧ (((_root_.BtcLean.Script.Taproot.stripAnnex
            wit).length - 1 : Nat) : Int) < sint.Z wsl'.len := ⟨by omega, by omega⟩
        rw [hsl1, ite_eq_left hlt1]
        wp_apply wp_load_slice_index wsl' _ ws2 DFrac.discard wc (by omega) $$ [] as -
        · iframe Hws2; ipureintro; simpa using Hwc
        wp_apply wpParseControlBlockFields C T wc (ofU8 control) DFrac.discard $$ [$Hc]
          as %cb %err Hpost
        rw [TxscriptCrypto.toU8_ofU8]
        rcases hpf : parseFieldsSpec control with _ | lcb
        · icases Hpost with ⟨%Herr, -⟩
          cases err with
          | nil => exact absurd rfl Herr
          | ok i =>
            wp_auto
            iapply HΦ
            isplitl [Hwp Hwv Hfl Hver Hb16]
            · iframe; try iexact Hprog
            ileft
            unfold witnessPost
            isplitr
            · ipureintro; simp
            isplitl [Hss]
            · iexists _; iexact Hss
            isplitl [Htc]
            · iexists _; iexact Htc
            iexists _; iexact Hst
        · icases Hpost with ⟨%proof, ⟨%Herr, %Hrel⟩, #Hkey, #Hproof, -⟩
          subst Herr
          simp only
          have hkey : (_root_.BtcLean.Secp256k1.parseXOnly lcb.internalKey).isSome := by
            unfold parseFieldsSpec at hpf
            split at hpf
            · split at hpf
              · cases hpf; assumption
              · cases hpf
            · cases hpf
          wp_auto
          have hsl2 : sint.Z (wsl'.len - W64 2) = (((_root_.BtcLean.Script.Taproot.stripAnnex
              wit).length - 2 : Nat) : Int) := by
            have : sint.Z wsl'.len = ((_root_.BtcLean.Script.Taproot.stripAnnex
                wit).length : Int) := by omega
            word
          have hgs' : ((_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8)[
              (_root_.BtcLean.Script.Taproot.stripAnnex wit).length - 2]? =
                some (ofU8 script) := by
            rw [List.getElem?_map, hgs]; rfl
          ihave ⟨%ws3, %wsc, #Hws3, %Hwsc, #Hscr⟩ := ownElements_lookup wsl' _ _ _ hgs' $$ Hel'
          have hlt2 : (0 : Int) ≤ (((_root_.BtcLean.Script.Taproot.stripAnnex
              wit).length - 2 : Nat) : Int) ∧ (((_root_.BtcLean.Script.Taproot.stripAnnex
              wit).length - 2 : Nat) : Int) < sint.Z wsl'.len := ⟨by omega, by omega⟩
          rw [hsl2, ite_eq_left hlt2]
          wp_apply wp_load_slice_index wsl' _ ws3 DFrac.discard wsc (by omega) $$ [] as -
          · iframe Hws3; ipureintro; simpa using Hwsc
          wp_apply wpVerifyTaprootLeafCommitmentFields C K T W.bytesEqual controlBlock_ptr cb lcb
            proof Hrel hkey wp wsc stagL stagB prog (ofU8 script) (DFrac.own 1) DFrac.discard
            DFrac.discard DFrac.discard
            $$ [$controlBlock $Hkey $Hproof $Hprog $Hscr $HgL $HtagL $HgB $HtagB $Hte $Hie]
            as %err2 ⟨%Herr2, controlBlock, -, -, -⟩
          rw [TxscriptCrypto.toU8_ofU8] at Herr2
          by_cases htw : _root_.BtcLean.Script.Taproot.tweakPubKey lcb.internalKey
              (lcb.merkleRoot script) = some (lcb.outputKeyOddY, toU8 prog)
          · have he : err2 = interface.nil := Herr2.mpr htw
            subst he
            rw [ite_eq_right (not_not.mpr htw)]
            wp_auto
            have hsmem : script ∈ _root_.BtcLean.Script.Taproot.stripAnnex wit :=
              List.mem_of_getElem? hgs
            have hslen : script.length ≤ goWitnessSize wit :=
              length_le_goWitnessSize (mem_of_mem_stripAnnex hsmem)
            have hrel1 := Hrel.1
            rw [T.leafByte_eq] at hrel1
            have hlvb : (cb.leafVersion' = W8 0xc0) ↔
                lcb.leafVersion = _root_.BtcLean.Script.tapscriptLeafVersion := by
              rw [← hrel1]
              constructor
              · intro h; rw [h]; rfl
              · intro h
                exact congrArg UInt8.toBitVec h
            by_cases hlv : lcb.leafVersion = _root_.BtcLean.Script.tapscriptLeafVersion
            · -- The base leaf version: the OP_SUCCESSx scan runs.
              rw [decide_eq_true (hlvb.mpr hlv)]
              wp_auto
              rw [FuncUnfold.func_unfold (f := txscript.v2.ScriptHasOpSuccess) (type_args := [])]
              wp_apply TxscriptTokenizer.wpScriptHasOpSuccess W.le16 W.le32 tbl wsc (ofU8 script)
                (by simp [TxscriptCrypto.ofU8]; omega) $$ [$Htbl $Hsucc $Hscr]
              rw [show List.map UInt8.ofBitVec (ofU8 script) = script from
                TxscriptCrypto.toU8_ofU8 _]
              by_cases hfound : _root_.BtcLean.Script.OpSuccessScan.scan script = .found
              · rw [decide_eq_true hfound, ite_eq_left (show _ ∧ _ from ⟨hlv, hfound⟩)]
                wp_auto
                wp_apply wpHasFlag vm fl (W32 262144) $$ [$Hfl] as Hfl
                cases hS : hasFlagBit fl (W32 262144)
                · wp_auto
                  iapply HΦ
                  isplitl [Hwp Hwv Hfl Hver Hb16]
                  · iframe; try iexact Hprog
                  ileft
                  unfold witnessPost
                  isplitr
                  · ipureintro; rfl
                  iframe
                  isplitr
                  · ipureintro; exact Htn
                  unfold ownTapAnnex
                  iexists a, ab
                  iframe
                  isplitr
                  · iexact Hab
                  ipureintro; exact hannE
                · -- the DISCOURAGE bit set: an error where the outcome succeeds
                  have hnex : ¬ Exact := fun hx => by
                    have h2 : hasFlagBit fl (W32 262144) = false := hpolS hx
                    rw [h2] at hS; cases hS
                  wp_auto
                  wp_apply wpScriptError
                  iapply HΦ
                  isplitl [Hwp Hwv Hfl Hver Hb16]
                  · iframe; try iexact Hprog
                  iright
                  isplitr
                  · ipureintro; exact hnex
                  unfold witnessPost
                  isplitr
                  · ipureintro; simp [interface.mkOk]
                  isplitl [Hss]
                  · iexists _; iexact Hss
                  isplitl [Htc]
                  · iexists _; iexact Htc
                  iexists _; iexact Hst
              · rw [decide_eq_false hfound, ite_eq_right (fun h => hfound h.2)]
                wp_auto
                rw [decide_eq_true (hlvb.mpr hlv), ite_eq_right (not_not.mpr hlv)]
                wp_auto
                ihave #Hscr2 := Hscr
                rw [FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
                wp_apply TxscriptTokenizer.wpCheckScriptParses W.le16 W.le32 tbl (W16 0) wsc _
                  (by simp [TxscriptCrypto.ofU8]; omega) $$ [$Htbl $Hscr] as %err3 %Herr3
                rw [show List.map UInt8.ofBitVec (ofU8 script) = script from
                  TxscriptCrypto.toU8_ofU8 _] at Herr3
                by_cases ht : (Token.tokenize script).isSome = true
                · have he : err3 = interface.nil := Herr3.mpr ⟨rfl, ht⟩
                  subst he
                  have ht' : (Token.tokenize script).isNone = false := by simpa using ht
                  rw [ht']
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  wp_auto
                  wp_apply wpTapLeafHash C K T (W8 192) wsc stagL (ofU8 script)
                    DFrac.discard $$ [$Hscr2 $HgL $HtagL] as -
                  rw [T.leafByte_eq, TxscriptCrypto.toU8_ofU8,
                    show UInt8.ofBitVec (W8 192) = _root_.BtcLean.Script.tapscriptLeafVersion
                      from rfl]
                  wp_apply wp_slice_literal (V := GoSlice) [wsc]
                  isplitr
                  · ipureintro; rfl
                  iintro %lit ⟨Hlit, -⟩
                  try wp_auto
                  wp_apply wp_slice_append_persistent (V := GoSlice) ss sl _ [wsc] (DFrac.own 1)
                    $$ [$Hsl $Hcap $Hlit] as %ss' ⟨#Hss', Hcap', -⟩
                  ihave %Hwf' := ownElements_wf $$ Hel'
                  have hk2 : 0 ≤ sint.Z (wsl'.len - W64 2) ∧
                      sint.Z (wsl'.len - W64 2) ≤ sint.Z wsl'.len := ⟨by omega, by omega⟩
                  have hcap2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (wsl'.len - W64 2) ∧
                      sint.Z (wsl'.len - W64 2) ≤ sint.Z wsl'.cap :=
                    ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, by omega⟩
                  rw [ite_eq_left hcap2]
                  have htake : ((_root_.BtcLean.Script.Taproot.stripAnnex wit).map ofU8).take
                      (sint.nat (wsl'.len - W64 2)) = inputs.reverse.map ofU8 := by
                    rw [← List.map_take, ← htk]
                    congr 2
                    have : sint.nat (wsl'.len - W64 2) = (sint.Z (wsl'.len - W64 2)).toNat := rfl
                    omega
                  ihave #Hin : ownElements (slice.slice wsl' GoSlice (W64 0) (wsl'.len - W64 2))
                      (inputs.reverse.map ofU8) $$ [Hel']
                  · rw [← htake]
                    iapply ownElements_take wsl' _ (wsl'.len - W64 2) hk2
                    iexact Hel'
                  wp_auto
                  wp_apply wpEngineSetStack vm minimal stack _ _ hstk $$ [$Hst $Hin] as Hst
                  rw [List.map_reverse, List.reverse_reverse]
                  wp_apply wpIsWitnessVersionActive vm wp (W64 1) (W64 1) $$ [$Hwp $Hwv]
                    as ⟨Hwp, Hwv⟩
                  rw [decide_eq_false hwp]
                  wp_auto
                  have hinl : inputs.length < 2 ^ 31 := by
                    have : (_root_.BtcLean.Script.Taproot.stripAnnex wit).length ≤
                        wit.length := by
                      unfold _root_.BtcLean.Script.Taproot.stripAnnex
                      split
                      · simp
                      · exact le_refl _
                    omega
                  wp_apply wpDepth _ minimal _ $$ [$Hst] as Hst
                  simp only [List.length_map]
                  have hz1 : sint.Z (W32 (inputs.length : Int)) = inputs.length := by
                    have := TxscriptTokenizer.sint_W32 (inputs.length : Int) ⟨by omega, by omega⟩
                    exact this
                  have c1000 : sint.Z (W32 1000) = 1000 := rfl
                  have hinm : ∀ e ∈ inputs, e ∈ wit := by
                    intro e he
                    apply mem_of_mem_stripAnnex
                    rw [← List.reverse_reverse (_root_.BtcLean.Script.Taproot.stripAnnex wit),
                      hrev]
                    simp [he]
                  by_cases hbig : 1000 < inputs.length
                  · rw [decide_eq_true (by omega)]
                    wp_auto
                    simp only [txscript.v2.ErrStackOverflow]
                    wp_apply wpScriptError
                    have hbad : elementsOk 1 inputs = false := by
                      unfold elementsOk; simp [hbig]
                    rw [hbad]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    iapply HΦ
                    isplitl [Hwp Hwv Hfl Hver Hb16]
                    · iframe; try iexact Hprog
                    ileft
                    unfold witnessPost
                    isplitr
                    · ipureintro; simp [interface.mkOk]
                    isplitl [Hss]
                    · iexists _; iexact Hss
                    isplitl [Htc]
                    · iexists _; iexact Htc
                    iexists _; iexact Hst
                  · rw [decide_eq_false (by omega)]
                    wp_auto
                    wp_apply wpEngineGetStack W.getStack vm minimal (inputs.map ofU8)
                      (by simp only [List.length_map]; omega) $$ [$Hst] as %out ⟨Hst, #Hout⟩
                    rw [← List.map_reverse]
                    unfold ownElements
                    icases Hout with ⟨%ws4, #Hws4, %Hwsl4, #Hwse⟩
                    ihave %Houtl := ownSlice_len $$ Hws4
                    have e3 : sint.nat out.len = (sint.Z out.len).toNat := rfl
                    ihave IH : iprop(∃ (k : w64) (we : GoSlice),
                        "i" ∷ i_ptr ↦ k ∗ "witElement" ∷ witElement_ptr ↦ we ∗
                        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z out.len ∧
                          ∀ j e, j < (sint.Z k).toNat → inputs.reverse[j]? = some e →
                            e.length ≤ 520⌝)
                        $$ [i witElement]
                    · iexists _, _
                      iframe
                      ipureintro
                      refine ⟨le_refl _, Houtl.2, ?_⟩
                      intro j e hj; simp at hj
                    wp_for IH
                    obtain ⟨hk0, hkl, hall⟩ := Hk
                    wp_if_destruct
                    · have hlt : (sint.Z k).toNat < ws4.length := by have := Houtl.1; omega
                      obtain ⟨it, hit⟩ : ∃ it, ws4[(sint.Z k).toNat]? = some it :=
                        ⟨_, List.getElem?_eq_getElem hlt⟩
                      obtain ⟨e, he⟩ : ∃ e, inputs.reverse[(sint.Z k).toNat]? = some e :=
                        ⟨_, List.getElem?_eq_getElem (by
                          simp only [List.length_map, List.length_reverse] at Hwsl4
                          simp only [List.length_reverse]; omega)⟩
                      ihave #Hit := BigSepL.bigSepL_lookup
                        (Φ := fun _ x => (x.1 ↦*□ x.2 : IProp GF)) (i := (sint.Z k).toNat)
                        (x := (it, ofU8 e))
                        (List.getElem?_zip_eq_some.mpr ⟨hit, by rw [List.getElem?_map, he]; rfl⟩)
                        $$ Hwse
                      ihave %Hitl := ownSlice_len $$ Hit
                      rw [ite_eq_left (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len from
                        ⟨hk0, Hif⟩)]
                      wp_apply wp_load_slice_index out (sint.Z k) ws4 DFrac.discard it hk0
                        $$ [] as -
                      · iframe Hws4; ipureintro; exact hit
                      have hitn : sint.Z it.len = (e.length : Int) := by
                        dsimp only at Hitl
                        simp only [TxscriptCrypto.ofU8, List.length_map] at Hitl
                        have : sint.nat it.len = (sint.Z it.len).toNat := rfl
                        omega
                      have c520 : sint.Z (W64 520) = 520 := rfl
                      wp_if_destruct
                      · simp only [txscript.v2.ErrElementTooBig]
                        wp_apply wpScriptError
                        wp_for_post
                        have hbad : elementsOk 1 inputs = false :=
                          elementsOk_false_of_mem (le_refl 1)
                            (List.mem_reverse.mp (List.mem_of_getElem? he)) (by omega)
                        rw [hbad]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        iapply HΦ
                        isplitl [Hwp Hwv Hfl Hver Hb16]
                        · iframe; try iexact Hprog
                        ileft
                        unfold witnessPost
                        isplitr
                        · ipureintro; simp [interface.mkOk]
                        isplitl [Hss]
                        · iexists _; iexact Hss
                        isplitl [Htc]
                        · iexists _; iexact Htc
                        iexists _; iexact Hst
                      · wp_for_post
                        iframe
                        iexists _, _
                        iframe
                        ipureintro
                        have hadv : sint.Z (k + W64 1) = sint.Z k + 1 := by word
                        refine ⟨by omega, by omega, ?_⟩
                        intro j e' hj hj'
                        by_cases hjk : j < (sint.Z k).toNat
                        · exact hall j e' hjk hj'
                        · have : j = (sint.Z k).toNat := by omega
                          subst this
                          rw [he] at hj'
                          cases hj'
                          omega
                    · have hend : (sint.Z k).toNat = inputs.length := by
                        simp only [List.length_map, List.length_reverse] at Hwsl4; omega
                      have hok : elementsOk 1 inputs = true := by
                        apply elementsOk_of_le (fun _ => by omega)
                        intro e he
                        obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mpr he)
                        exact hall j e (by
                          rw [hend, ← List.length_reverse]
                          exact (List.getElem?_eq_some_iff.mp hj).1) hj
                      rw [hok]
                      simp only [↓reduceIte]
                      have hbud : sint.Z (W32 50 + W32 (sint.Z (W64 (goWitnessSize wit : Int)))) =
                          (_root_.BtcLean.Script.witnessSerializedSize wit : Int) + 50 := by
                        have hge : ∀ e ∈ wit, e.length < 2 ^ 64 := by
                          intro e he
                          have := length_le_goWitnessSize he
                          omega
                        rw [← goWitnessSize_eq wit (by omega) hge]
                        have h64 : sint.Z (W64 (goWitnessSize wit : Int)) = goWitnessSize wit := by
                          have := TxscriptTokenizer.sint_W64 (goWitnessSize wit : Int)
                            ⟨by omega, by omega⟩
                          exact this
                        rw [h64]
                        word
                      iapply HΦ
                      isplitl [Hwp Hwv Hfl Hver Hb16]
                      · iframe; try iexact Hprog
                      ileft
                      unfold witnessPost
                      isplitr
                      · ipureintro; rfl
                      isplitl [Hss Hcap']
                      · iexists ss', wsc
                        iframe
                        isplitr
                        · iexact Hss'
                        iexact Hscr2
                      iframe
                      dsimp only
                      iexists t
                      iframe
                      isplitr
                      · ipureintro; exact Htn
                      isplitl [Hann]
                      · unfold ownTapAnnex
                        iexists a, ab
                        iframe
                        isplitr
                        · iexact Hab
                        ipureintro; exact hannE
                      ipureintro; exact hbud
                · have he : err3 ≠ interface.nil := fun h => ht (Herr3.mp h).2
                  have ht' : (Token.tokenize script).isNone = true := by simpa using ht
                  rw [ht']
                  simp only [↓reduceIte]
                  cases err3 with
                  | nil => exact absurd rfl he
                  | ok i =>
                    wp_auto
                    iapply HΦ
                    isplitl [Hwp Hwv Hfl Hver Hb16]
                    · iframe; try iexact Hprog
                    ileft
                    unfold witnessPost
                    isplitr
                    · ipureintro; simp
                    isplitl [Hss]
                    · iexists _; iexact Hss
                    isplitl [Htc]
                    · iexists _; iexact Htc
                    iexists _; iexact Hst
            · -- Another leaf version: no scan; the leaf succeeds unexecuted.
              rw [decide_eq_false (fun h => hlv (hlvb.mp h))]
              wp_auto
              rw [ite_eq_right (fun h => hlv h.1)]
              rw [decide_eq_false (fun h => hlv (hlvb.mp h)), ite_eq_left hlv]
              wp_auto
              wp_apply wpHasFlag vm fl (W32 131072) $$ [$Hfl] as Hfl
              cases hV : hasFlagBit fl (W32 131072)
              · wp_auto
                iapply HΦ
                isplitl [Hwp Hwv Hfl Hver Hb16]
                · iframe; try iexact Hprog
                ileft
                unfold witnessPost
                isplitr
                · ipureintro; rfl
                iframe
                isplitr
                · ipureintro; exact Htn
                unfold ownTapAnnex
                iexists a, ab
                iframe
                isplitr
                · iexact Hab
                ipureintro; exact hannE
              · -- the DISCOURAGE bit set: an error where the outcome succeeds
                have hnex : ¬ Exact := fun hx => by
                    have h2 : hasFlagBit fl (W32 131072) = false := hpolV hx
                    rw [h2] at hV; cases hV
                wp_auto
                wp_apply wpScriptError
                iapply HΦ
                isplitl [Hwp Hwv Hfl Hver Hb16]
                · iframe; try iexact Hprog
                iright
                isplitr
                · ipureintro; exact hnex
                unfold witnessPost
                isplitr
                · ipureintro; simp [interface.mkOk]
                isplitl [Hss]
                · iexists _; iexact Hss
                isplitl [Htc]
                · iexists _; iexact Htc
                iexists _; iexact Hst
          · have he : err2 ≠ interface.nil := fun h => htw (Herr2.mp h)
            rw [ite_eq_left htw]
            cases err2 with
            | nil => exact absurd rfl he
            | ok i =>
              wp_auto
              iapply HΦ
              isplitl [Hwp Hwv Hfl Hver Hb16]
              · iframe; try iexact Hprog
              ileft
              unfold witnessPost
              isplitr
              · ipureintro; simp
              isplitl [Hss]
              · iexists _; iexact Hss
              isplitl [Htc]
              · iexists _; iexact Htc
              iexists _; iexact Hst

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- For an unwrapped 32-byte version 1 program, with the two Taproot
DISCOURAGE flags off, a recorded program, a data stack of fewer than `2 ^ 31`
items, the input's own witness `w` (fewer than `2 ^ 31` elements, Go size
below `2 ^ 31 - 50`), a non-negative index naming the input, one spent output
per input and `prevOuts` holding the signed input's spent output,
`VerifyWitnessProgramSpec` holds. -/
theorem wpVerifyWitnessProgram_taproot (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (w : _root_.BtcLean.WitnessStack)
    (hv : wv = W64 1) (h32 : prog.length = 32) (hb : b16 = false)
    (hpolS : hasFlagBit fl flagDiscourageOpSuccess = false)
    (hpolV : hasFlagBit fl flagDiscourageUpgradeableTaprootVersion = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : goWitnessSize wit + 50 < 2 ^ 31)
    (hidx : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hw : tx.witnesses[(sint.Z idx).toNat]? = some w) (hwit : wit = w.val.map (·.val))
    (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z idx).toNat]? = some o →
      outs[(sint.Z idx).toNat]? = some (some o)) :
    VerifyWitnessProgramSpec T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc spent := by
  have : Persistent (TxscriptSighash.sigHashesV1 (GF := GF) hc tx.body spent) := by
    unfold TxscriptSighash.sigHashesV1; infer_instance
  have G := wpVerifyWitnessProgram_taproot_gen C K T D TD W vm wsl wit wp prog wv fl b16 ss sl
    minimal stack tbl stagL stagB tx idx po outs hc sigc
    (TxscriptSighash.sigHashesV1 hc tx.body spent)
    (fun sig => keySpendVerdict W.ops spent tx (sint.Z idx).toNat
      (_root_.BtcLean.Script.Taproot.annex? wit) (toU8 prog) sig) True hv h32 hb (fun _ => hpolS)
    (fun _ => hpolV)
    hwp hstk hwl hsize (fun sigSl raw => by
      iintro %Φ Hpre HΦ
      iapply (wpVerifyTaprootKeySpend D TD C K W.isAnnexed W.extractAnnex W.ops
        W.schnorrPubKey W.schnorrSig wp sigSl prog raw _ tx idx po outs sigc hc spent inp w
        hidx hinp hw hspent hprev) $$ [$Hpre]
      inext
      iintro %err %Herr
      iapply HΦ
      ipureintro
      rw [← hwit] at Herr
      exact ⟨Herr.mp, fun _ => Herr.mpr⟩)
  unfold VerifyWitnessProgramSpecWith at G
  unfold VerifyWitnessProgramSpec
  rw [ownKeySpendInputs_eq]
  iintro %Φ Hpre HΦ
  iapply G $$ [$Hpre]
  inext
  iintro %err ⟨Hm, Hpost⟩
  icases Hpost with (Hpost | ⟨%Hf, -⟩)
  · iapply HΦ; iframe
  · exact absurd trivial Hf

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- **The Taproot case with previous outputs that may be unresolved.** For an
unwrapped 32-byte version 1 program, under the hypotheses of
`wpVerifyWitnessProgram_taproot` with, in place of the signed input's
resolved previous output, previous-output entries agreeing with the spent
outputs where resolved, `VerifyWitnessProgramSpecAny` holds: on the key path
the hash cache may be `nil`, and the method returns the outcome of
`goWitnessOutcome` or a non-`nil` error. -/
theorem wpVerifyWitnessProgram_taproot_any (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : WitnessProgramDeps T)
    (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (wp : GoSlice) (prog : List w8)
    (wv : w64) (fl : w32) (b16 : Bool) (ss : GoSlice) (sl : List GoSlice) (minimal : Bool)
    (stack : List (List w8)) (tbl : Loc) (stagL stagB : GoSlice) (tx : _root_.BtcLean.Tx)
    (idx : w64) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut)) (hc sigc : Loc)
    (spent : List _root_.BtcLean.TxOut)
    (inp : _root_.BtcLean.TxIn) (w : _root_.BtcLean.WitnessStack)
    (hv : wv = W64 1) (h32 : prog.length = 32) (hb : b16 = false)
    (hwp : wp ≠ slice.nil) (hstk : stack.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : goWitnessSize wit + 50 < 2 ^ 31)
    (hidx : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hw : tx.witnesses[(sint.Z idx).toNat]? = some w) (hwit : wit = w.val.map (·.val))
    (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z idx).toNat]? = some (some o) → spent[(sint.Z idx).toNat]? = some o) :
    VerifyWitnessProgramSpecAny T D TD W vm wsl wit wp prog wv fl b16 ss sl minimal stack tbl
      stagL stagB tx idx po outs hc sigc spent := by
  have : Persistent (iprop(⌜hc = null⌝ ∨ TxscriptSighash.sigHashesV1 (GF := GF) hc tx.body
      spent)) := by
    unfold TxscriptSighash.sigHashesV1; infer_instance
  exact wpVerifyWitnessProgram_taproot_gen C K T D TD W vm wsl wit wp prog wv fl b16 ss sl
    minimal stack tbl stagL stagB tx idx po outs hc sigc _ _ False hv h32 hb (fun h => h.elim)
    (fun h => h.elim)
    hwp hstk hwl hsize (fun sigSl raw => by
      iintro %Φ Hpre HΦ
      iapply (wpVerifyTaprootKeySpend_any D TD C K W.isAnnexed W.extractAnnex W.ops
        W.schnorrPubKey W.schnorrSig wp sigSl prog raw _ tx idx po outs sigc hc spent inp w
        hidx hinp hw hspent hag) $$ [$Hpre]
      inext
      iintro %err %Herr
      iapply HΦ
      ipureintro
      rw [← hwit] at Herr
      exact ⟨Herr, fun h => h.elim⟩)

end

end
end Setup
end TxscriptEngine
end Perennial
