import Txscript.Engine.Sig.Go.CheckSigLegacy
import Txscript.Engine.Sig.Go.DepsProved

/-!
  # Legacy `opcodeCheckSig` with the proved `removeSignature` and sighash

  `wpOpcodeCheckSigLegacyProved` is `wpOpcodeCheckSigLegacy` with the two
  `SigDeps` fields `removeSignature` and `calcSignatureHash` replaced by
  their proved triples (`wpVerifyBaseProved`, `DepsProved.lean`); the other
  `SigDeps` fields are still used. The proof is `wpOpcodeCheckSigLegacy`'s
  with that one call changed.

  The triple adds what those triples assume: the byte-equality, sighash and
  `LittleEndian` contracts, the opcode table (`isOpcodeTable`, read-only), and
  `RemovalFits` for the script code and a non-empty signature on the stack:
  the signature is shorter than `2 ^ 63 - 5` bytes and the script code after
  signature removal tokenizes to its end with fewer than `2 ^ 31` bytes.

  Checked claims:
  * `wpOpcodeCheckSigLegacyProved`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptSighash (SighashContracts)
open TxscriptTokenizer (isOpcodeTable LittleEndianUint16Spec LittleEndianUint32Spec)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

/-- What the proved `removeSignature` and `calcSignatureHash` triples need of
a script code and a signature: the signature is shorter than `2 ^ 63 - 5`
bytes, and the script code with the signature removed has fewer than
`2 ^ 31` bytes and tokenizes to its end. -/
def RemovalFits (code sig : List UInt8) : Prop :=
  sig.length + 5 < 2 ^ 63 ∧ (Sig.removeSignature code sig).1.length < 2 ^ 31 ∧
    (_root_.BtcLean.Script.Token.tokenize (Sig.removeSignature code sig).1).isSome

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
variable [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]

variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
variable [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
variable [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
variable [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
variable [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
variable [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
variable [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- **`opcodeCheckSig` in a legacy script, with `removeSignature` and
`calcSignatureHash` from their triples** (module header). -/
theorem wpOpcodeCheckSigLegacyProved
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (beq : BytesEqualContract (GF := GF))
    (K : SighashContracts GF) (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (lcs : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram = slice.nil)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (hsmall : s.stack.length < 2 ^ 30)
    (hrm : ∀ (pk sig : List UInt8) (rest : List (List UInt8)), s.stack = pk :: sig :: rest →
      sig ≠ [] → RemovalFits ((toU8 v.scriptBytes).drop (SigEnv.lastCodeSep s)) sig)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hL : ∀ code ht, ops.legacySighash code ht =
      (_root_.BtcLean.Script.Sighash.legacy code tx (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        isOpcodeTable tbl ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSig [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        ModelPost vm m (checkSig ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := true,
            witnessV0Active := false, taprootActive := false, script := toU8 v.scriptBytes } s)
          err }} := by
  wp_start as ⟨Hm, Hd, Hlcs, #Hview, Hscripts, #Htx, #Htbl, #Hg⟩
  set env : SigEnv := ⟨m.flags, m.dstackMinimal, true, false, false, toU8 v.scriptBytes⟩
    with henv
  have eT : env.taprootActive = false := rfl
  have eW : env.witnessV0Active = false := rfl
  have eP : env.witnessProgramNil = true := rfl
  have eF : env.flags = m.flags := rfl
  icases ownMode_sigFields vm m $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hlcs hlcs2 hrm ⊢
  unfold checkSig
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err Hpost
  rcases st with _ | ⟨pk, rest⟩
  · -- An empty stack.
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [popByteArray, bind, Except.bind, ModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists []; iExactEq Hd; rfl
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hpk, Hd⟩
  subst Herr
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (rest.map ofU8)
    (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %so2 %err2 Hpost
  rcases rest with _ | ⟨sig, rest⟩
  · simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [popByteArray, bind, Except.bind, ModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists []; iExactEq Hd; rfl
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hsig, Hd⟩
  subst Herr
  wp_auto
  -- CONST_SCRIPTCODE, read with no witness program: the bit is clear.
  rw [show decide (m.witnessProgram = slice.nil) = true by simp [hprog]]
  wp_auto
  simp only [txscript.v2.ScriptVerifyConstScriptCode]
  wp_apply wpHasFlag vm m.flags (W32 1048576) $$ [$Hf] as Hf
  rw [show hasFlagBit m.flags (W32 1048576) = false from hpol _ (by decide)]
  wp_auto
  rw [htap]
  ihave %HlenSig := ownSlice_len $$ Hsig
  have env_v0 : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = false := by
    simp [hprog]
  have hcE : env.hasFlag flagConstScriptCode = false := hpol _ (by decide)
  simp only [popByteArray, bind, Except.bind, hcE, eP, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rcases sig with _ | ⟨b0, sigt⟩
  · -- An empty signature: the key's encoding check, then `false`.
    have hz : sint.Z so2.len < sint.Z (W64 1) := by
      have := sliceLen_Z HlenSig; simp at this; rw [this]; decide
    wp_auto
    rw [decide_eq_true hz]
    wp_auto
    wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion so (ofU8 pk)
      DFrac.discard $$ [$Hf $Hwp $Hwv] as %err ⟨Hf, Hwp, Hwv, -, %Herr⟩
    on_goal 1 => iexact Hpk
    rw [env_v0, TxscriptCrypto.toU8_ofU8, checkPubKeyEncoding_of_policyOffMinimal hpol] at Herr
    change err = interface.nil at Herr
    subst Herr
    wp_auto
    wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [eT, eW, eF, Bool.not_false, Bool.true_and, List.length_nil, Nat.lt_one_iff,
      decide_true, ↓reduceIte, checkPubKeyEncoding_of_policyOffMinimal hpol, ModelPost, pushBool,
      pushByteArray]
    isplitr
    · ipureintro; trivial
    · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
  · -- A non-empty signature: the legacy verifier.
    have hnz : ¬ sint.Z so2.len < sint.Z (W64 1) := by
      have := sliceLen_Z HlenSig; simp at this; rw [this]; simp
    wp_auto
    rw [decide_eq_false hnz]
    wp_auto
    rw [show decide (true = decide (m.witnessProgram = slice.nil)) = true by simp [hprog]]
    wp_auto
    simp only [eT, eP, Bool.not_false, Bool.true_and, List.length_cons, Nat.lt_one_iff,
      Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, selectVerifier,
      newBaseSigVerifier, bind, Except.bind]
    unfold ownSigView
    icases Hview with ⟨#HtxIdx, #Hamt, #Hpo, #Hsc, #Hhc, #HsList, #Hscript, %Hget, -⟩
    have hne : ofU8 (b0 :: sigt) ≠ [] := by simp
    have hlcs' : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ (v.scriptBytes.length : Int) := by omega
    wp_apply wpNewBaseSigVerifier C ops env hP hS vm m.flags m.witnessProgram m.witnessVersion rfl
      env_v0.symm v.scripts v.scriptList
      m.scriptIdx v.script v.scriptBytes lcs hsi Hget hlcs' so so2 (ofU8 pk) (ofU8 (b0 :: sigt)) hne
      D.ecdsaErr D.ecdsaErr_ne_nil $$ [Hf Hwp Hwv Hscripts Hsi Hlcs] as %vr %err ⟨Hfs, Hpost⟩
    on_goal 1 => (
      unfold ownBaseFields
      isplitl [Hf Hwp Hwv Hscripts Hsi Hlcs]
      · iframe; isplitr; iexact HsList; iexact Hscript
      isplitr; iexact Hpk; isplitr; iexact Hsig
      unfold ownSigGlobals; icases Hg with ⟨Hpg, -⟩; iexact Hpg)
    rw [TxscriptCrypto.toU8_ofU8, TxscriptCrypto.toU8_ofU8]
    unfold ownBaseFields
    icases Hfs with ⟨Hf, Hwp, Hwv, Hscripts, -, -, Hsi, Hlcs⟩
    unfold BaseOutcome
    obtain ⟨init, last, hil⟩ := List.eq_nil_or_concat (b0 :: sigt) |>.resolve_left (by simp)
    simp only [List.concat_eq_append] at hil
    rcases hr : parseBaseSigAndPubkey ops env pk (b0 :: sigt) with e | h
    · icases Hpost with %Hrel
      rcases parseBase_error_of_policyOff (env := env) hpol (hil ▸ hr) with rfl | rfl
      · -- A DER error: a script error, which `errors.As` recognizes.
        obtain ⟨-, hsv⟩ := Hrel
        obtain ⟨c, d, rfl⟩ := hsv rfl
        simp only [interface.mkOk]
        wp_auto
        rw [show (GoInterface.ok ⟨txscript.v2.Error.ty, #(txscript.v2.Error.mk c d)⟩) =
          interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk c d) from rfl]
        wp_apply D.errorsAsScript c d scriptErr_ptr _ $$ [$scriptErr] as -
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        simp only [SigError.isScriptError, ↓reduceIte, ModelPost]
        isplitr
        · ipureintro; exact scriptErrorValue_ne_nil _ _
        · iexists _; iExactEq Hd; rfl
      · -- A parse failure: `errECDSAParse`, not a script error; push false.
        change err = D.ecdsaErr at Hrel
        subst Hrel
        have hEA := D.errorsAsEcdsa
        obtain ⟨ie, hie⟩ : ∃ ie, D.ecdsaErr = GoInterface.ok ie := by
          cases h : D.ecdsaErr with
          | nil => exact absurd h D.ecdsaErr_ne_nil
          | ok ie => exact ⟨ie, rfl⟩
        rw [hie] at hEA ⊢
        dsimp only
        wp_auto
        wp_apply hEA scriptErr_ptr _ $$ [$scriptErr] as -
        have hnf : hasFlagBit m.flags (W32 512) = false := hpol _ (by decide)
        simp only [txscript.v2.ScriptVerifyNullFail]
        wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
        rw [hnf]
        wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        have hnf' : env.hasFlag flagNullFail = false := hpol _ (by decide)
        simp only [SigError.isScriptError, Bool.false_eq_true, ↓reduceIte, ModelPost, pushBool,
          pushByteArray, finishCheckSig, finishValid, eT, hnf', Bool.not_false,
          Bool.false_and, Bool.and_false]
        isplitr
        · ipureintro; trivial
        · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
    · -- A parsed verifier: verify, then the policy tests, then push the verdict.
      icases Hpost with ⟨%Herr, %Hk, #Hrep⟩
      subst Herr
      dsimp only
      obtain ⟨hf1, hf2, hf3⟩ := hrm pk (b0 :: sigt) rest rfl (by simp)
      have hcode : Sig.removeSignature (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat))
          (toU8 (ofU8 (b0 :: sigt))) = Sig.removeSignature ((toU8 v.scriptBytes).drop
            (SigEnv.lastCodeSep ⟨pk :: (b0 :: sigt) :: rest, alt, conds, opc, opos, csep, wt⟩))
            (b0 :: sigt) := by
        rw [TxscriptCrypto.toU8_ofU8, hlcs, Int.toNat_natCast]
        simp only [TxscriptCrypto.toU8, List.map_drop]
      try wp_auto
      wp_apply wpVerifyBaseProved D C beq K le16 le32 tbl verifier_ptr vr Hk vm so so2 h
        (ofU8 pk) (ofU8 (b0 :: sigt)).dropLast (ofU8 (b0 :: sigt))
        (v.scriptBytes.drop (sint.Z lcs).toNat) tx v.txIdx v.sigCache
        (by simpa [TxscriptCrypto.ofU8] using hf1) (by rw [hcode]; exact hf2)
        (by rw [hcode]; exact hf3) hidx hidx2
        $$ [$verifier] as verifier
      on_goal 1 => (
        isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr; iexact Htx
        isplitr; iexact HtxIdx; isplitr; iexact Hsc; isplitr; iexact Htbl; iexact Hg)
      have hnf : hasFlagBit m.flags (W32 512) = false := hpol _ (by decide)
      generalize hval : _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 (ofU8 pk))
        (toU8 (ofU8 (b0 :: sigt)).dropLast)
        (_root_.BtcLean.Script.Sighash.legacy
          (_root_.BtcLean.Script.findAndDelete
            (toU8 (List.drop (sint.Z lcs).toNat v.scriptBytes))
            (_root_.BtcLean.Script.pushEncoding (toU8 (ofU8 (b0 :: sigt)))))
          tx (sint.Z v.txIdx).toNat h).bytes = val
      have hvalid : ops.ecdsaVerify pk (b0 :: sigt).dropLast
          (ops.legacySighash (removeSignature (env.subScript
            ⟨rest, alt, conds, opc, opos, csep, wt⟩) (b0 :: sigt)).1 h) = val := by
        rw [hV, hL, ← hval]
        have e1 : (sint.Z lcs).toNat =
            SigEnv.lastCodeSep ⟨rest, alt, conds, opc, opos, csep, wt⟩ := by
          rw [hlcs]; simp [SigEnv.lastCodeSep]
        simp only [TxscriptCrypto.toU8_ofU8, TxscriptCrypto.toU8, List.map_dropLast, List.map_drop,
          e1, SigEnv.subScript, removeSignature, henv]
      cases val
      all_goals (try wp_auto)
      all_goals try (
        simp only [txscript.v2.ScriptVerifyNullFail]
        wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
        rw [hnf]
        wp_auto)
      all_goals wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) _ $$ [$Hd] as Hd
      all_goals (
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        have hnf' : env.hasFlag flagNullFail = false := hpol _ (by decide)
        simp only [finishCheckSig, finishValid, SigVerifier.verify, hvalid, hnf', eT,
          Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, ModelPost, pushBool,
          pushByteArray]
        isplitr
        · ipureintro; trivial
        · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl)


end

end Sig
end TxscriptEngine
end Perennial
