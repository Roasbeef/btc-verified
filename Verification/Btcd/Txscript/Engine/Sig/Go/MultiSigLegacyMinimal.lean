import Txscript.Engine.Sig.Go.MultiSigLegacy
import Txscript.Engine.Sig.EncodingMinimal

/-!
  # `opcodeCheckMultiSig` in a legacy script, MINIMALDATA free

  `wpOpcodeCheckMultiSigLegacy` (`MultiSigLegacy.lean`) is stated for every
  value of the data stack's minimal flag (the model reads the counts with
  `popInt env.dstackMinimal`), but under `PolicyOff`, which also clears the
  MINIMALDATA bit of the flag word. The proof reads only the CONST_SCRIPTCODE,
  NULLFAIL, STRICTENC, LOW_S and WITNESS_PUBKEYTYPE bits, so it holds under
  `PolicyOffMinimal` (`FlagsMinimal.lean`): `wpOpcodeCheckMultiSigLegacy_minimal`
  is its statement with that hypothesis, by the same proof with the
  `…_of_policyOffMinimal` encoding lemmas (`EncodingMinimal.lean`).

  CONST_SCRIPTCODE is free: the signature-removal loop carries, besides the
  script code removed so far, that the model's `removeSignatures` over all
  signatures equals its run over the signatures not yet removed from that
  code. With the bit set and a signature found, the loop returns
  `ErrNonConstScriptCode` and the model fails at the same signature.

  Snapshot bodies unfolded: those of `MultiSigLegacy.lean`.

  Checked claims:
  * `wpOpcodeCheckMultiSigLegacy_minimal`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts wpECDSASignatureParses)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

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
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions] [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

attribute [-instance] go.SliceSemantics.composite_literal_slice

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
-- The handler is one Go function with four loops, proved in one Iris proof.
/-- **`opcodeCheckMultiSig` in a legacy script.** With no taproot context and
no witness program, under `PolicyOffMinimal`, with the last code separator inside the
running script, an input index naming an input, an operation count below
`2 ^ 62` and a small data stack, `opcodeCheckMultiSig` returns the Go-order
model's outcome `checkMultiSig ops (legacyEnv m v) s` on the data stack and
`numOps` (`MultiSigPost`), and leaves the mode and `lastCodeSep` unchanged
(module header). -/
theorem wpOpcodeCheckMultiSigLegacy_minimal
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (lcs nops : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram = slice.nil)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hnops : sint.Z nops = (s.opCount : Int)) (hopc : s.opCount < 2 ^ 62)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (hsmall : s.stack.length < 2 ^ 30)
    (hfit : ∀ x ∈ s.stack, x.length ≤ 0xffff)
    (hcl : ((toU8 v.scriptBytes).drop (SigEnv.lastCodeSep s)).length < 2 ^ 31)
    (hct : (_root_.BtcLean.Script.Token.tokenize
      ((toU8 v.scriptBytes).drop (SigEnv.lastCodeSep s))).isSome)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hL : ∀ code ht, ops.legacySighash code ht =
      (_root_.BtcLean.Script.Sighash.legacy code tx (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"numOps" vm ↦ nops ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckMultiSig [])) (Val #opp))
        (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        MultiSigPost vm m (checkMultiSig ops (legacyEnv m v) s) err }} := by
  wp_start as ⟨Hm, Hd, Hlcs, Hn, #Hview, Hscripts, #Htx, #Hg⟩
  icases ownMode_sigFields vm m $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  unfold ownSigView
  icases Hview with ⟨#HtxIdx, #Hamt, #Hpo, #Hsc, #Hhc, #HsList, #Hscript, %Hget, -⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hlcs hlcs2 hnops hopc hfit ⊢
  have htok0 : (_root_.BtcLean.Script.Token.tokenize
      (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat))).isSome ∧
      (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat)).length < 2 ^ 31 := by
    have e : (sint.Z lcs).toNat = SigEnv.lastCodeSep ⟨st, alt, conds, opc, opos, csep, wt⟩ := by
      rw [hlcs]; simp
    rw [e]
    simp only [TxscriptCrypto.toU8, List.map_drop] at hct hcl ⊢
    exact ⟨hct, hcl⟩
  wp_auto
  rw [htap]
  wp_auto
  wp_apply wpPopInt (dstackRef vm) m.dstackMinimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %n %err Hpost
  have hn0 : 0 ≤ sint.Z nops := by omega
  generalize hR : checkMultiSig ops (legacyEnv m v) _ = R
  unfold checkMultiSig at hR
  simp only [legacyEnv, Bool.false_eq_true, ↓reduceIte, popInt, popByteArray, bind,
    Except.bind] at hR
  rcases st with _ | ⟨top, tail⟩
  · -- An empty stack.
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error [] nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
    iExactEq Hd; rfl
  simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
  icases Hpost with ⟨%Hres, Hd⟩
  simp only at hR
  cases hread : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 top with
  | none =>
    rw [hread] at Hres hR
    obtain ⟨rfl, Herr⟩ := Hres
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ Herr hn0)
    iframe
  | some k =>
  rw [hread] at Hres hR
  obtain ⟨rfl, Hk⟩ := Hres
  have hk := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hread
  simp only [clampInt32_of_abs_lt (by simpa using hk)] at hR
  wp_auto
  wp_apply wpPtrInt32 numKeys_ptr n $$ [$numKeys] as %r ⟨numKeys, %Hr⟩
  have hrk : sint.Z r = k := by rw [Hr, Hk]; simp at hk; rw [abs_lt] at hk; omega
  have hk' : -2 ^ 31 < k ∧ k < 2 ^ 31 := by simp at hk; rw [abs_lt] at hk; omega
  have hkZ : sint.Z (W64 k) = k := by word
  rw [hrk]
  wp_if_destruct
  · -- A negative key count.
    have hneg : k < 0 := by rw [hkZ] at Hif; simpa using Hif
    simp only [hneg, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidPubKeyCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
  have hpos : ¬ k < 0 := by rw [hkZ] at Hif; simpa using Hif
  simp only [hpos, ↓reduceIte] at hR
  wp_if_destruct
  · -- Too many keys.
    have hbig : k > 20 := by rw [hkZ, show sint.Z (W64 20) = 20 from rfl] at Hif; exact Hif
    simp only [hbig, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidPubKeyCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ nops ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _) hn0)
    iframe
  have hsm : ¬ k > 20 := by
    rw [hkZ, show sint.Z (W64 20) = 20 from rfl] at Hif; simpa using Hif
  simp only [hsm, ↓reduceIte] at hR
  have hops : sint.Z (nops + W64 k) = (opc : Int) + k := by
    rw [← hkZ, ← hnops]; word
  wp_if_destruct
  · -- Too many operations.
    have hbig : opc + k.toNat > 201 := by
      have := Hif; rw [hops, show sint.Z (W64 201) = 201 from rfl] at this; omega
    simp only [hbig, ↓reduceIte] at hR
    rw [show txscript.v2.errStrMaxOps = #(go!"exceeded max operation limit of 201") from rfl]
    wp_auto
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hsm2 : ¬ opc + k.toNat > 201 := by
    have := Hif; rw [hops, show sint.Z (W64 201) = 201 from rfl] at this; omega
  simp only [hsm2, ↓reduceIte, popN_eq] at hR
  have l0 : sint.Z (W64 0) = 0 := rfl
  wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 k) (by rw [hkZ, l0]; omega)
    as %ksl0 ⟨Hks0, Hcap0, -⟩
  rw [List.replicate_zero]
  ihave Hk0 := ownKeys_nil (GF := GF)
  -- The key loop: `j` keys popped into `slots`.
  ihave IH : iprop(∃ (iw : w64) (j : Nat) (ksl : GoSlice) (slots : List GoSlice),
      "i" ∷ i_ptr ↦ iw ∗ "pubKeys" ∷ pubKeys_ptr ↦ ksl ∗
      "Hks" ∷ ksl ↦* slots ∗ "Hcap" ∷ ownSliceCap GoSlice ksl (DFrac.own 1) ∗
      "Hd" ∷ ownStack (dstackRef vm) m.dstackMinimal ((tail.drop j).map ofU8) ∗
      "#Hkeys" ∷ ownKeys slots (tail.take j) ∗
      "%Hj" ∷ ⌜sint.Z iw = j ∧ (j : Int) ≤ k ∧ j ≤ tail.length⌝)
    $$ [i pubKeys Hks0 Hcap0 Hd Hk0]
  · iexists (W64 0), 0, ksl0, []
    simp only [List.drop_zero, List.take_zero]
    iframe
    isplitl [Hk0]
    · iexact Hk0
    · ipureintro; omega
  wp_for IH
  wp_if_destruct
  · have hjk : (j : Int) < k := by rw [hkZ, Hj.1] at Hif; exact Hif
    wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail.drop j).map ofU8)
      (by simp only [List.length_map, List.length_drop]; simp at hsmall; omega) $$ [$Hd]
      as %so %err2 Hpost
    cases hdrop : tail.drop j with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Hpost, Hd⟩
      obtain ⟨rfl, rfl⟩ := Hpost
      simp only [stackError]
      wp_auto
      wp_for_post
      have hlen : tail.length ≤ j := List.drop_eq_nil_iff.mp hdrop
      have hno : ¬ k.toNat ≤ tail.length := by omega
      simp only [hno, ↓reduceIte] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
      iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨%Herr, #Hso, Hd⟩
      subst Herr
      wp_auto
      wp_apply wp_slice_literal [so]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := GoSlice) (t := go.byte.SliceType) ksl slots _ [so]
        (DFrac.own 1) $$ [$Hks $Hcap $Hsingle] as %grown ⟨Hgrown, Hcap, -⟩
      wp_for_post
      iframe
      have hjl : j < tail.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      have htake : tail.take (j + 1) = tail.take j ++ [x] := by
        rw [List.take_add_one, ← List.head?_drop, hdrop]; rfl
      have hrest : tail.drop (j + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      iexists iw + W64 1, j + 1, grown, slots ++ [so]
      rw [htake, hrest]
      iframe
      isplitr
      · iapply ownKeys_snoc; isplitr; iexact Hkeys; iexact Hso
      · ipureintro
        have : sint.Z (iw + W64 1) = sint.Z iw + 1 := by
          rw [Hj.1]; have := hsmall; simp at this; word
        omega
  -- The key loop ends after `k` keys.
  have hjk : j = k.toNat := by rw [hkZ, Hj.1] at Hif; omega
  subst hjk
  have hkl : k.toNat ≤ tail.length := Hj.2.2
  simp only [hkl, ↓reduceIte] at hR
  wp_apply wpPopInt (dstackRef vm) m.dstackMinimal ((tail.drop k.toNat).map ofU8)
    (by simp only [List.length_map, List.length_drop]; simp at hsmall; omega) $$ [$Hd]
    as %n2 %err3 Hpost
  cases hd1 : tail.drop k.toNat with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    simp only [hd1] at hR
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
    iExactEq Hd; rfl
  | cons sc tail2 =>
  have hfit2 : ∀ x ∈ tail2, x.length ≤ 0xffff := by
    intro x hx
    apply hfit x
    apply List.mem_cons_of_mem
    apply List.mem_of_mem_drop (i := k.toNat)
    rw [hd1]
    exact List.mem_cons_of_mem _ hx
  simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
  icases Hpost with ⟨%Hres, Hd⟩
  simp only [hd1] at hR
  cases hread2 : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 sc with
  | none =>
    rw [hread2] at Hres hR
    obtain ⟨rfl, Herr⟩ := Hres
    cases err3
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ Herr (by rw [hops]; omega))
    iframe
  | some ms =>
  rw [hread2] at Hres hR
  obtain ⟨rfl, Hms⟩ := Hres
  have hm := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hread2
  simp only [clampInt32_of_abs_lt (by simpa using hm)] at hR
  wp_auto
  wp_apply wpPtrInt32 numSigs_ptr n2 $$ [$numSigs] as %r2 ⟨numSigs, %Hr2⟩
  have hm' : -2 ^ 31 < ms ∧ ms < 2 ^ 31 := by simp at hm; rw [abs_lt] at hm; omega
  have hrm : sint.Z r2 = ms := by rw [Hr2, Hms]; omega
  have hmZ : sint.Z (W64 ms) = ms := by word
  rw [hrm]
  wp_if_destruct
  · -- A negative signature count.
    have hneg : ms < 0 := by rw [hmZ] at Hif; simpa using Hif
    simp only [hneg, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidSignatureCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hmpos : ¬ ms < 0 := by rw [hmZ] at Hif; simpa using Hif
  simp only [hmpos, ↓reduceIte] at hR
  wp_if_destruct
  · -- More signatures than keys.
    have hbig : ms > k := by rw [hmZ, hkZ] at Hif; exact Hif
    simp only [hbig, ↓reduceIte] at hR
    simp only [txscript.v2.ErrInvalidSignatureCount]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  have hmk : ¬ ms > k := by rw [hmZ, hkZ] at Hif; simpa using Hif
  simp only [hmk, ↓reduceIte] at hR
  have htl2 : tail2.length < 2 ^ 30 := by
    have := congrArg List.length hd1; simp at this hsmall; omega
  wp_apply wp_slice_make3 (V := Loc) (W64 0) (W64 ms) (by rw [hmZ, l0]; omega)
    as %ssl0 ⟨Hss0, Hscap0, -⟩
  rw [List.replicate_zero]
  ihave Hi0 := ownInfos_nil (GF := GF)
  -- The signature loop: `j` signatures popped into fresh infos.
  ihave IH : iprop(∃ (iw : w64) (j : Nat) (ssl : GoSlice) (ptrs : List Loc),
      "i" ∷ i_ptr ↦ iw ∗ "signatures" ∷ signatures_ptr ↦ ssl ∗
      "Hss" ∷ ssl ↦* ptrs ∗ "Hscap" ∷ ownSliceCap Loc ssl (DFrac.own 1) ∗
      "Hd" ∷ ownStack (dstackRef vm) m.dstackMinimal ((tail2.drop j).map ofU8) ∗
      "Hinfos" ∷ ownInfos ptrs ((tail2.take j).map ParsedSigInfo.fresh) ∗
      "%Hj" ∷ ⌜sint.Z iw = j ∧ (j : Int) ≤ ms ∧ j ≤ tail2.length⌝)
    $$ [i signatures Hss0 Hscap0 Hd Hi0]
  · iexists (W64 0), 0, ssl0, []
    simp only [List.drop_zero, List.take_zero, List.map_nil]
    iframe
    isplitl [Hi0]
    · iexact Hi0
    · ipureintro; omega
  wp_for IH
  wp_if_destruct
  · have hjm : (j : Int) < ms := by have h := Hif; rw [hmZ, Hj.1] at h; simpa using h
    wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail2.drop j).map ofU8)
      (by simp only [List.length_map, List.length_drop]; omega) $$ [$Hd]
      as %so %err2 Hpost
    cases hdrop : tail2.drop j with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Hpost, Hd⟩
      obtain ⟨rfl, rfl⟩ := Hpost
      simp only [stackError]
      wp_auto
      wp_for_post
      have hlen : tail2.length ≤ j := List.drop_eq_nil_iff.mp hdrop
      have hno : ¬ ms.toNat ≤ tail2.length := by omega
      simp only [hno, ↓reduceIte] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
      iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨%Herr, #Hso, Hd⟩
      subst Herr
      wp_auto
      wp_apply wp_slice_literal [«$r0_ptr»]
      isplitr
      · ipureintro; rfl
      iintro %single ⟨Hsingle, -⟩
      wp_auto
      wp_apply wp_slice_append (V := Loc) (t := txscript.v2.parsedSigInfo.ty.PointerType) ssl
        ptrs _ [«$r0_ptr»] (DFrac.own 1) $$ [$Hss $Hscap $Hsingle]
        as %grown ⟨Hgrown, Hscap, -⟩
      wp_for_post
      iframe
      have hjl : j < tail2.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      have htake : tail2.take (j + 1) = tail2.take j ++ [x] := by
        rw [List.take_add_one, ← List.head?_drop, hdrop]; rfl
      have hrest : tail2.drop (j + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      iexists iw + W64 1, j + 1, grown, ptrs ++ [«$r0_ptr»]
      rw [htake, hrest]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe
      isplitl [Hinfos «$r0»]
      · iapply ownInfos_snoc
        isplitl [Hinfos]
        · iexact Hinfos
        unfold ownInfo
        iexists so
        simp only [ParsedSigInfo.fresh]
        iframe
        iexact Hso
      · ipureintro
        have : sint.Z (iw + W64 1) = sint.Z iw + 1 := by rw [Hj.1]; word
        omega
  -- The signature loop ends after `ms` signatures.
  have hjm : j = ms.toNat := by
    have h := Hif; rw [hmZ, Hj.1] at h; simp at h; omega
  subst hjm
  have hml : ms.toNat ≤ tail2.length := Hj.2.2
  simp only [hml, ↓reduceIte] at hR
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal ((tail2.drop ms.toNat).map ofU8)
    (by simp only [List.length_map, List.length_drop]; omega) $$ [$Hd] as %dsl %err4 Hpost
  cases hd2 : tail2.drop ms.toNat with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    simp only [hd2] at hR
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error [] (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
    iExactEq Hd; rfl
  | cons dummy rest =>
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hdummy, Hd⟩
  subst Herr
  simp only [hd2] at hR
  ihave %Hdlen := ownSlice_len $$ Hdummy
  wp_auto
  simp only [txscript.v2.ScriptStrictMultiSig]
  wp_apply wpHasFlag vm m.flags (W32 2) $$ [$Hf] as Hf
  have hsmf : SigEnv.hasFlag (legacyEnv m v) flagStrictMultiSig = hasFlagBit m.flags (W32 2) := rfl
  simp only [legacyEnv] at hsmf
  rw [hsmf] at hR
  have hdl := sliceLen_Z Hdlen
  simp only [TxscriptCrypto.ofU8, List.length_map] at hdl
  by_cases hchk : (hasFlagBit m.flags (W32 2) && dummy.length != 0) = true
  · -- NULLDUMMY with a non-empty dummy element.
    simp only [hchk, ↓reduceIte] at hR
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rw [hchk.1]
    have hnz : dsl.len ≠ W64 0 := by
      intro h; rw [h] at hdl; exact hchk.2 (by simp at hdl; omega)
    wp_auto
    rw [decide_eq_false hnz]
    wp_auto
    simp only [txscript.v2.ErrSigNullDummy]
    wp_apply wpScriptError
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
      (by rw [hops]; omega))
    iframe
  simp only [hchk, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hR
  -- Both flag values reach the same continuation `?cont`.
  cases hb : hasFlagBit m.flags (W32 2)
  on_goal 2 => (
    have hz : dsl.len = W64 0 := by
      have : dummy = [] := by simp at hchk; exact hchk hb
      rw [w64_eq_iff_sint, hdl, this]; rfl
    wp_auto
    rw [decide_eq_true hz]
    wp_auto
    clear hb hz)
  on_goal 1 => (wp_auto; clear hb)
  merge_two_goals
  have hlcs' : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ (v.scriptBytes.length : Int) := by omega
  wp_apply wpSubScript vm v.scripts v.scriptList m.scriptIdx v.script v.scriptBytes lcs hsi Hget
    hlcs' $$ [Hscripts Hsi Hlcs] as %sub ⟨#Hsub, Hscripts, Hsi, Hlcs⟩
  on_goal 1 => (iframe; isplitr; iexact HsList; iexact Hscript)
  wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0) $$ [$Hwp $Hwv]
    as ⟨Hwp, Hwv⟩
  rw [show decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = false by
    simp [hprog]]
  wp_auto
  -- The removal loop over the signatures: with CONST_SCRIPTCODE set, a
  -- signature found in the script code fails.
  have hsubEq : SigEnv.subScript (legacyEnv m v)
      ⟨rest, alt, conds, opc + k.toNat, opos, csep, wt⟩ =
      toU8 (v.scriptBytes.drop (sint.Z lcs).toNat) := by
    simp only [SigEnv.subScript, legacyEnv, TxscriptCrypto.toU8, List.map_drop]
    congr 1; rw [hlcs]; simp [SigEnv.lastCodeSep]
  simp only [legacyEnv] at hsubEq
  rw [hsubEq] at hR
  ihave ⟨%Hssl, Hss⟩ := ownSlice_len_keep ssl _ ptrs $$ Hss
  ihave ⟨%Hil, Hinfos⟩ := ownInfos_length ptrs _ $$ Hinfos
  simp only [List.length_map, List.length_take, hml, min_eq_left] at Hil
  have hsl : sint.Z ssl.len = (ms.toNat : Int) := by rw [sliceLen_Z Hssl, Hil]
  ihave IH : iprop(∃ (iw : w64) (j : Nat) (cur : GoSlice) (q : Loc),
      "i" ∷ i_ptr ↦ iw ∗ "script" ∷ script_ptr ↦ cur ∗
      "#Hcur" ∷ cur ↦*□ ofU8 (((tail2.take ms.toNat).take j).foldl
        (fun code sig => _root_.BtcLean.Script.findAndDelete code
          (_root_.BtcLean.Script.pushEncoding sig))
        (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat))) ∗
      "sigInfo" ∷ sigInfo_ptr ↦ q ∗
      "%Hj" ∷ ⌜sint.Z iw = j ∧ j ≤ ms.toNat⌝ ∗
      "%Hrm" ∷ ⌜removeSignatures
        (⟨m.flags, m.dstackMinimal, true, false, false, toU8 v.scriptBytes⟩ : SigEnv)
        (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat))
        (tail2.take ms.toNat) = removeSignatures
        (⟨m.flags, m.dstackMinimal, true, false, false, toU8 v.scriptBytes⟩ : SigEnv)
        (((tail2.take ms.toNat).take j).foldl
          (fun code sig => _root_.BtcLean.Script.findAndDelete code
            (_root_.BtcLean.Script.pushEncoding sig))
          (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat))) ((tail2.take ms.toNat).drop j)⌝)
    $$ [i script sigInfo]
  · iexists W64 0, 0, sub, _
    simp only [List.take_zero, List.foldl_nil, TxscriptCrypto.ofU8_toU8, List.drop_zero]
    iframe
    isplitr
    · iexact Hsub
    isplitr
    · ipureintro; omega
    · ipureintro; first | rfl | trivial
  wp_for IH
  wp_if_destruct
  · have hjm : j < ms.toNat := by rw [Hj.1, hsl] at Hif; omega
    obtain ⟨sg, hsg⟩ : ∃ sg, (tail2.take ms.toNat)[j]? = some sg :=
      Option.isSome_iff_exists.mp (by simp; omega)
    have hinfo : ((tail2.take ms.toNat).map ParsedSigInfo.fresh)[j]? =
        some (ParsedSigInfo.fresh sg) := by simp only [List.getElem?_map, hsg]; rfl
    ihave ⟨%p, %Hp, Hinfo, Hclose⟩ := ownInfos_acc ptrs _ j _ hinfo $$ Hinfos
    unfold ownInfo
    icases Hinfo with ⟨%isl, Hpt, #Hsig⟩
    simp only [ParsedSigInfo.fresh]
    have hb : 0 ≤ sint.Z iw ∧ sint.Z iw < sint.Z ssl.len := by omega
    simp only [hb, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ssl (sint.Z iw) ptrs (DFrac.own 1) p (by omega) $$ [Hss]
    on_goal 1 => (isplitl [Hss]; iexact Hss; ipureintro; rw [Hj.1]; simpa using Hp)
    iintro Hss
    wp_auto
    have hsgl : (ofU8 sg).length + 5 < 2 ^ 63 := by
      have := hfit2 sg (List.mem_of_mem_take (List.mem_of_getElem? hsg))
      simp only [TxscriptCrypto.ofU8, List.length_map]
      omega
    wp_apply D.removeSignature cur isl _ (ofU8 sg) hsgl $$ [] as %r %mt ⟨#Hr, %Hmt⟩
    on_goal 1 => (isplitr; iexact Hcur; iexact Hsig)
    simp only [txscript.v2.ScriptVerifyConstScriptCode]
    wp_apply wpHasFlag vm m.flags (W32 1048576) $$ [$Hf] as Hf
    have hdrop : (tail2.take ms.toNat).drop j = sg :: (tail2.take ms.toNat).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      congr 1
      simpa using (List.getElem?_eq_some_iff.mp hsg).2
    rw [hdrop] at Hrm
    simp only [TxscriptCrypto.toU8_ofU8] at Hmt
    simp only [removeSignatures] at Hrm
    have hcF : SigEnv.hasFlag
        (⟨m.flags, m.dstackMinimal, true, false, false, toU8 v.scriptBytes⟩ : SigEnv)
        flagConstScriptCode = hasFlagBit m.flags (W32 1048576) := rfl
    rw [hcF, ← Hmt] at Hrm
    cases hcb : hasFlagBit m.flags (W32 1048576) <;> cases mt
    on_goal 4 => (
      -- The signature is found in the script code: `ErrNonConstScriptCode`.
      simp only [hcb, Bool.and_self, ↓reduceIte] at Hrm
      rw [Hrm] at hR
      wp_auto
      simp only [txscript.v2.ErrNonConstScriptCode]
      wp_apply wpScriptError
      wp_for_post
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe)
    all_goals simp only [hcb, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at Hrm
    all_goals wp_auto
    all_goals wp_for_post
    all_goals iframe
    all_goals (
      ispecialize Hclose $$ %(ParsedSigInfo.fresh sg) [Hpt]
      · iexists isl; simp only [ParsedSigInfo.fresh]; iframe; iexact Hsig
      rw [list_set_of_getElem? hinfo]
      iframe
      have htake : (tail2.take ms.toNat).take (j + 1) = (tail2.take ms.toNat).take j ++ [sg] := by
        rw [List.take_add_one, hsg]; rfl
      iexists iw + W64 1, j + 1, r
      rw [htake, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, TxscriptCrypto.toU8_ofU8] at Hr ⊢
      iframe
      isplitr
      · iexact Hr
      isplitr
      · ipureintro
        have : sint.Z (iw + W64 1) = sint.Z iw + 1 := sint_succ iw ⟨by omega, by omega⟩
        omega
      · ipureintro
        rw [Hrm]
        simp only [Sig.removeSignature])
  -- The removal loop ends after every signature.
  have hjm : j = ms.toNat := by rw [Hj.1, hsl] at Hif; omega
  subst hjm
  rw [List.take_take, min_self]
  rw [List.take_take, min_self, List.drop_eq_nil_of_le (List.length_take_le _ _)] at Hrm
  rw [Hrm] at hR
  simp only [removeSignatures] at hR
  set code := (tail2.take ms.toNat).foldl
    (fun code sig => _root_.BtcLean.Script.findAndDelete code
      (_root_.BtcLean.Script.pushEncoding sig))
    (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat)) with hcode
  have hcodeFit : (_root_.BtcLean.Script.Token.tokenize code).isSome ∧
      code.length ≤ (toU8 (v.scriptBytes.drop (sint.Z lcs).toNat)).length :=
    tokenize_foldl_findAndDelete (sigs := tail2.take ms.toNat)
      (fun x hx => hfit2 x (List.mem_of_mem_take hx)) htok0.1
  have hcodeTok : (_root_.BtcLean.Script.Token.tokenize (toU8 (ofU8 code))).isSome := by
    rw [TxscriptCrypto.toU8_ofU8]; exact hcodeFit.1
  have hcodeLen : (ofU8 code).length < 2 ^ 31 := by
    have h1 := hcodeFit.2
    have h2 := htok0.2
    simp only [TxscriptCrypto.ofU8, List.length_map]
    omega
  clear hcodeFit
  set M0 := multiSigLoop ops (legacyEnv m v) code (tail.take k.toNat)
    ((tail2.take ms.toNat).map ParsedSigInfo.fresh) 0 ms.toNat (k.toNat + 1) with hM0
  simp only [legacyEnv] at hM0
  rw [← hM0] at hR
  have hk1 : sint.Z (W64 k + W64 1) = k + 1 := by
    rw [sint_succ _ ⟨by omega, by omega⟩, hkZ]
  -- The key walk: `t` keys tried, signature `si` next, `ns` signatures left.
  ihave IH : iprop(∃ (t si ns : Nat) (pw npw sw nsw : w64) (infos : List ParsedSigInfo),
      "pubKeyIdx" ∷ pubKeyIdx_ptr ↦ pw ∗ "numPubKeys" ∷ numPubKeys_ptr ↦ npw ∗
      "signatureIdx" ∷ signatureIdx_ptr ↦ sw ∗
      "numSignatures" ∷ numSignatures_ptr ↦ nsw ∗
      "Hinfos" ∷ ownInfos ptrs infos ∗
      "%Hinv" ∷ ⌜sint.Z pw = (t : Int) - 1 ∧ sint.Z npw = k + 1 - t ∧ sint.Z sw = si ∧
        sint.Z nsw = ns ∧ t ≤ k.toNat ∧ si + ns = ms.toNat ∧ infos.length = ms.toNat ∧
        multiSigLoop ops (legacyEnv m v) code ((tail.take k.toNat).drop t) infos si ns
          (k.toNat + 1 - t) = M0 ∧
        infos.map ParsedSigInfo.signature = tail2.take ms.toNat⌝)
    $$ [pubKeyIdx numPubKeys signatureIdx numSignatures Hinfos]
  · iexists 0, 0, ms.toNat, W64 (-1), W64 k + W64 1, W64 0, W64 ms,
      (tail2.take ms.toNat).map ParsedSigInfo.fresh
    iframe
    ipureintro
    refine ⟨rfl, by rw [hk1]; simp, rfl, by rw [hmZ]; omega, by omega, by omega,
      by simp; omega, ?_, ?_⟩
    · rw [hM0]; simp only [List.drop_zero, Nat.sub_zero]; rfl
    · simp [List.map_map, Function.comp_def, ParsedSigInfo.fresh]
  ihave ⟨%Hksl, Hks⟩ := ownSlice_len_keep ksl _ slots $$ Hks
  ihave %Hkl := ownKeys_length slots _ $$ Hkeys
  simp only [List.length_take, hkl, min_eq_left] at Hkl
  have hkslZ : sint.Z ksl.len = (k.toNat : Int) := by rw [sliceLen_Z Hksl, Hkl]
  have hnfE : SigEnv.hasFlag (legacyEnv m v) flagNullFail = hasFlagBit m.flags (W32 512) := rfl
  simp only [legacyEnv] at hnfE
  simp only [hnfE] at hR
  wp_for IH
  obtain ⟨hpw, hnpw, hsw, hnsw, ht, hsins, hil, hM, hsigs⟩ := Hinv
  wp_if_destruct
  · -- Signatures remain.
    have hns : 0 < ns := by rw [l0, hnsw] at Hif; omega
    have hnpw1 : sint.Z (npw - W64 1) = k - t := by rw [sint_sub_one _ (by omega), hnpw]; ring
    have hpw1 : sint.Z (pw + W64 1) = t := by
      rw [sint_succ pw ⟨by omega, by omega⟩, hpw]; ring
    wp_if_destruct
    · -- More signatures than keys left: `false`.
      have hbig : ns > k.toNat + 1 - t - 1 := by rw [hnpw1, hnsw] at Hif; omega
      rw [multiSigLoop_false ops _ code _ infos si (by omega) (by omega)] at hM
      wp_for_post
      simp only [txscript.v2.ScriptVerifyNullFail]
      wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
      rw [← hM] at hR
      cases hnfb : hasFlagBit m.flags (W32 512)
      · wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        simp only [hnfb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR
        subst hR
        unfold MultiSigPost
        isplitr
        · ipureintro; trivial
        isplitl [Hd]
        · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
        · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
            pushByteArray]; rw [hops]; omega
      -- NULLFAIL set: the scan over the signatures for a non-empty one.
      simp only [hnfb, Bool.not_false, Bool.true_and] at hR
      wp_auto
      ihave IH2 : iprop(∃ (iw : w64) (j : Nat) (q : Loc),
          "i" ∷ i_ptr ↦ iw ∗ "sig" ∷ sig_ptr ↦ q ∗ "Hinfos" ∷ ownInfos ptrs infos ∗
          "%Hj" ∷ ⌜sint.Z iw = j ∧ j ≤ ms.toNat ∧
            ∀ x ∈ infos.take j, x.signature = []⌝) $$ [i sig Hinfos]
      · iexists W64 0, 0, _
        iframe
        ipureintro
        exact ⟨rfl, by omega, by simp⟩
      wp_for IH2
      wp_if_destruct
      · -- Signatures remain to scan.
        have hjm : j < ms.toNat := by rw [Hj.1, hsl] at Hif; omega
        obtain ⟨info, hinfo⟩ : ∃ info, infos[j]? = some info :=
          Option.isSome_iff_exists.mp (by simp; omega)
        ihave ⟨%p, %Hp, Hinfo, Hclose⟩ := ownInfos_acc ptrs infos j info hinfo $$ Hinfos
        obtain ⟨sg, ps, pd⟩ := info
        unfold ownInfo
        icases Hinfo with ⟨%isl, Hpt, #Hsig⟩
        have hb : 0 ≤ sint.Z iw ∧ sint.Z iw < sint.Z ssl.len := by omega
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index ssl (sint.Z iw) ptrs (DFrac.own 1) p (by omega) $$ [Hss]
        on_goal 1 => (isplitl [Hss]; iexact Hss; ipureintro; rw [Hj.1]; simpa using Hp)
        iintro Hss
        wp_auto
        ihave %Hisl := ownSlice_len $$ Hsig
        have hislZ := sliceLen_Z Hisl
        simp only [TxscriptCrypto.ofU8, List.length_map] at hislZ
        have hsgj : (tail2.take ms.toNat)[j]? = some sg := by
          rw [← hsigs, List.getElem?_map, hinfo]; rfl
        wp_if_destruct
        · -- A non-empty signature: `ErrNullFail`.
          have hne : sg ≠ [] := by
            intro h; subst h; simp at hislZ; rw [hislZ] at Hif; simp at Hif
          have hany : ((tail2.take ms.toNat).any fun sig => decide (sig.length > 0)) = true := by
            rw [List.any_eq_true]
            exact ⟨sg, List.mem_of_getElem? hsgj, by simpa [List.length_pos_iff] using hne⟩
          simp only [hany, ↓reduceIte] at hR
          try wp_auto
          simp only [txscript.v2.ErrNullFail]
          wp_apply wpScriptError
          wp_for_post
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
            (by rw [hops]; omega))
          iframe
        · -- An empty signature: the next one.
          have he : sg = [] := by
            rcases sg with _ | ⟨b, t'⟩
            · rfl
            · simp at hislZ; exfalso; apply Hif; rw [hislZ]; simp
          wp_for_post
          iframe
          ispecialize Hclose $$ %(ParsedSigInfo.mk sg ps pd) [Hpt]
          · iexists isl; iframe; iexact Hsig
          rw [list_set_of_getElem? hinfo]
          iexists iw + W64 1, j + 1, p
          iframe
          ipureintro
          refine ⟨?_, by omega, ?_⟩
          · have : sint.Z (iw + W64 1) = sint.Z iw + 1 := sint_succ iw ⟨by omega, by omega⟩
            omega
          · intro x hx
            rw [List.take_add_one, hinfo] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact Hj.2.2 x hx
            · simp at hx; subst hx; exact he
      · -- Every signature is empty: push `false`.
        have hjm : j = ms.toNat := by rw [Hj.1, hsl] at Hif; omega
        have hany : ((tail2.take ms.toNat).any fun sig => decide (sig.length > 0)) = false := by
          rw [← hsigs, List.any_map, List.any_eq_false]
          intro x hx
          have := Hj.2.2 x (by rw [hjm, ← hil, List.take_length]; exact hx)
          simp [Function.comp_def, this]
        simp only [hany, Bool.false_eq_true, ↓reduceIte] at hR
        try wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        subst hR
        unfold MultiSigPost
        isplitr
        · ipureintro; trivial
        isplitl [Hd]
        · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
        · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
            pushByteArray]; rw [hops]; omega
    have hle : ¬ ns > k.toNat - t := by rw [hnpw1, hnsw] at Hif; omega
    have htk : t < k.toNat := by omega
    obtain ⟨info, hinfo⟩ : ∃ info, infos[si]? = some info :=
      Option.isSome_iff_exists.mp (by simp; omega)
    have hkeys := List.drop_eq_getElem_cons (l := tail.take k.toNat) (i := t) (by simp; omega)
    set pk := (tail.take k.toNat)[t]'(by simp; omega) with hpkdef
    have hpk : (tail.take k.toNat)[t]? = some pk := by rw [hpkdef]; exact List.getElem?_eq_getElem _
    have hnpk : k.toNat + 1 - t - 1 = k.toNat + 1 - (t + 1) := by omega
    rw [hkeys, multiSigLoop] at hM
    simp only [show ns ≠ 0 by omega, ↓reduceIte, hnpk,
      List.getD_eq_getElem?_getD, hinfo, Option.getD_some,
      show ¬ ns > k.toNat + 1 - (t + 1) by omega] at hM
    ihave ⟨%p, %Hp, Hinfo, Hclose⟩ := ownInfos_acc ptrs infos si info hinfo $$ Hinfos
    ihave ⟨%psl, %Hps, #Hpk⟩ := ownKeys_lookup slots _ t pk hpk $$ Hkeys
    obtain ⟨sg, ps, pd⟩ := info
    unfold ownInfo
    icases Hinfo with ⟨%isl, Hpt, #Hsig⟩
    have hb1 : 0 ≤ sint.Z sw ∧ sint.Z sw < sint.Z ssl.len := by omega
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ssl (sint.Z sw) ptrs (DFrac.own 1) p (by omega) $$ [Hss]
    on_goal 1 => (isplitl [Hss]; iexact Hss; ipureintro; rw [hsw]; simpa using Hp)
    iintro Hss
    wp_auto
    simp only at hM
    have hb2 : 0 ≤ sint.Z (pw + W64 1) ∧ sint.Z (pw + W64 1) < sint.Z ksl.len := by omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ksl (sint.Z (pw + W64 1)) slots (DFrac.own 1) psl (by omega)
      $$ [Hks]
    on_goal 1 => (isplitl [Hks]; iexact Hks; ipureintro; rw [hpw1]; simpa using Hps)
    iintro Hks
    wp_auto
    ihave %Hisl := ownSlice_len $$ Hsig
    have hislZ := sliceLen_Z Hisl
    simp only [TxscriptCrypto.ofU8, List.length_map] at hislZ
    by_cases hemp : sg = []
    · -- An empty signature: the key's encoding check (policy, clear), then
      -- the next key.
      subst hemp
      have hz : isl.len = W64 0 := by rw [w64_eq_iff_sint, hislZ]; rfl
      rw [decide_eq_true hz]
      wp_auto
      have hv0e : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = false := by
        simp [hprog]
      wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion psl (ofU8 pk)
        DFrac.discard $$ [$Hf $Hwp $Hwv] as %err0 ⟨Hf, Hwp, Hwv, -, %Herr0⟩
      on_goal 1 => iexact Hpk
      rw [hv0e, TxscriptCrypto.toU8_ofU8] at Herr0
      rcases h0 : checkPubKeyEncoding m.flags false pk with e0 | u0
      · -- A key encoding error (STRICTENC or WITNESS_PUBKEYTYPE).
        rw [h0] at Herr0
        obtain ⟨c, d, rfl⟩ := Herr0
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        simp only [List.length_nil, ↓reduceIte, legacyEnv, h0] at hM
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h0] at Herr0
      change err0 = interface.nil at Herr0
      subst Herr0
      wp_auto
      wp_for_post
      simp only [List.length_nil, ↓reduceIte, legacyEnv, h0] at hM
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk [] ps pd) [Hpt]
      · iexists isl; iframe; iexact Hsig
      rw [list_set_of_getElem? hinfo]
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, infos
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, hil, hM, hsigs⟩
    -- A non-empty signature: split off the hash-type byte.
    obtain ⟨ginit, glast, hg⟩ :=
      (List.eq_nil_or_concat (ofU8 sg)).resolve_left (by simpa using hemp)
    rw [List.concat_eq_append] at hg
    have hsg : sg = toU8 ginit ++ [UInt8.ofBitVec glast] := by
      have h1 := congrArg toU8 hg
      rw [TxscriptCrypto.toU8_ofU8] at h1
      rw [h1, TxscriptCrypto.toU8_append]; rfl
    subst hsg
    rw [hg] at Hisl
    rw [hg]
    have hnz : isl.len ≠ W64 0 := by
      intro h; rw [h] at hislZ; simp at hislZ; omega
    rw [decide_eq_false hnz]
    wp_auto
    simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_one_ne_zero,
      ↓reduceIte, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some, List.dropLast_concat] at hM
    have hLi := sliceLen_Z Hisl
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hLi
    have hsub1 : sint.Z (isl.len - W64 1) = (ginit.length : Int) := by
      rw [sint_sub_one _ (by omega), hLi]; ring
    obtain ⟨Hb, Hget⟩ := sliceIdx Hisl (isl.len - W64 1) ginit.length hsub1 (by simp)
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index isl _ (ginit ++ [glast]) DFrac.discard _ Hb.1
    on_goal 1 => (isplitr; iexact Hsig; ipureintro; exact Hget)
    iintro -
    have hgl : (ginit ++ [glast]).getD ginit.length 0 = glast := by simp
    rw [hgl]
    wp_auto
    ihave ⟨%Hsb, #Hinit⟩ := dropLast_slice isl ginit glast $$ Hsig
    simp only [Hsb.2, _root_.and_self, ↓reduceIte]
    wp_auto
    unfold ownSigGlobals ownParseGlobals
    icases Hg with ⟨⟨#Hecd, #Hho, #Hgo⟩, #Hsho, #Hle, #Hei⟩
    have hsigsX : ∀ x : ParsedSigInfo, x.signature = toU8 ginit ++ [UInt8.ofBitVec glast] →
        (infos.set si x).map ParsedSigInfo.signature = tail2.take ms.toNat :=
      fun x hx => by rw [map_signature_set hinfo hx]; exact hsigs
    clear hinfo
    revert hM
    cases pd
    on_goal 1 =>
      intro hM
      wp_auto
      wp_apply wpCheckHashTypeEncoding vm m.flags (W32 (uint.Z glast)) $$ [$Hf]
        as %err1 ⟨Hf, %Herr1⟩
      rw [ofBitVec_W32_uint] at Herr1
      rcases h1 : checkHashTypeEncoding m.flags (UInt8.ofBitVec glast).toUInt32 with e1 | u1
      · -- A hash-type encoding error (STRICTENC).
        rw [h1] at Herr1
        obtain ⟨c, d, rfl⟩ := Herr1
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        simp only [Bool.not_false, ↓reduceIte, legacyEnv, h1, bind, Except.bind] at hM
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h1] at Herr1
      change err1 = interface.nil at Herr1
      subst Herr1
      wp_auto
      wp_apply wpCheckSignatureEncoding vm m.flags _ ginit $$ [$Hf] as %err2 ⟨Hf, %Herr2⟩
      on_goal 1 => (isplitr; iexact Hinit; iexact Hho)
      simp only [Bool.not_false, ↓reduceIte, legacyEnv, h1, bind, Except.bind] at hM
      rcases h2 : checkSignatureEncoding m.flags (toU8 ginit) with e2 | u2
      · -- A DER error.
        rw [h2] at Herr2 hM
        obtain ⟨c, d, rfl⟩ := Herr2
        simp only [interface.mkOk]
        wp_auto
        wp_for_post
        rw [← hM] at hR
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
          (by rw [hops]; omega))
        iframe
      rw [h2] at Herr2 hM
      change err2 = interface.nil at Herr2
      subst Herr2
      wp_auto
      wp_apply wpECDSASignatureParses _ ginit DFrac.discard
      on_goal 1 => (isplitr; iexact Hinit; iexact Hgo)
      iintro -
      rw [ecdsaSignatureParses_eq_lax]
      simp only [hS] at hM
      cases hp : laxSignatureParses (toU8 ginit)
      · -- It does not parse: try the next key.
        rw [hp] at hM
        simp only [Bool.not_false, ↓reduceIte] at hM
        wp_auto
        wp_for_post
        iframe
        ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) false true)
          [Hpt]
        · iexists isl; iframe; rw [hg]; iexact Hsig
        iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
        iframe
        ipureintro
        exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
          by omega, hsins, by simp [hil], hM,
          hsigsX _ rfl⟩
      rw [hp] at hM
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
      wp_auto
      irevert Hf Hpt
      revert hM
      dsimp only
      clear hp h2 ps
    on_goal 2 =>
      intro hM
      cases ps
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hM
        wp_auto
        wp_for_post
        iframe
        ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) false true)
          [Hpt]
        · iexists isl; iframe; rw [hg]; iexact Hsig
        iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
        iframe
        ipureintro
        exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
          by omega, hsins, by simp [hil], hM,
          hsigsX _ rfl⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, legacyEnv] at hM
      wp_auto
      irevert Hf Hpt
      revert hM
    merge_two_goals
    intro hM
    iintro Hf Hpt
    -- A parsed signature: the key's encoding, its parse, the sighash and ECDSA.
    simp only [hP] at hM
    have hv0 : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = false := by
      simp [hprog]
    wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion psl (ofU8 pk)
      DFrac.discard $$ [$Hf $Hwp $Hwv] as %err3 ⟨Hf, Hwp, Hwv, -, %Herr3⟩
    on_goal 1 => iexact Hpk
    rw [hv0, TxscriptCrypto.toU8_ofU8] at Herr3
    rcases h3 : checkPubKeyEncoding m.flags false pk with e3 | u3
    · -- A key encoding error (STRICTENC or WITNESS_PUBKEYTYPE).
      rw [h3] at Herr3
      obtain ⟨c, d, rfl⟩ := Herr3
      simp only [interface.mkOk]
      wp_auto
      wp_for_post
      simp only [h3] at hM
      rw [← hM] at hR
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      iapply (multiSigPost_error _ (nops + W64 k) ⟨_, hR.symm⟩ (scriptErrorValue_ne_nil _ _)
        (by rw [hops]; omega))
      iframe
    rw [h3] at Herr3
    change err3 = interface.nil at Herr3
    subst Herr3
    simp only [h3] at hM
    wp_auto
    wp_apply C.ecdsaPubKeyParses psl (ofU8 pk) DFrac.discard
    on_goal 1 => iexact Hpk
    iintro -
    rw [TxscriptCrypto.toU8_ofU8]
    cases hk : (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome
    · -- The key does not parse: try the next key.
      rw [hk] at hM
      simp only [Bool.not_false, ↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, by simp [hil], hM,
        hsigsX _ rfl⟩
    rw [hk] at hM
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
    wp_auto
    wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0)
      $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
    rw [hv0]
    wp_auto
    wp_apply D.calcSignatureHash cur (ofU8 code) (W32 (uint.Z glast)) _ tx v.txIdx hcodeLen
      hcodeTok hidx hidx2
      as %h #Hh
    on_goal 1 => (isplitr; iexact Hcur; iexact Htx)
    have hlen : (ofU8 (_root_.BtcLean.Script.Sighash.legacy (toU8 (ofU8 code)) tx
        (sint.Z v.txIdx).toNat (UInt32.ofBitVec (W32 (uint.Z glast)))).bytes).length = 32 := by
      simp
    wp_apply wpCheckSignatureECDSA D C v.sigCache «$a1_ptr» _ (ofU8 pk) ginit _ rfl hlen
      $$ [$«$a1»]
    on_goal 1 => (
      isplitr; iexact Hpk; isplitr; iexact Hinit; isplitr; iexact Hh; isplitr; iexact Hgo
      iexact Hsho)
    iintro -
    have hval : _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 (ofU8 pk))
        (toU8 ginit) (toU8 (ofU8 (_root_.BtcLean.Script.Sighash.legacy (toU8 (ofU8 code)) tx
          (sint.Z v.txIdx).toNat (UInt32.ofBitVec (W32 (uint.Z glast)))).bytes)) =
        ops.ecdsaVerify pk (toU8 ginit)
          (ops.legacySighash code (UInt8.ofBitVec glast).toUInt32) := by
      rw [hV, hL, ofBitVec_W32_uint]; simp only [TxscriptCrypto.toU8_ofU8]
    rw [hval]
    cases hvv : ops.ecdsaVerify pk (toU8 ginit)
        (ops.legacySighash code (UInt8.ofBitVec glast).toUInt32)
    · -- No match: the next key, same signature.
      rw [hvv] at hM
      simp only [Bool.false_eq_true, ↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si, ns, pw + W64 1, npw - W64 1, sw, nsw, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring, hsw, hnsw,
        by omega, hsins, by simp [hil], hM,
        hsigsX _ rfl⟩
    · -- A match: the next key and the next signature.
      rw [hvv] at hM
      simp only [↓reduceIte] at hM
      wp_auto
      wp_for_post
      iframe
      ispecialize Hclose $$ %(ParsedSigInfo.mk (toU8 ginit ++ [UInt8.ofBitVec glast]) true true)
        [Hpt]
      · iexists isl; iframe; rw [hg]; iexact Hsig
      iexists t + 1, si + 1, ns - 1, pw + W64 1, npw - W64 1, sw + W64 1, nsw - W64 1, _
      iframe
      ipureintro
      exact ⟨by rw [hpw1]; push_cast; ring, by rw [hnpw1]; push_cast; ring,
        by rw [sint_succ sw ⟨by omega, by omega⟩, hsw]; push_cast; ring,
        by rw [sint_sub_one _ (by omega), hnsw]; omega,
        by omega, by omega, by simp [hil], hM,
        hsigsX _ rfl⟩
  -- No signature left: `true`.
  have hns : ns = 0 := by rw [l0, hnsw] at Hif; omega
  subst hns
  rw [multiSigLoop] at hM
  simp only [↓reduceIte] at hM
  wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) true $$ [$Hd] as Hd
  iapply HΦ
  ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
  iframe
  rw [← hM] at hR
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR
  subst hR
  unfold MultiSigPost
  isplitr
  · ipureintro; trivial
  isplitl [Hd]
  · iExactEq Hd; simp only [pushBool, pushByteArray, boolBytes_eq_ofU8]; rfl
  · unfold ownNumOps; iexists nops + W64 k; iframe; ipureintro; simp only [pushBool,
      pushByteArray]; rw [hops]; omega

end

end Sig
end TxscriptEngine
end Perennial
