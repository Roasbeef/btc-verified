import Txscript.Engine.Sig.Go.Deps

/-!
  # `Verify` of the legacy ECDSA verifier

  The call chain of `sigVerifier.Verify()` on a verifier of kind
  `sigVerifierBase` (`sigvalidate.go`, commit `b2f0ec5`):

  * `verifySigCheck(c)` on an ECDSA check returns `ECDSAVerify(pubKey, sig,
    sigHash)`, the Lean `Ecdsa.verifyEncoded false` (`wpECDSAVerify`) on a
    32-byte hash;
  * `baseSigVerifier.verifySig(sigHash)` builds the ECDSA `sigCheck` and calls
    `checkSignature(vm.sigCache, c)`, which behaves as `verifySigCheck`
    (`SigDeps.checkSignature`);
  * `baseSigVerifier.Verify()` removes the signature from the script code
    (`SigDeps.removeSignature`), computes the legacy sighash
    (`SigDeps.calcSignatureHash`) and verifies; both specifications carry size
    and tokenization conditions, which `wpBaseVerify` takes as hypotheses;
  * `sigVerifier.Verify()` dispatches on the kind.

  The result is the transcription's `SigVerifier.verify` of the `base`
  verifier, with `ops.ecdsaVerify` and `ops.legacySighash` the Lean functions
  the Go calls compute.

  Checked claims:
  * `wpVerifySigCheckECDSA`, `wpBaseVerifySig`, `wpBaseVerify`,
    `wpVerifyBase`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts wpECDSAVerify)
open _root_.BtcLean.Btcd.ScriptCrypto (halfOrderBytes groupOrderBytes)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
variable [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]

/-- `verifySigCheck(c)` on an ECDSA check (kind `0`) of a 32-byte hash returns
the Lean `Ecdsa.verifyEncoded false` of the key, signature and hash. -/
theorem wpVerifySigCheckECDSA
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (C : ScriptCryptoContracts GF) (c : Loc) (chk : txscript.v2.sigCheck) (pk sig hash : List w8)
    (hk : chk.kind' = W8 0) (hlen : hash.length = 32) :
    {{ (c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗ chk.sigHash' ↦*□ hash ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
        (toU8 hash)); c ↦ chk }} := by
  wp_start as ⟨Hc, #Hpk, #Hsig, #Hh, #Hg, #Hho⟩
  wp_auto
  rw [hk]
  wp_if_destruct
  · simp at Hif
  wp_apply wpECDSAVerify C _ _ _ pk sig hash DFrac.discard hlen
  on_goal 1 => (
    isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr; iexact Hh; isplitr; iexact Hg
    iexact Hho)
  iintro -
  wp_auto
  iapply HΦ
  iexact Hc

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- `checkSignature(sigCache, c)` on an ECDSA check of a 32-byte hash returns
the Lean `Ecdsa.verifyEncoded false` (through `SigDeps.checkSignature`). -/
theorem wpCheckSignatureECDSA
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (sc c : Loc) (chk : txscript.v2.sigCheck)
    (pk sig hash : List w8) (hk : chk.kind' = W8 0) (hlen : hash.length = 32) :
    {{ (c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗ chk.sigHash' ↦*□ hash ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (App (Val #(functions txscript.v2.checkSignature [])) (Val #sc)) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
        (toU8 hash)); c ↦ chk }} := by
  iintro %Φ Hpre HΦ
  ihave Hw := D.checkSignature sc c (fun b => iprop(⌜b =
      (_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
        (toU8 hash))⌝ ∗ Φ #b))
    $$ [Hpre HΦ]
  · iapply (wpVerifySigCheckECDSA C c chk pk sig hash hk hlen) $$ Hpre
    inext
    iintro Hc
    iexists _
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    iapply HΦ $$ Hc
  ihave H2 := wp_wand $$ Hw
  iapply H2
  iintro %v ⟨%b, %hv, %hb, HΦ⟩
  subst hv
  iexact HΦ

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- `b.verifySig(sigHash)` on a base verifier whose key and signature fields
hold `pk` and `sig` returns the Lean `Ecdsa.verifyEncoded false` of them and a
32-byte hash. -/
theorem wpBaseVerifySig [txscript.v2.baseSigVerifier.TypeAssumptions]
    [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (bp : Loc) (b : txscript.v2.baseSigVerifier)
    (sc : Loc) (hsl : GoSlice) (pk sig hash : List w8) (hlen : hash.length = 32) :
    {{ (bp ↦ b ∗ engineField go!"sigCache" b.vm' ↦□ sc ∗ b.pkBytes' ↦*□ pk ∗ b.sigBytes' ↦*□ sig ∗
        hsl ↦*□ hash ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (bp @!! go.GoType.PointerType txscript.v2.baseSigVerifier.ty @!! go!"verifySig"))
        (Val #hsl))
    {{ RET #(_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
        (toU8 hash)); bp ↦ b }} := by
  wp_start as ⟨Hb, #Hsc, #Hpk, #Hsig, #Hh, #Hg⟩
  unfold ownSigGlobals ownParseGlobals
  icases Hg with ⟨⟨-, -, #Hgo⟩, #Hho, -, -⟩
  wp_auto
  wp_apply wpCheckSignatureECDSA D C sc «$a1_ptr» _ pk sig hash rfl hlen $$ [$«$a1»]
  on_goal 1 => (
    isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr; iexact Hh; isplitr; iexact Hgo
    iexact Hho)
  iintro -
  wp_auto
  iapply HΦ
  iexact Hb

/-- The Lean result of the legacy verifier: ECDSA over the legacy sighash of
the script code with the signature removed. -/
noncomputable def baseResult (pk sig full sub : List w8) (tx : _root_.BtcLean.Tx) (idx : Nat)
    (ht : UInt32) : txscript.v2.verifyResult :=
  let rs := Sig.removeSignature (toU8 sub) (toU8 full)
  txscript.v2.verifyResult.mk
    (_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
      (_root_.BtcLean.Script.Sighash.legacy rs.1 tx idx ht).bytes)

/-- `b.Verify()` on a represented base verifier returns `baseResult` for the
represented transaction and an input index naming one of its inputs, for a
full signature shorter than `2 ^ 63 - 5` bytes and a script code that, after
signature removal, tokenizes to its end with fewer than `2 ^ 31` bytes. -/
theorem wpBaseVerify [txscript.v2.baseSigVerifier.TypeAssumptions]
    [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
    [txscript.v2.verifyResult.TypeAssumptions]
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (bp : Loc) (b : txscript.v2.baseSigVerifier)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig full sub : List w8)
    (tx : _root_.BtcLean.Tx) (idx : w64) (sc : Loc)
    (hfull : full.length + 5 < 2 ^ 63)
    (hlen : (Sig.removeSignature (toU8 sub) (toU8 full)).1.length < 2 ^ 31)
    (htok : (_root_.BtcLean.Script.Token.tokenize
      (Sig.removeSignature (toU8 sub) (toU8 full)).1).isSome)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (bp ↦ b ∗ BaseRep vm pkSl sigSl b ht sig sub ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ full ∗
        TxscriptSighash.ownMsgTx (structFieldRef txscript.v2.Engine go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"sigCache" vm ↦□ sc ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (bp @!! go.GoType.PointerType txscript.v2.baseSigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(baseResult pk sig full sub tx (sint.Z idx).toNat ht); bp ↦ b }} := by
  wp_start as ⟨Hb, #Hrep, #Hpk, #Hfull, #Htx, #Hidx, #Hsc, #Hg⟩
  unfold BaseRep
  icases Hrep with ⟨%Hf, #Hsig, #Hsub⟩
  obtain ⟨hvm, hpk, hfs, hht⟩ := Hf
  wp_auto
  rw [hfs]
  wp_apply D.removeSignature b.subScript' sigSl sub full hfull as %r %m ⟨#Hr, -⟩
  on_goal 1 => (isplitr; iexact Hsub; iexact Hfull)
  rw [hvm, hht]
  wp_auto
  wp_apply D.calcSignatureHash r (ofU8 (Sig.removeSignature (toU8 sub) (toU8 full)).1)
    (ht.toBitVec) _ tx idx (by simpa [TxscriptCrypto.ofU8] using hlen)
    (by rw [TxscriptCrypto.toU8_ofU8]; exact htok) hidx hidx2 as %h #Hh
  on_goal 1 => (
    isplitr
    · iExactEq Hr; rfl
    iexact Htx)
  have hlen32 : (ofU8 (_root_.BtcLean.Script.Sighash.legacy
      (toU8 (ofU8 (Sig.removeSignature (toU8 sub) (toU8 full)).1)) tx (sint.Z idx).toNat
      (UInt32.ofBitVec ht.toBitVec)).bytes).length = 32 := by
    simp
  wp_apply wpBaseVerifySig D C bp b sc h pk sig _ hlen32 $$ [$Hb]
  on_goal 1 => (
    rw [hvm, hpk]
    isplitr; iexact Hsc; isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr
    · iExactEq Hh; rfl
    iexact Hg)
  iintro Hb
  wp_auto
  ispecialize HΦ $$ Hb
  iExactEq HΦ
  simp only [TxscriptCrypto.toU8_ofU8]
  rfl

/-- `v.Verify()` on a verifier of kind `sigVerifierBase` returns the legacy
verifier's `baseResult`, under the size and tokenization hypotheses of
`wpBaseVerify`. -/
theorem wpVerifyBase [txscript.v2.baseSigVerifier.TypeAssumptions]
    [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
    [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
    [txscript.v2.sigVerifierKind.TypeAssumptions] [txscript.v2.taprootSigVerifier.TypeAssumptions]
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (l : Loc) (v : txscript.v2.sigVerifier)
    (hk : v.kind' = W8 1)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig full sub : List w8)
    (tx : _root_.BtcLean.Tx) (idx : w64) (sc : Loc)
    (hfull : full.length + 5 < 2 ^ 63)
    (hlen : (Sig.removeSignature (toU8 sub) (toU8 full)).1.length < 2 ^ 31)
    (htok : (_root_.BtcLean.Script.Token.tokenize
      (Sig.removeSignature (toU8 sub) (toU8 full)).1).isSome)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (l ↦ v ∗ BaseRep vm pkSl sigSl v.base' ht sig sub ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ full ∗
        TxscriptSighash.ownMsgTx (structFieldRef txscript.v2.Engine go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"sigCache" vm ↦□ sc ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(baseResult pk sig full sub tx (sint.Z idx).toNat ht); l ↦ v }} := by
  wp_start as ⟨Hl, #Hrep, #Hpk, #Hfull, #Htx, #Hidx, #Hsc, #Hg⟩
  wp_auto
  rw [hk]
  wp_auto
  icases sigVerifier_base_acc l v $$ Hl with ⟨Hb, Hclose⟩
  wp_apply wpBaseVerify D C _ v.base' vm pkSl sigSl ht pk sig full sub tx idx sc hfull hlen htok
    hidx hidx2 $$ [$Hb] as Hb
  on_goal 1 => (
    isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Hfull; isplitr; iexact Htx
    isplitr; iexact Hidx; isplitr; iexact Hsc; iexact Hg)
  iapply HΦ
  iapply Hclose $$ Hb

end

end Sig
end TxscriptEngine
end Perennial
