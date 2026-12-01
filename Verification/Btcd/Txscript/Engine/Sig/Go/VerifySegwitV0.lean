import Txscript.Engine.Sig.Go.VerifyBase
import Txscript.Sighash.NewTxSigHashes

/-!
  # `Verify` of the witness v0 ECDSA verifier

  The call chain of `sigVerifier.Verify()` on a verifier of kind
  `sigVerifierSegwitV0` (`2`, `sigvalidate.go`, commit `b2f0ec5`):

  * `baseSigVerifier.verifySegwitV0()` takes the hash cache `vm.hashCache`
    when it is set and builds one with `newTxSigHashes(&vm.tx, vm.prevOuts)`
    (`wpNewTxSigHashes`) otherwise; either way the cache is `ownTxSigHashes`
    of the represented transaction and spent outputs, which yields the BIP143
    midstate (`ownTxSigHashes_sigHashesV0`) when some input counts as
    version 0. It then computes `calcWitnessSignatureHashRaw` of the script
    code (`wpCalcWitnessSignatureHashRaw`), which for an index naming an
    input returns the Lean `witnessV0` digest of `witnessScriptCode` of the
    script code and `nil`, and verifies it (`wpBaseVerifySig`). No signature
    is removed; the match flag is `false`.
  * `sigVerifier.Verify()` dispatches on the kind.

  The result is `segwitResult`: ECDSA over the BIP143 sighash, and `false`.

  With no hash cache, the triples ask for `BuildsCache`: one previous-output
  entry per input, agreeing with the spent outputs, and every previous output
  `newTxSigHashes` reads resolved (`SigHashesBuildable`). Fully resolved
  entries meet it (`buildsCache_of_allPrevOuts`); `opcodeCheckSig` checks it
  before calling `Verify` and returns `ErrMissingPrevOut` otherwise.

  Checked claims:
  * `buildsCache_of_allPrevOuts`: fully resolved entries build the cache.
  * `wpVerifySegwitV0`, `wpVerifyWitnessV0`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptSighash (ownMsgTx ownPrevOuts allPrevOuts ownTxSigHashes hasV0Inputs
  witnessScriptCode SighashContracts)

namespace TxscriptEngine
namespace Sig

/-- The Lean result of the witness v0 verifier: ECDSA over the BIP143 sighash
of `witnessScriptCode` of the script code, and no signature match. -/
noncomputable def segwitResult [GooseExts] (pk sig sub : List w8) (tx : _root_.BtcLean.Tx)
    (idx : Nat) (amt : UInt64) (ht : UInt32) : txscript.v2.verifyResult :=
  txscript.v2.verifyResult.mk
    (_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
      (_root_.BtcLean.Script.Sighash.witnessV0 (witnessScriptCode sub) amt tx idx ht).bytes)
    false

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
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- The hash cache field read by `verifySegwitV0`: `nil`, or a cache built for
the represented transaction and spent outputs. -/
noncomputable def ownHashCache (hc : Loc) (tx : _root_.BtcLean.Tx)
    (spent : List _root_.BtcLean.TxOut) : IProp GF :=
  iprop(if hc = null then True else ownTxSigHashes hc tx spent)

/-- With no hash cache (`hc = null`), the previous-output entries `outs` are
one per input, agree with the spent outputs, and resolve every previous
output `newTxSigHashes` reads. -/
def BuildsCache [GooseExts] (hc : Loc) (body : _root_.BtcLean.TxBody)
    (spent : List _root_.BtcLean.TxOut) (outs : List (Option _root_.BtcLean.TxOut)) : Prop :=
  hc = null → outs.length = body.inputs.val.length ∧
    (∀ (i : Nat) (o : _root_.BtcLean.TxOut), outs[i]? = some (some o) → spent[i]? = some o) ∧
    TxscriptSighash.SigHashesBuildable body spent outs

/-- Fully resolved entries, one per input, build the cache. -/
theorem buildsCache_of_allPrevOuts [GooseExts] {hc : Loc} {body : _root_.BtcLean.TxBody}
    {spent : List _root_.BtcLean.TxOut} {outs : List (Option _root_.BtcLean.TxOut)}
    (hspent : spent.length = body.inputs.val.length)
    (houts : hc = null → outs = allPrevOuts spent) : BuildsCache hc body spent outs := by
  intro h
  rw [houts h]
  exact ⟨by rw [allPrevOuts, List.length_map, hspent],
    fun i o h => by simpa [allPrevOuts] using h,
    TxscriptSighash.sigHashesBuildable_allPrevOuts _ _ hspent⟩

/-- `ownHashCache` is persistent. -/
instance ownHashCache_persistent (hc : Loc) (tx : _root_.BtcLean.Tx)
    (spent : List _root_.BtcLean.TxOut) : Persistent (ownHashCache (GF := GF) hc tx spent) := by
  unfold ownHashCache
  by_cases h : hc = null <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- `b.verifySegwitV0()` on a represented base verifier, with a hash cache
that is `nil` or built for the represented transaction and spent outputs (one
per input, some input counting as version 0), previous-output entries that
build the cache when it is `nil` (`BuildsCache`), and an input index naming an
input, returns `segwitResult` of the engine's input amount. -/
theorem wpVerifySegwitV0
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (bp : Loc) (b : txscript.v2.baseSigVerifier)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig sub : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (idx amt : w64)
    (sc hc : Loc) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut))
    (houts : BuildsCache hc tx.body spent outs)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0 : hasV0Inputs tx.body spent = true)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (bp ↦ b ∗ BaseRep vm pkSl sigSl b ht sig sub ∗ pkSl ↦*□ pk ∗
        ownMsgTx (engineField go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"inputAmount" vm ↦□ amt ∗
        engineField go!"sigCache" vm ↦□ sc ∗ engineField go!"hashCache" vm ↦□ hc ∗
        engineField go!"prevOuts" vm ↦□ po ∗ ownPrevOuts po outs ∗
        ownHashCache hc tx spent ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (bp @!! go.GoType.PointerType txscript.v2.baseSigVerifier.ty @!!
          go!"verifySegwitV0")) (Val #()))
    {{ RET #(segwitResult pk sig sub tx (sint.Z idx).toNat (UInt64.ofBitVec amt) ht);
        bp ↦ b }} := by
  wp_start as ⟨Hb, #Hrep, #Hpk, #Htx, #Hidx, #Hamt, #Hsc, #Hhc, #Hpo, #Hprev, #Hcache, #Hg⟩
  unfold BaseRep
  icases Hrep with ⟨%Hf, #Hsig, #Hsub⟩
  obtain ⟨hvm, hpk, hfs, hht⟩ := Hf
  ihave #Hg' := Hg
  unfold ownSigGlobals
  icases Hg' with ⟨-, -, #Hle, #Herr⟩
  subst hvm
  wp_auto
  wp_join (iprop(∃ sh : Loc, sigHashes_ptr ↦ sh ∗ s_ptr ↦ bp ∗ bp ↦ b ∗
      ownTxSigHashes sh tx spent))
    with [sigHashes s Hb] as ⟨%sh, sigHashes, s, Hb, #Hsh⟩
  · obtain ⟨hl, hag, hb⟩ := houts (by simpa using Hif)
    wp_apply (TxscriptSighash.wpNewTxSigHashes_entries C K _ tx D.le po spent outs hspent hl hag)
      $$ [] as %sh Hpost
    · isplitr; iexact Htx; isplitr; iexact Hprev; iexact Hle
    icases Hpost with (%Hn | ⟨#Hsh, -⟩)
    · exact absurd hb Hn.2
    wp_join_done
    iexists sh
    iframe
    iexact Hsh
  · unfold ownHashCache
    simp only [Hif, ↓reduceIte]
    iexists hc
    iframe
    iexact Hcache
  ihave #HV0 := TxscriptSighash.ownTxSigHashes_sigHashesV0 sh tx spent hv0 $$ Hsh
  wp_apply (TxscriptSighash.wpCalcWitnessSignatureHashRaw K b.subScript' sub sh b.hashType'
    _ tx idx amt D.le D.errIdx hidx) $$ [] as %r %err Hr
  · isplitr; iexact Hsub; isplitr; iexact HV0; isplitr; iexact Htx; isplitr; iexact Hle
    iexact Herr
  simp only [hidx2, ↓reduceIte]
  icases Hr with ⟨%Herr0, Hr⟩
  subst Herr0
  imod ownSlice_persist $$ Hr with #Hr
  wp_auto
  have hlen : (ofU8 (_root_.BtcLean.Script.Sighash.witnessV0 (witnessScriptCode sub)
      (UInt64.ofBitVec amt) tx (sint.Z idx).toNat (UInt32.ofBitVec b.hashType')).bytes).length =
      32 := by
    simp
  wp_apply wpBaseVerifySig D C bp b sc r pk sig _ hlen $$ [$Hb]
  on_goal 1 => (
    rw [hpk]
    isplitr; iexact Hsc; isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr; iexact Hr
    unfold ownSigGlobals; iexact Hg)
  iintro Hb
  wp_auto
  ispecialize HΦ $$ Hb
  iExactEq HΦ
  rw [hht]
  simp only [TxscriptCrypto.toU8_ofU8]
  rfl

/-- `v.Verify()` on a verifier of kind `sigVerifierSegwitV0` (`2`) returns the
witness v0 verifier's `segwitResult`, under the hypotheses of
`wpVerifySegwitV0`. -/
theorem wpVerifyWitnessV0 [txscript.v2.sigVerifier.TypeAssumptions]
    [txscript.v2.sigVerifierKind.TypeAssumptions] [txscript.v2.taprootSigVerifier.TypeAssumptions]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (l : Loc) (v : txscript.v2.sigVerifier) (hk : v.kind' = W8 2)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig sub : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (idx amt : w64)
    (sc hc : Loc) (po : GoSlice) (outs : List (Option _root_.BtcLean.TxOut))
    (houts : BuildsCache hc tx.body spent outs)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0 : hasV0Inputs tx.body spent = true)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (l ↦ v ∗ BaseRep vm pkSl sigSl v.base' ht sig sub ∗ pkSl ↦*□ pk ∗
        ownMsgTx (engineField go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"inputAmount" vm ↦□ amt ∗
        engineField go!"sigCache" vm ↦□ sc ∗ engineField go!"hashCache" vm ↦□ hc ∗
        engineField go!"prevOuts" vm ↦□ po ∗ ownPrevOuts po outs ∗
        ownHashCache hc tx spent ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(segwitResult pk sig sub tx (sint.Z idx).toNat (UInt64.ofBitVec amt) ht);
        l ↦ v }} := by
  wp_start as ⟨Hl, #Hrep, #Hpk, #Htx, #Hidx, #Hamt, #Hsc, #Hhc, #Hpo, #Hprev, #Hcache, #Hg⟩
  wp_auto
  rw [hk]
  wp_auto
  icases sigVerifier_base_acc l v $$ Hl with ⟨Hb, Hclose⟩
  wp_apply wpVerifySegwitV0 D C K _ v.base' vm pkSl sigSl ht pk sig sub tx spent idx amt sc hc
    po outs houts hspent hv0 hidx hidx2 $$ [$Hb] as Hb
  on_goal 1 => (
    isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Htx; isplitr; iexact Hidx
    isplitr; iexact Hamt; isplitr; iexact Hsc; isplitr; iexact Hhc; isplitr; iexact Hpo
    isplitr; iexact Hprev; isplitr; iexact Hcache; iexact Hg)
  iapply HΦ
  iapply Hclose $$ Hb

end

end Sig
end TxscriptEngine
end Perennial
