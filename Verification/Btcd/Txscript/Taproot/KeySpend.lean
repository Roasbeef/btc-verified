import Txscript.Engine.Sig.Go.TapscriptVerify

/-!
  # `taprootSigVerifier.Verify` checks a BIP341 key-path signature

  The key-path verifier's `Verify()` (`sigvalidate.go`, commit `bfb9708`)
  builds the option list `WithAnnex(annex)` when the verifier holds an annex
  (none otherwise), computes `calcTaprootSignatureHashRaw` from the
  verifier's cache, hash type, transaction, index and previous outputs
  (`wpCalcTaprootSignatureHashRaw`, with no BIP342 extension), and returns
  `verifySig(sigHash)` (`wpTapVerifySig`) as `sigValid`; a sighash error
  gives the zero result.

  `keySpendResult` is that verdict on the Lean side: BIP340 verification of
  the signature over `Sighash.taproot` with the annex and no extension, or
  invalid where that sighash is undefined. The triple takes the verifier as
  `newTaprootSigVerifier` returns it (`TapRep`, `wpNewTaprootSigVerifier`),
  and assumes what `wpVerifyTapscript` assumes: the cache holds the BIP341
  sub-hashes (`sigHashesV1`), a non-negative index, one spent output per
  input, and `prevOuts` holding the signed input's spent output.

  Snapshot bodies unfolded: `taprootSigVerifier.Verify`; through their
  triples `WithAnnex`, `calcTaprootSignatureHashRaw`,
  `taprootSigVerifier.verifySig`, `checkSignature` (`SigDeps`) and
  `verifySigCheck`.

  Checked claims:
  * `wpTaprootSigVerifierVerify`: `Verify()` returns `keySpendResult`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptEngine TxscriptEngine.Sig

namespace TxscriptTaproot

/-- The key-path verdict on the Lean side: invalid where the BIP341 sighash
(with the annex, no extension) is undefined, else the BIP340 verdict of the
signature over it. -/
def keySpendResult (spent : List _root_.BtcVerified.TxOut) (tx : _root_.BtcVerified.Tx)
    (idx : Nat) (ht : UInt8) (annex : Option (List UInt8)) (pk sig : List UInt8) :
    VerifyResult :=
  match _root_.BtcVerified.Script.Sighash.taproot spent tx idx ht annex Option.none with
  | Option.none => ⟨false, false⟩
  | some h => ⟨_root_.BtcVerified.Secp256k1.Schnorr.verify pk h.bytes sig, false⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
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

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `t.Verify()` on a key-path verifier represented by `TapRep` returns
`keySpendResult` of the represented transaction, its spent outputs, the input
index, the hash type, the verifier's annex (absent for a nil slice), the key
and the signature, and gives the verifier back. -/
theorem wpTaprootSigVerifierVerify
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF)
    (tp : Loc) (t : txscript.v2.taprootSigVerifier)
    (pkSl sigSl : GoSlice) (pk : List w8) (c : TapCtx) (sig : List UInt8) (ht : UInt8)
    (annexBytes : List w8)
    (tx : _root_.BtcVerified.Tx) (spent : List _root_.BtcVerified.TxOut)
    (outs : List (Option _root_.BtcVerified.TxOut))
    (hidx : 0 ≤ sint.Z c.idx) (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z c.idx).toNat]? = some o →
      outs[(sint.Z c.idx).toNat]? = some (some o)) :
    {{ (tp ↦ t ∗ TapRep pkSl sigSl c t sig ht ∗ pkSl ↦*□ pk ∗
        c.annex ↦*□ annexBytes ∗ TxscriptSighash.sigHashesV1 c.hashCache tx.body spent ∗
        TxscriptSighash.ownMsgTx c.tx tx ∗ TxscriptSighash.ownPrevOuts c.prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType txscript.v2.taprootSigVerifier.ty @!!
        go!"Verify")) (Val #()))
    {{ RET #(goVerifyResult (keySpendResult spent tx (sint.Z c.idx).toNat ht
          (if c.annex = slice.nil then Option.none else some (toU8 annexBytes)) (toU8 pk) sig));
        tp ↦ t }} := by
  wp_start as ⟨Ht, #Hrep, #Hpk, #Hanb, Hsh, #Htx, #Hpo, #Hg, #Htg⟩
  unfold TapRep
  icases Hrep with ⟨%Hr, #Hsb⟩
  obtain ⟨hpkf, hfs, hht, htx, hidx', hpo, hsc, hhc, han⟩ := Hr
  wp_auto
  rw [han]
  wp_join (iprop(∃ (osl : GoSlice) (fs : List (GoFunc × (TxscriptSighash.TapOpts →
      TxscriptSighash.TapOpts))), opts_ptr ↦ osl ∗ osl ↦* fs.map Prod.fst ∗
      ([∗list] f ∈ fs, TxscriptSighash.tapOptSpec f.1 f.2) ∗
      ⌜TxscriptSighash.applyTapOpts fs =
        ⟨if c.annex = slice.nil then Option.none else some (toU8 annexBytes),
          Option.none⟩⌝ ∗
      tp ↦ t ∗ t_ptr ↦ tp))
    with [opts Ht t] as ⟨%osl, %fs, opts, Hosl, Hfs, %Hfa, Ht, t⟩
  · have ha : c.annex = slice.nil := by simpa using Hif
    ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    iexists slice.nil, []
    isplitl [opts]
    · iExactEq opts; rfl
    isplitl [Hnil]
    · iExactEq Hnil; rfl
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    isplitr
    · ipureintro; simp only [ha, ↓reduceIte]; rfl
    iframe
  · have ha : ¬ c.annex = slice.nil := by simpa using Hif
    rw [han]
    wp_apply TxscriptSighash.wpWithAnnex C K c.annex annexBytes as %f2 Hf2
    · iexact Hanb
    wp_apply wp_slice_literal [f2]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_auto
    ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
    ihave Hnilc := ownSliceCap_nil (V := GoFunc) (GF := GF)
    wp_apply wp_slice_append (V := GoFunc) (t := txscript.v2.TaprootSigHashOption.ty) slice.nil []
      _ [f2] (DFrac.own 1) $$ [$Hnil $Hnilc $Hsl2] as %o2 ⟨Ho2, -, -⟩
    isplitr
    · ipureintro; rfl
    iexists o2, [(f2, fun opts => { opts with annex := some (toU8 annexBytes) })]
    isplitl [opts]
    · iexact opts
    isplitl [Ho2]
    · iExactEq Ho2; rfl
    isplitl [Hf2]
    · iapply BigSepL.bigSepL_singleton.2; iexact Hf2
    isplitr
    · ipureintro; simp only [ha, ↓reduceIte]; rfl
    iframe
  rw [hhc, hht, htx, hidx', hpo]
  imod ownSlice_persist $$ Hosl with #Hosl
  unfold ownSigGlobals ownTapGlobals
  icases Hg with ⟨-, -, #Hle, #HeI⟩
  icases Htg with ⟨#HeT, #HeS, #Htag, #Htags⟩
  wp_apply TxscriptSighash.wpCalcTaprootSignatureHashRaw C K c.hashCache
    ht.toUInt32.toBitVec c.tx tx c.idx
    c.prevOuts outs spent osl fs D.le T.errType D.errIdx T.errSingle T.stag hidx
    (by simpa using ht.toNat_lt) hspent hprev $$ [Hsh Hfs] as %r %err Hres
  · iframe
    isplitr
    · iexact Htx
    isplitr
    · iexact Hpo
    isplitr
    · iexact Hosl
    isplitr
    · iexact Hle
    isplitr
    · iexact HeT
    isplitr
    · iexact HeI
    isplitr
    · iexact HeS
    isplitr
    · iexact Htag
    iexact Htags
  simp only [BitVec.toNat_ofFin, UInt8.ofNat_toNat, Hfa]
  unfold keySpendResult
  rcases hres : _root_.BtcVerified.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat ht
    (if c.annex = slice.nil then Option.none else some (toU8 annexBytes)) Option.none with _ | h
  · simp only
    icases Hres with %He
    have hne : err ≠ interface.nil := by
      rw [He]
      unfold TxscriptSighash.taprootError
      split_ifs
      · exact T.errType_ne_nil
      · exact T.errIdx_ne_nil
      · exact T.errSingle_ne_nil
    cases err with
    | nil => exact absurd rfl hne
    | ok i =>
      wp_auto
      rw [show (zero_val txscript.v2.verifyResult) = goVerifyResult ⟨false, false⟩ from rfl]
      iapply HΦ
      iframe
  · simp only
    icases Hres with ⟨%He, Hr⟩
    subst He
    imod ownSlice_persist $$ Hr with #Hr
    wp_auto
    have hlen : (ofU8 h.bytes).length = 32 := by simp [h.length_val]
    wp_apply wpTapVerifySig D C _ t r pk (ofU8 sig) (ofU8 h.bytes) hlen $$ [$Ht] as Ht
    · rw [hpkf]
      isplitr
      · iexact Hpk
      isplitr
      · iexact Hsb
      · iexact Hr
    simp only [goVerifyResult, TxscriptCrypto.toU8_ofU8]
    iapply HΦ
    iframe

end
end TxscriptTaproot
end Perennial
