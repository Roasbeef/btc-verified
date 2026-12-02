import Txscript.Crypto.Secp.Schnorr
import Txscript.Engine.Sig.Go.TapscriptNew
import Txscript.Engine.Sig.Go.TapscriptDeps

/-!
  # `Verify` of the tapscript verifier

  The call chain of `sigVerifier.Verify()` on a verifier of kind
  `sigVerifierTapscript` (`sigvalidate.go`, commit `b2f0ec5`):

  * `verifySigCheck(c)` on a Schnorr check returns `SchnorrVerify(pubKey, sig,
    sigHash)`, the Lean `Schnorr.verify` on a 32-byte hash (the contract);
  * `taprootSigVerifier.verifySig(sigHash)` builds the Schnorr `sigCheck` and
    calls `checkSignature(sigCache, c)`, which behaves as `verifySigCheck`
    (`SigDeps.checkSignature`);
  * `sigVerifier.verifyTapscript()` builds the option list
    `WithBaseTapscriptVersion(codeSepPos, tapLeafHash[:])` and, when the
    taproot context has an annex, `WithAnnex(annex)`, computes
    `calcTaprootSignatureHashRaw` from the verifier's cache, hash type,
    transaction, index and previous outputs (`wpCalcTaprootSignatureHashRaw`),
    and verifies; a sighash error gives the zero result;
  * `sigVerifier.Verify()` dispatches on the kind; kind `4` (unknown key
    type) returns a valid result.

  The result is the Lean `tapResult`: BIP340 verification of the signature
  over the Lean `Sighash.taproot` with the annex and the BIP342 extension, or
  invalid where that sighash is undefined. The triple assumes the cache holds
  the BIP341 sub-hashes of the transaction and its spent outputs
  (`sigHashesV1`; `ownTxSigHashes_sigHashesV1` gives it when some input spends
  a version 1 output) and that `prevOuts` holds the signed input's spent
  output.

  Snapshot bodies unfolded: `verifySigCheck`, `taprootSigVerifier.verifySig`,
  `sigVerifier.verifyTapscript`, `sigVerifier.Verify` and, through their
  triples, `calcTaprootSignatureHashRaw` and its options.

  Checked claims:
  * `wpVerifySigCheckSchnorr`, `wpCheckSignatureSchnorr`, `wpTapVerifySig`,
    `wpVerifyTapscript`, `wpVerifyTapscriptKind`, `wpVerifyUnknownKey`.
  * `wpVerifyTapscript_any`, `wpVerifyTapscriptKind_any`: the same with a
    cache that may be `nil` and previous outputs that need not be resolved,
    for every `SigOps` whose tapscript sighash is undefined where `TapReady`
    fails (the fork's sighash returns `ErrMissingPrevOut` there, fork commit
    `713a2a4`, and the verifier reports an invalid signature).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)

namespace TxscriptEngine
namespace Sig

/-- The result of the tapscript verifier in the transcription: invalid where
the sighash is undefined, else the Schnorr verdict (`SigVerifier.verify` of a
`tapscript` verifier). -/
def tapscriptResult (ops : SigOps) (pos : UInt32) (pk sig : List UInt8) (ht : UInt8) :
    VerifyResult :=
  match ops.tapscriptSighash ht pos with
  | Option.none => ⟨false⟩
  | some h => ⟨ops.schnorrVerify pk sig h⟩

/-- `SigVerifier.verify` of a `tapscript` verifier succeeds with
`tapscriptResult`. -/
theorem verify_tapscript (ops : SigOps) (pos : UInt32) (pk sig full : List UInt8) (ht : UInt8) :
    SigVerifier.verify ops pos (.tapscript pk sig full ht) =
      .ok (tapscriptResult ops pos pk sig ht) := by

  simp only [SigVerifier.verify, tapscriptResult]
  split <;> (rename_i h; rw [h])

/-- A transcription result as the Go `verifyResult` value. -/
def goVerifyResult [GooseExts] (r : VerifyResult) : txscript.v2.verifyResult :=
  txscript.v2.verifyResult.mk r.sigValid

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

section acc
variable [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]

/-- Lend out the `taproot` field of a `sigVerifier` points-to (full
ownership), with a wand that closes it again. -/
theorem sigVerifier_taproot_acc (l : Loc) (v : txscript.v2.sigVerifier) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot'
        (DFrac.own 1) ∗
      (typedPointsto (structFieldRef txscript.v2.sigVerifier go!"taproot" l) v.taproot'
          (DFrac.own 1) -∗ typedPointsto l v (DFrac.own 1)) := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, -⟩, %Hnn⟩
  iframe
  iintro H2
  iframe
  ipureintro; exact Hnn

end acc

variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]

/-- `verifySigCheck(c)` on a Schnorr check (kind `1`) of a 32-byte hash
returns the Lean `Schnorr.verify` of the key, hash and signature. -/
theorem wpVerifySigCheckSchnorr
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (C : ScriptCryptoContracts GF) (c : Loc) (chk : txscript.v2.sigCheck) (pk sig hash : List w8)
    (hk : chk.kind' = W8 1) (hlen : hash.length = 32) :
    {{ (c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗ chk.sigHash' ↦*□ hash : IProp GF) }}
      (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 hash) (toU8 sig));
        c ↦ chk }} := by
  wp_start as ⟨Hc, #Hpk, #Hsig, #Hh⟩
  wp_auto
  rw [hk]
  wp_auto
  wp_apply C.schnorrVerify _ _ _ pk sig hash DFrac.discard
  on_goal 1 => (isplitr; iexact Hpk; isplitr; iexact Hsig; iexact Hh)
  iintro -
  wp_auto
  rw [hlen]
  simp only [beq_self_eq_true, Bool.true_and]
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

/-- `checkSignature(sigCache, c)` on a Schnorr check of a 32-byte hash
returns the Lean `Schnorr.verify` (through `SigDeps.checkSignature`). -/
theorem wpCheckSignatureSchnorr
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (sc c : Loc) (chk : txscript.v2.sigCheck)
    (pk sig hash : List w8) (hk : chk.kind' = W8 1) (hlen : hash.length = 32) :
    {{ (c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗ chk.sigHash' ↦*□ hash : IProp GF) }}
      (App (App (Val #(functions txscript.v2.checkSignature [])) (Val #sc)) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 hash) (toU8 sig));
        c ↦ chk }} := by
  iintro %Φ Hpre HΦ
  ihave Hw := D.checkSignature sc c (fun b => iprop(⌜b =
      (_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 hash) (toU8 sig))⌝ ∗ Φ #b))
    $$ [Hpre HΦ]
  · iapply (wpVerifySigCheckSchnorr C c chk pk sig hash hk hlen) $$ Hpre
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

/-- `t.verifySig(sigHash)` on a taproot verifier whose key and signature
fields hold `pk` and `sig` returns the Lean `Schnorr.verify` of them and a
32-byte hash. -/
theorem wpTapVerifySig [txscript.v2.taprootSigVerifier.TypeAssumptions]
    [txscript.v2.SigHashType.TypeAssumptions]
    [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (tp : Loc) (t : txscript.v2.taprootSigVerifier)
    (hsl : GoSlice) (pk sig hash : List w8) (hlen : hash.length = 32) :
    {{ (tp ↦ t ∗ t.pkBytes' ↦*□ pk ∗ t.sigBytes' ↦*□ sig ∗ hsl ↦*□ hash : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType txscript.v2.taprootSigVerifier.ty @!!
        go!"verifySig")) (Val #hsl))
    {{ RET #(_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 hash) (toU8 sig));
        tp ↦ t }} := by
  wp_start as ⟨Ht, #Hpk, #Hsig, #Hh⟩
  wp_auto
  wp_apply wpCheckSignatureSchnorr D C t.sigCache' «$a1_ptr» _ pk sig hash rfl hlen $$ [$«$a1»]
  on_goal 1 => (isplitr; iexact Hpk; isplitr; iexact Hsig; iexact Hh)
  iintro -
  wp_auto
  iapply HΦ
  iexact Ht

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithBaseTapscriptVersion []
  txscript.v2.WithBaseTapscriptVersion.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]

attribute [-instance] go.SliceSemantics.composite_literal_slice in
open Classical in
/-- `v.verifyTapscript()` on a sigVerifier whose taproot part is represented,
with a cache that may be `nil` and previous outputs that need not be
resolved, returns `tapscriptResult` for every `SigOps` whose Schnorr field is
BIP340 verification and whose tapscript sighash is the Lean one where
`TapReady` holds for the hash type and undefined where it fails. -/
theorem wpVerifyTapscript_any (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (l : Loc) (v : txscript.v2.sigVerifier) (vm tc : Loc) (hvm : v.vm' = vm)
    (pkSl sigSl : GoSlice) (pk : List w8) (c : TapCtx) (sig : List UInt8) (ht : UInt8)
    (posw : w32) (leafArr : GoArray w8 32) (leaf : _root_.BtcLean.Hash256)
    (hleaf : toU8 leafArr.arr = leaf.bytes) (annexBytes : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hidx : 0 ≤ sint.Z c.idx) (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z c.idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z c.idx).toNat]? = some (some o) → spent[(sint.Z c.idx).toNat]? = some o)
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      if TxscriptSighash.TapReady c.hashCache outs tx.body.inputs.val.length
          (sint.Z c.idx).toNat h then
        (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat h
          (if c.annex = slice.nil then Option.none else some (toU8 annexBytes))
          (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes)
      else Option.none)
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (l ↦ v ∗ TapRep pkSl sigSl c v.taproot' sig ht ∗ pkSl ↦*□ pk ∗
        engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw ∗
        tapField go!"tapLeafHash" tc ↦□ leafArr ∗ tapField go!"annex" tc ↦□ c.annex ∗
        c.annex ↦*□ annexBytes ∗ (⌜c.hashCache = null⌝ ∨
          TxscriptSighash.sigHashesV1 c.hashCache tx.body spent) ∗
        TxscriptSighash.ownMsgTx c.tx tx ∗ TxscriptSighash.ownPrevOuts c.prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"verifyTapscript"))
        (Val #()))
    {{ RET #(goVerifyResult (tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht));
        l ↦ v ∗ engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw }} := by
  wp_start as ⟨Hl, #Hrep, #Hpk, Htc, Hpos, #Hleaf, #Han, #Hanb, #Hsh, #Htx, #Hpo, #Hg, #Htg⟩
  subst hvm
  wp_auto
  rw [TxscriptSighash.slice_full_array]
  have hla : leafArr.arr = ofU8 leaf.bytes := by rw [← hleaf, TxscriptCrypto.ofU8_toU8]
  have hl32 : leafArr.arr.length = 32 := by
    rw [hla, List.length_map]; exact leaf.length_val
  ihave #Hls := TxscriptSighash.slice_array_dq _ 32 leafArr DFrac.discard
    (by rw [hl32]; norm_num) $$ Hleaf
  rw [hla]
  wp_apply TxscriptSighash.wpWithBaseTapscriptVersion posw _ leaf as %f1 Hf1
  on_goal 1 => iexact Hls
  wp_apply wp_slice_literal [f1]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := GoFunc) (GF := GF)
  wp_apply wp_slice_append (V := GoFunc) (t := txscript.v2.TaprootSigHashOption.ty) slice.nil []
    _ [f1] (DFrac.own 1) $$ [$Hnil $Hnilc $Hsl1] as %o1 ⟨Ho1, Hc1, -⟩
  simp only [List.nil_append]
  wp_join (iprop(∃ (osl : GoSlice) (fs : List (GoFunc × (TxscriptSighash.TapOpts →
      TxscriptSighash.TapOpts))), opts_ptr ↦ osl ∗ osl ↦* fs.map Prod.fst ∗
      ([∗list] f ∈ fs, TxscriptSighash.tapOptSpec f.1 f.2) ∗
      ⌜TxscriptSighash.applyTapOpts fs =
        ⟨if c.annex = slice.nil then Option.none else some (toU8 annexBytes),
          some { tapleafHash := leaf, codeSeparatorPosition := UInt32.ofBitVec posw }⟩⌝ ∗
      l ↦ v ∗ engineField go!"taprootCtx" v.vm' ↦ tc ∗ v_ptr ↦ l))
    with [Ho1 Hc1 opts Hf1 Hl Htc v] as ⟨%osl, %fs, opts, Hosl, Hfs, %Hfa, Hl, Htc, v⟩
  · have ha : c.annex = slice.nil := by simpa using Hif
    iexists o1, [(f1, fun opts => { opts with
      ext := some ⟨leaf, 0, UInt32.ofBitVec posw⟩ })]
    isplitl [opts]
    · iexact opts
    isplitl [Ho1]
    · iExactEq Ho1; rfl
    isplitl [Hf1]
    · iapply BigSepL.bigSepL_singleton.2; iexact Hf1
    isplitr
    · ipureintro; simp only [ha, ↓reduceIte]; rfl
    iframe
  · have ha : ¬ c.annex = slice.nil := by simpa using Hif
    wp_apply TxscriptSighash.wpWithAnnex C K c.annex annexBytes as %f2 Hf2
    on_goal 1 => iexact Hanb
    wp_apply wp_slice_literal [f2]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_auto
    wp_apply wp_slice_append (V := GoFunc) (t := txscript.v2.TaprootSigHashOption.ty) o1 [f1]
      _ [f2] (DFrac.own 1) $$ [$Ho1 $Hc1 $Hsl2] as %o2 ⟨Ho2, -, -⟩
    isplitr
    · ipureintro; rfl
    iexists o2, [(f1, fun opts => { opts with
      ext := some ⟨leaf, 0, UInt32.ofBitVec posw⟩ }),
      (f2, fun opts => { opts with annex := some (toU8 annexBytes) })]
    isplitl [opts]
    · iexact opts
    isplitl [Ho2]
    · iExactEq Ho2; rfl
    isplitl [Hf1 Hf2]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hf1]
      · iexact Hf1
      · iapply BigSepL.bigSepL_singleton.2; iexact Hf2
    isplitr
    · ipureintro; simp only [ha, ↓reduceIte]; rfl
    iframe
  unfold TapRep
  icases Hrep with ⟨%Hr, #Hsb⟩
  obtain ⟨hpkf, hfs, hht, htx, hidx', hpo, hsc, hhc, han⟩ := Hr
  rw [hhc, hht, htx, hidx', hpo]
  imod ownSlice_persist $$ Hosl with #Hosl
  unfold ownSigGlobals ownTapGlobals
  icases Hg with ⟨-, -, #Hle, #HeI⟩
  icases Htg with ⟨#HeT, #HeS, #Htag, #Htags⟩
  wp_apply TxscriptSighash.wpCalcTaprootSignatureHashRaw_any C K c.hashCache
    ht.toUInt32.toBitVec c.tx tx c.idx
    c.prevOuts outs spent osl fs D.le T.errType D.errIdx T.errSingle T.stag hidx
    (by simpa using ht.toNat_lt) hspent hag $$ [Hsh Hfs] as %r %err Hres
  on_goal 1 => (
    iframe
    isplitr; iexact Hsh
    isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hosl; isplitr; iexact Hle
    isplitr; iexact HeT; isplitr; iexact HeI; isplitr; iexact HeS; isplitr; iexact Htag
    iexact Htags)
  simp only [BitVec.toNat_ofFin, UInt8.ofNat_toNat, Hfa]
  by_cases hR : TxscriptSighash.TapReady c.hashCache outs tx.body.inputs.val.length
      (sint.Z c.idx).toNat ht
  swap
  · simp only [hR, ↓reduceIte]
    icases Hres with %He
    obtain ⟨d, rfl⟩ := He
    simp only [interface.mkOk]
    wp_auto
    have hres' :
        tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht = ⟨false⟩ := by
      simp only [tapscriptResult, hT, hR, ↓reduceIte]
    rw [hres', show (zero_val txscript.v2.verifyResult) = goVerifyResult ⟨false⟩ from rfl]
    iapply HΦ
    iframe
  simp only [hR, ↓reduceIte]
  have hTs := hT ht (UInt32.ofBitVec posw)
  simp only [hR, ↓reduceIte] at hTs
  rcases hres : _root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat ht
    (if c.annex = slice.nil then Option.none else some (toU8 annexBytes))
    (some { tapleafHash := leaf, codeSeparatorPosition := UInt32.ofBitVec posw }) with _ | h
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
      have hres' :
          tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht = ⟨false⟩ := by

        simp only [tapscriptResult, hTs, hres, Option.map_none]
      rw [hres', show (zero_val txscript.v2.verifyResult) = goVerifyResult ⟨false⟩ from rfl]
      iapply HΦ
      iframe
  · simp only
    icases Hres with ⟨%He, Hr⟩
    subst He
    imod ownSlice_persist $$ Hr with #Hr
    wp_auto
    icases sigVerifier_taproot_acc l v $$ Hl with ⟨Ht, Hclose⟩
    have hlen : (ofU8 h.bytes).length = 32 := by simp [h.length_val]
    wp_apply wpTapVerifySig D C _ v.taproot' r pk (ofU8 sig) (ofU8 h.bytes) hlen $$ [$Ht] as Ht
    on_goal 1 => (rw [hpkf]; isplitr; iexact Hpk; isplitr; iexact Hsb; iexact Hr)
    have hres' : tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht =
        ⟨_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 (ofU8 h.bytes))
          (toU8 (ofU8 sig))⟩ := by
      simp only [tapscriptResult, hTs, hres, Option.map_some, hV, TxscriptCrypto.toU8_ofU8]
    rw [hres']
    simp only [goVerifyResult]
    iapply HΦ
    iframe
    iapply Hclose $$ Ht


/-- `v.verifyTapscript()` on a sigVerifier whose taproot part is represented
returns `tapscriptResult` for every `SigOps` whose tapscript sighash and
Schnorr fields are the Lean functions the Go calls compute (module
header). -/
theorem wpVerifyTapscript (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (l : Loc) (v : txscript.v2.sigVerifier) (vm tc : Loc) (hvm : v.vm' = vm)
    (pkSl sigSl : GoSlice) (pk : List w8) (c : TapCtx) (sig : List UInt8) (ht : UInt8)
    (posw : w32) (leafArr : GoArray w8 32) (leaf : _root_.BtcLean.Hash256)
    (hleaf : toU8 leafArr.arr = leaf.bytes) (annexBytes : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hidx : 0 ≤ sint.Z c.idx) (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z c.idx).toNat]? = some o →
      outs[(sint.Z c.idx).toNat]? = some (some o))
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat h
        (if c.annex = slice.nil then Option.none else some (toU8 annexBytes))
        (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes))
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (l ↦ v ∗ TapRep pkSl sigSl c v.taproot' sig ht ∗ pkSl ↦*□ pk ∗
        engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw ∗
        tapField go!"tapLeafHash" tc ↦□ leafArr ∗ tapField go!"annex" tc ↦□ c.annex ∗
        c.annex ↦*□ annexBytes ∗ TxscriptSighash.sigHashesV1 c.hashCache tx.body spent ∗
        TxscriptSighash.ownMsgTx c.tx tx ∗ TxscriptSighash.ownPrevOuts c.prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"verifyTapscript"))
        (Val #()))
    {{ RET #(goVerifyResult (tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht));
        l ↦ v ∗ engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw }} := by
  iintro %Φ ⟨Hl, #Hrep, #Hpk, Htc, Hpos, #Hleaf, #Han, #Hanb, #Hsh, #Htx, #Hpo, #Hg, #Htg⟩ HΦ
  ihave %Hshnn : ⌜c.hashCache ≠ null⌝ $$ []
  · unfold TxscriptSighash.sigHashesV1; icases Hsh with ⟨%h, -⟩; ipureintro; exact h
  have hag : (sint.Z c.idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z c.idx).toNat]? = some (some o) → spent[(sint.Z c.idx).toNat]? = some o := by
    intro hi o ho
    obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z c.idx).toNat]? = some so :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hprev so hso] at ho
    cases ho
    exact hso
  have hR : TxscriptSighash.TapReady c.hashCache outs tx.body.inputs.val.length
      (sint.Z c.idx).toNat ht := by
    by_cases hi : (sint.Z c.idx).toNat < tx.body.inputs.val.length
    · obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z c.idx).toNat]? = some so :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact Or.inr (Or.inr ⟨fun _ => Hshnn, fun _ => ⟨so, hprev so hso⟩⟩)
    · exact Or.inr (Or.inl (by omega))
  have hR' : ∀ h, TxscriptSighash.TapReady c.hashCache outs tx.body.inputs.val.length
      (sint.Z c.idx).toNat h := by
    intro h
    by_cases hi : (sint.Z c.idx).toNat < tx.body.inputs.val.length
    · obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z c.idx).toNat]? = some so :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact Or.inr (Or.inr ⟨fun _ => Hshnn, fun _ => ⟨so, hprev so hso⟩⟩)
    · exact Or.inr (Or.inl (by omega))
  iapply (wpVerifyTapscript_any D T C K ops l v vm tc hvm pkSl sigSl pk c sig ht posw leafArr leaf
    hleaf annexBytes tx spent outs hidx hspent hag
    (fun h pos => by simp only [hR' h, ↓reduceIte]; exact hT h pos)
    hV) $$ [Hl Htc Hpos]
  · isplitl [Hl]; iexact Hl
    isplitr; iexact Hrep; isplitr; iexact Hpk
    isplitl [Htc]; iexact Htc
    isplitl [Hpos]; iexact Hpos
    isplitr; iexact Hleaf; isplitr; iexact Han; isplitr; iexact Hanb
    isplitr; iright; iexact Hsh
    isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hg; iexact Htg
  iexact HΦ


open Classical in
/-- `v.Verify()` on a verifier of kind `sigVerifierTapscript` (`3`) is
`v.verifyTapscript()`: it returns `tapscriptResult` under the hypotheses of
`wpVerifyTapscript`.
The cache may be `nil` and the previous outputs need not be resolved; the
tapscript sighash of `ops` is undefined where `TapReady` fails. -/
theorem wpVerifyTapscriptKind_any (D : SigDeps GF) (T : TapSigDeps GF D)
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (l : Loc) (v : txscript.v2.sigVerifier) (hk : v.kind' = W8 3) (vm tc : Loc)
    (hvm : v.vm' = vm)
    (pkSl sigSl : GoSlice) (pk : List w8) (c : TapCtx) (sig : List UInt8) (ht : UInt8)
    (posw : w32) (leafArr : GoArray w8 32) (leaf : _root_.BtcLean.Hash256)
    (hleaf : toU8 leafArr.arr = leaf.bytes) (annexBytes : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hidx : 0 ≤ sint.Z c.idx) (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z c.idx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z c.idx).toNat]? = some (some o) → spent[(sint.Z c.idx).toNat]? = some o)
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      if TxscriptSighash.TapReady c.hashCache outs tx.body.inputs.val.length
          (sint.Z c.idx).toNat h then
        (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat h
          (if c.annex = slice.nil then Option.none else some (toU8 annexBytes))
          (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes)
      else Option.none)
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (l ↦ v ∗ TapRep pkSl sigSl c v.taproot' sig ht ∗ pkSl ↦*□ pk ∗
        engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw ∗
        tapField go!"tapLeafHash" tc ↦□ leafArr ∗ tapField go!"annex" tc ↦□ c.annex ∗
        c.annex ↦*□ annexBytes ∗
        (⌜c.hashCache = null⌝ ∨ TxscriptSighash.sigHashesV1 c.hashCache tx.body spent) ∗
        TxscriptSighash.ownMsgTx c.tx tx ∗ TxscriptSighash.ownPrevOuts c.prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(goVerifyResult (tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht));
        l ↦ v ∗ engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw }} := by
  wp_start as ⟨Hl, Hrest⟩
  wp_auto
  rw [hk]
  wp_auto
  wp_apply wpVerifyTapscript_any D T C K ops l v vm tc hvm pkSl sigSl pk c sig ht posw leafArr leaf
    hleaf annexBytes tx spent outs hidx hspent hag hT hV $$ [$Hl $Hrest] as Hpost
  iapply HΦ
  iexact Hpost

/-- `v.Verify()` on a verifier of kind `sigVerifierTapscript` (`3`) is
`v.verifyTapscript()`: it returns `tapscriptResult` under the hypotheses of
`wpVerifyTapscript`. -/
theorem wpVerifyTapscriptKind (D : SigDeps GF) (T : TapSigDeps GF D)
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (l : Loc) (v : txscript.v2.sigVerifier) (hk : v.kind' = W8 3) (vm tc : Loc)
    (hvm : v.vm' = vm)
    (pkSl sigSl : GoSlice) (pk : List w8) (c : TapCtx) (sig : List UInt8) (ht : UInt8)
    (posw : w32) (leafArr : GoArray w8 32) (leaf : _root_.BtcLean.Hash256)
    (hleaf : toU8 leafArr.arr = leaf.bytes) (annexBytes : List w8)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hidx : 0 ≤ sint.Z c.idx) (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z c.idx).toNat]? = some o →
      outs[(sint.Z c.idx).toNat]? = some (some o))
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z c.idx).toNat h
        (if c.annex = slice.nil then Option.none else some (toU8 annexBytes))
        (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes))
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (l ↦ v ∗ TapRep pkSl sigSl c v.taproot' sig ht ∗ pkSl ↦*□ pk ∗
        engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw ∗
        tapField go!"tapLeafHash" tc ↦□ leafArr ∗ tapField go!"annex" tc ↦□ c.annex ∗
        c.annex ↦*□ annexBytes ∗ TxscriptSighash.sigHashesV1 c.hashCache tx.body spent ∗
        TxscriptSighash.ownMsgTx c.tx tx ∗ TxscriptSighash.ownPrevOuts c.prevOuts outs ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(goVerifyResult (tapscriptResult ops (UInt32.ofBitVec posw) (toU8 pk) sig ht));
        l ↦ v ∗ engineField go!"taprootCtx" vm ↦ tc ∗ tapField go!"codeSepPos" tc ↦ posw }} := by
  wp_start as ⟨Hl, Hrest⟩
  wp_auto
  rw [hk]
  wp_auto
  wp_apply wpVerifyTapscript D T C K ops l v vm tc hvm pkSl sigSl pk c sig ht posw leafArr leaf
    hleaf annexBytes tx spent outs hidx hspent hprev hT hV $$ [$Hl $Hrest] as Hpost
  iapply HΦ
  iexact Hpost

/-- `v.Verify()` on a verifier of kind `sigVerifierTapscriptUnknownKey`
(`4`) returns a valid result without a removal, the transcription's
`SigVerifier.verify` of `tapscriptUnknownKey`. -/
theorem wpVerifyUnknownKey (l : Loc) (v : txscript.v2.sigVerifier) (hk : v.kind' = W8 4) :
    {{ (l ↦ v : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(goVerifyResult ⟨true⟩); l ↦ v }} := by
  wp_start as Hl
  wp_auto
  rw [hk]
  wp_auto
  simp only [goVerifyResult]
  iapply HΦ
  iexact Hl

end

end Sig
end TxscriptEngine
end Perennial
