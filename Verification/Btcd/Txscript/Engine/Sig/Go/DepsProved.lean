import Txscript.Engine.Sig.Go.VerifyBase
import Txscript.FindAndDelete.Delete
import Txscript.Sighash.LegacyHash

/-!
  # Two `SigDeps` fields from the proved triples

  `SigDeps` (`Deps.lean`) takes `removeSignature` and `calcSignatureHash` as
  hypotheses. Both now have proved triples: `wpRemoveSignature`
  (`FindAndDelete/Delete.lean`) and `wpCalcSignatureHash`
  (`Sighash/LegacyHash.lean`). Their statements carry preconditions the
  `SigDeps` fields do not, so this module derives each field's statement in
  the shape `SigDeps` uses (a read-only result) under those preconditions,
  and re-proves the legacy verifier's `Verify` from them, so that only the
  remaining `SigDeps` fields are used there.

  * `wpRemoveSignatureRO`: the `SigDeps.removeSignature` statement, given
    the byte-equality contract `BytesEqualContract` and a signature of length
    below `2 ^ 63 - 5` (`pushEncoding` adds at most five bytes). The proved
    triple returns the script slice itself or a fresh slice; the fresh one is
    made read-only, and its match flag (`result ≠ script`) is the
    transcription's (`result.length ≠ script.length`) because a fresh result
    is strictly shorter.
  * `wpCalcSignatureHashRO`: the `SigDeps.calcSignatureHash` statement, with
    the result made read-only, given the `SighashContracts`, the two
    `LittleEndian` specs, the opcode table (`isOpcodeTable`), the initialized
    `LittleEndian` variable in the precondition, and a script code that
    tokenizes to its end with fewer than `2 ^ 31` bytes.
  * `wpBaseVerifyProved`, `wpVerifyBaseProved`: `wpBaseVerify` and
    `wpVerifyBase` with those two triples in place of the fields; the script
    code passed to `calcSignatureHash` is the subscript after signature
    removal, so the tokenization and length assumptions are stated for it.

  `errors.As` (`SigDeps.errorsAsScript`, `SigDeps.errorsAsEcdsa`) stays a
  hypothesis here: Perennial's `errors.As.spec` asks for the `errors` package
  to be initialized (`isPkgInit`), which the fields' preconditions do not
  hold, and the no-match case needs the value of `errECDSAParse` to be a
  known `errors.New` error, which `SigDeps` does not state.

  Checked claims:
  * `wpRemoveSignatureRO`, `wpCalcSignatureHashRO`.
  * `wpBaseVerifyProved`, `wpVerifyBaseProved`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptSighash (ownMsgTx SighashContracts)
open TxscriptTokenizer (isOpcodeTable LittleEndianUint16Spec LittleEndianUint32Spec)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With the byte-equality contract and a signature shorter than
`2 ^ 63 - 5` bytes, `removeSignature(script, sig)` on read-only slices returns
a read-only slice holding the transcription's `removeSignature` result and
its match flag. -/
theorem wpRemoveSignatureRO
    [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
    [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
    [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
    [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
    (beq : BytesEqualContract (GF := GF))
    (sub sig : GoSlice) (code s : List w8) (hs : s.length + 5 < 2 ^ 63) :
    {{ (sub ↦*□ code ∗ sig ↦*□ s : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeSignature [])) (Val #sub)) (Val #sig))
    {{ (r : GoSlice) (m : Bool), RET (PairV #r #m);
        r ↦*□ ofU8 (Sig.removeSignature (toU8 code) (toU8 s)).1 ∗
        ⌜m = (Sig.removeSignature (toU8 code) (toU8 s)).2⌝ }} := by
  iintro %Φ ⟨#Hc, #Hs⟩ HΦ
  iapply wp_fupd
  wp_apply (TxscriptFindAndDelete.wpRemoveSignature beq sub sig code s hs) $$ [] as
    %out %found ⟨Hout, %Hf⟩
  · isplitr; iexact Hc; iexact Hs
  unfold TxscriptFindAndDelete.ownFindAndDelete
  icases Hout with (%Hal | ⟨Ho, -, %Hlt⟩)
  · obtain ⟨rfl, Heq⟩ := Hal
    imodintro
    iapply HΦ
    simp only [Sig.removeSignature, Heq, TxscriptCrypto.ofU8_toU8]
    isplitr
    · iexact Hc
    · ipureintro
      rw [Hf, Heq]
      simp
  · imod ownSlice_persist $$ Ho with #Ho
    imodintro
    iapply HΦ
    simp only [Sig.removeSignature]
    isplitr
    · iexact Ho
    · ipureintro
      have hlen : (toU8 code).length = code.length := by simp [TxscriptCrypto.toU8]
      have hne : _root_.BtcVerified.Script.findAndDelete (toU8 code)
          (_root_.BtcVerified.Script.pushEncoding (toU8 s)) ≠ toU8 code := by
        intro h; rw [h, hlen] at Hlt; omega
      rw [Hf]
      simp only [ne_eq, hne, not_false_eq_true, decide_true]
      symm
      rw [bne_iff_ne]
      intro h; rw [hlen] at h; omega

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]

/-- Given the sighash contracts, the `LittleEndian` specs and the opcode
table, `calcSignatureHash(script, hashType, tx, idx)` on a read-only script
code that tokenizes to its end with fewer than `2 ^ 31` bytes, for an index
naming an input of the represented transaction, returns a read-only slice
holding the legacy sighash. -/
theorem wpCalcSignatureHashRO
    [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
    [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
    [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
    (K : SighashContracts GF) (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (le : encoding.binary.littleEndian)
    (sub : GoSlice) (code : List w8) (hlen : code.length < 2 ^ 31)
    (htok : (_root_.BtcVerified.Script.Token.tokenize (toU8 code)).isSome)
    (ht : w32) (txl : Loc) (tx : _root_.BtcVerified.Tx) (idx : w64)
    (hidx : 0 ≤ sint.Z idx) (hin : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (sub ↦*□ code ∗ ownMsgTx txl tx ∗ isOpcodeTable tbl ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash [])) (Val #sub))
        (Val #ht)) (Val #txl)) (Val #idx))
    {{ (h : GoSlice), RET #h; h ↦*□ ofU8 (_root_.BtcVerified.Script.Sighash.legacy (toU8 code) tx
        (sint.Z idx).toNat (UInt32.ofBitVec ht)).bytes }} := by
  iintro %Φ ⟨#Hsub, #Htx, #Htbl, #Hle⟩ HΦ
  iapply wp_fupd
  wp_apply (TxscriptSighash.wpCalcSignatureHash K le16 le32 tbl sub code hlen htok ht txl tx idx
    le hidx hin) $$ [] as %r ⟨Hr, -⟩
  · isplitr; iexact Htbl; isplitr; iexact Hsub; isplitr; iexact Htx; iexact Hle
  imod ownSlice_persist $$ Hr with #Hr
  imodintro
  iapply HΦ
  iexact Hr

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
variable [txscript.v2.baseSigVerifier.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
variable [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
variable [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
variable [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
variable [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
variable [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
variable [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- `b.Verify()` on a represented base verifier returns `baseResult`, as in
`wpBaseVerify`, with `removeSignature` and `calcSignatureHash` taken from
their proved triples: given the byte-equality, sighash and `LittleEndian`
contracts and the opcode table, for a full signature shorter than
`2 ^ 63 - 5` bytes and a script code that, after signature removal, tokenizes
to its end with fewer than `2 ^ 31` bytes. -/
theorem wpBaseVerifyProved
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (beq : BytesEqualContract (GF := GF))
    (K : SighashContracts GF) (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc)
    (bp : Loc) (b : txscript.v2.baseSigVerifier)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig full sub : List w8)
    (tx : _root_.BtcVerified.Tx) (idx : w64) (sc : Loc)
    (hfull : full.length + 5 < 2 ^ 63)
    (hlen : (Sig.removeSignature (toU8 sub) (toU8 full)).1.length < 2 ^ 31)
    (htok : (_root_.BtcVerified.Script.Token.tokenize
      (Sig.removeSignature (toU8 sub) (toU8 full)).1).isSome)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (bp ↦ b ∗ BaseRep vm pkSl sigSl b ht sig sub ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ full ∗
        ownMsgTx (engineField go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"sigCache" vm ↦□ sc ∗
        isOpcodeTable tbl ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (bp @!! go.GoType.PointerType txscript.v2.baseSigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(baseResult pk sig full sub tx (sint.Z idx).toNat ht); bp ↦ b }} := by
  wp_start as ⟨Hb, #Hrep, #Hpk, #Hfull, #Htx, #Hidx, #Hsc, #Htbl, #Hg⟩
  ihave #Hg' := Hg
  unfold BaseRep
  icases Hrep with ⟨%Hf, #Hsig, #Hsub⟩
  obtain ⟨hvm, hpk, hfs, hht⟩ := Hf
  wp_auto
  rw [hfs]
  wp_apply wpRemoveSignatureRO beq b.subScript' sigSl sub full hfull as %r %m ⟨#Hr, %Hm⟩
  on_goal 1 => (isplitr; iexact Hsub; iexact Hfull)
  rw [hvm, hht]
  wp_auto
  unfold ownSigGlobals
  icases Hg' with ⟨-, -, #Hle, -⟩
  wp_apply wpCalcSignatureHashRO K le16 le32 tbl D.le r
    (ofU8 (Sig.removeSignature (toU8 sub) (toU8 full)).1)
    (by simpa [TxscriptCrypto.ofU8] using hlen)
    (by rw [TxscriptCrypto.toU8_ofU8]; exact htok) (ht.toBitVec) _ tx idx hidx hidx2
    as %h #Hh
  on_goal 1 => (
    isplitr
    · iExactEq Hr; rfl
    isplitr; iexact Htx; isplitr; iexact Htbl; iexact Hle)
  have hlen32 : (ofU8 (_root_.BtcVerified.Script.Sighash.legacy
      (toU8 (ofU8 (Sig.removeSignature (toU8 sub) (toU8 full)).1)) tx (sint.Z idx).toNat
      (UInt32.ofBitVec ht.toBitVec)).bytes).length = 32 := by
    simp
  wp_apply wpBaseVerifySig D C bp b sc h pk sig _ hlen32 $$ [$Hb]
  on_goal 1 => (
    rw [hvm, hpk]
    isplitr; iexact Hsc; isplitr; iexact Hpk; isplitr; iexact Hsig; isplitr
    · iExactEq Hh; rfl
    unfold ownSigGlobals; iexact Hg)
  iintro Hb
  wp_auto
  ispecialize HΦ $$ Hb
  iExactEq HΦ
  rw [Hm]
  simp only [TxscriptCrypto.toU8_ofU8]
  rfl

/-- `v.Verify()` on a verifier of kind `sigVerifierBase` returns the legacy
verifier's `baseResult`, under the hypotheses of `wpBaseVerifyProved`. -/
theorem wpVerifyBaseProved [txscript.v2.sigVerifier.TypeAssumptions]
    [txscript.v2.sigVerifierKind.TypeAssumptions] [txscript.v2.taprootSigVerifier.TypeAssumptions]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (beq : BytesEqualContract (GF := GF))
    (K : SighashContracts GF) (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc)
    (l : Loc) (v : txscript.v2.sigVerifier) (hk : v.kind' = W8 1)
    (vm : Loc) (pkSl sigSl : GoSlice) (ht : UInt32) (pk sig full sub : List w8)
    (tx : _root_.BtcVerified.Tx) (idx : w64) (sc : Loc)
    (hfull : full.length + 5 < 2 ^ 63)
    (hlen : (Sig.removeSignature (toU8 sub) (toU8 full)).1.length < 2 ^ 31)
    (htok : (_root_.BtcVerified.Script.Token.tokenize
      (Sig.removeSignature (toU8 sub) (toU8 full)).1).isSome)
    (hidx : 0 ≤ sint.Z idx) (hidx2 : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (l ↦ v ∗ BaseRep vm pkSl sigSl v.base' ht sig sub ∗ pkSl ↦*□ pk ∗ sigSl ↦*□ full ∗
        ownMsgTx (engineField go!"tx" vm) tx ∗
        engineField go!"txIdx" vm ↦□ idx ∗ engineField go!"sigCache" vm ↦□ sc ∗
        isOpcodeTable tbl ∗ ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType txscript.v2.sigVerifier.ty @!! go!"Verify"))
        (Val #()))
    {{ RET #(baseResult pk sig full sub tx (sint.Z idx).toNat ht); l ↦ v }} := by
  wp_start as ⟨Hl, #Hrep, #Hpk, #Hfull, #Htx, #Hidx, #Hsc, #Htbl, #Hg⟩
  wp_auto
  rw [hk]
  wp_auto
  icases sigVerifier_base_acc l v $$ Hl with ⟨Hb, Hclose⟩
  wp_apply wpBaseVerifyProved D C beq K le16 le32 tbl _ v.base' vm pkSl sigSl ht pk sig full sub
    tx idx sc hfull hlen htok hidx hidx2 $$ [$Hb] as Hb
  on_goal 1 => (
    isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Hfull; isplitr; iexact Htx
    isplitr; iexact Hidx; isplitr; iexact Hsc; isplitr; iexact Htbl; iexact Hg)
  iapply HΦ
  iapply Hclose $$ Hb

end

end Sig
end TxscriptEngine
end Perennial
