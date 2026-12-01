import Txscript.Engine.Sig.Go.VerifyBase
import Txscript.FindAndDelete.Delete
import Txscript.Sighash.LegacyHash

/-!
  # Two `SigDeps` fields from the proved triples

  `SigDeps` (`Deps.lean`) states `removeSignature` and `calcSignatureHash` as
  `RemoveSignatureSpec` and `CalcSignatureHashSpec`, with the side conditions
  of their proved triples: `wpRemoveSignature`
  (`FindAndDelete/Delete.lean`) and `wpCalcSignatureHash`
  (`Sighash/LegacyHash.lean`). This module derives each statement in the
  shape `SigDeps` uses (a read-only result), so both fields are discharged
  by proof.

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
  * `removeSignatureSpec_of`, `calcSignatureHashSpec_of`: the two `SigDeps`
    fields, the second from the opcode table and the `LittleEndian` variable
    given as persistent facts (which `ExecHyps.globals` provides).

  The other proved fields, `errors.As` and `checkSignature`, are in
  `StdErrorsAs.lean` and `StdCheckSignature.lean`.

  Checked claims:
  * `wpRemoveSignatureRO`, `wpCalcSignatureHashRO`.
  * `removeSignatureSpec_of`, `calcSignatureHashSpec_of`.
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
      have hne : _root_.BtcLean.Script.findAndDelete (toU8 code)
          (_root_.BtcLean.Script.pushEncoding (toU8 s)) ≠ toU8 code := by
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
    (htok : (_root_.BtcLean.Script.Token.tokenize (toU8 code)).isSome)
    (ht : w32) (txl : Loc) (tx : _root_.BtcLean.Tx) (idx : w64)
    (hidx : 0 ≤ sint.Z idx) (hin : (sint.Z idx).toNat < tx.body.inputs.val.length) :
    {{ (sub ↦*□ code ∗ ownMsgTx txl tx ∗ isOpcodeTable tbl ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash [])) (Val #sub))
        (Val #ht)) (Val #txl)) (Val #idx))
    {{ (h : GoSlice), RET #h; h ↦*□ ofU8 (_root_.BtcLean.Script.Sighash.legacy (toU8 code) tx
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

/-- `RemoveSignatureSpec` holds, given the byte-equality contract
(`wpRemoveSignatureRO`). -/
theorem removeSignatureSpec_of
    [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
    [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
    [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
    [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
    (beq : BytesEqualContract (GF := GF)) : RemoveSignatureSpec GF :=
  fun sub sig code s hs => wpRemoveSignatureRO beq sub sig code s hs

/-- `CalcSignatureHashSpec` holds, given the sighash contracts, the two
`LittleEndian` specs, the opcode table and the `LittleEndian` variable, each
as a persistent fact (`wpCalcSignatureHashRO`). -/
theorem calcSignatureHashSpec_of
    [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
    [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
    [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
    [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
    [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
    [txscript.v2.TxSigHashes.TypeAssumptions]
    (K : SighashContracts GF) (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc)
    (Htbl : ⊢ isOpcodeTable (GF := GF) tbl) (le : encoding.binary.littleEndian)
    (Hle : ⊢ (globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF)) :
    CalcSignatureHashSpec GF := by
  intro sub code ht txl tx idx hlen htok hidx hin
  iintro %Φ ⟨#Hc, #Htx⟩ HΦ
  ihave #Ht := Htbl
  ihave #Hl := Hle
  wp_apply (wpCalcSignatureHashRO K le16 le32 tbl le sub code hlen htok ht txl tx idx hidx hin)
    as %h #Hh
  on_goal 1 => (isplitr; iexact Hc; isplitr; iexact Htx; isplitr; iexact Ht; iexact Hl)
  iapply HΦ
  iexact Hh

end

end Sig
end TxscriptEngine
end Perennial
