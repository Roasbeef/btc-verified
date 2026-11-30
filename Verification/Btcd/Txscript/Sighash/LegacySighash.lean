import Txscript.Sighash.Serialize
import Txscript.Sighash.LegacyBody

/-!
  # The legacy signature hash

  `calcSignatureHash(script, hashType, tx, idx)` (`sighash.go`) first handles
  the `SIGHASH_SINGLE` case without an output at the index, returning the
  constant `01 00 … 00` (`Sighash.one`), as the Lean `Sighash.legacy` does.
  Otherwise it removes `OP_CODESEPARATOR` from the script code with
  `removeOpcodeRaw`; this file states that call as the named hypothesis
  `RemoveOpcodeRawCodeSepContract`, against the Lean `removeCodeSeparators`,
  for scripts that tokenize to their end, and `LegacyHash.lean` proves it from
  the translated function.

  Checked claims:
  * `wpCalcSignatureHashSingleNoOutput`: for `SIGHASH_SINGLE` and a
    non-negative index with no output at it, `calcSignatureHash` returns a
    fresh slice holding the bytes of the Lean `Sighash.legacy`, which is
    `Sighash.one` there.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]

/-- `removeOpcodeRaw(script, OP_CODESEPARATOR)`, given the resource `P`, on a
read-only script shorter than `2 ^ 31` bytes that tokenizes to its end returns
a read-only slice holding the script with every `OP_CODESEPARATOR` token
removed (`removeCodeSeparators`). Go (`script.go`): it walks the script with
the tokenizer, copying every token whose opcode differs from the one removed,
and returns the script itself when nothing was removed. A named hypothesis
here; `removeOpcodeRawCodeSepContract` (`LegacyHash.lean`) proves it from the
translated function with `P` the opcode table. -/
def RemoveOpcodeRawCodeSepContract (P : IProp GF) : Prop :=
  ∀ (s : GoSlice) (code : List w8), parsesFully (toU8 code) = true → code.length < 2 ^ 31 →
    {{ P ∗ (s ↦*□ code : IProp GF) }}
      (App (App (Val #(functions txscript.v2.removeOpcodeRaw [])) (Val #s)) (Val #(W8 0xab)))
    {{ (r : GoSlice), RET #r; r ↦*□ ofU8 (Script.Sighash.removeCodeSeparators (toU8 code)) }}

/-- For `SIGHASH_SINGLE` (base type 3) and a non-negative index with no output
at it, `calcSignatureHash` on a represented transaction returns a fresh slice
holding the bytes of the Lean `Sighash.legacy`, the constant `Sighash.one`. -/
theorem wpCalcSignatureHashSingleNoOutput
    [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
    (sub : GoSlice) (code : List UInt8) (hashType : w32) (m : Loc) (tx : Tx) (idx : w64)
    (hidx : 0 ≤ sint.Z idx) (hs : hashType &&& W32 31 = W32 3)
    (hout : tx.body.outputs.val.length ≤ (sint.Z idx).toNat) :
    {{ (ownMsgTx m tx : IProp GF) }}
      (App (App (App (App (Val #(functions txscript.v2.calcSignatureHash []))
        (Val #sub)) (Val #hashType)) (Val #m)) (Val #idx))
    {{ (r : GoSlice), RET #r;
        r ↦* ofU8 (Script.Sighash.legacy code tx (sint.Z idx).toNat
          (UInt32.ofBitVec hashType)).bytes }} := by
  wp_start as #Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %HlenO := ownSlice_len $$ Houts
  simp only [txscript.v2.sigHashMask, txscript.v2.SigHashSingle]
  wp_auto
  rw [decide_eq_true hs]
  wp_auto
  have hge : sint.Z v.TxOut'.len ≤ sint.Z idx := by have := Hrel.2.2.2; word
  rw [decide_eq_true hge]
  wp_auto
  icases array_acc (V := w8) hash_ptr (sint.Z (W64 0)) (DFrac.own 1) 32
    (zero_val (GoArray w8 32)) (W8 0) (by decide) (by rfl) $$ hash with ⟨Hel, Hback⟩
  wp_auto
  ihave hash := Hback $$ Hel
  ihave Hsl := slice_array (GF := GF) hash_ptr 32 _
    (by simp only [List.length_set]; exact (by decide : (32 : Nat) < 2 ^ 63)) $$ hash
  rw [slice_full_array]
  iapply HΦ
  have hsingle : Script.Sighash.isSingle (UInt32.ofBitVec hashType) = true := by
    rw [isSingle_ofBitVec, decide_eq_true hs]
  rw [Script.Sighash.legacy_single_bug code tx hsingle hout, Script.Sighash.one_bytes,
    show ofU8 ((1 : UInt8) :: List.replicate 31 0) =
      (array.mk 32 ((zero_val (GoArray w8 32)).arr.set (sint.Z (W64 0)).toNat (W8 1))).arr
      from rfl]
  iexact Hsl

end
end
end TxscriptSighash
end Perennial
