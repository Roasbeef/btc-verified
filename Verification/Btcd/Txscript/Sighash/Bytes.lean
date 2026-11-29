import Txscript.Crypto.Contracts
import BtcVerified.Script.Sighash.Legacy
import BtcVerified.Script.Sighash.WitnessV0
import BtcVerified.Script.Sighash.Taproot

/-!
  # Go words as Lean codec bytes

  The fork writes integers with `binary.LittleEndian.PutUint32`/`PutUint64`,
  whose translated bodies store `byte(v >> 8k)` for `k = 0, 1, …`; the Lean
  rule serializes them with `Codec.encode` (`encodeBitVecLE`). These lemmas
  identify the two, as Go bytes (`ofU8`).

  Checked claims:
  * `ofU8_encode_uint32`, `ofU8_encode_uint64`: the codec's bytes of a word
    are its bytes `byte(v >> 8k)`, low first.
  * `length_ofU8_encode_uint32`, `length_ofU8_encode_uint64`: four and eight
    bytes.
-/

namespace Perennial
namespace TxscriptSighash

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

/-- The Lean codec's four bytes of a 32-bit word, as Go bytes, are the bytes
`byte(v)`, `byte(v >> 8)`, `byte(v >> 16)`, `byte(v >> 24)`. -/
theorem ofU8_encode_uint32 (x : BitVec 32) :
    ofU8 (Codec.encode (UInt32.ofBitVec x)) =
      [W8 (uint.Z x), W8 (uint.Z (x >>> W64 8)), W8 (uint.Z (x >>> W64 16)),
        W8 (uint.Z (x >>> W64 24))] := by
  simp only [Codec.encode, encodeBitVecLE, ofU8, List.map_cons, List.map_nil, W8, uint.Z,
    List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega)

/-- The Lean codec's eight bytes of a 64-bit word, as Go bytes, are the bytes
`byte(v >> 8k)` for `k = 0, …, 7`. -/
theorem ofU8_encode_uint64 (x : BitVec 64) :
    ofU8 (Codec.encode (UInt64.ofBitVec x)) =
      [W8 (uint.Z x), W8 (uint.Z (x >>> W64 8)), W8 (uint.Z (x >>> W64 16)),
        W8 (uint.Z (x >>> W64 24)), W8 (uint.Z (x >>> W64 32)), W8 (uint.Z (x >>> W64 40)),
        W8 (uint.Z (x >>> W64 48)), W8 (uint.Z (x >>> W64 56))] := by
  simp only [Codec.encode, encodeBitVecLE, ofU8, List.map_cons, List.map_nil, W8, uint.Z,
    List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega)

/-- A 32-bit word encodes to four bytes. -/
@[simp] theorem length_ofU8_encode_uint32 (x : UInt32) : (ofU8 (Codec.encode x)).length = 4 := by
  simp [Codec.encode, encodeBitVecLE, ofU8]

/-- A 64-bit word encodes to eight bytes. -/
@[simp] theorem length_ofU8_encode_uint64 (x : UInt64) : (ofU8 (Codec.encode x)).length = 8 := by
  simp [Codec.encode, encodeBitVecLE, ofU8]

/-- `SIGHASH_ANYONECANPAY` of a Go hash-type word is Go's
`hashType & SigHashAnyOneCanPay != 0`. -/
theorem anyoneCanPay_ofBitVec (h : BitVec 32) :
    Script.Sighash.anyoneCanPay (UInt32.ofBitVec h) = !decide (h &&& W32 128 = W32 0) := by
  simp only [Script.Sighash.anyoneCanPay, bne, W32]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt32.toBitVec_inj]
  rfl

/-- `SIGHASH_SINGLE` of a Go hash-type word is Go's
`hashType & sigHashMask == SigHashSingle`. -/
theorem isSingle_ofBitVec (h : BitVec 32) :
    Script.Sighash.isSingle (UInt32.ofBitVec h) = decide (h &&& W32 31 = W32 3) := by
  simp only [Script.Sighash.isSingle, Script.Sighash.baseType, W32]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt32.toBitVec_inj]
  rfl

/-- `SIGHASH_NONE` of a Go hash-type word is Go's
`hashType & sigHashMask == SigHashNone`. -/
theorem isNone_ofBitVec (h : BitVec 32) :
    Script.Sighash.isNone (UInt32.ofBitVec h) = decide (h &&& W32 31 = W32 2) := by
  simp only [Script.Sighash.isNone, Script.Sighash.baseType, W32]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt32.toBitVec_inj]
  rfl

/-- An outpoint encodes to its txid's 32 bytes and its index's four. -/
theorem encode_outPoint (op : OutPoint) :
    Codec.encode op = op.txid.bytes ++ Codec.encode op.vout := rfl

/-- An output encodes to its amount's eight bytes and its CompactSize-prefixed
script. -/
theorem encode_txOut (out : TxOut) :
    Codec.encode out = Codec.encode out.value ++ Codec.encode out.scriptPubKey := rfl

/-- The encoding of a concatenation is the concatenation of the encodings. -/
theorem encodeElems_append {α : Type} [Codec α] (a b : List α) :
    encodeElems (a ++ b) = encodeElems a ++ encodeElems b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- Encoding one more element of a list: the prefix of length `k + 1` encodes
to the prefix of length `k` followed by element `k`. -/
theorem ofU8_encodeElems_take_succ {α : Type} [Codec α] (l : List α) (k : Nat) (x : α)
    (h : l[k]? = some x) :
    ofU8 (encodeElems (l.take (k + 1))) =
      ofU8 (encodeElems (l.take k)) ++ ofU8 (Codec.encode x) := by
  rw [List.take_add_one, h]
  simp [encodeElems_append, encodeElems, ofU8]

/-- The whole list is the prefix of its length. -/
theorem encodeElems_take_length {α : Type} [Codec α] (l : List α) (k : Nat) (h : l.length ≤ k) :
    encodeElems (l.take k) = encodeElems l := by
  rw [List.take_of_length_le h]

end TxscriptSighash
end Perennial
