import BtcVerified.Serialize.Codec

/-!
  # Reading one Bitcoin Script opcode

  The interpreter asks for one token from a nonempty script suffix. A data
  push can encode its length directly in its opcode or in a little-endian
  field of one, two or four bytes. Other opcodes carry no operand bytes.
  This interface permits execution to stop before parsing the remaining suffix.

  Checked claims:
  * A successful read preserves the opcode, consumes exactly its encoded size
    and partitions the operand bytes from the remaining script.
  * Each successful read strictly reduces the number of bytes left to parse.
-/

namespace BtcVerified.Script

open BtcVerified.Serialize

/-- One parsed script opcode and the literal data bytes that follow it. -/
structure Token where
  /-- The opcode byte exactly as it appeared in the script. -/
  opcode : UInt8
  /-- Payload of a push, or the empty list for an opcode without a payload. -/
  data : List UInt8
  deriving DecidableEq

/-- The three PUSHDATA opcodes carry a little-endian length of one, two or four bytes. -/
def Token.lengthFieldSize (op : UInt8) : Nat :=
  if op = 0x4c then 1 else if op = 0x4d then 2 else if op = 0x4e then 4 else 0

/-- Opcodes from zero through 75 encode their payload length in the opcode byte. -/
def Token.directPushLength (op : UInt8) : Option Nat :=
  if op.toNat ≤ 75 then some op.toNat else none

/-- The number of script bytes occupied by this token. -/
def Token.byteSize (t : Token) : Nat := 1 + lengthFieldSize t.opcode + t.data.length

/-- Read one opcode and any data it pushes, leaving the unparsed script suffix.
The caller supplies the first opcode byte. Truncation of either the length field
or its payload fails the read. Small-integer opcodes acquire their stack values
when the VM executes them. -/
def Token.read (op : UInt8) (bytes : List UInt8) : Option (Token × List UInt8) := do
  let (field, body) ← decodeBitVecLE (lengthFieldSize op) bytes
  -- For opcodes above PUSHDATA4, the zero-width field has value zero.
  let n := (directPushLength op).getD field.toNat
  let data := body.take n
  if data.length = n then return (⟨op, data⟩, body.drop n) else none

/-- Reading a token preserves its opcode and leaves exactly the suffix after its
encoded bytes. The payload and suffix recover the input after its length field,
and the encoded size plus the suffix length equals the input length. -/
theorem Token.read_consumes {op : UInt8} {bytes rest : List UInt8} {t : Token}
    (h : read op bytes = some (t, rest)) :
    t.opcode = op ∧ t.data ++ rest = bytes.drop (lengthFieldSize op) ∧
      rest = (op :: bytes).drop t.byteSize ∧
      t.byteSize + rest.length = (op :: bytes).length := by
  unfold read at h
  cases hf : decodeBitVecLE (lengthFieldSize op) bytes with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨field, body⟩ := pair
    let n := (directPushLength op).getD field.toNat
    rw [hf] at h
    change (if (body.take n).length = n then some (Token.mk op (body.take n), body.drop n)
      else none) = some (t, rest) at h
    have enough : min n body.length = n ↔ n ≤ body.length := by omega
    simp only [List.length_take, enough] at h
    by_cases hn : n ≤ body.length
    · rw [ite_eq_left hn] at h
      cases h
      have input := decodeBitVecLE_canonical _ _ _ _ hf
      have size : (encodeBitVecLE _ field).length = lengthFieldSize op := encodeBitVecLE_length _ _
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [input, List.drop_left' size]
        exact List.take_append_drop _ _
      · rw [input]
        simp only [byteSize, List.length_take, Nat.min_eq_left hn]
        rw [show 1 + lengthFieldSize op + n = (encodeBitVecLE _ field).length + n + 1 by omega]
        simp
      · rw [input]
        simp only [byteSize, List.length_take, Nat.min_eq_left hn, List.length_drop,
          List.length_cons, List.length_append, size]
        omega
    · simp [hn] at h

/-- Each successful token read leaves fewer script bytes, including when a
PUSHDATA opcode declares a payload of length zero. -/
theorem Token.read_progress {op : UInt8} {bytes rest : List UInt8} {t : Token}
    (h : read op bytes = some (t, rest)) : rest.length < (op :: bytes).length := by
  have count := (read_consumes h).2.2.2
  unfold byteSize at count
  omega

end BtcVerified.Script
