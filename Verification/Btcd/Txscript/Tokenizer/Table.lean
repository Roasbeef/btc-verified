import BtcVerified.Script.OpSuccess
import Perennial.Std.LittleEndian

/-!
  # The fork's opcode tables against the Lean tokenizer

  The fork's tokenizer looks up each opcode byte in two fixed 256-entry
  tables of `txscript/opcode.go` at f437783:

  * `opcodeArray[b].length` is the opcode's encoded length metadata: `1` for
    an opcode without a payload, `n + 1` for `OP_DATA_n` (`n` from 1 to 75),
    and `-1`, `-2`, `-4` for `OP_PUSHDATA1/2/4`, whose operand is a
    little-endian length field of that many bytes.
  * `successOpcodes[b]` marks the BIP342 OP_SUCCESSx opcodes.

  Goose translates the tables' declarations but not their initialisers: the
  package initialiser `initialize'` is dropped from the snapshot (it needs a
  model of `bufio`, see `TxscriptGoose/Dropped.txt`), so the snapshot names the
  globals `opcodeArray`, `opcodeArrayRef` and `successOpcodes` without their
  contents. The tables below are transcribed from `opcode.go` mechanically
  (every key of both composite literals equals its entry's `value`, and the
  `opcodeArray` literal lists all 256 keys). The heap-side hypothesis that the
  globals hold these tables is `Perennial.TxscriptTokenizer.isOpcodeTable` in
  `State.lean`; the connection from the tables to the Lean rule is proved
  here by exhaustive case analysis over all 256 bytes.

  Checked claims:
  * Every byte's `length` falls in exactly one of Go's three branches, with
    the payload length (`length - 1`) or the length-field width (`-length`)
    the Lean rule's `Token.directPushLength` and `Token.lengthFieldSize`.
  * `successOpcodes[b]` is `isOpSuccess b` for every byte.
  * A Go-shaped description of `Token.read` for each branch: no payload, a
    direct push of `length - 1` bytes, or a little-endian length field read
    with `LittleEndian.combine` and then that many bytes.
-/

namespace Perennial.TxscriptTokenizer

/-- `opcodeArray[b].length` for `b` from 0 to 255, transcribed from the
fork's `txscript/opcode.go` (f437783, lines 304-581). -/
def opcodeLengths : List Int := [
  1, 2, 3, 4, 5, 6, 7, 8,
  9, 10, 11, 12, 13, 14, 15, 16,
  17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 31, 32,
  33, 34, 35, 36, 37, 38, 39, 40,
  41, 42, 43, 44, 45, 46, 47, 48,
  49, 50, 51, 52, 53, 54, 55, 56,
  57, 58, 59, 60, 61, 62, 63, 64,
  65, 66, 67, 68, 69, 70, 71, 72,
  73, 74, 75, 76, -1, -2, -4, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1
]

/-- `successOpcodes[b]` for `b` from 0 to 255, transcribed from the fork's
`txscript/opcode.go` (f437783, lines 613-702). -/
def successOpcodeTable : List Bool := [
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  true, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, true, true,
  true, true, false, true, true, true, true, false,
  false, true, true, false, false, true, true, false,
  false, false, false, false, false, true, true, true,
  true, true, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false,
  false, false, false, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, false
]

/-- The `length` metadata of opcode byte `i`, for `i < 256`. -/
def opcodeLength (i : Nat) : Int := opcodeLengths.getD i 0

/-- Both transcribed tables have 256 entries. -/
theorem opcodeLengths_length : opcodeLengths.length = 256 ∧ successOpcodeTable.length = 256 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every opcode byte's `length` metadata is `1` for byte 0 and the bytes from
79 on, `i + 1` for the bytes `i` from 1 to 75, and `-1`, `-2`, `-4` for bytes
76, 77, 78. -/
theorem opcodeLength_cases :
    ∀ i, i < 256 →
      (opcodeLength i = 1 ∧ (i = 0 ∨ 79 ≤ i)) ∨
      (opcodeLength i = i + 1 ∧ 1 ≤ i ∧ i ≤ 75) ∨
      (i = 76 ∧ opcodeLength i = -1) ∨ (i = 77 ∧ opcodeLength i = -2) ∨
      (i = 78 ∧ opcodeLength i = -4) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The fork's `successOpcodes` table is the BIP342 OP_SUCCESSx set. -/
theorem successOpcodeTable_eq : ∀ i, i < 256 →
    successOpcodeTable.getD i false = BtcVerified.Script.isOpSuccess (UInt8.ofNat i) := by
  decide +kernel

open BtcVerified.Script in
/-- For every opcode byte, the table's `length` metadata determines the Lean
rule's two length functions: a negative `length` is minus the width of the
length field and leaves no direct push length; otherwise there is no length
field, and the direct push length is `length - 1` whenever `length > 1`, `0`
for byte 0, and absent for the other bytes. -/
theorem opcodeLength_token (b : UInt8) :
    Token.lengthFieldSize b = (if opcodeLength b.toNat <
        0 then (-opcodeLength b.toNat).toNat else 0) ∧
    Token.directPushLength b =
      (if 1 < opcodeLength b.toNat then some (opcodeLength b.toNat - 1).toNat
       else if b = 0 then some 0 else none) := by
  have hb := b.toNat_lt
  rcases opcodeLength_cases b.toNat hb with ⟨h, h0 | h0⟩ | ⟨h, h1, h2⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ |
      ⟨h0, h⟩ <;> rw [h]
  · have : b = 0 := UInt8.toNat_inj.mp h0
    subst this; decide
  · have ne : ∀ x : UInt8, x.toNat < 79 → b ≠ x := fun x hx e => by subst e; omega
    simp [Token.lengthFieldSize, Token.directPushLength, ne 0x4c (by decide),
      ne 0x4d (by decide), ne 0x4e (by decide), ne 0 (by decide)]
    omega
  · have ne : ∀ x : UInt8, 76 ≤ x.toNat → b ≠ x := fun x hx e => by subst e; omega
    have hz : b ≠ 0 := fun e => by subst e; simp at h1
    simp [Token.lengthFieldSize, Token.directPushLength, ne 0x4c (by decide),
      ne 0x4d (by decide), ne 0x4e (by decide), hz, h2]
    omega
  all_goals
    have : b = UInt8.ofNat b.toNat := by simp
    rw [this, h0]; decide

open BtcVerified.Script BtcVerified.Serialize

/-- Decoding a `k`-byte little-endian field from machine bytes fails exactly
when fewer than `k` bytes remain, and otherwise yields the value
`LittleEndian.combine` of the first `k` bytes with the rest as the tail. -/
theorem decodeBitVecLE_map (k : Nat) (rest : List (BitVec 8)) :
    decodeBitVecLE k (rest.map UInt8.ofBitVec) =
      if rest.length < k then none
      else some (BitVec.ofNat (8 * k) (LittleEndian.combine (rest.take k)),
        (rest.drop k).map UInt8.ofBitVec) := by
  induction k generalizing rest with
  | zero => simp [decodeBitVecLE, LittleEndian.combine]
  | succ k ih =>
    cases rest with
    | nil => simp [decodeBitVecLE, decodeByte]
    | cons b rest =>
      simp only [List.map_cons, decodeBitVecLE, decodeByte, Option.bind_eq_bind, Option.bind_some,
        ih, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons, List.drop_succ_cons]
      split
      · rfl
      · simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true]
        apply BitVec.eq_of_toNat_eq
        have hc := LittleEndian.combine_bound (rest.take k)
        have hlen : (rest.take k).length = k := by simp; omega
        rw [hlen] at hc
        simp only [BitVec.toNat_append, LittleEndian.combine]
        have hb := b.isLt
        have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
          rw [Nat.mul_succ, Nat.pow_add]
        have hsum : b.toNat + 256 * LittleEndian.combine (rest.take k) < 2 ^ (8 * (k + 1)) := by
          rw [hpow]; omega
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hc]
        erw [BitVec.toNat_ofNat]
        rw [show 8 * k + 8 = 8 * (k + 1) by omega, Nat.mod_eq_of_lt hsum,
          ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
        omega

/-- `Token.read` unfolded at a known width `k` of the opcode's length field. -/
theorem read_eq_of_lengthFieldSize (op : UInt8) (bytes : List UInt8) (k : Nat)
    (hk : Token.lengthFieldSize op = k) :
    Token.read op bytes = (decodeBitVecLE k bytes).bind fun (field, body) =>
      let n := (Token.directPushLength op).getD field.toNat
      if (body.take n).length = n then some (⟨op, body.take n⟩, body.drop n) else none := by
  subst hk
  rfl

/-- A byte with `length` metadata `1` reads as a token without payload,
leaving the suffix untouched. -/
theorem read_of_opcodeLength_eq_one (op : BitVec 8) (rest : List (BitVec 8))
    (h : opcodeLength op.toNat = 1) :
    Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) =
      some (⟨UInt8.ofBitVec op, []⟩, rest.map UInt8.ofBitVec) := by
  obtain ⟨field, direct⟩ := opcodeLength_token (UInt8.ofBitVec op)
  simp only [UInt8.toNat_ofBitVec, h] at field direct
  simp only [Int.reduceLT, ↓reduceIte, Int.lt_irrefl] at field direct
  rw [read_eq_of_lengthFieldSize _ _ _ field, show decodeBitVecLE 0 (rest.map UInt8.ofBitVec) =
    some (0#0, rest.map UInt8.ofBitVec) from rfl, Option.bind_some]
  have hn : (Token.directPushLength (UInt8.ofBitVec op)).getD (0#0 : BitVec (8 * 0)).toNat = 0 := by
    rw [direct]; split <;> rfl
  dsimp only
  rw [hn]
  rfl

/-- A byte with `length` metadata above one is a direct push of `length - 1`
bytes: it reads those bytes as its payload when they are present, and fails
otherwise. -/
theorem read_of_one_lt_opcodeLength (op : BitVec 8) (rest : List (BitVec 8))
    (h : 1 < opcodeLength op.toNat) :
    Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) =
      if (opcodeLength op.toNat - 1).toNat ≤ rest.length then
        some (⟨UInt8.ofBitVec op, (rest.take (opcodeLength op.toNat - 1).toNat).map UInt8.ofBitVec⟩,
          (rest.drop (opcodeLength op.toNat - 1).toNat).map UInt8.ofBitVec)
      else none := by
  obtain ⟨field, direct⟩ := opcodeLength_token (UInt8.ofBitVec op)
  simp only [UInt8.toNat_ofBitVec, h, ↓reduceIte, show ¬ opcodeLength op.toNat < 0 by omega]
    at field direct
  rw [read_eq_of_lengthFieldSize _ _ _ field, show decodeBitVecLE 0 (rest.map UInt8.ofBitVec) =
    some (0#0, rest.map UInt8.ofBitVec) from rfl, Option.bind_some]
  dsimp only
  rw [direct, Option.getD_some]
  generalize (opcodeLength op.toNat - 1).toNat = n
  rw [List.length_take, List.length_map, ← List.map_take, ← List.map_drop]
  split <;> split <;> first | rfl | (exfalso; omega)

/-- A byte with negative `length` metadata reads a little-endian length field
of `-length` bytes and then that many payload bytes; it fails when either is
truncated. -/
theorem read_of_opcodeLength_neg (op : BitVec 8) (rest : List (BitVec 8))
    (h : opcodeLength op.toNat < 0) :
    Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) =
      if rest.length < (-opcodeLength op.toNat).toNat then none
      else if LittleEndian.combine (rest.take (-opcodeLength op.toNat).toNat) ≤
          (rest.drop (-opcodeLength op.toNat).toNat).length then
        some (⟨UInt8.ofBitVec op, ((rest.drop (-opcodeLength op.toNat).toNat).take
            (LittleEndian.combine (rest.take (-opcodeLength op.toNat).toNat))).map UInt8.ofBitVec⟩,
          ((rest.drop (-opcodeLength op.toNat).toNat).drop
            (LittleEndian.combine (rest.take (-opcodeLength op.toNat).toNat))).map UInt8.ofBitVec)
      else none := by
  obtain ⟨field, direct⟩ := opcodeLength_token (UInt8.ofBitVec op)
  simp only [UInt8.toNat_ofBitVec, h, ↓reduceIte, show ¬ 1 < opcodeLength op.toNat by omega]
    at field direct
  have hz : UInt8.ofBitVec op ≠ 0 := by
    intro e
    have := opcodeLength_cases op.toNat op.isLt
    have h0 : op.toNat = 0 := by
      have := congrArg UInt8.toNat e; simpa using this
    omega
  simp only [hz, ↓reduceIte] at direct
  rw [read_eq_of_lengthFieldSize _ _ _ field, decodeBitVecLE_map]
  generalize (-opcodeLength op.toNat).toNat = k
  by_cases hk : rest.length < k
  · simp only [hk, ↓reduceIte]; rfl
  · have hc := LittleEndian.combine_bound (rest.take k)
    have hlen : (rest.take k).length = k := by simp; omega
    rw [hlen] at hc
    simp only [hk, ↓reduceIte, Option.bind_some]
    rw [direct, Option.getD_none, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    generalize LittleEndian.combine (rest.take k) = n
    simp only [List.length_take, List.length_map, List.length_drop, ← List.map_drop,
      ← List.map_take]
    split <;> split <;> first | rfl | (exfalso; omega)

end Perennial.TxscriptTokenizer
