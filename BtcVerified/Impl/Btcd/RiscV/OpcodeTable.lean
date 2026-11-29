import BtcVerified.Impl.Btcd.RiscV.OpcodeTableImage
import BtcVerified.Script.Token

/-!
  # Script token widths in the linked Go opcode table

  btcd encodes a fixed total width as a positive word and a PUSHDATA length
  prefix as the negation of its byte count. Each Go record occupies 40 bytes.

  Checked claims:
  * Every one of the 256 extracted words agrees with the independent parser's
    direct push length or little-endian length-field size.
  * For a width of one the reader yields an empty payload and preserves the tail.
-/

namespace BtcVerified.Impl.Btcd.RiscV.OpcodeTable

/-- Virtual address of the record selected by the script byte. -/
def record (op : UInt8) : Word := base + op.toBitVec.zeroExtend 64 * 40

/-- The Go width encoding for the Bitcoin token's framing. -/
def width (op : UInt8) : Word :=
  match Script.Token.directPushLength op with
  | some n => BitVec.ofNat 64 (n + 1)
  | none => if Script.Token.lengthFieldSize op = 0 then 1
    else -BitVec.ofNat 64 (Script.Token.lengthFieldSize op)

/-- All 256 linked words equal the framing widths specified by Bitcoin token parsing. -/
theorem width_eq (op : UInt8) : widths[op.toNat]! = width op := by
  have checked : ∀ h l : Fin 16, let byte := UInt8.ofNat (16 * h.val + l.val)
    widths[byte.toNat]! = width byte := by decide +kernel
  have bound := op.toNat_lt
  let h : Fin 16 := ⟨op.toNat / 16, by omega⟩
  let l : Fin 16 := ⟨op.toNat % 16, by omega⟩
  have combine : 16 * h.val + l.val = op.toNat := Nat.div_add_mod _ _
  simpa only [combine, UInt8.ofNat_toNat] using checked h l

/-- When the machine width is one, the Lean reader consumes just the opcode,
returns no payload and leaves every following byte untouched. -/
theorem read_of_width_one (op : UInt8) (tail : List UInt8) (one : width op = 1) :
    Script.Token.read op tail = some (⟨op, []⟩, tail) := by
  by_cases small : op.toNat ≤ 75
  · simp only [width, Script.Token.directPushLength, ite_eq_left small] at one
    have count := congrArg BitVec.toNat one
    have noWrap : op.toNat + 1 < 2 ^ 64 := by omega
    have zero : op.toNat = 0 := by
      change (op.toNat + 1) % 2 ^ 64 = 1 at count
      rwa [Nat.mod_eq_of_lt noWrap, Nat.add_left_inj] at count
    have zeroOp : op = 0 := UInt8.toNat_inj.mp zero
    subst op
    rfl
  · by_cases field : Script.Token.lengthFieldSize op = 0
    · have empty (n : Nat) (h : n = 0) : Serialize.decodeBitVecLE n tail = some (0, tail) := by
        subst n
        rfl
      simp [Script.Token.read, Script.Token.directPushLength, empty _ field, small]
    · simp only [width, Script.Token.directPushLength, ite_eq_right small, ite_eq_right field]
        at one
      unfold Script.Token.lengthFieldSize at one
      split at one
      · contradiction
      · split at one
        · contradiction
        · split at one <;> contradiction

/-- Memory contains each authenticated length word at its record's length field. -/
def Mapped (m : Memory) : Prop :=
  ∀ op : UInt8, readLE m (record op + 24) 8 = widths[op.toNat]!

end BtcVerified.Impl.Btcd.RiscV.OpcodeTable
