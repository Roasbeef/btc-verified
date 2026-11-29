import BtcVerified.Script.Token

/-!
  # Bitcoin Script Boolean values

  Script tests a stack item as a byte string. Every all-zero string is false.
  A final sign byte `0x80` after only zero bytes is negative zero and is also
  false; any other nonzero byte makes the item true. This rule applies before
  opcode and spend-mode logic decide whether a Boolean value is accepted.

  Checked claims:
  * Zero bytes do not change a stack item's Boolean value.
  * Both positive zero and negative zero are false at every byte length.
  * A nonzero byte before the final position makes the item true.
-/

namespace BtcVerified.Script

/-- Interpret a Script stack item as a Boolean, including negative zero. -/
def castToBool : List UInt8 → Bool
  | [] => false
  | byte :: rest =>
      if byte == 0 then castToBool rest
      else if rest.isEmpty && byte == 0x80 then false else true

/-- A leading zero byte does not change the Script Boolean value. -/
theorem castToBool_zero_cons (bytes : List UInt8) :
    castToBool (0 :: bytes) = castToBool bytes := by
  simp [castToBool]

/-- A stack item containing only zero bytes is false. -/
theorem castToBool_zeros (n : Nat) :
    castToBool (List.replicate n 0) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate, castToBool] using ih

/-- Zero bytes followed by the negative sign byte are false. -/
theorem castToBool_negative_zero (n : Nat) :
    castToBool (List.replicate n 0 ++ [0x80]) = false := by
  induction n with
  | zero => decide
  | succ n ih => simpa [List.replicate, castToBool] using ih

/-- A nonzero byte before the end makes the stack item true, even when its
last byte is the negative sign byte. -/
theorem castToBool_nonzero_prefix (byte : UInt8) (tail : List UInt8)
    (nonzero : byte ≠ 0) (nonempty : tail ≠ []) :
    castToBool (byte :: tail) = true := by
  cases tail with
  | nil => contradiction
  | cons head rest => simp [castToBool, nonzero]

/-- The two byte-string forms that represent false in Bitcoin Script. -/
def falseEncoding (bytes : List UInt8) : Prop :=
  (∀ byte ∈ bytes, byte = 0) ∨
    ∃ n, bytes = List.replicate n 0 ++ [0x80]

private theorem negative_zero_zero_cons (bytes : List UInt8) :
    (∃ n, (0 : UInt8) :: bytes = List.replicate n 0 ++ [0x80]) ↔
      ∃ n, bytes = List.replicate n 0 ++ [0x80] := by
  constructor
  · rintro ⟨n, eq⟩
    cases n with
    | zero => simp at eq
    | succ n => exact ⟨n, by simpa [List.replicate] using eq⟩
  · rintro ⟨n, eq⟩
    exact ⟨n + 1, by simpa [List.replicate] using congrArg (List.cons 0) eq⟩

private theorem negative_zero_nonzero_cons (byte : UInt8) (bytes : List UInt8)
    (nonzero : byte ≠ 0) :
    (∃ n, byte :: bytes = List.replicate n 0 ++ [0x80]) ↔
      byte = 0x80 ∧ bytes = [] := by
  constructor
  · rintro ⟨n, eq⟩
    cases n with
    | zero => simpa using eq
    | succ n => simp [List.replicate, nonzero] at eq
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, rfl⟩

/-- A Script stack item is false exactly when all bytes are zero or it is
negative zero: zero bytes followed by a final `0x80` sign byte. -/
theorem castToBool_false_iff (bytes : List UInt8) :
    castToBool bytes = false ↔ falseEncoding bytes := by
  induction bytes with
  | nil => simp [castToBool, falseEncoding]
  | cons byte rest ih =>
    by_cases zero : byte = 0
    · subst byte
      simp [falseEncoding, castToBool_zero_cons, negative_zero_zero_cons, ih]
    · rw [falseEncoding, negative_zero_nonzero_cons byte rest zero]
      simp [castToBool, zero, and_comm]

end BtcVerified.Script
