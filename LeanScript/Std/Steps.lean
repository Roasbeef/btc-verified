import LeanScript.Run

/-!
  # Tapscript steps of the standard primitives

  What the compiler's push tokens execute to in an executing tapscript
  branch. With `step_of_execute` (in the interpreter's `Properties`), a
  step is that result followed by the stack-size check.

  Checked claims:
  * `execute_pushToken`, `execute_pushNum`: the pushes push their payload, a
    number's minimal encoding.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- A direct push of at most 75 bytes pushes its payload. -/
theorem execute_pushToken (ctx : Context) (n : Nat) {data : List UInt8} (h : data.length ≤ 75)
    (s : ExecState) :
    execute ctx (pushToken data).data n (Opcode.ofByte (pushToken data).opcode) s =
      .ok (push data s) := by
  have hop : (UInt8.ofNat data.length).toNat ≤ 0x4e := by simp; omega
  simp [pushToken, Opcode.ofByte_of_le hop, execute]

private theorem small_number_meaning : ∀ n < 17, 0 < n →
    Opcode.ofByte (UInt8.ofNat (0x50 + n)) = .pushNumber (n : Int) := by
  decide +kernel

/-- A direct push of at most 75 bytes is not a disabled opcode. -/
theorem pushToken_notDisabled {data : List UInt8} (h : data.length ≤ 75) :
    (Opcode.ofByte (pushToken data).opcode).isDisabled = false := by
  have hop : (UInt8.ofNat data.length).toNat ≤ 0x4e := by simp; omega
  simp [pushToken, Opcode.ofByte_of_le hop, Opcode.isDisabled]

/-- `pushNum n` pushes the minimal encoding of `n`. -/
theorem execute_pushNum (ctx : Context) (k : Nat) {n : Nat} (h : n < 2 ^ 31) (s : ExecState) :
    execute ctx (pushNum n).data k (Opcode.ofByte (pushNum n).opcode) s =
      .ok (push (ScriptNum.encode n) s) := by
  unfold pushNum
  by_cases h0 : n = 0
  · subst h0
    simp only [ite_true, opToken]
    have : Opcode.ofByte 0 = .pushData := rfl
    simp [this, execute, ScriptNum.encode_zero]
  · by_cases h16 : n ≤ 16
    · simp only [h0, h16, ite_false, ite_true, opToken]
      rw [small_number_meaning n (by omega) (by omega)]
      rfl
    · simp only [h0, h16, ite_false]
      exact execute_pushToken ctx k (by
        have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
        omega) s

/-- The tokens `pushToken` and `pushNum` are not disabled and carry at most
75 bytes. -/
theorem pushNum_data_length {n : Nat} (h : n < 2 ^ 31) : (pushNum n).data.length ≤ 75 := by
  unfold pushNum
  split
  · simp [opToken]
  · split
    · simp [opToken]
    · have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
      simp [pushToken]; omega

end LeanScript
