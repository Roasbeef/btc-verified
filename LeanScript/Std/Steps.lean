import LeanScript.Run

/-!
  # Tapscript steps of the standard primitives

  One equation per opcode the standard primitives use, for an executing
  tapscript branch: what `execute` does on the stack shapes the primitives
  produce. With `step_of_execute`, a step is that result followed by the
  stack-size check.

  Checked claims:
  * `execute_pushToken`, `execute_pushNum`: the pushes push their payload, a
    number's minimal encoding.
  * `checkSignature_tapscript`: a tapscript signature check with no executed
    `OP_CODESEPARATOR` on a 32-byte key: an empty signature is a miss; a
    non-empty one costs 50 weight, aborts when the budget goes negative,
    and otherwise aborts unless the Schnorr check passes.
  * `readNumber_encode`: a number below `2 ^ 31` reads back from its
    encoding.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- In an executing tapscript branch, a step on a non-disabled token of at
most 520 bytes whose opcode executes to a state is the stack-size check on
that state. -/
theorem step_of_execute {ctx : Context} {t : Token} {n : Nat} {s s₁ : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok s₁) :
    step ctx t n s = checkStackSize s₁ := by
  rw [step_tapscript_exec hv hexec hsize hdis, hx]
  rfl

/-- In an executing tapscript branch, a step whose opcode fails fails. -/
theorem step_of_execute_error {ctx : Context} {t : Token} {n : Nat} {s : ExecState}
    {e : ScriptError} (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .error e) :
    step ctx t n s = .error e := by
  rw [step_tapscript_exec hv hexec hsize hdis, hx]
  rfl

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

/-- A number below `2 ^ 31` reads back from its minimal encoding as a
four-byte operand. -/
theorem readNumber_encode {n : Int} (h : |n| < 2 ^ 31) :
    readNumber (ScriptNum.encode n) = .ok n := by
  have hl : (ScriptNum.encode n).length ≤ 4 := ScriptNum.encode_length_le (by simpa using h)
  simp [readNumber, ScriptNum.read_encode false hl]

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

/-- A tapscript signature check with no executed `OP_CODESEPARATOR` on a
32-byte key: an empty signature is a miss; a non-empty one costs 50 weight,
fails when the budget goes negative, and otherwise fails unless the Schnorr
check (at position `0xFFFFFFFF`) passes. -/
theorem checkSignature_tapscript {ctx : Context} {s : ExecState} {sig key : List UInt8}
    (hv : ctx.sigVersion = .tapscript) (hcs : s.codeSeparator = none) (hkey : key.length = 32) :
    checkSignature ctx s sig key =
      if sig = [] then .ok (false, s)
      else if s.validationWeight - 50 < 0 then .error .tapscriptValidationWeight
      else if ctx.checker.checkSchnorr sig key 0xFFFFFFFF then
        .ok (true, { s with validationWeight := s.validationWeight - 50 })
      else .error .schnorrSignature := by
  have hkne : key.isEmpty = false := by
    cases key with
    | nil => simp at hkey
    | cons _ _ => rfl
  unfold checkSignature
  rw [hv]
  by_cases hs : sig = []
  · subst hs
    simp [hkne]
  · have hsne : sig.isEmpty = false := by
      cases sig with
      | nil => exact absurd rfl hs
      | cons _ _ => rfl
    by_cases hw : s.validationWeight - 50 < 0
    · simp [hs, hsne, hw]
    · simp only [hsne, Bool.not_false, ite_true, Bool.true_and, hw, decide_false,
        Bool.false_eq_true, ite_false, hkne, hkey, hs]
      simp only [codeSeparatorPosition, hcs, Option.bind_none, Option.getD_none]
      cases ctx.checker.checkSchnorr sig key 0xFFFFFFFF <;> rfl

/-- In an executing tapscript branch, a successful step on a non-disabled
token of at most 520 bytes executed its opcode to a state with at most 1,000
elements and advanced the opcode position. -/
theorem step_eq_ok_tapscript {ctx : Context} {t : Token} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (h : step ctx t n s = .ok s') :
    ∃ x, execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok x ∧
      s' = { x with opcodePosition := x.opcodePosition + 1 } ∧
      x.stack.length + x.altStack.length ≤ 1000 := by
  rw [step_tapscript_exec hv hexec hsize hdis, bind_eq_ok] at h
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨rfl, hroom⟩ := checkStackSize_eq_ok hc
  exact ⟨x, hx, rfl, hroom⟩

/-- `step_eq_ok_tapscript` with the successful step first, so that the state
is read off it. -/
theorem step_ok_inv {ctx : Context} {t : Token} {n : Nat} {s s' : ExecState}
    (h : step ctx t n s = .ok s') (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hsize : t.data.length ≤ 520)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false) :
    ∃ x, execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok x ∧
      s' = { x with opcodePosition := x.opcodePosition + 1 } ∧
      x.stack.length + x.altStack.length ≤ 1000 :=
  step_eq_ok_tapscript hv hexec hsize hdis h

end LeanScript
