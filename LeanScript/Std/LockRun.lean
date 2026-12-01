import LeanScript.Std.PrimMeaning
import LeanScript.Std.Steps

/-!
  # Tapscript run of the time locks

  `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` and `<n> OP_CHECKSEQUENCEVERIFY
  OP_DROP` for `n < 2 ^ 31`, with BIP65 and BIP112 active. The operand is
  pushed minimally, read back as a non-negative five-byte number, its
  disable bit is clear, and the checker decides; `OP_DROP` removes it.

  Checked claims:
  * `after_run_complete`, `older_run_complete`: when the spend satisfies the
    lock time and there is room for one element, the fragment runs and
    leaves the stack as it was.
  * `after_run_sound`, `older_run_sound`: every successful run had the spend
    satisfy the lock time and left the stack and weight as they were.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

private theorem byte_cltv : Opcode.ofByte 0xb1 = .checkLockTimeVerify := rfl
private theorem byte_csv : Opcode.ofByte 0xb2 = .checkSequenceVerify := rfl
private theorem byte_drop : Opcode.ofByte 0x75 = .drop := rfl

private theorem read_encode_nat {n : Nat} (hn : n < 2 ^ 31) :
    ScriptNum.read false 5 (ScriptNum.encode n) = some n :=
  ScriptNum.read_encode false (by
    have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
    omega)

private theorem pushNum_notDisabled {n : Nat} (hn : n < 2 ^ 31) :
    (Opcode.ofByte (pushNum n).opcode).isDisabled = false := by
  have := pushNum_plain hn
  simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.2

/-- The lock-time check opcodes on a stack whose top is the pushed operand:
CLTV and CSV leave the state unchanged when the checker accepts and fail
otherwise. -/
private theorem execute_lock {ctx : Context} (hctx : TapContext ctx) {n : Nat}
    (hn : n < 2 ^ 31) {s : ExecState} (hstack : s.stack = ScriptNum.encode n :: s.stack.tail)
    (csv : Bool) :
    execute ctx [] 0 (Opcode.ofByte (if csv then 0xb2 else 0xb1)) s =
      if (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) then .ok s
      else .error .unsatisfiedLockTime := by
  cases csv
  · simp only [Bool.false_eq_true, ite_false, byte_cltv, execute, checkLockTimeVerify,
      hctx.2.1, Bool.not_true]
    rw [hstack]
    simp [read_encode_nat hn]
  · simp only [ite_true, byte_csv, execute, checkSequenceVerify, hctx.2.2, Bool.not_true]
    rw [hstack]
    have hb : n.testBit 31 = false := Nat.testBit_lt_two_pow hn
    simp [read_encode_nat hn, hb]

/-- The time-lock fragment for a checker answer `ok`: complete direction,
for CLTV (`csv = false`) and CSV (`csv = true`). -/
theorem lock_run_complete {ctx : Context} (hctx : TapContext ctx) {n : Nat} (hn : n < 2 ^ 31)
    (csv : Bool)
    (hok : (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) = true)
    {s : ExecState} (hs : Ready s) (hroom : s.stack.length + s.altStack.length + 1 ≤ 1000) :
    ∃ s', runTokens ctx [pushNum n, opToken (if csv then 0xb2 else 0xb1), opToken 0x75] s =
      .ok s' ∧ Frame s s' ∧ s'.stack = s.stack ∧ s'.validationWeight = s.validationWeight := by
  have hv := hctx.1
  set s₁ : ExecState := { push (ScriptNum.encode n) s with
    opcodePosition := (push (ScriptNum.encode n) s).opcodePosition + 1 }
  have h₁ : step ctx (pushNum n) 0 s = .ok s₁ := by
    rw [step_of_execute hv hs.1 (by have := pushNum_data_length hn; omega)
      (pushNum_notDisabled hn) (execute_pushNum ctx 0 hn s)]
    exact checkStackSize_of_le (by simp [push]; omega)
  have h₂ : step ctx (opToken (if csv then 0xb2 else 0xb1)) 0 s₁ =
      .ok { s₁ with opcodePosition := s₁.opcodePosition + 1 } := by
    rw [step_of_execute (s := s₁) hv hs.1 (by simp [opToken]) (by cases csv <;> rfl)
      (by rw [opToken, execute_lock hctx hn (s := s₁) rfl csv, hok]; rfl)]
    exact checkStackSize_of_le (by simp [s₁, push]; omega)
  set s₂ : ExecState := { s₁ with opcodePosition := s₁.opcodePosition + 1 }
  have h₃ : step ctx (opToken 0x75) 0 s₂ =
      .ok { s₂ with stack := s.stack, opcodePosition := s₂.opcodePosition + 1 } := by
    rw [step_of_execute (s := s₂) hv hs.1 (by simp [opToken]) rfl
      (s₁ := { s₂ with stack := s.stack })]
    · exact checkStackSize_of_le (by simp [s₂, s₁, push]; omega)
    · simp [opToken, byte_drop, execute, applyShuffle, shuffle, s₂, s₁, push]
  refine ⟨{ s₂ with stack := s.stack, opcodePosition := s₂.opcodePosition + 1 }, ?_,
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [runTokens_cons, h₁]
  simp only [bind, Except.bind]
  rw [runTokens_cons, h₂]
  simp only [bind, Except.bind]
  rw [runTokens_singleton, h₃]

/-- The time-lock fragment, sound direction: every successful run had the
checker accept the lock time and left the stack and weight unchanged. -/
theorem lock_run_sound {ctx : Context} (hctx : TapContext ctx) {n : Nat} (hn : n < 2 ^ 31)
    (csv : Bool) {s s' : ExecState} (hs : Ready s)
    (h : runTokens ctx [pushNum n, opToken (if csv then 0xb2 else 0xb1), opToken 0x75] s =
      .ok s') :
    (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) = true ∧
      Frame s s' ∧ s'.stack = s.stack ∧ s'.validationWeight = s.validationWeight := by
  by_cases hok : (if csv then ctx.checker.checkSequence n else ctx.checker.checkLockTime n) = true
  · by_cases hroom : s.stack.length + s.altStack.length + 1 ≤ 1000
    · obtain ⟨s'', h'', f'', st'', w''⟩ := lock_run_complete hctx hn csv hok hs hroom
      rw [h''] at h
      cases h
      exact ⟨hok, f'', st'', w''⟩
    · exfalso
      have hv := hctx.1
      rw [runTokens_cons, bind_eq_ok] at h
      obtain ⟨s₁, h₁, -⟩ := h
      have := step_stackCount_le h₁
      rw [step_of_execute hv hs.1 (by have := pushNum_data_length hn; omega)
        (pushNum_notDisabled hn) (execute_pushNum ctx 0 hn s)] at h₁
      obtain ⟨rfl, hr⟩ := checkStackSize_eq_ok h₁
      simp [push] at hr
      omega
  · exfalso
    have hv := hctx.1
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, h₁, h⟩ := h
    rw [step_of_execute hv hs.1 (by have := pushNum_data_length hn; omega)
      (pushNum_notDisabled hn)
      (execute_pushNum ctx 0 hn s)] at h₁
    obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₁
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₂, h₂, -⟩ := h
    rw [step_of_execute_error (e := .unsatisfiedLockTime) (s := { push (ScriptNum.encode n) s with
        opcodePosition := (push (ScriptNum.encode n) s).opcodePosition + 1 })
      hv hs.1 (by simp [opToken]) (by cases csv <;> rfl)
      (by rw [opToken, execute_lock hctx hn rfl csv]; simp [hok])] at h₂
    cases h₂

end LeanScript
