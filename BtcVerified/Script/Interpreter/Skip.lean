import BtcVerified.Script.Interpreter.Properties

/-!
  # Skipped branches

  In a branch that does not execute, every opcode outside `OP_IF … OP_ENDIF`
  is passed over: it is still tokenized, its push size and opcode count are
  still checked, and a disabled opcode still fails, but the stacks, the
  conditions, the code separator and the tapscript budget are untouched
  (`src/script/interpreter.cpp:438-482`, v28.0).

  Checked claims:
  * `Token.read_of_lt`: an opcode above `OP_PUSHDATA4` reads as one byte.
  * `step_skipped`: in a skipped branch, one step on a non-conditional,
    non-disabled token of at most 520 bytes changes only the opcode count
    (by at most one) and the opcode position.
  * `run_skipped`: in a skipped branch, a run over a skippable script leaves
    the stacks, conditions, code separator and budget unchanged, given room
    in the opcode budget.
  * `run_zero_if_endIf`: `OP_0 OP_IF body OP_ENDIF` with a skippable body
    leaves the stacks and conditions as they were.
-/

namespace BtcVerified.Script

namespace Interpreter

open Serialize

/-- An opcode byte above `OP_PUSHDATA4` reads as a one-byte token with no
payload, whatever follows it. -/
theorem Token.read_of_lt {op : UInt8} (h : 0x4e < op.toNat) (tail : List UInt8) :
    Token.read op tail = some (⟨op, []⟩, tail) := by
  have hfield : Token.lengthFieldSize op = 0 := by
    have outside (x : UInt8) (hx : x.toNat ≤ 0x4e) : op ≠ x := by
      rintro rfl
      omega
    simp [Token.lengthFieldSize, outside 0x4c (by decide), outside 0x4d (by decide),
      outside 0x4e (by decide)]
  have field : decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [hfield]
    rfl
  simp [Token.read, field, Token.directPushLength, show ¬ op.toNat ≤ 75 by omega]

/-- Whether a script is a sequence of whole tokens, none of them conditional
or disabled and none pushing more than 520 bytes: the scripts a skipped
branch passes over. -/
def skippable (bytes : List UInt8) : Bool :=
  match bytes with
  | [] => true
  | op :: tail =>
    match _h : Token.read op tail with
    | none => false
    | some (token, rest) =>
      decide (token.data.length ≤ 520) && !(Opcode.ofByte op).isConditional &&
        !(Opcode.ofByte op).isDisabled && skippable rest
termination_by bytes.length
decreasing_by exact Token.read_progress _h

/-- In a skipped branch, a step on a non-conditional, non-disabled token of
at most 520 bytes, with room in the opcode and stack budgets, only adds zero
or one to the opcode count and advances the opcode position. -/
theorem step_skipped {ctx : Context} {token : Token} {nextByte : Nat} {s : ExecState}
    (hexec : s.conditions.all id = false) (hsize : token.data.length ≤ 520)
    (hcond : (Opcode.ofByte token.opcode).isConditional = false)
    (hdisabled : (Opcode.ofByte token.opcode).isDisabled = false)
    (hcount : ctx.sigVersion.isPreTapscript = true → s.opCount < 201)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    ∃ k ≤ 1, step ctx token nextByte s =
      .ok { s with opCount := s.opCount + k, opcodePosition := s.opcodePosition + 1 } := by
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  by_cases hc : ctx.sigVersion.isPreTapscript = true ∧ 0x60 < token.opcode.toNat
  · have hlt := hcount hc.1
    refine ⟨1, le_rfl, ?_⟩
    simp [step, dispatch, show ¬ 520 < token.data.length by omega, countOpcode, hc.1, hc.2,
      show ¬ 201 < s.opCount + 1 by omega, hdisabled, hexec, hcond, bind, Except.bind,
      checkStackSize, hfit]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hcount' : countOpcode ctx token.opcode s = .ok s := by
      unfold countOpcode
      rw [ite_eq_right (by simpa using hc)]
    simp [step, dispatch, show ¬ 520 < token.data.length by omega, hcount', hdisabled, hexec,
      hcond, bind, Except.bind, checkStackSize, hfit]

/-- In a skipped branch, running over a skippable script followed by more
bytes amounts to running the remaining bytes from a state with the same
stacks, conditions, code separator and budget and at most `body.length` more
opcodes counted, provided the opcode count has room for `body.length` more
and the stacks hold at most 1,000 elements. -/
theorem run_skipped {ctx : Context} {body : List UInt8} (rest : List UInt8) {s : ExecState}
    (hbody : skippable body = true) (hexec : s.conditions.all id = false)
    (hcount : ctx.sigVersion.isPreTapscript = true → s.opCount + body.length ≤ 201)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    ∃ s', run ctx (body ++ rest) s = run ctx rest s' ∧ s'.stack = s.stack ∧
      s'.altStack = s.altStack ∧ s'.conditions = s.conditions ∧
      s'.codeSeparator = s.codeSeparator ∧ s'.validationWeight = s.validationWeight ∧
      s'.opCount ≤ s.opCount + body.length := by
  induction hn : body.length using Nat.strongRecOn generalizing body s with
  | _ n ih =>
    cases body with
    | nil => exact ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    | cons op tail =>
      simp only [List.length_cons] at hn
      rw [skippable] at hbody
      split at hbody
      · cases hbody
      · rename_i token after hread
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbody
        obtain ⟨⟨⟨hsize, hcond⟩, hdisabled⟩, hafter⟩ := hbody
        have hprogress := Token.read_progress hread
        have hop := (Token.read_consumes hread).1
        have hread' := Token.read_append (extra := rest) hread
        rw [List.cons_append, run_cons_of_read s hread']
        obtain ⟨k, hk, hstep⟩ := step_skipped (ctx := ctx)
          (nextByte := ctx.script.length - (after ++ rest).length) hexec hsize
          (hop ▸ hcond) (hop ▸ hdisabled)
          (fun h => by have := hcount h; simp at this; omega) hroom
        rw [hstep]
        simp only
        obtain ⟨s', hrun, h1, h2, h3, h4, h5, h6⟩ := ih after.length
          (by simp at hprogress; omega) hafter (s := { s with
            opCount := s.opCount + k, opcodePosition := s.opcodePosition + 1 }) hexec
          (fun h => by have := hcount h; simp at this hprogress ⊢; omega) hroom rfl
        refine ⟨s', hrun, h1, h2, h3, h4, h5, ?_⟩
        simp at h6 hprogress ⊢
        omega

/-- `OP_0 OP_IF body OP_ENDIF` with a skippable body, run in an executing
branch on fewer than 1,000 elements with room for `body.length + 2` more
counted opcodes, continues after `OP_ENDIF` with the same stacks and
conditions: the body is skipped. -/
theorem run_zero_if_endIf {ctx : Context} {body : List UInt8} (rest : List UInt8)
    {s : ExecState} (hbody : skippable body = true) (hexec : s.conditions.all id = true)
    (hcount : ctx.sigVersion.isPreTapscript = true → s.opCount + body.length + 2 ≤ 201)
    (hroom : s.stack.length + s.altStack.length < 1000) :
    ∃ s', run ctx (0x00 :: 0x63 :: (body ++ 0x68 :: rest)) s = run ctx rest s' ∧
      s'.stack = s.stack ∧ s'.altStack = s.altStack ∧ s'.conditions = s.conditions := by
  -- `OP_0` pushes the empty string.
  have hread0 : Token.read 0x00 (0x63 :: (body ++ 0x68 :: rest)) =
      some (⟨0x00, []⟩, 0x63 :: (body ++ 0x68 :: rest)) := by
    simp [Token.read, Token.lengthFieldSize, Token.directPushLength, decodeBitVecLE]
  rw [run_cons_of_read s hread0, step_push (by decide) (by decide) hexec hroom]
  simp only
  -- `OP_IF` pops it and opens a skipped branch.
  rw [run_cons_of_read _ (Token.read_of_lt (by decide) _)]
  set s₁ : ExecState := { s with stack := [] :: s.stack, opcodePosition := s.opcodePosition + 1 }
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  obtain ⟨k, hk, hstepIf⟩ : ∃ k ≤ 1, step ctx ⟨0x63, []⟩
      (ctx.script.length - (body ++ 0x68 :: rest).length) s₁ =
      .ok ({ s with
        conditions := false :: s.conditions
        opCount := s.opCount + k
        opcodePosition := s.opcodePosition + 2 }) := by
    by_cases hpre : ctx.sigVersion.isPreTapscript = true
    · have := hcount hpre
      refine ⟨1, le_rfl, ?_⟩
      simp [step, dispatch, countOpcode, hpre, show ¬ 201 < s.opCount + 1 by omega, hif,
        Opcode.isDisabled, s₁, hexec, execute, conditional, castToBool, bind, Except.bind,
        checkStackSize, hfit]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp [step, dispatch, countOpcode, hpre, hif, Opcode.isDisabled, s₁, hexec, execute,
        conditional, castToBool, bind, Except.bind, checkStackSize, hfit]
  rw [hstepIf]
  simp only
  -- The body is skipped.
  obtain ⟨s₂, hrun, h1, h2, h3, -, -, h6⟩ := run_skipped (ctx := ctx) (0x68 :: rest) hbody
    (s := { s with
      conditions := false :: s.conditions
      opCount := s.opCount + k
      opcodePosition := s.opcodePosition + 2 })
    (by simp) (fun h => by have := hcount h; simp; omega) (by simp; omega)
  rw [hrun]
  -- `OP_ENDIF` closes the branch.
  rw [run_cons_of_read _ (Token.read_of_lt (by decide) _)]
  have hend : Opcode.ofByte 0x68 = .endIf := rfl
  simp only at h1 h2 h3 h6
  have hfit₂ : ¬ 1000 < s₂.stack.length + s₂.altStack.length := by rw [h1, h2]; omega
  by_cases hpre : ctx.sigVersion.isPreTapscript = true
  · have := hcount hpre
    refine ⟨{ s₂ with
      conditions := s.conditions
      opCount := s₂.opCount + 1
      opcodePosition := s₂.opcodePosition + 1 }, ?_, h1, h2, rfl⟩
    simp [step, dispatch, countOpcode, hpre, show ¬ 201 < s₂.opCount + 1 by omega, hend,
      Opcode.isDisabled, Opcode.isConditional, conditional, h3, bind, Except.bind,
      checkStackSize, hfit₂]
  · refine ⟨{ s₂ with conditions := s.conditions, opcodePosition := s₂.opcodePosition + 1 },
      ?_, h1, h2, rfl⟩
    simp [step, dispatch, countOpcode, hpre, hend, Opcode.isDisabled,
      Opcode.isConditional, conditional, h3, bind, Except.bind, checkStackSize, hfit₂]

end Interpreter

end BtcVerified.Script
