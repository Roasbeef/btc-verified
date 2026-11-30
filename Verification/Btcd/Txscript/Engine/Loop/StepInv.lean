import Txscript.Engine.Loop.RuleBounds

/-!
  # The rule-state invariant the Go step theorem needs

  `StepInv ctx s` collects four facts about the Lean rule's interpreter
  state that the Go step theorem's numeric preconditions follow from:

  * the operation count is at most 201;
  * the stack and altstack together hold at most `2 ^ 30 - 4` elements (a
    successful rule step leaves at most 1,000; the bound is larger so that
    a witness script can start on more than 1,000 witness items);
  * the byte offset after the last executed code separator lies within the
    script (`codeSepEnd s ≤ ctx.script.length`);
  * the tapscript validation weight is at least `-2 ^ 31 + 50`.

  It holds of an initial state whose stack has at most `2 ^ 30 - 4` elements
  and whose weight is in range (`StepInv.initial`), and every successful rule
  `step` whose token ends within the script preserves it (`StepInv.step`),
  so it holds along every successful `Interpreter.run` (`StepInv.run`,
  where the token ends are within the script by construction).

  From it: both stacks together hold fewer than `2 ^ 30` elements before and
  after `dispatch` (at most 1,003 after: `dispatch_bound`), the operation
  count is below `2 ^ 62` before and after counting the opcode, and the
  code-separator and budget facts survive `countOpcode`.

  Checked claims:
  * `StepInv.initial`, `StepInv.step`, `StepInv.run`: the statements above.
  * `StepInv.small`, `StepInv.opCount_lt`: the bounds of the state itself.
  * `StepInv.dispatch_small`: after a successful `dispatch`, fewer than
    `2 ^ 30` elements.
  * `StepInv.countOpcode`: after counting the opcode, the operation count is
    below `2 ^ 62`, the code separator lies within the script and the budget
    is at least `-2 ^ 31 + 50`.
-/

namespace Perennial.TxscriptEngine
open BtcLean.Script
open BtcLean.Script.Interpreter

/-- The rule-state invariant (module header). -/
structure StepInv (ctx : Context) (s : ExecState) : Prop where
  /-- The operation count is at most 201. -/
  opCount : s.opCount ≤ 201
  /-- The stack and altstack together hold at most `2 ^ 30 - 4` elements. -/
  stackSize : s.stack.length + s.altStack.length + 4 ≤ 2 ^ 30
  /-- The last executed code separator lies within the script. -/
  codeSep : codeSepEnd s ≤ ctx.script.length
  /-- The validation weight is at least `-2 ^ 31 + 50`. -/
  budget : -2 ^ 31 + 50 ≤ s.validationWeight

namespace StepInv

variable {ctx : Context}

/-- An initial state with at most `2 ^ 30 - 4` stack elements and a
validation weight of at least `-2 ^ 31 + 50` satisfies the invariant. -/
theorem initial {stack : List (List UInt8)} {w : Int} (hs : stack.length + 4 ≤ 2 ^ 30)
    (hw : -2 ^ 31 + 50 ≤ w) : StepInv ctx (ExecState.initial stack w) :=
  ⟨by simp [ExecState.initial], by simpa [ExecState.initial] using hs,
    by simp [ExecState.initial, codeSepEnd], hw⟩

/-- Under the invariant both stacks together hold fewer than `2 ^ 30`
elements. -/
theorem small {s : ExecState} (h : StepInv ctx s) :
    s.stack.length + s.altStack.length < 2 ^ 30 := by
  have := h.stackSize; omega

/-- Under the invariant the operation count is below `2 ^ 62`. -/
theorem opCount_lt {s : ExecState} (h : StepInv ctx s) : s.opCount < 2 ^ 62 := by
  have := h.opCount; omega

/-- From a state satisfying the invariant, a successful `dispatch` leaves
fewer than `2 ^ 30` elements on both stacks together. -/
theorem dispatch_small {s s1 : ExecState} {token : Token} {nb : Nat} (h : StepInv ctx s)
    (hd : dispatch ctx token nb s = .ok s1) :
    s1.stack.length + s1.altStack.length < 2 ^ 30 := by
  have := (dispatch_bound hd).1
  have := h.stackSize
  omega

/-- From a state satisfying the invariant, counting an opcode leaves an
operation count below `2 ^ 62`, the code separator within the script and the
budget at least `-2 ^ 31 + 50`. -/
theorem countOpcode {s s1 : ExecState} {b : UInt8} (h : StepInv ctx s)
    (hc : Interpreter.countOpcode ctx b s = .ok s1) :
    s1.opCount < 2 ^ 62 ∧ codeSepEnd s1 ≤ ctx.script.length ∧
      -2 ^ 31 + 50 ≤ s1.validationWeight := by
  obtain ⟨hs1, hop, -⟩ := countOpcode_fields hc
  have h1 := hop h.opCount
  refine ⟨by omega, ?_, ?_⟩
  · rw [hs1]; exact h.codeSep
  · rw [hs1]; exact h.budget

/-- A successful rule `step` whose token ends within the script preserves
the invariant. -/
theorem step {s s' : ExecState} {token : Token} {nb : Nat} (h : StepInv ctx s)
    (hnb : nb ≤ ctx.script.length) (hs : Interpreter.step ctx token nb s = .ok s') :
    StepInv ctx s' := by
  have hcount := step_stackCount_le hs
  unfold Interpreter.step at hs
  cases hd : dispatch ctx token nb s with
  | error e => simp [hd, bind, Except.bind] at hs
  | ok s1 =>
    obtain ⟨-, hop, hcs, hw⟩ := dispatch_bound hd
    simp only [hd, bind, Except.bind] at hs
    unfold checkStackSize at hs
    split at hs
    · cases hs
    · cases hs
      refine ⟨hop h.opCount, by omega, ?_, ?_⟩
      · change codeSepEnd s1 ≤ _
        rcases hcs with hcs | hcs <;> rw [hcs]
        · exact h.codeSep
        · exact hnb
      · change -2 ^ 31 + 50 ≤ s1.validationWeight
        rcases hw with hw | hw
        · rw [hw]; exact h.budget
        · omega

/-- The invariant holds of the result of every successful run from a state
satisfying it. -/
theorem run {rest : List UInt8} {s s' : ExecState} (h : StepInv ctx s)
    (hr : Interpreter.run ctx rest s = .ok s') : StepInv ctx s' := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil =>
      rw [run_nil] at hr
      split at hr
      · cases hr; exact h
      · cases hr
    | cons op tail =>
      cases hread : Token.read op tail with
      | none => rw [run_cons_of_read_none s hread] at hr; cases hr
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [run_cons_of_read s hread] at hr
        cases hstep : Interpreter.step ctx token (ctx.script.length - after.length) s with
        | error e => rw [hstep] at hr; cases hr
        | ok next =>
          rw [hstep] at hr
          exact ih after.length (hn ▸ Token.read_progress hread)
            (h.step (by omega) hstep) hr rfl

end StepInv

end Perennial.TxscriptEngine
