import BtcLean.Script.Interpreter.Properties
import BtcLean.Script.Interpreter.PolicyOff

/-!
  # The rule's script loop takes at most one step per byte

  The Lean rule is total by construction: every function of
  `BtcLean/Script` is accepted by Lean's termination checker, `run` and
  `runWith` by the measure `rest.length`, which each token read decreases
  (`Token.read_progress`). This module makes the bound on the loop explicit:
  `runFuel n` is `run` allowed at most `n` calls of `step`, returning `none`
  when it would need more, and it returns `some (run ctx rest s)` whenever
  `n` is at least the number of bytes left. A script of `k` bytes therefore
  runs to its result in at most `k` steps (each step reads one token of at
  least one byte), and the same holds of `runWith` under any policy flags.

  Checked claims:
  * `runFuel_eq`: with fuel at least `rest.length`, `runFuel` returns
    `run`'s result.
  * `runFuel_script`: a whole script runs within as many steps as it has
    bytes.
  * `runWithFuel_eq`: the same for `runWith`.
-/

namespace Perennial
namespace TxscriptEngine
namespace Exec

open _root_.BtcLean.Script (Context ExecState ScriptError Token PolicyFlags)
open _root_.BtcLean.Script.Interpreter (run runWith step stepWith run_nil run_cons_of_read
  run_cons_of_read_none runWith_nil runWith_cons_of_read runWith_cons_of_read_none)

/-- `run` allowed at most `n` calls of `step`: the result of the loop, or
`none` if it would call `step` more than `n` times. -/
def runFuel : Nat → Context → List UInt8 → ExecState → Option (Except ScriptError ExecState)
  | _, _, [], s => some (if s.conditions.isEmpty then .ok s else .error .unbalancedConditional)
  | 0, _, _ :: _, _ => none
  | n + 1, ctx, op :: tail, s =>
    match Token.read op tail with
    | none => some (.error .badOpcode)
    | some (token, after) =>
      match step ctx token (ctx.script.length - after.length) s with
      | .error e => some (.error e)
      | .ok next => runFuel n ctx after next

/-- With fuel at least the number of bytes left, `runFuel` returns `run`'s
result: the loop calls `step` at most once per remaining byte. -/
theorem runFuel_eq (n : Nat) (ctx : Context) (rest : List UInt8) (s : ExecState)
    (h : rest.length ≤ n) : runFuel n ctx rest s = some (run ctx rest s) := by
  induction n generalizing rest s with
  | zero =>
    cases rest with
    | nil => simp only [runFuel, run_nil]
    | cons op tail => simp at h
  | succ n ih =>
    cases rest with
    | nil => simp only [runFuel, run_nil]
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => simp only [runFuel, hr, run_cons_of_read_none s hr]
      | some ta =>
        obtain ⟨token, after⟩ := ta
        rw [run_cons_of_read s hr]
        simp only [runFuel, hr]
        have hp := Token.read_progress hr
        cases step ctx token (ctx.script.length - after.length) s with
        | error e => rfl
        | ok next => exact ih after next (by simp only [List.length_cons] at hp h; omega)

/-- A whole script runs within as many calls of `step` as it has bytes. -/
theorem runFuel_script (ctx : Context) (s : ExecState) :
    runFuel ctx.script.length ctx ctx.script s = some (run ctx ctx.script s) :=
  runFuel_eq _ ctx ctx.script s le_rfl

/-- `runWith p` allowed at most `n` calls of `stepWith p`. -/
def runWithFuel (p : PolicyFlags) :
    Nat → Context → List UInt8 → ExecState → Option (Except ScriptError ExecState)
  | _, _, [], s => some (if s.conditions.isEmpty then .ok s else .error .unbalancedConditional)
  | 0, _, _ :: _, _ => none
  | n + 1, ctx, op :: tail, s =>
    match Token.read op tail with
    | none => some (.error .badOpcode)
    | some (token, after) =>
      match stepWith p ctx token (ctx.script.length - after.length) s with
      | .error e => some (.error e)
      | .ok next => runWithFuel p n ctx after next

/-- With fuel at least the number of bytes left, `runWithFuel` returns
`runWith`'s result. -/
theorem runWithFuel_eq (p : PolicyFlags) (n : Nat) (ctx : Context) (rest : List UInt8)
    (s : ExecState) (h : rest.length ≤ n) :
    runWithFuel p n ctx rest s = some (runWith p ctx rest s) := by
  induction n generalizing rest s with
  | zero =>
    cases rest with
    | nil => simp only [runWithFuel, runWith_nil]
    | cons op tail => simp at h
  | succ n ih =>
    cases rest with
    | nil => simp only [runWithFuel, runWith_nil]
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => simp only [runWithFuel, hr, runWith_cons_of_read_none s hr]
      | some ta =>
        obtain ⟨token, after⟩ := ta
        rw [runWith_cons_of_read s hr]
        simp only [runWithFuel, hr]
        have hp := Token.read_progress hr
        cases stepWith p ctx token (ctx.script.length - after.length) s with
        | error e => rfl
        | ok next => exact ih after next (by simp only [List.length_cons] at hp h; omega)

end Exec
end TxscriptEngine
end Perennial
