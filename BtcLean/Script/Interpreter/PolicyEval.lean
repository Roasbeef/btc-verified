import BtcLean.Script.Interpreter.Eval
import BtcLean.Script.Interpreter.PolicyStep

/-!
  # Evaluating a script under the policy flags

  `evalWith p` is Bitcoin Core's `EvalScript` (`src/script/interpreter.cpp:406-1234`,
  v28.0) with the policy flags `p` as well as the consensus flags: the same
  loop as `eval`, running `stepWith p` on each token. `evalWith .none` is
  `eval` (`PolicyProperties.evalWith_none`).
-/

namespace BtcLean.Script

namespace Interpreter

/-- Run the remaining script bytes under the policy flags. -/
def runWith (p : PolicyFlags) (ctx : Context) (rest : List UInt8) (s : ExecState) :
    Except ScriptError ExecState :=
  match rest with
  | [] => if s.conditions.isEmpty then .ok s else .error .unbalancedConditional
  | op :: tail =>
    match _h : Token.read op tail with
    | none => .error .badOpcode
    | some (token, after) =>
      match stepWith p ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => runWith p ctx after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

end Interpreter

/-- Run a script from its start under the policy and consensus flags and
return the final execution state. -/
def evalStateWith (p : PolicyFlags) (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) : Except ScriptError ExecState :=
  if sigVersion.isPreTapscript && 10000 < script.length then .error .scriptSize
  else Interpreter.runWith p ⟨flags, sigVersion, checker, script⟩ script
    (ExecState.initial stack validationWeight)

/-- `EvalScript` under the policy flags `p` and the consensus flags: the final
stack, or the reason the script failed. -/
def evalWith (p : PolicyFlags) (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  (evalStateWith p flags sigVersion checker validationWeight script stack).map (·.stack)

end BtcLean.Script
