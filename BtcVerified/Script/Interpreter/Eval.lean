import BtcVerified.Script.Interpreter.Step

/-!
  # Evaluating a script

  `eval` is Bitcoin Core's `EvalScript` (`src/script/interpreter.cpp:406-1234`,
  v28.0) as a total function: it reads one token at a time with `Token.read`,
  runs `Interpreter.step` on it, and stops at the first failure. A truncated
  push fails only when it is reached (`:444-445`). At the end of the script
  every conditional must be closed (`:1230-1231`). Legacy and witness v0
  scripts longer than 10,000 bytes fail before anything runs (`:427-429`).
  Termination follows from `Token.read_progress`; there is no fuel.

  `eval` covers one script only. The spend-mode layer composes it: scriptSig
  then scriptPubKey, the P2SH redeem script, witness scripts, the tapscript
  OP_SUCCESSx pre-scan (`OpSuccessScan.scan`), the initial witness stack size
  limit, the final clean-stack and truth checks, and the initial tapscript
  validation weight.

  Its checked claims are in `Properties`, `Skip` and `ElementSize`.
-/

namespace BtcVerified.Script

namespace Interpreter

/-- Run the remaining script bytes from a state: one token per step, then
the balanced-conditional check at the end. `ctx.script` is the whole
script, of which `rest` is a suffix. -/
def run (ctx : Context) (rest : List UInt8) (s : ExecState) : Except ScriptError ExecState :=
  match rest with
  | [] => if s.conditions.isEmpty then .ok s else .error .unbalancedConditional
  | op :: tail =>
    match _h : Token.read op tail with
    | none => .error .badOpcode
    | some (token, after) =>
      match step ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => run ctx after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

end Interpreter

/-- Run a script from its start on the given stack (top element first) and
return the final execution state. -/
def evalState (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    Except ScriptError ExecState :=
  if sigVersion.isPreTapscript && 10000 < script.length then .error .scriptSize
  else Interpreter.run ⟨flags, sigVersion, checker, script⟩ script
    (ExecState.initial stack validationWeight)

/-- `EvalScript`: run a script on the given stack (top element first) and
return the final stack, or the reason it failed. `validationWeight` is the
initial tapscript signature-operation budget (BIP342: 50 plus the witness
size); it is ignored outside tapscript. -/
def eval (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  (evalState flags sigVersion checker validationWeight script stack).map (·.stack)

end BtcVerified.Script
