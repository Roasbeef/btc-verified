import BtcLean.Script.Interpreter.Eval
import BtcLean.Script.Ext.ExtOpcodes
import BtcLean.Script.Ext.Operations

/-!
  # The extended interpreter loop

  `xstep` is one iteration of the extended `EvalScript` loop. A token whose
  byte the opcode table does not make active (every byte outside tapscript,
  and every byte that is not an enabled `OP_SUCCESSx` byte in tapscript) is
  handed unchanged to the consensus `Interpreter.step`, lifted to the
  extended state (`liftStep`): the residual, log and halt flag are
  untouched. An active byte runs its proposed opcode (`execOp`) in an
  executing branch and is skipped in an unexecuted one, followed by the
  consensus stack-size check. An active byte is never disabled: `OP_CAT`'s
  byte `0x7e` fails even in an unexecuted branch under the consensus rule,
  but BIP 347 redefines it as an ordinary opcode in tapscript.

  `xrun` is `Interpreter.run` over `xstep`, stopping with the current
  state as soon as an opcode halts the script with success. `xevalState`
  starts it from `XState.initial`, with the residual set to the input's
  amount (BIP 443's input initialisation).
-/

namespace BtcLean.Script.Ext

open BtcLean.Script.Interpreter

/-- Lift the result of a consensus step to the extended state. -/
def liftStep (r : Except ScriptError ExecState) (s : XState) : Except ExtError XState :=
  match r with
  | .ok core => .ok { s with core }
  | .error e => .error (scriptError e)

/-- One iteration of the extended `EvalScript` loop on a parsed token. -/
def xstep (ops : ExtOpcodes) (v : TxView) (ctx : Context) (token : Token) (nextByte : Nat)
    (s : XState) : Except ExtError XState :=
  match ops.active ctx.sigVersion token.opcode with
  | Option.none => liftStep (step ctx token nextByte s.core) s
  | some op =>
    if s.core.conditions.all id then
      match execOp op v s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else liftStep (checkStackSize s'.core) s'
    else liftStep (checkStackSize s.core) s

/-- Run the remaining script bytes from a state, stopping early when an
opcode halts the script with success. -/
def xrun (ops : ExtOpcodes) (v : TxView) (ctx : Context) (rest : List UInt8) (s : XState) :
    Except ExtError XState :=
  match rest with
  | [] => if s.core.conditions.isEmpty then .ok s else .error (scriptError .unbalancedConditional)
  | op :: tail =>
    match _h : Token.read op tail with
    | Option.none => .error (scriptError .badOpcode)
    | some (token, after) =>
      match xstep ops v ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => if next.halted then .ok next else xrun ops v ctx after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

/-- Run a script from its start on the given stack (top first), with the
residual set to the current input's amount. -/
def xevalState (ops : ExtOpcodes) (v : TxView) (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) : Except ExtError XState :=
  if sigVersion.isPreTapscript && 10000 < script.length then .error (scriptError .scriptSize)
  else xrun ops v ⟨flags, sigVersion, checker, script⟩ script
    (XState.initial stack validationWeight v.amount)

end BtcLean.Script.Ext
