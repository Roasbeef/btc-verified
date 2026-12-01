import BtcLean.Script.Interpreter.ExecState
import BtcLean.Script.Ext.CcvEvent

/-!
  # The extended execution state

  The consensus interpreter's state (`ExecState`) plus what BIP 443 adds
  per input: the residual amount (`residual_input_amount`, initialised to
  the input's amount) and the log of `OP_CHECKCONTRACTVERIFY` checks
  (`CcvEvent`, oldest first). `halted` records that an opcode ended the
  script's validation with success (an undefined `OP_CHECKCONTRACTVERIFY`
  mode, an `OP_TX` selector with undefined bits).
-/

namespace BtcLean.Script.Ext

/-- The state of one extended script execution. -/
structure XState where
  /-- The consensus interpreter's state. -/
  core : ExecState
  /-- BIP 443's `residual_input_amount`. -/
  residual : UInt64
  /-- The `OP_CHECKCONTRACTVERIFY` checks performed so far, oldest first. -/
  log : List CcvEvent
  /-- Whether an opcode made the script succeed immediately. -/
  halted : Bool

/-- The state at the start of a script: the consensus initial state, the
residual set to the input's amount, an empty log, not halted. -/
def XState.initial (stack : List (List UInt8)) (validationWeight : Int) (amount : UInt64) :
    XState :=
  ⟨ExecState.initial stack validationWeight, amount, [], false⟩

end BtcLean.Script.Ext
