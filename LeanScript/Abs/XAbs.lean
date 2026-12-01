import BtcLean.Script.Ext

/-!
  # The abstract state of a program-leaf run

  The extended interpreter's state (`XState`) carries bookkeeping no
  program leaf's meaning depends on: the opcode position, the opcode count
  (unused in tapscript) and the code separator (never executed by the
  leaves proved here). `XAbs` keeps exactly what a leaf's meaning reads:
  the stack and altstack, the open conditionals, the validation weight,
  BIP 443's residual and log, and the halt flag. `XAbs.Of a S` says the
  concrete state `S` has those fields and no executed code separator.

  Program-leaf proofs run the abstract interpreter (`AStep.lean`) on
  explicit records: its steps are small functions of these fields, so a
  whole leaf evaluates by rewriting.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- What a program leaf's meaning reads of an extended run's state. -/
structure XAbs where
  /-- The main stack, top first. -/
  stack : List (List UInt8)
  /-- The altstack, top first. -/
  alt : List (List UInt8)
  /-- The open conditionals, innermost first. -/
  conds : List Bool
  /-- The remaining tapscript validation weight. -/
  weight : Int
  /-- BIP 443's residual input amount. -/
  residual : UInt64
  /-- The `OP_CHECKCONTRACTVERIFY` checks so far, oldest first. -/
  log : List CcvEvent
  /-- Whether an opcode ended the script with success. -/
  halted : Bool

namespace XAbs

/-- A concrete state has the abstract state's fields and no executed code
separator. -/
def Of (a : XAbs) (S : XState) : Prop :=
  S.core.stack = a.stack ∧ S.core.altStack = a.alt ∧ S.core.conditions = a.conds ∧
    S.core.validationWeight = a.weight ∧ S.residual = a.residual ∧ S.log = a.log ∧
    S.halted = a.halted ∧ S.core.codeSeparator = none

/-- The abstract state at the start of a leaf: the witness stack, nothing
else, the budget and the input's amount as residual. -/
def initial (stack : List (List UInt8)) (weight : Int) (amount : UInt64) : XAbs :=
  ⟨stack, [], [], weight, amount, [], false⟩

/-- The initial concrete state has the initial abstract state. -/
theorem of_initial (stack : List (List UInt8)) (weight : Int) (amount : UInt64) :
    (initial stack weight amount).Of (XState.initial stack weight amount) := by
  simp [Of, initial, XState.initial, ExecState.initial]

end XAbs

end LeanScript
