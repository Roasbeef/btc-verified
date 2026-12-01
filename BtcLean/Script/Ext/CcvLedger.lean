import BtcLean.Script.Ext.TxCheck

/-!
  # BIP 443's transaction-wide amount state, run sequentially

  BIP 443's "Transaction-wide initialization" creates three per-output
  arrays: `output_min_amount = [0] * n_outputs`,
  `output_checked_default = [False] * n_outputs` and
  `output_checked_deduct = [False] * n_outputs`. Its opcode pseudocode then
  updates them at each check, failing immediately:

  * default (`mode = 0`): fail if `output_checked_deduct[index]`; add the
    residual to `output_min_amount[index]`; fail if the output's amount is
    below it; set `output_checked_default[index]`;
  * deduct (`mode = 2`): fail if `output_checked_default[index]` or
    `output_checked_deduct[index]`; set `output_checked_deduct[index]`
    (the residual comparison is per input and happens in the run);
  * modes `-1` and `1`: no change.

  `CcvLedger` holds the arrays as functions on output indices;
  `ccvLedgerStep` is one check, with the BIP's out-of-bounds failure; and
  `ccvSequential` runs the checks in the given order from the initial
  state.
-/

namespace BtcLean.Script.Ext

/-- BIP 443's three transaction-wide arrays, indexed by output. -/
structure CcvLedger where
  /-- `output_min_amount`. -/
  minAmount : Nat → Nat
  /-- `output_checked_default`. -/
  checkedDefault : Nat → Bool
  /-- `output_checked_deduct`. -/
  checkedDeduct : Nat → Bool

namespace CcvLedger

/-- The transaction-wide initialisation: all zero and false. -/
def initial : CcvLedger := ⟨fun _ => 0, fun _ => false, fun _ => false⟩

end CcvLedger

/-- One check's update of the transaction-wide arrays, or `none` when BIP
443's pseudocode fails. -/
def ccvLedgerStep (outputs : List TxOut) (σ : CcvLedger) (e : CcvEvent) : Option CcvLedger :=
  match e.mode with
  | .default =>
    if e.index < outputs.length ∧ σ.checkedDeduct e.index = false ∧
        σ.minAmount e.index + e.amount.toNat ≤ outputValue outputs e.index then
      some { σ with
        minAmount := Function.update σ.minAmount e.index (σ.minAmount e.index + e.amount.toNat)
        checkedDefault := Function.update σ.checkedDefault e.index true }
    else Option.none
  | .deduct =>
    if e.index < outputs.length ∧ σ.checkedDefault e.index = false ∧
        σ.checkedDeduct e.index = false then
      some { σ with checkedDeduct := Function.update σ.checkedDeduct e.index true }
    else Option.none
  | _ => some σ

/-- Run BIP 443's transaction-wide bookkeeping over checks in the given
order: whether no check fails. -/
def ccvSequential (outputs : List TxOut) (events : List CcvEvent) : Bool :=
  (events.foldlM (ccvLedgerStep outputs) CcvLedger.initial).isSome

end BtcLean.Script.Ext
