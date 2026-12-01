import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Ext.Spend

/-!
  # The transaction-level judgment

  BIP 443's amount rule is transaction-wide: every input's checks feed
  three per-output arrays (`output_min_amount`, `output_checked_default`,
  `output_checked_deduct`), and a check fails as soon as they become
  inconsistent. The arrays only grow, and the two exclusions are
  symmetric, so the verdict depends only on the set of checks made. Given
  every input's log of `OP_CHECKCONTRACTVERIFY` checks, `ccvTxOk` holds
  when:

  * every default or deduct check names an existing output;
  * for each output, the residuals default checks assigned to it sum to at
    most its amount;
  * no output is checked by both a default and a deduct check;
  * no output is checked by more than one deduct check.

  `Ext.Sequential` proves this equal to running BIP 443's pseudocode over
  the inputs in any order (`ccvTxOk_iff_sequential`). The per-input parts of
  the rule (the residual, the deduct check against it) are checked during
  each input's run.

  `xScriptCheck` is `scriptCheck` under the extended rule, returning the
  input's log; `xTxCheck` is the extended transaction check: every input
  passes and `ccvTxOk` holds over all their logs.

  Checked claims:
  * `ccvTxOk_nil_logs`: logs with no checks satisfy `ccvTxOk`.
  * `xTxCheck_eq_true_iff`: the extended transaction check holds exactly
    when every input passes and `ccvTxOk` holds over their logs.
-/

namespace BtcLean.Script.Ext

/-- Whether the event is a default check of output `j`. -/
def CcvEvent.isDefaultTo (j : Nat) (e : CcvEvent) : Bool := e.mode == .default && e.index == j

/-- Whether the event is a deduct check of output `j`. -/
def CcvEvent.isDeductTo (j : Nat) (e : CcvEvent) : Bool := e.mode == .deduct && e.index == j

/-- The residuals assigned to output `j` by default checks. -/
def defaultTotal (events : List CcvEvent) (j : Nat) : Nat :=
  ((events.filter (CcvEvent.isDefaultTo j)).map fun e => e.amount.toNat).sum

/-- The number of default checks of output `j`. -/
def defaultCount (events : List CcvEvent) (j : Nat) : Nat :=
  events.countP (CcvEvent.isDefaultTo j)

/-- The number of deduct checks of output `j`. -/
def deductCount (events : List CcvEvent) (j : Nat) : Nat :=
  events.countP (CcvEvent.isDeductTo j)

/-- The amount of output `j`, or `0` if there is none. -/
def outputValue (outputs : List TxOut) (j : Nat) : Nat :=
  ((outputs[j]?).map fun o => o.value.toNat).getD 0

/-- A default or deduct check names an existing output. -/
def ccvIndexOk (outputs : List TxOut) (e : CcvEvent) : Bool :=
  !e.mode.isAmount || decide (e.index < outputs.length)

/-- BIP 443's amount conditions on output `j`. -/
def ccvOutputOk (outputs : List TxOut) (events : List CcvEvent) (j : Nat) : Bool :=
  decide (defaultTotal events j ≤ outputValue outputs j) &&
    decide (defaultCount events j = 0 ∨ deductCount events j = 0) &&
    decide (deductCount events j ≤ 1)

/-- BIP 443's amount rule over a list of checks. -/
def ccvEventsOk (outputs : List TxOut) (events : List CcvEvent) : Bool :=
  events.all (ccvIndexOk outputs) && (List.range outputs.length).all (ccvOutputOk outputs events)

/-- BIP 443's transaction-wide amount rule over every input's log. -/
def ccvTxOk (outputs : List TxOut) (logs : List (List CcvEvent)) : Bool :=
  ccvEventsOk outputs logs.flatten

/-- Logs with no checks satisfy the amount rule. -/
theorem ccvTxOk_nil_logs (outputs : List TxOut) {logs : List (List CcvEvent)}
    (h : ∀ log ∈ logs, log = []) : ccvTxOk outputs logs = true := by
  have hf : logs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]; exact h
  simp [ccvTxOk, hf, ccvEventsOk, ccvOutputOk, defaultTotal, defaultCount, deductCount]

/-- The extended script judgment for input `i`: `xVerifyScript` on its
scriptSig and witness and coin `i`'s scriptPubKey, returning the input's
log, or `none` when the input fails. -/
def xScriptCheck (flags : Flags) (ops : ExtOpcodes) (coins : List Coin) (i : Nat) (tx : Tx) :
    Option (List CcvEvent) :=
  if coins.length ≠ tx.body.inputs.val.length then Option.none else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin =>
    match xVerifyScript ops flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
        coin.output.scriptPubKey.code.val (tx.inputWitness i) with
    | .ok log => some log
    | .error _ => Option.none
  | _, _ => Option.none

/-- The logs of every input, in input order (an empty log for a failing
input). -/
def xLogs (flags : Flags) (ops : ExtOpcodes) (coins : List Coin) (tx : Tx) :
    List (List CcvEvent) :=
  (List.range tx.body.inputs.val.length).map fun i => (xScriptCheck flags ops coins i tx).getD []

/-- The extended transaction check: every input passes the extended script
judgment, and BIP 443's amount rule holds over all their logs. -/
def xTxCheck (flags : Flags) (ops : ExtOpcodes) (coins : List Coin) (tx : Tx) : Bool :=
  (List.range tx.body.inputs.val.length).all (fun i => (xScriptCheck flags ops coins i tx).isSome)
    && ccvTxOk tx.body.outputs.val (xLogs flags ops coins tx)

/-- The extended transaction check holds exactly when every input passes
and the amount rule holds over the inputs' logs. -/
theorem xTxCheck_eq_true_iff (flags : Flags) (ops : ExtOpcodes) (coins : List Coin) (tx : Tx) :
    xTxCheck flags ops coins tx = true ↔
      (∀ i < tx.body.inputs.val.length, ∃ log, xScriptCheck flags ops coins i tx = some log) ∧
        ccvTxOk tx.body.outputs.val (xLogs flags ops coins tx) = true := by
  simp [xTxCheck, Option.isSome_iff_exists]

end BtcLean.Script.Ext
