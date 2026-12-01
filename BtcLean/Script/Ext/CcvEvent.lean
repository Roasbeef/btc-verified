import BtcLean.Script.Ext.CcvMode

/-!
  # One `OP_CHECKCONTRACTVERIFY` check, as the transaction sees it

  BIP 443 keeps transaction-wide amount state (`output_min_amount`,
  `output_checked_default`, `output_checked_deduct`) that every input's
  script mutates. The extension does not thread that state through the
  inputs. Each input's run instead records one event per successful
  `OP_CHECKCONTRACTVERIFY` (in execution order), and the transaction-level
  judgment `ccvTxOk` reads every input's events; `ccvTxOk_iff_sequential`
  proves this equal to the BIP's sequential bookkeeping in any input order.

  The `amount` of an event is what it contributes to the bookkeeping: for
  `default`, the residual it assigned to the output; for `deduct`, the
  output amount it deducted; `0` for the other modes.
-/

namespace BtcLean.Script.Ext

/-- A successful `OP_CHECKCONTRACTVERIFY` check: its mode, the input or
output index it checked, and the amount it assigned or deducted. -/
structure CcvEvent where
  /-- The mode of the check. -/
  mode : CcvMode
  /-- The checked input (for `checkInput`) or output index. -/
  index : Nat
  /-- The residual assigned (`default`), the amount deducted (`deduct`), or
  `0`. -/
  amount : UInt64
  deriving DecidableEq, Repr

end BtcLean.Script.Ext
