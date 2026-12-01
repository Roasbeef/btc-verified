/-!
  # The modes of `OP_CHECKCONTRACTVERIFY`

  BIP 443 ("Specification") defines four values of the `<mode>` operand:

  * `-1`, `CCV_MODE_CHECK_INPUT`: check an input's program; no amount check;
  * `0`, `CCV_MODE_CHECK_OUTPUT`: check an output's program and assign the
    current input's residual amount to it (the *default* semantic);
  * `1`, `CCV_MODE_CHECK_OUTPUT_IGNORE_AMOUNT`: check an output's program;
    ignore amounts;
  * `2`, `CCV_MODE_CHECK_OUTPUT_DEDUCT_AMOUNT`: check an output's program
    and deduct its amount from the residual (the *deduct* semantic).

  Every other value makes the opcode succeed validation immediately for the
  current input (`ofInt` returns `none`).

  Checked claims:
  * `ofInt_eq_none_iff`: exactly the values outside `-1..2` are undefined.
-/

namespace BtcLean.Script.Ext

/-- A defined mode of `OP_CHECKCONTRACTVERIFY` (BIP 443). -/
inductive CcvMode where
  /-- `CCV_MODE_CHECK_INPUT = -1`. -/
  | checkInput
  /-- `CCV_MODE_CHECK_OUTPUT = 0`: the default amount semantic. -/
  | default
  /-- `CCV_MODE_CHECK_OUTPUT_IGNORE_AMOUNT = 1`. -/
  | ignore
  /-- `CCV_MODE_CHECK_OUTPUT_DEDUCT_AMOUNT = 2`: the deduct amount semantic. -/
  | deduct
  deriving DecidableEq, Repr

namespace CcvMode

/-- The mode a `<mode>` value names, or `none` for an undefined value. -/
def ofInt (n : Int) : Option CcvMode :=
  if n = -1 then some .checkInput
  else if n = 0 then some .default
  else if n = 1 then some .ignore
  else if n = 2 then some .deduct
  else none

/-- The `<mode>` value of a mode. -/
def toInt : CcvMode → Int
  | .checkInput => -1
  | .default => 0
  | .ignore => 1
  | .deduct => 2

/-- Whether the mode checks an output (every mode but `checkInput`). -/
def checksOutput : CcvMode → Bool
  | .checkInput => false
  | _ => true

/-- Whether the mode takes part in the transaction's amount bookkeeping
(`default` and `deduct`). -/
def isAmount : CcvMode → Bool
  | .default | .deduct => true
  | _ => false

/-- A `<mode>` value is undefined exactly when it lies outside `-1..2`. -/
theorem ofInt_eq_none_iff (n : Int) : ofInt n = none ↔ n < -1 ∨ 2 < n := by
  unfold ofInt
  by_cases h1 : n = -1 <;> by_cases h2 : n = 0 <;> by_cases h3 : n = 1 <;>
    by_cases h4 : n = 2 <;> simp [h1, h2, h3, h4] <;> omega

/-- Reading a mode's own value gives the mode back. -/
@[simp] theorem ofInt_toInt (m : CcvMode) : ofInt m.toInt = some m := by
  cases m <;> rfl

end CcvMode

end BtcLean.Script.Ext
