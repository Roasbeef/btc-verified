import Tests.ScriptSpend.Harness
import Tests.ScriptSpend.ScriptVectors

/-!
  # Running all of `script_tests.json` through `verifyScript`

  Each row is run as Core's `script_tests.cpp` `DoTest` runs it
  (`src/test/script_tests.cpp:115-138`, v28.0): the crediting and spending
  transactions of `BuildCreditingTransaction` / `BuildSpendingTransaction`
  (`src/test/util/transaction_utils.cpp`), the spent amount from the
  witness array (0 without one), `CLEANSTACK` implying `P2SH` and `WITNESS`,
  and the real transaction checker.

  Every row runs under its full flag set, consensus and policy flags alike,
  through `verifyScriptWith`; its verdict and error name are compared with
  Core's. A row is excluded only if a script does not assemble (none does).
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

/-- One row: JSON index, witness (if an array was given), amount, scriptSig,
scriptPubKey, flags, expected result. -/
abbrev ScriptRow := Nat × Option (List (List UInt8)) × Nat × String × String × String × String

/-- The rows, parsed. -/
def scriptRows : List ScriptRow :=
  (fields ScriptVectors.rawEntries '\n').filterMap fun line =>
    match fields line '\t' with
    | [index, witness, amount, sig, pubKey, flags, expected] =>
      some (index.toNat!, parseWitness witness, amount.toNat!, sig, pubKey, flags, expected)
    | _ => none

/-- The flags a row runs under: its flags, with `CLEANSTACK` implying `P2SH`
and `WITNESS` as in `DoTest`. -/
def rowFlags (names : List String) : VerifyFlags :=
  let names := if names.contains "CLEANSTACK" then "P2SH" :: "WITNESS" :: names else names
  verifyFlagsOf names

/-- Why a row is not run, or `none` if it runs. -/
def scriptRowExclusion (row : ScriptRow) : Option String :=
  let (_, _, _, sig, pubKey, _, _) := row
  if (assemble sig).isNone || (assemble pubKey).isNone then some "does not assemble"
  else none

/-- Run one row: Core's expected result and the specification's. -/
def runScriptRow (row : ScriptRow) : Nat × String × String :=
  let (index, witness, amount, sigText, pubKeyText, flags, expected) := row
  let sig := (assemble sigText).getD []
  let pubKey := (assemble pubKeyText).getD []
  let witness := witness.getD []
  let got :=
    match creditingTx pubKey amount with
    | none => "TEST_ERROR: crediting transaction"
    | some credit =>
      match spendingTx credit sig witness amount with
      | none => "TEST_ERROR: spending transaction"
      | some spend =>
        let flags := rowFlags (flagNames flags)
        resultName (verifyScriptWith flags.policy flags.consensus
          ⟨credit.body.outputs.val, 0, spend⟩ sig pubKey witness)
  (index, expected, got)

end Tests.ScriptSpend
