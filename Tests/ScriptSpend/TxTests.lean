import Tests.ScriptSpend.Harness
import Tests.ScriptSpend.TxVectors

/-!
  # Running `tx_valid.json` and `tx_invalid.json` through `scriptCheck`

  Each row is a serialized transaction with the scriptPubKey (in Core's
  script notation) and optional amount of every output it spends. Following
  Core's `transaction_tests.cpp` (`src/test/transaction_tests.cpp:192-340`,
  v28.0):

  * `tx_valid` rows list the flags to *exclude*: Core verifies every input
    under all other flags and expects success. Here every input runs under
    the modelled consensus flags not excluded. Dropping the policy flags is
    sound for a passing row: Core's own test checks that removing flags
    never invalidates a valid transaction (`:258-270`).
  * `tx_invalid` rows list the flags to *include*; `BADTX` marks a
    transaction that fails `CheckTransaction` (a non-script rule) and is
    out of scope. Core expects some input to fail. A row that includes a
    policy flag is excluded (the failure may come from it), counted by
    flag; every other row runs under its flags and must have a failing
    input.

  Inputs are judged by `scriptCheck` on the coins looked up by outpoint, in
  input order; a missing amount is 0, as in Core's test.
-/

namespace Tests.ScriptSpend

open BtcVerified BtcVerified.Script Tests.ScriptInterpreter

/-- One row: `valid` or `invalid`, JSON index, prevouts (txid in display
order, vout, scriptPubKey text, amount text), transaction hex, flags. -/
abbrev TxRow := String × Nat × List (String × Nat × String × String) × String × String

/-- The rows, parsed. -/
def txRows : List TxRow :=
  (fields TxVectors.rawEntries '\n').filterMap fun line =>
    match fields line '\t' with
    | [kind, index, prevouts, txHex, flags] =>
      let prevouts := (fields prevouts ';').filterMap fun p =>
        match fields p '|' with
        | [txid, vout, script, amount] => some (txid, vout.toNat!, script, amount)
        | _ => none
      some (kind, index.toNat!, prevouts, txHex, flags)
    | _ => none

/-- The flags a row runs under: for `valid`, every modelled flag not
excluded; for `invalid`, the listed flags. -/
def txRowFlags (kind : String) (names : List String) : Flags :=
  if kind == "valid" then toFlags (consensusFlagNames.filter fun f => !names.contains f)
  else toFlags names

/-- The coins a transaction spends, in input order, from the row's prevouts;
`none` if a script does not assemble or an input's prevout is missing. -/
def txRowCoins (tx : Tx) (prevouts : List (String × Nat × String × String)) :
    Option (List Coin) :=
  tx.body.inputs.val.mapM fun input =>
    match prevouts.find? fun (txid, vout, _, _) =>
        (hex txid).reverse == input.prevout.txid.bytes && vout == input.prevout.vout.toNat with
    | none => none
    | some (_, _, script, amount) => do
      let spk ← assemble script
      let value : Int := if amount.isEmpty then 0 else amount.toInt!
      -- A negative amount is its two's-complement 64-bit encoding.
      let wire := if value < 0 then value + 2 ^ 64 else value
      let output ← decodeTxOutExact (le 8 wire.toNat ++ prefixed spk)
      pure (coinOf output)

/-- Why a row is not run, or `none` if it runs. -/
def txRowExclusion (row : TxRow) : Option String :=
  let (kind, _, _, _, flags) := row
  if kind == "invalid" && flags == "BADTX" then some "CheckTransaction (BADTX)"
  else if kind == "invalid" && !(policyFlags (flagNames flags)).isEmpty then
    some "failure under a policy flag"
  else none

/-- The per-input verdicts of a row, or a test error. -/
def txRowVerdicts (row : TxRow) : Except String (List Bool) :=
  let (kind, _, prevouts, txHex, flags) := row
  match decodeTxExact (hex txHex) with
  | none => .error "transaction does not decode"
  | some tx =>
    match txRowCoins tx prevouts with
    | none => .error "missing prevout or unassemblable script"
    | some coins =>
      let flags := txRowFlags kind (flagNames flags)
      .ok ((List.range coins.length).map fun i => scriptCheck flags coins i tx)

/-- Run one row: index, kind, and whether the outcome is Core's (every input
passes for `valid`, some input fails for `invalid`), or the test error. -/
def runTxRow (row : TxRow) : Nat × String × Except String Bool :=
  let (kind, index, _, _, _) := row
  (index, kind, (txRowVerdicts row).map fun verdicts =>
    if kind == "valid" then verdicts.all id else verdicts.any (!·))

end Tests.ScriptSpend
