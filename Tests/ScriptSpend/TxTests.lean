import Tests.ScriptSpend.Harness
import Tests.ScriptSpend.TxVectors
import BtcLean.Consensus.CoinbaseStateless

/-!
  # Running `tx_valid.json` and `tx_invalid.json` through `scriptCheck`

  Each row is a serialized transaction with the scriptPubKey (in Core's
  script notation) and optional amount of every output it spends. Following
  Core's `transaction_tests.cpp` (`src/test/transaction_tests.cpp:192-340`,
  v28.0):

  * `tx_valid` rows list the flags to *exclude*: Core verifies every input
    under all other flags, policy flags included, and expects success
    (`:255-256`). It then checks that the flags are maximal: for each
    excluded flag, turning it back on (with `TrimFlags` keeping the
    combination valid) must make some input fail (`:272-277`,
    `ExcludeIndividualFlags`, `:179-189`).
  * `tx_invalid` rows list the flags to *include*; `BADTX` marks a
    transaction that fails `CheckTransaction` (a non-script rule), which
    Core's test skips (`:337-339`). Those rows are not run through the
    script rule; `txRowCheckTransaction` runs them through the Lean
    stateless transaction rules instead. Core expects some input to fail under the listed flags
    (`:346-347`), and checks that they are minimal: turning off any one of
    them must make every input pass (`:363-368`).

  Every flag runs through `scriptCheckWith`, so the policy-flag rows are
  judged like the others. `CheckTxScripts` stops at the first failing input
  (`:124`); the verdicts here are the same Boolean.

  Inputs are judged by `scriptCheck` on the coins looked up by outpoint, in
  input order; a missing amount is 0, as in Core's test.
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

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

/-- The complement of a flag set within Core's 21 flags (`~flags`). -/
def complementFlags (v : VerifyFlags) : VerifyFlags := VerifyFlags.ofPredicate fun f => !v.has f

/-- Core's `TrimFlags` (`transaction_tests.cpp:153-162`): drop WITNESS
without P2SH, then CLEANSTACK without WITNESS. -/
def trimFlags (v : VerifyFlags) : VerifyFlags :=
  let v := if !v.has .p2sh then v.erase .witness else v
  if !v.has .witness then v.erase .cleanStack else v

/-- Core's `ExcludeIndividualFlags` (`transaction_tests.cpp:179-189`): each
flag set obtained by removing one flag and trimming, when it differs. -/
def excludeIndividualFlags (v : VerifyFlags) : List VerifyFlags :=
  (VerifyFlag.all.map fun f => trimFlags (v.erase f)).filter (· ≠ v) |>.dedup

/-- The flags a row runs under: for `valid`, every flag not excluded; for
`invalid`, the listed flags. -/
def txRowFlags (kind : String) (names : List String) : VerifyFlags :=
  if kind == "valid" then complementFlags (verifyFlagsOf names) else verifyFlagsOf names

/-- The flag sets of Core's maximality (`valid`) or minimality (`invalid`)
check: for `valid`, the complement of each `excludeIndividualFlags` set of
the excluded flags, which must fail; for `invalid`, each
`excludeIndividualFlags` set of the listed flags, which must pass. -/
def txRowNeighbourFlags (kind : String) (names : List String) : List VerifyFlags :=
  if kind == "valid" then (excludeIndividualFlags (verifyFlagsOf names)).map complementFlags
  else excludeIndividualFlags (verifyFlagsOf names)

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
  else none

/-- Core's `CheckTransaction` verdict (`tx_check.cpp`, v28.0) from the two Lean
stateless rules: a coinbase (one null-prevout input) is judged by
`Tx.CoinbaseWellFormed`, every other transaction by `Tx.isWellFormed`. -/
def coreCheckTransaction (tx : Tx) : Bool :=
  if decide tx.Coinbase then decide tx.CoinbaseWellFormed else tx.isWellFormed

/-- Whether the Lean stateless rules accept a row's transaction
(`CheckTransaction`), or the test error. Core's test treats a row as `BADTX`
exactly when this is `false`. -/
def txRowCheckTransaction (row : TxRow) : Except String Bool :=
  match decodeTxExact (hex row.2.2.2.1) with
  | none => .error "transaction does not decode"
  | some tx => .ok (coreCheckTransaction tx)

/-- The transaction and coins of a row, or a test error. -/
def txRowInputs (row : TxRow) : Except String (Tx × List Coin) :=
  let (_, _, prevouts, txHex, _) := row
  match decodeTxExact (hex txHex) with
  | none => .error "transaction does not decode"
  | some tx =>
    match txRowCoins tx prevouts with
    | none => .error "missing prevout or unassemblable script"
    | some coins => .ok (tx, coins)

/-- Whether every input passes under the flags (`CheckTxScripts`). -/
def txAllInputsPass (tx : Tx) (coins : List Coin) (flags : VerifyFlags) : Bool :=
  (List.range coins.length).all fun i => scriptCheckWith flags.policy flags.consensus coins i tx

/-- Run one row: index, kind, and whether the outcome is Core's (every input
passes for `valid`, some input fails for `invalid`), or the test error. -/
def runTxRow (row : TxRow) : Nat × String × Except String Bool :=
  let (kind, index, _, _, flags) := row
  (index, kind, (txRowInputs row).map fun (tx, coins) =>
    txAllInputsPass tx coins (txRowFlags kind (flagNames flags)) == (kind == "valid"))

/-- Run Core's maximality (`valid`) or minimality (`invalid`) check of one
row: index, kind, how many neighbouring flag sets were checked, and whether
each gave the opposite outcome, or the test error. -/
def runTxRowNeighbours (row : TxRow) : Nat × String × Except String (Nat × Bool) :=
  let (kind, index, _, _, flags) := row
  (index, kind, (txRowInputs row).map fun (tx, coins) =>
    let sets := txRowNeighbourFlags kind (flagNames flags)
    (sets.length, sets.all fun v => txAllInputsPass tx coins v == (kind == "invalid")))

end Tests.ScriptSpend
