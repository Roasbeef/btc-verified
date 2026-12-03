import Tests.ScriptSpend.ScriptTests
import Tests.ScriptSpend.TxTests
import Tests.ScriptSpend.AssetTests

/-!
  # The full vector run

  Runs every selected row of `script_tests.json`, `tx_valid.json` and
  `tx_invalid.json`, and every entry of `script_assets_test.json`, and prints
  each disagreement with Core and the totals. Not part of the build: the
  asset file is read from `Tests/fixtures/script_assets_test.tsv`, which
  `Tests/ScriptSpend/generate.py` writes (the fixtures directory is
  gitignored). From the repository root, after building the test modules
  (`lake build Tests.ScriptSpend.FullRun`):

      ulimit -s unlimited
      lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean

  The large stack is needed for the few asset entries with witness elements
  of tens of kilobytes: the repository's byte-list decoder recurses once per
  byte, which exceeds the interpreter's default stack.

  Pass `--assets-only` to skip the embedded sets, `--no-assets` to run only
  them, and `--every N --rem R` (run the asset entries whose index is `R`
  modulo `N`) or `--from K` (start at asset index `K`) to run part of the
  asset set, e.g. in parallel. `Tests/ScriptSpend/full-run.sh` does all of
  this: it fetches the pinned files, builds, and runs the shards in parallel.
  Pass `--hybrid-key TXID:INDEX` to run `hybridKeyChecks` on that entry of the
  asset file (`mainnet_spends.py` does, for the hybrid-key spend), and
  `--hybrid-only` with it to skip the asset entries.
  Pass `--assets FILE` to read the asset entries from `FILE` in place of the
  default fixture (`Tests/ScriptSpend/core_diff.py` passes its fresh
  `feature_taproot.py` dumps this way).
-/

namespace Tests.ScriptSpend.FullRun

open Tests.ScriptSpend

/-- Run the selected `script_tests.json` rows and print disagreements. -/
def runScriptTests : IO Unit := do
  let selected := scriptRows.filter fun r => (scriptRowExclusion r).isNone
  let mut agree := 0
  let mut sameError := 0
  for row in selected do
    let (index, expected, got) := runScriptRow row
    if (expected == "OK") == (got == "OK") then agree := agree + 1
    else IO.println s!"script_tests MISMATCH {index}: Core {expected}, spec {got}"
    if expected == got then sameError := sameError + 1
  IO.println s!"script_tests: {scriptRows.length} rows, {selected.length} selected, \
    {agree} verdicts agree, {sameError} error names agree"

/-- Run the selected transaction rows and print disagreements. -/
def runTxTests : IO Unit := do
  let selected := txRows.filter fun r => (txRowExclusion r).isNone
  let mut agree := 0
  for row in selected do
    match runTxRow row with
    | (_, _, .ok true) => agree := agree + 1
    | (index, kind, .ok false) => IO.println s!"tx_{kind} MISMATCH {index}"
    | (index, kind, .error e) => IO.println s!"tx_{kind} TEST ERROR {index}: {e}"
  IO.println s!"tx tests: {txRows.length} rows, {selected.length} selected, {agree} agree"
  -- Core's test skips a row exactly when `CheckTransaction` fails (`BADTX`).
  let rejected := txRows.filter fun r => txRowCheckTransaction r == .ok false
  let badtx := txRows.filter fun r => (txRowExclusion r).isSome
  IO.println s!"CheckTransaction: {rejected.length} rows rejected by the stateless rules, \
    {badtx.length} marked BADTX, same rows: {rejected.map (·.2.1) == badtx.map (·.2.1)}"

/-- Run asset entries and print disagreements. -/
def runAssets (path : String) (every rem start : Nat) : IO Unit := do
  let raw ← IO.FS.readFile path
  let rows := (parseAssetRows raw).filter fun r => start ≤ r.1 && r.1 % every == rem
  let mut checks := 0
  let mut agree := 0
  let mut done := 0
  for row in rows do
    done := done + 1
    for check in runAssetRow row do
      checks := checks + 1
      if assetCheckAgrees check then agree := agree + 1
      else
        let (index, side, label, result) := check
        let comment := row.2.2.2.2.2.2.2.2.2.2
        IO.println s!"assets MISMATCH {index} {side} flags={label}: {result} ({comment})"
    if done % 25 == 0 then
      IO.println s!"assets progress: index {row.1}, {checks} checks, {agree} agree"
      (← IO.getStdout).flush
  IO.println s!"assets: {rows.length} entries, {checks} checks, {agree} agree"

/-- Run `hybridKeyChecks` on the one entry whose comment starts with
`SPEND: ` (`txid:index`) and print the totals. -/
def runHybridKey (path spend : String) : IO Unit := do
  let rows := (parseAssetRows (← IO.FS.readFile path)).filter fun r =>
    r.2.2.2.2.2.2.2.2.2.2.startsWith (spend ++ ": ")
  match rows with
  | [row] =>
    let checks := hybridKeyChecks row
    for (label, ok) in checks do
      if !ok then IO.println s!"hybrid key MISMATCH {spend}: {label}"
    IO.println s!"hybrid key: {checks.length} checks, {(checks.filter (·.2)).length} agree"
  | _ => IO.println s!"hybrid key MISMATCH {spend}: {rows.length} entries match, expected 1"

/-- The text following a flag on the command line. -/
def argText (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· ≠ flag) with
  | _ :: value :: _ => some value
  | _ => none

/-- The number following a flag on the command line. -/
def argValue (args : List String) (flag : String) : Option Nat :=
  (argText args flag).bind String.toNat?

end Tests.ScriptSpend.FullRun

open Tests.ScriptSpend.FullRun in
/-- Run everything, only the asset entries with `--assets-only`, or only the
embedded sets with `--no-assets`. -/
def main (args : List String) : IO Unit := do
  if !args.contains "--assets-only" then
    runScriptTests
    runTxTests
  if let some spend := argText args "--hybrid-key" then
    runHybridKey ((argText args "--assets").getD "Tests/fixtures/script_assets_test.tsv") spend
  if !args.contains "--no-assets" && !args.contains "--hybrid-only" then
    runAssets ((argText args "--assets").getD "Tests/fixtures/script_assets_test.tsv")
      ((argValue args "--every").getD 1) ((argValue args "--rem").getD 0)
      ((argValue args "--from").getD 0)
