import Tests.ScriptSpend.ScriptTests
import Tests.ScriptSpend.TxTests
import Tests.ScriptSpend.AssetTests
import Tests.ScriptSpend.AssetVectors

/-!
  # Spend verification tests

  Bitcoin Core's own vectors run through `verifyScript` and `scriptCheck`
  with the real transaction checker, at build time. Sources (fetched, never
  hand-edited; `Tests/ScriptSpend/generate.py` embeds them and refuses any
  file whose sha256 differs):

  1. `script_tests.json` (Core v28.0, sha256
     `195d1ae4c1701ffa4e4b0ac14ba2b451da0e73fb22292656cd0f2196a78010db`):
     all 1,207 test rows, 107 of them with a witness, run under their full
     flag sets through `verifyScriptWith`, and all 1,207 verdicts and all
     1,207 error names agree with Core. That includes the 457 rows that
     expect a failure under a policy flag (counted by flag below).
  2. `tx_valid.json` / `tx_invalid.json` (Core v28.0, sha256
     `a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90` /
     `0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52`):
     120 valid and 93 invalid rows; 9 invalid rows are `BADTX`
     (`CheckTransaction`, a non-script rule): they are run through the Lean
     stateless transaction rules instead, which reject exactly those nine
     and accept the other 204 rows of both files. The other 120
     valid and 84 invalid rows, the 14 invalid rows with a policy flag
     among them (12 `CONST_SCRIPTCODE`, 2
     `DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM`), all agree with Core under
     `scriptCheckWith`, and so do the 190 flag sets of Core's maximality
     (`tx_valid`) and minimality (`tx_invalid`) checks.
  3. `script_assets_test.json` (bitcoin-core/qa-assets commit
     `b33d85102d169b54d966ea315ad81a636680aefa`, sha256
     `cd789a58ec45916e1721cdd14e82ca4c93100959f1cef4e229b22e3bf539f095`):
     the pinned 22-entry sample of `AssetVectors.lean` (9 of them with an
     annex), 42 checks, all agreeing with Core. The full set (2,244 entries)
     runs with `Tests/ScriptSpend/FullRun.lean` (see its header); its last
     run gave 4,252 checks over all 2,244 entries, all agreeing with Core.

  Build cost: about 8 minutes, dominated by the asset sample's signature
  and Taproot commitment checks (about 2–4 s per check, interpreted) and
  the transaction rows' flag neighbours.
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

set_option linter.hashCommand false

/-! ## `script_tests.json` -/

/-- The selected rows (every row assembles, so every row). -/
def selectedScriptRows : List ScriptRow := scriptRows.filter fun r => (scriptRowExclusion r).isNone

/-- Rows that expect a failure and carry a policy flag, counted by each policy
flag they carry. -/
def policyExclusionCounts (flagsOf : α → String) (rows : List α) : List (String × Nat) :=
  let names := (rows.flatMap fun r => policyFlags (flagNames (flagsOf r))).dedup
  names.map fun f => (f, (rows.filter fun r => (flagNames (flagsOf r)).contains f).length)

/-- The rows of `script_tests.json` that expect a failure under a policy flag:
before the policy flags were modelled these were not judged. -/
def policyScriptRows : List ScriptRow :=
  scriptRows.filter fun (_, _, _, _, _, flags, expected) =>
    expected ≠ "OK" && !(policyFlags (flagNames flags)).isEmpty

/-- The summary of the selected rows: how many ran, how many verdicts agree
with Core, how many error names agree, and every verdict mismatch. -/
def scriptSummary : Nat × Nat × Nat × List (Nat × String × String) :=
  let outcomes := selectedScriptRows.map runScriptRow
  (outcomes.length,
    (outcomes.filter fun (_, e, g) => (e == "OK") == (g == "OK")).length,
    (outcomes.filter fun (_, e, g) => e == g).length,
    outcomes.filter fun (_, e, g) => (e == "OK") != (g == "OK"))

#guard ScriptVectors.sourceSha256 ==
  "195d1ae4c1701ffa4e4b0ac14ba2b451da0e73fb22292656cd0f2196a78010db"
#guard ScriptVectors.sourceTestCount == 1207
#guard scriptRows.length == 1207
#guard (scriptRows.filter fun (_, w, _) => w.isSome).length == 107
#guard selectedScriptRows.length == 1207
#guard policyScriptRows.length == 457
#guard policyExclusionCounts (fun (r : ScriptRow) => r.2.2.2.2.2.1) policyScriptRows ==
  [("DISCOURAGE_UPGRADABLE_NOPS", 10), ("LOW_S", 1), ("STRICTENC", 319), ("SIGPUSHONLY", 2),
    ("CLEANSTACK", 2), ("DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", 1), ("WITNESS_PUBKEYTYPE", 10),
    ("MINIMALDATA", 76), ("MINIMALIF", 32), ("NULLFAIL", 4)]
#guard (selectedScriptRows.filter fun (_, _, _, _, _, _, e) => e == "OK").length == 668
#guard scriptSummary == (1207, 1207, 1207, [])

/-! ## `tx_valid.json` and `tx_invalid.json` -/

/-- The selected rows. -/
def selectedTxRows : List TxRow := txRows.filter fun r => (txRowExclusion r).isNone

/-- How many selected rows agree with Core, and every row that does not
(mismatch or test error). -/
def txSummary : Nat × List (Nat × String × Except String Bool) :=
  let outcomes := selectedTxRows.map runTxRow
  ((outcomes.filter fun (_, _, r) => r == .ok true).length,
    outcomes.filter fun (_, _, r) => r != .ok true)

/-- How many neighbouring flag sets Core's maximality and minimality checks
visit over the selected rows, and every row where one of them does not give
the opposite outcome (or a test error). -/
def txNeighbourSummary : Nat × List (Nat × String × Except String (Nat × Bool)) :=
  let outcomes := selectedTxRows.map runTxRowNeighbours
  ((outcomes.map fun (_, _, r) => match r with | .ok (n, _) => n | .error _ => 0).sum,
    outcomes.filter fun (_, _, r) => match r with | .ok (_, b) => !b | .error _ => true)

#guard TxVectors.validSha256 == "a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90"
#guard TxVectors.invalidSha256 ==
  "0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52"
#guard TxVectors.validCount == 120 && TxVectors.invalidCount == 93
#guard txRows.length == 213
#guard (txRows.filter fun r => txRowExclusion r == some "CheckTransaction (BADTX)").length == 9
#guard policyExclusionCounts (fun (r : TxRow) => r.2.2.2.2)
    (selectedTxRows.filter fun r =>
      r.1 == "invalid" && !(policyFlags (flagNames r.2.2.2.2)).isEmpty) ==
  [("DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", 2), ("CONST_SCRIPTCODE", 12)]
#guard (selectedTxRows.filter fun r => r.1 == "valid").length == 120
#guard (selectedTxRows.filter fun r => r.1 == "invalid").length == 84
#guard txSummary == (204, [])
-- The nine `BADTX` rows fail `CheckTransaction`, as the Lean stateless rules
-- judge it, and every other row of both files passes it: in `tx_valid`, and
-- in `tx_invalid` (Core's test only skips a row when `CheckTransaction` fails).
#guard (txRows.filter fun r => txRowCheckTransaction r == .ok false).map (·.2.1) ==
  [22, 24, 26, 28, 30, 33, 36, 38, 39]
#guard (txRows.filter fun r => txRowCheckTransaction r == .ok false).all fun r =>
  txRowExclusion r == some "CheckTransaction (BADTX)"
#guard (txRows.filter fun r => txRowCheckTransaction r == .ok true).length == 204
#guard txNeighbourSummary == (190, [])

/-! ## `script_assets_test.json` sample -/

/-- The embedded asset sample. -/
def assetSample : List AssetRow := parseAssetRows AssetVectors.rawEntries

/-- How many checks the sample runs, how many agree with Core, and every one
that does not. -/
def assetSummary : Nat × Nat × List (Nat × String × String × String) :=
  let checks := assetSample.flatMap runAssetRow
  (checks.length, (checks.filter assetCheckAgrees).length, checks.filter (!assetCheckAgrees ·))

#guard AssetVectors.sourceSha256 ==
  "cd789a58ec45916e1721cdd14e82ca4c93100959f1cef4e229b22e3bf539f095"
#guard AssetVectors.sourceCount == 2244
#guard assetSample.length == 22
-- Every entry's own flags have WITNESS imply P2SH, so `verifyScript_mono`
-- extends each `failure` check to every superset of them.
#guard assetSample.all fun r =>
  let flags := toFlags (flagNames r.2.2.2.2.1)
  !flags.witness || flags.p2sh
#guard assetSummary == (42, 42, [])

end Tests.ScriptSpend
