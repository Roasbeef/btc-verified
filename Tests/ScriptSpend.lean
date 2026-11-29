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
     all 1,207 test rows, 107 of them with a witness. 457 rows expect a
     failure under a policy flag the specification does not model and are
     excluded (counted by flag below); the other 750 — including every
     signature row — run, and all 750 verdicts and all 750 error names agree
     with Core. Of the 457 excluded rows, 340 fail anyway with the policy
     flags dropped, 331 of them with Core's error name (informational).
  2. `tx_valid.json` / `tx_invalid.json` (Core v28.0, sha256
     `a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90` /
     `0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52`):
     120 valid and 93 invalid rows; 9 invalid rows are `BADTX`
     (`CheckTransaction`, out of scope) and 14 invalid rows include a policy
     flag (12 `CONST_SCRIPTCODE`, 2 `DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM`);
     the remaining 120 valid and 70 invalid rows all agree with Core.
  3. `script_assets_test.json` (bitcoin-core/qa-assets `main`, sha256
     `cd789a58ec45916e1721cdd14e82ca4c93100959f1cef4e229b22e3bf539f095`):
     the pinned 22-entry sample of `AssetVectors.lean` (9 of them with an
     annex), 42 checks, all agreeing with Core. The full set (2,244 entries)
     runs with `Tests/ScriptSpend/FullRun.lean` (see its header); its last
     run gave 4,136 checks over all 2,244 entries, all agreeing with Core.

  Build cost: about 5 minutes, dominated by the asset sample's signature
  and Taproot commitment checks (about 2–4 s per check, interpreted).
-/

namespace Tests.ScriptSpend

open BtcVerified BtcVerified.Script Tests.ScriptInterpreter

set_option linter.hashCommand false

/-! ## `script_tests.json` -/

/-- The selected rows. -/
def selectedScriptRows : List ScriptRow := scriptRows.filter fun r => (scriptRowExclusion r).isNone

/-- Rows excluded for a policy-flag failure, counted by each policy flag they
carry. -/
def policyExclusionCounts (flagsOf : α → String) (rows : List α) : List (String × Nat) :=
  let names := (rows.flatMap fun r => policyFlags (flagNames (flagsOf r))).dedup
  names.map fun f => (f, (rows.filter fun r => (flagNames (flagsOf r)).contains f).length)

/-- The rows `script_tests.json` excludes for a policy-flag failure. -/
def policyExcludedScriptRows : List ScriptRow :=
  scriptRows.filter fun r => scriptRowExclusion r == some "failure under a policy flag"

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
#guard (scriptRows.filter fun r => scriptRowExclusion r == some "does not assemble").length == 0
#guard policyExcludedScriptRows.length == 457
#guard policyExclusionCounts (fun (r : ScriptRow) => r.2.2.2.2.2.1) policyExcludedScriptRows ==
  [("DISCOURAGE_UPGRADABLE_NOPS", 10), ("LOW_S", 1), ("STRICTENC", 319), ("SIGPUSHONLY", 2),
    ("CLEANSTACK", 2), ("DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", 1), ("WITNESS_PUBKEYTYPE", 10),
    ("MINIMALDATA", 76), ("MINIMALIF", 32), ("NULLFAIL", 4)]
#guard (selectedScriptRows.filter fun (_, w, _) => w.isSome).length == 76
#guard (selectedScriptRows.filter fun (_, _, _, s, p, _) =>
  hasSignatureOpcode ((assemble s).getD []) || hasSignatureOpcode ((assemble p).getD [])).length ==
    146
#guard (selectedScriptRows.filter fun (_, _, _, _, _, _, e) => e == "OK").length == 668
#guard scriptSummary == (750, 750, 750, [])

/-- Informational: how many excluded policy-flag rows fail even with every
policy flag dropped, and how many of those with Core's error name. -/
def policyExcludedStillFailing : Nat × Nat :=
  let outcomes := policyExcludedScriptRows.map runScriptRow
  ((outcomes.filter fun (_, _, g) => g != "OK").length,
    (outcomes.filter fun (_, e, g) => g == e).length)

#guard policyExcludedStillFailing == (340, 331)

/-! ## `tx_valid.json` and `tx_invalid.json` -/

/-- The selected rows. -/
def selectedTxRows : List TxRow := txRows.filter fun r => (txRowExclusion r).isNone

/-- How many selected rows agree with Core, and every row that does not
(mismatch or test error). -/
def txSummary : Nat × List (Nat × String × Except String Bool) :=
  let outcomes := selectedTxRows.map runTxRow
  ((outcomes.filter fun (_, _, r) => r == .ok true).length,
    outcomes.filter fun (_, _, r) => r != .ok true)

#guard TxVectors.validSha256 == "a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90"
#guard TxVectors.invalidSha256 ==
  "0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52"
#guard TxVectors.validCount == 120 && TxVectors.invalidCount == 93
#guard txRows.length == 213
#guard (txRows.filter fun r => txRowExclusion r == some "CheckTransaction (BADTX)").length == 9
#guard policyExclusionCounts (fun (r : TxRow) => r.2.2.2.2)
    (txRows.filter fun r => txRowExclusion r == some "failure under a policy flag") ==
  [("DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", 2), ("CONST_SCRIPTCODE", 12)]
#guard (selectedTxRows.filter fun r => r.1 == "valid").length == 120
#guard (selectedTxRows.filter fun r => r.1 == "invalid").length == 70
#guard txSummary == (190, [])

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
#guard assetSummary == (42, 42, [])

end Tests.ScriptSpend
