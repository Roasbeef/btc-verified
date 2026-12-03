import Tests.ScriptSpend.ScriptTests

/-!
  # Derived flag sets for `script_tests.json` rows

  Bitcoin Core v28.0's `DoTest` (`src/test/script_tests.cpp:115-138`) checks a
  row under its own flags, then re-verifies it under 16 flag sets drawn at
  random and expects the same verdict (pass or fail; the error is not
  compared):

  * `expect` is "the row's expected error is `OK`". `CLEANSTACK` in the row's
    flags first adds `P2SH` and `WITNESS`.
  * `extra_flags` is `InsecureRandBits(16)`, so only flag bits 0 to 15 are
    ever touched: `TAPROOT`, `CONST_SCRIPTCODE` and the three `DISCOURAGE_*`
    flags above them keep the value the row gave them.
  * a passing row is re-run under `flags & ~extra_flags` (flags removed), a
    failing row under `flags | extra_flags` (flags added).
  * a combination is skipped (`continue`) when `CLEANSTACK` is on without
    `P2SH` and `WITNESS`, or `WITNESS` is on without `P2SH`. Nothing repairs
    a combination; no other combination is skipped.

  This module runs a deterministic version for every row. The masks are, in
  order: the sixteen single-bit masks `1 <<< 0` to `1 <<< 15` (every single
  flag removed or added, exhaustively), then sixteen masks from a 64-bit
  linear congruential generator seeded with the row's index in the JSON file
  (Core draws 16 masks too, from a random generator that is not reproduced
  here). Derived sets that Core skips are skipped; so are sets equal to the
  row's own flags, which re-run the row's own check. Every skip is counted.

  Checked claims (run by `lake test` over all rows, and at build time over a
  sample, in `Tests/ScriptSpend.lean` and `TestsMain.lean`):
  * every derived flag set of every row gives the row's verdict;
  * the own flags of every one of the 1,207 rows are a
    `VerifyFlags.ValidCombination` (`invalidOwnFlagRows` is empty), the
    hypothesis `verifyScriptWith_mono` needs for the fail direction.
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

/-- The bits `InsecureRandBits(16)` can set: flag bits 0 to 15. -/
def extraFlagBits : Nat := 16

/-- How many random masks each row gets, as in Core. -/
def randomMaskCount : Nat := 16

/-- A word with every flag bit set (bits 0 to 20). -/
def allFlagBits : Nat := 2 ^ 21 - 1

/-- One step of the 64-bit linear congruential generator (Knuth's MMIX
constants). -/
def lcgNext (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- `n` masks of `extraFlagBits` bits each, from the high bits of successive
generator states. -/
def randomMasks : Nat → UInt64 → List Nat
  | 0, _ => []
  | n + 1, x =>
    let x' := lcgNext x
    (x' >>> 48).toNat % 2 ^ extraFlagBits :: randomMasks n x'

/-- The masks of a row: every single bit, then the seeded random ones. -/
def rowMasks (index : Nat) : List Nat :=
  (List.range extraFlagBits).map (1 <<< ·) ++
    randomMasks randomMaskCount (UInt64.ofNat index + 0x9E3779B97F4A7C15)

/-- Core's derived flag word: the mask's flags removed from a passing row's
word, added to a failing row's. -/
def derivedWord (pass : Bool) (word mask : Nat) : Nat :=
  if pass then word &&& (allFlagBits ^^^ mask) else word ||| mask

/-- Core's `continue` conditions: `CLEANSTACK` without `P2SH` and `WITNESS`, or
`WITNESS` without `P2SH`. -/
def coreSkips (word : Nat) : Bool :=
  (word.testBit VerifyFlag.cleanStack.bit &&
      (!word.testBit VerifyFlag.p2sh.bit || !word.testBit VerifyFlag.witness.bit)) ||
    (word.testBit VerifyFlag.witness.bit && !word.testBit VerifyFlag.p2sh.bit)

/-- What one row's derived sets did: how many were verified, how many Core
skips, how many equal the row's own flags, and the words whose verdict
differs from the row's (or `none` if the transactions do not build). -/
def runRowFamily (row : ScriptRow) : Option (Nat × Nat × Nat × List Nat) :=
  let (index, witness, amount, sigText, pubKeyText, flags, expected) := row
  let sig := (assemble sigText).getD []
  let pubKey := (assemble pubKeyText).getD []
  let witness := witness.getD []
  let pass := expected == "OK"
  let word := (rowFlags (flagNames flags)).toWord
  (creditingTx pubKey amount).bind fun credit =>
    (spendingTx credit sig witness amount).map fun spend =>
      (rowMasks index).foldl (init := (0, 0, 0, [])) fun (checked, skipped, same, bad) mask =>
        let derived := derivedWord pass word mask
        if coreSkips derived then (checked, skipped + 1, same, bad)
        else if derived == word then (checked, skipped, same + 1, bad)
        else
          let v := VerifyFlags.ofWord derived
          let ok := verifyScriptWith v.policy v.consensus ⟨credit.body.outputs.val, 0, spend⟩ sig
            pubKey witness == .ok ()
          if ok == pass then (checked + 1, skipped, same, bad)
          else (checked, skipped, same, derived :: bad)

/-- The totals over rows: derived sets in all, verified and agreeing, skipped
by Core's rule, equal to the row's flags, and every disagreement as (row
index, flag word); a row whose transactions do not build counts as a
disagreement with word `0`. -/
def familySummary (rows : List ScriptRow) : Nat × Nat × Nat × Nat × List (Nat × Nat) :=
  rows.foldl (init := (0, 0, 0, 0, [])) fun (all, checked, skipped, same, bad) row =>
    match runRowFamily row with
    | none => (all, checked, skipped, same, (row.1, 0) :: bad)
    | some (c, s, e, b) =>
      (all + (rowMasks row.1).length, checked + c, skipped + s, same + e,
        bad ++ b.map (row.1, ·))

/-- The rows of `script_tests.json` that run (every one). -/
def familyRows : List ScriptRow := scriptRows.filter fun r => (scriptRowExclusion r).isNone

/-- The indices of the rows whose own flags (as `rowFlags` decodes them) are not a
`VerifyFlags.ValidCombination`. `verifyScriptWith_mono` needs that of a failing
row's own flags to turn "passes under fewer flags" into "fails under more". -/
def invalidOwnFlagRows (rows : List ScriptRow) : List Nat :=
  (rows.filter fun row => !decide (rowFlags (flagNames row.2.2.2.2.2.1)).ValidCombination).map
    (·.1)

/-- Run the family over every row (`lake test`) and compare the totals with
the pinned ones, so that a dropped row, an empty family or a changed skip rule
fails. -/
def checkFamily : IO Bool := do
  let (all, checked, skipped, same, bad) := familySummary familyRows
  IO.println s!"script_tests derived flag sets: {familyRows.length} rows, {all} derived, \
    {checked} verified, {skipped} skipped by Core's rule, {same} equal to the row's flags, \
    {bad.length} disagree"
  for (index, word) in bad do
    IO.println s!"  MISMATCH row {index}: flag word {word}"
  let invalid := invalidOwnFlagRows familyRows
  IO.println s!"script_tests rows whose own flags are not a valid combination: {invalid.length}"
  for index in invalid do
    IO.println s!"  INVALID OWN FLAGS row {index}"
  return familyRows.length == 1207 && bad.isEmpty && invalid.isEmpty &&
    (all, checked, skipped, same) == (38624, 20678, 3238, 14708)

end Tests.ScriptSpend
