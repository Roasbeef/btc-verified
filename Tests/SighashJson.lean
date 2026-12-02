import Tests.PinnedFixture
import Tests.Sighash
import Tests.ScriptSpend.TxTests
import Lean.Data.Json
/-!
  # All of `sighash.json`

  Every row of Bitcoin Core's `src/test/data/sighash.json` at the `v28.0` tag,
  run against `Sighash.legacy`. The file is 210 KB, so it is fetched into
  `Tests/fixtures/` and checked against its SHA-256 (`Tests.PinnedFixture`)
  rather than committed; the run is part of `lake test`. `Tests/Sighash.lean`
  keeps a dozen of the rows inline as build-time `#guard`s.

  The file is one JSON array: a header row naming the columns, then one row
  per test, `[raw_transaction, script, input_index, hashType,
  signature_hash]`. The hash type is a signed 32-bit integer (read as its
  unsigned two's-complement value) and the expected hash is in display order.
  This is the data `SignatureHash` is tested with in Core's
  `src/test/sighash_tests.cpp` (`sighash_from_data`), which also asserts that
  every row's transaction passes `CheckTransaction`; the run here does the
  same through the Lean stateless rules (`coreCheckTransaction`). The file is
  also the 500-row dump of the random `sighash_test`, whose reference
  implementation produced the expected hashes.
-/

namespace Tests.SighashJson

open Tests.PinnedFixture Tests.Sighash Lean

/-- Where the file is fetched from: Bitcoin Core's `v28.0` tag. -/
def url : String :=
  "https://raw.githubusercontent.com/bitcoin/bitcoin/v28.0/src/test/data/sighash.json"

/-- The SHA-256 of `sighash.json` at `v28.0`. -/
def sha256 : String := "52cf23c2076e7f129c71d5508631d3e5ae3be1b1cb0585c0e23bbb4bb373e924"

/-- The number of test rows in the file (its header row not counted). -/
def expectedRows : Nat := 500

/-- Run the rows of a parsed file: how many test rows there were, and the
index of every row whose legacy signature hash differs from the expected one
or whose transaction fails `CheckTransaction`. -/
def runRows (rows : Array Json) : Except String (Nat × List Nat) := do
  let mut count := 0
  let mut failures := []
  for h : i in [0:rows.size] do
    let row ← rows[i].getArr?
    if row.size == 1 then continue
    unless row.size == 5 do throw s!"row {i}: expected 5 fields"
    let txHex ← row[0]!.getStr?
    let scriptHex ← row[1]!.getStr?
    let index ← row[2]!.getNat?
    let hashType ← row[3]!.getInt?
    let expected ← row[4]!.getStr?
    count := count + 1
    -- The signed hash type is read as its unsigned two's-complement value.
    let wire := UInt32.ofNat (hashType % 4294967296).toNat
    let wellFormed := match txOfHex? txHex with
      | some tx => Tests.ScriptSpend.coreCheckTransaction tx
      | none => false
    unless legacyChecksOut txHex scriptHex index wire expected && wellFormed do
      failures := i :: failures
  return (count, failures.reverse)

/-- Fetch and run `sighash.json`; `true` when all 500 rows agree. -/
def check : IO Bool := do
  let bytes ← fetchPinned "sighash-v28.0.json" url sha256
  let some text := String.fromUTF8? bytes | throw <| IO.userError "sighash.json is not UTF-8"
  let json ← IO.ofExcept (Json.parse text)
  let rows ← IO.ofExcept json.getArr?
  match runRows rows with
  | .error e => IO.eprintln s!"sighash.json: {e}"; return false
  | .ok (count, failures) =>
    IO.println s!"sighash.json (v28.0, sha256 {sha256}): {count} rows, \
      {count - failures.length} agree with Sighash.legacy and pass CheckTransaction"
    unless failures.isEmpty do IO.eprintln s!"sighash.json: mismatching rows {failures}"
    return count == expectedRows && failures.isEmpty

end Tests.SighashJson
