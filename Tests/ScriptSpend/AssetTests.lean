import Tests.ScriptSpend.Harness

/-!
  # Running `script_assets_test.json` entries through `verifyScript`

  Bitcoin Core's `script_assets_test` (`src/test/script_tests.cpp:1514-1587`,
  v28.0): each entry is a transaction, the outputs all its inputs spend, an
  input index, a flag set, and a `success` and/or `failure` scriptSig and
  witness for that input. Core substitutes each into the transaction and
  verifies it under every consensus flag combination (`ALL_CONSENSUS_FLAGS`):
  `success` must pass under every combination contained in the entry's
  flags (every combination at all when `final` is set), and `failure` must
  fail under every combination containing the entry's flags.

  Here each side runs under the extreme combinations of that rule: `success`
  under the entry's flags and, when `final`, also under every flag; `failure`
  under the entry's flags and under every flag. By `verifyScript_mono` (the
  consensus rule is monotone in its flags wherever WITNESS implies P2SH)
  these extremes decide the whole rule: a success under the entry's flags
  is a success under each of Core's combinations below them, a success
  under every flag is a success under each combination, and, as every
  entry's own flags have WITNESS imply P2SH (checked in
  `Tests/ScriptSpend.lean`), a failure under the entry's flags is a failure
  under each combination above them. This is the only vector source for
  annexes and tapscript signatures.
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

/-- One entry: index, transaction hex, prevout hexes, input index, flags,
final, success scriptSig/witness, failure scriptSig/witness, comment. -/
abbrev AssetRow :=
  Nat × String × List String × Nat × String × Bool × String × String × String × String × String

/-- Parse asset lines. -/
def parseAssetRows (raw : String) : List AssetRow :=
  (fields raw '\n').filterMap fun line =>
    match fields line '\t' with
    | [index, tx, prevouts, input, flags, final, sSig, sWit, fSig, fWit, comment] =>
      some (index.toNat!, tx, fields prevouts ',', input.toNat!, flags, final == "1", sSig, sWit,
        fSig, fWit, comment)
    | _ => none

/-- Verify one side (scriptSig hex, witness field) of an entry under the
given flags: Core's error name, `OK`, or a test error. -/
def runAssetSide (row : AssetRow) (sigHex witnessField : String) (flags : Flags) : String :=
  let (_, txHex, prevoutHexes, index, _, _, _, _, _, _, _) := row
  match decodeTxExact (hex txHex), prevoutHexes.mapM (decodeTxOutExact ∘ hex),
      parseWitness witnessField with
  | some tx, some prevouts, some witness =>
    match withInput tx index (hex sigHex) witness, prevouts[index]? with
    | some tx, some spent =>
      resultName (verifyScript flags ⟨prevouts, index, tx⟩ (hex sigHex)
        spent.scriptPubKey.code.val witness)
    | _, _ => "TEST_ERROR: input"
  | _, _, _ => "TEST_ERROR: decode"

/-- The checks of one entry: (index, side, flag-set label, result). A
`success` check is right when its result is `OK`, a `failure` check when it
is not. -/
def runAssetRow (row : AssetRow) : List (Nat × String × String × String) :=
  let (index, _, _, _, flagText, final, sSig, sWit, fSig, fWit, _) := row
  let own := toFlags (flagNames flagText)
  let success :=
    if sWit == "-" then [] else
      (index, "success", "own", runAssetSide row sSig sWit own) ::
        (if final && own ≠ .all then [(index, "success", "all", runAssetSide row sSig sWit .all)]
         else [])
  let failure :=
    if fWit == "-" then [] else
      (index, "failure", "own", runAssetSide row fSig fWit own) ::
        (if own ≠ .all then [(index, "failure", "all", runAssetSide row fSig fWit .all)] else [])
  success ++ failure

/-- Whether a check's result is the one Core expects. -/
def assetCheckAgrees (check : Nat × String × String × String) : Bool :=
  let (_, side, _, result) := check
  if side == "success" then result == "OK" else result != "OK" && !result.startsWith "TEST_ERROR"

end Tests.ScriptSpend
