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

  `hybridKeyChecks` is a different kind of check on one entry: it takes a P2SH
  1-of-2 spend whose redeem script holds the same point as a compressed and as
  a hybrid-encoded key, and asks the Script rule's own ECDSA checker
  (`SpendContext.checkEcdsa`, the function `OP_CHECKSIG` and
  `OP_CHECKMULTISIG` call) about the recorded signature under each key alone.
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

/-- The data pushed by each opcode of a script, in order, or `none` if the
script does not tokenize. `fuel` bounds the number of opcodes. -/
def pushedData : Nat → List UInt8 → Option (List (List UInt8))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, op :: rest => do
    let (token, rest') ← Token.read op rest
    let tail ← pushedData fuel rest'
    pure (token.data :: tail)

/-- Direct checks of the recorded signature of a P2SH 1-of-2 spend whose
redeem script holds one point twice, compressed and hybrid-encoded: each
check's label and whether it came out as intended. The signature, the 33-byte
and the 65-byte key are read out of the entry's own scriptSig and redeem
script, and every verdict is `SpendContext.checkEcdsa`, which computes the
real legacy signature hash of the entry's input over the redeem script.
The checks, in order: the redeem script holds exactly one 33-byte key and one
65-byte key with prefix `06` or `07`; the signature verifies under the hybrid
key alone; under the compressed key alone; it does not verify under the
hybrid key with the other hybrid prefix (a parity mismatch); and it does not
verify under the hybrid key over a different script code (the signature hash
is the one that was signed). -/
def hybridKeyChecks (row : AssetRow) : List (String × Bool) :=
  let (_, txHex, prevoutHexes, index, _, _, sSig, sWit, _, _, _) := row
  match decodeTxExact (hex txHex), prevoutHexes.mapM (decodeTxOutExact ∘ hex),
      parseWitness sWit with
  | some tx, some prevouts, some witness =>
    match withInput tx index (hex sSig) witness with
    | none => [("withInput", false)]
    | some tx =>
      let ctx : SpendContext := ⟨prevouts, index, tx⟩
      match eval .all .base (ctx.signatureChecker none none) 0 (hex sSig) [] with
      | .ok (redeem :: sig :: _) =>
        match pushedData redeem.length redeem with
        | none => [("redeem script tokenizes", false)]
        | some pushes =>
          match pushes.filter (·.length = 33), pushes.filter (·.length = 65) with
          | [compressed], [hybrid] =>
            let flipped := (if hybrid.head? = some 0x06 then 0x07 else 0x06) :: hybrid.tail
            [("redeem script holds one 33-byte key and one 65-byte hybrid key",
                hybrid.head? = some 0x06 || hybrid.head? = some 0x07),
              ("verifies under the hybrid key alone",
                ctx.checkEcdsa sig hybrid redeem .base),
              ("verifies under the compressed key alone",
                ctx.checkEcdsa sig compressed redeem .base),
              ("does not verify under the hybrid key with the other prefix",
                !ctx.checkEcdsa sig flipped redeem .base),
              ("does not verify over a different script code",
                !ctx.checkEcdsa sig hybrid (redeem ++ [0x61]) .base)]
          | _, _ => [("redeem script holds one 33-byte key and one 65-byte key", false)]
      | _ => [("scriptSig pushes a redeem script and a signature", false)]
  | _, _, _ => [("decode", false)]

end Tests.ScriptSpend
