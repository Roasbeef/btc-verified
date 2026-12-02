import Tests.PinnedFixture
import Tests.Ecdsa
import Lean.Data.Json
/-!
  # All of the Wycheproof secp256k1 ECDSA files

  Every row of the two Wycheproof secp256k1 ECDSA files, run against
  `Ecdsa.verifyEncoded` with BIP66 strictness on and off. Both files come from
  `C2SP/wycheproof` at commit `12fd3aaf33eb5fa1f52e026912ee00c054f9d984`
  (`testvectors_v1/`), are about 300 KB each, and so are fetched into
  `Tests/fixtures/` and checked against their SHA-256 rather than committed.
  The run is part of `lake test`; `Tests/Ecdsa.lean` keeps a sample inline.

  * `ecdsa_secp256k1_sha256_test.json`: 476 rows.
  * `ecdsa_secp256k1_sha256_bitcoin_test.json`: 464 rows.

  The expected verdicts are those of `Tests/Ecdsa.lean`. Strict: a row passes
  exactly when Wycheproof marks it `valid`, except `SignatureMalleabilityBitcoin`
  (the file encodes the LOW_S policy, which consensus does not enforce, so
  the high-S signature verifies). Lax: `valid` rows pass; `invalid` rows that
  are not about the encoding fail; `invalid` rows flagged with an encoding
  flag may legitimately verify under Core's tolerant parser, and the exact
  set of those rows is pinned below (35 in each file). The bitcoin file's one
  other high-S row (tcId 388) is pinned too.
-/

namespace Tests.WycheproofEcdsa

open Tests.PinnedFixture Tests.Ecdsa Lean

/-- The commit of `C2SP/wycheproof` both files are read at. -/
def commit : String := "12fd3aaf33eb5fa1f52e026912ee00c054f9d984"

/-- The SHA-256 of `ecdsa_secp256k1_sha256_test.json` at `commit`. -/
def plainSha256 : String := "43db761c0a2eae71fb0755d355d5130e28ce64a5b07846cf27e7072082597a81"

/-- The SHA-256 of `ecdsa_secp256k1_sha256_bitcoin_test.json` at `commit`. -/
def bitcoinSha256 : String := "d3729ce83ff9740c45e74921009a4061eff6c09185b8dd1225ccd06ac57048a4"

/-- The flags that mark an `invalid` row as an encoding problem. -/
def encodingFlags : List String :=
  ["BerEncodedSignature", "MissingZero", "InvalidEncoding", "ModifiedSignature"]

/-- Run every row of a file: the row count, the `tcId`s whose verdicts differ
from the expected ones, and the `tcId`s of `invalid` encoding rows the lax
parser accepts. -/
def runFile (policyRows : List Nat) (file : Json) :
    Except String (Nat × List Nat × List Nat) := do
  let mut count := 0
  let mut bad := []
  let mut laxAccepted := []
  for group in ← (← file.getObjVal? "testGroups").getArr? do
    let pk ← (← (← group.getObjVal? "publicKey").getObjVal? "uncompressed").getStr?
    for test in ← (← group.getObjVal? "tests").getArr? do
      let tcId ← (← test.getObjVal? "tcId").getNat?
      let msg ← (← test.getObjVal? "msg").getStr?
      let sig ← (← test.getObjVal? "sig").getStr?
      let result ← (← test.getObjVal? "result").getStr?
      let flags ← (← (← test.getObjVal? "flags").getArr?).mapM Json.getStr?
      let valid := result == "valid"
      let encoding := flags.any encodingFlags.contains
      -- The bitcoin file applies LOW_S policy: besides its flagged row it marks
      -- the high-S row listed in `policyRows` invalid. Consensus normalises
      -- `s`, so that row verifies like the flagged one.
      let malleable := flags.contains "SignatureMalleabilityBitcoin" || policyRows.contains tcId
      let pkBytes := hex pk
      let sigBytes := hex sig
      let digest := BtcLean.Sha256.sha256 (hex msg)
      let strict := BtcLean.Secp256k1.Ecdsa.verifyEncoded true pkBytes sigBytes digest
      let lax := BtcLean.Secp256k1.Ecdsa.verifyEncoded false pkBytes sigBytes digest
      count := count + 1
      let strictOk := strict == (valid || malleable)
      let laxOk := if valid || malleable then lax else encoding || !lax
      unless strictOk && laxOk do bad := tcId :: bad
      if !valid && !malleable && lax then laxAccepted := tcId :: laxAccepted
  return (count, bad.reverse, laxAccepted.reverse)

/-- The `invalid` encoding rows of the plain file that the lax parser accepts. -/
def plainLaxAccepted : List Nat :=
  [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 25, 26, 47, 48, 49, 50, 51, 52, 53, 55,
    56, 57, 58, 59, 62, 67, 68, 84, 113, 114, 127]

/-- The `invalid` encoding rows of the bitcoin file that the lax parser accepts. -/
def bitcoinLaxAccepted : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52,
    53, 54, 57, 62, 63, 79, 100, 109, 110, 123]

/-- The row of the bitcoin file, besides its `SignatureMalleabilityBitcoin` row,
that Wycheproof marks `invalid` only because `s` is high: tcId 388, with
`s = (n + 1) / 2` (checked independently, outside Lean, to be a valid ECDSA
signature). Consensus normalises `s`, so it verifies. -/
def bitcoinPolicyRows : List Nat :=
  [388]

/-- Fetch and run one file; `true` when it has the expected row count, no
disagreement, and exactly the expected lax-accepted rows. -/
def checkFile (file sha : String) (rows : Nat) (expectedLax policyRows : List Nat) :
    IO Bool := do
  let url := s!"https://raw.githubusercontent.com/C2SP/wycheproof/{commit}/testvectors_v1/{file}"
  let bytes ← fetchPinned s!"wycheproof-{commit.take 8}-{file}" url sha
  let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{file} is not UTF-8"
  match runFile policyRows (← IO.ofExcept (Json.parse text)) with
  | .error e => IO.eprintln s!"{file}: {e}"; return false
  | .ok (count, bad, lax) =>
    IO.println s!"{file} (sha256 {sha}): {count} rows, {count - bad.length} agree; \
      {lax.length} invalid encoding rows accepted by the lax parser"
    unless bad.isEmpty do IO.eprintln s!"{file}: mismatching tcIds {bad}"
    unless lax == expectedLax do IO.eprintln s!"{file}: lax-accepted tcIds {lax}"
    return count == rows && bad.isEmpty && lax == expectedLax

/-- Run both Wycheproof files. -/
def check : IO Bool := do
  let a ← checkFile "ecdsa_secp256k1_sha256_test.json" plainSha256 476 plainLaxAccepted []
  let b ← checkFile "ecdsa_secp256k1_sha256_bitcoin_test.json" bitcoinSha256 464
    bitcoinLaxAccepted bitcoinPolicyRows
  return a && b

end Tests.WycheproofEcdsa
