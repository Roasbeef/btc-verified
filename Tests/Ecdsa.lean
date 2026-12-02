import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Crypto.Sha256
/-!
  # ECDSA and DER signature vectors

  Checks `Ecdsa.verifyEncoded`, `Der.isStrict` and `Der.parseLax` against
  published data:

  - **Wycheproof** `ecdsa_secp256k1_sha256_test.json` (from
    `C2SP/wycheproof` commit `12fd3aaf33eb5fa1f52e026912ee00c054f9d984`,
    `testvectors_v1/`; all rows run in `lake test` by
    `Tests/WycheproofEcdsa.lean`,
    SHA-256 `43db761c0a2eae71fb0755d355d5130e28ce64a5b07846cf27e7072082597a81`,
    476 tests; rows below transcribed by script, not by hand). Each row is
    checked twice, with `strictDer` on (post-BIP66 consensus) and off
    (pre-BIP66 consensus, Core's lax parser only); the message is hashed
    with the repository's `sha256`, as the file specifies. The chosen rows
    span every flag in the file.
  - **Wycheproof** `ecdsa_secp256k1_sha256_bitcoin_test.json` (same
    directory, SHA-256
    `d3729ce83ff9740c45e74921009a4061eff6c09185b8dd1225ccd06ac57048a4`):
    its tcId 1, a high-S signature that file marks invalid.

  ## How Wycheproof verdicts map onto consensus

  - `valid` rows must pass both strict and lax.
  - `invalid` rows that are not about the encoding (`InvalidSignature`,
    `RangeCheck`, `ModifiedInteger`, `IntegerOverflow`, `ArithmeticError`,
    `PointDuplication`, `InvalidTypesInSignature`) must fail both.
  - `invalid` rows flagged `BerEncodedSignature`, `MissingZero`,
    `InvalidEncoding` or `ModifiedSignature` must fail strict (every one of
    them is outside BIP66). Under lax parsing, some of them *legitimately
    verify*, because Core's `ecdsa_signature_parse_der_lax` ignores the
    sequence length, accepts long-form and zero-padded integer lengths,
    strips leading zero content bytes, reads integers unsigned and ignores
    trailing bytes; the reason is noted on each such row. The others fail
    lax too (the framing is broken beyond what the lax parser tolerates, or
    the modified bytes change `r` or `s`).
  - `SignatureMalleabilityBitcoin` (the bitcoin-flavoured file): the file
    encodes the *policy* rule LOW_S; consensus normalises `s` first
    (pubkey.cpp line 292), so the high-S signature verifies under both.
    The plain file lists the same signature (tcId 5) as `valid`.

  Under all 476 rows of the plain file the strict verdict equals the
  Wycheproof verdict, and exactly 35 `invalid` encoding rows verify lax
  (checked offline when choosing rows; the rows below are a sample).

  ## Other checks

  - The high-S signature of Wycheproof tcId 1 and its low-S twin
    `(r, n - s)` (re-encoded to DER by the transcription script) both
    verify, strict and lax, under the uncompressed key and the compressed
    and hybrid encodings of the same point (derived from its coordinates).
  - BIP66 (`bip-0066.mediawiki`, SHA-256
    `c42d25a3aa18341212c53065131d415f6ed3bb10166a63def9002f300c98a3be`)
    publishes no concrete encodings, only symbolic examples. The boundary
    encodings below are written from its rules, one rule per example, with
    the expected verdicts read off the BIP's code; each is also checked
    against the literal transcription `isValidSignatureEncoding` with a
    sighash byte appended.

  Each `#guard` runs at build time. The file imports only the secp256k1
  modules and SHA-256 (not the `BtcLean` root), so it carries its own
  small hex reader.
-/

namespace Tests.Ecdsa

open BtcLean.Secp256k1 BtcLean.Sha256

set_option linter.hashCommand false

/-- The value of one ASCII hexadecimal digit (either case). -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a list of hex characters, two per byte; `none` on odd length or a
non-hex character. -/
def hexCharsBytes? : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest => do
    let h ← hexDigit? hi
    let l ← hexDigit? lo
    let tail ← hexCharsBytes? rest
    pure (UInt8.ofNat (16 * h + l) :: tail)
  | [_] => none

/-- Parse an even-length hex string into bytes (`[]` if malformed; every
literal below is well formed, which the first guards check). -/
def hex (s : String) : List UInt8 := (hexCharsBytes? s.toList).getD []

#guard hexCharsBytes? "00ff10Ab".toList == some [0x00, 0xff, 0x10, 0xab]
#guard hexCharsBytes? "0".toList == none

/-- One Wycheproof row, with byte fields as hex, and the expected consensus
verdicts with and without BIP66. -/
structure EcdsaVector where
  /-- Which Wycheproof file the row comes from. -/
  source : String
  /-- The row's `tcId`. -/
  tcId : Nat
  /-- The group's uncompressed SEC1 public key. -/
  publicKey : String
  /-- The message (hashed with SHA-256 before verification). -/
  message : String
  /-- The DER signature (no sighash byte). -/
  signature : String
  /-- The expected verdict with BIP66 strict DER enforced. -/
  strict : Bool
  /-- The expected verdict with only Core's lax parser. -/
  lax : Bool

/-- The row's verdicts under `verifyEncoded` with and without BIP66 equal the
expected ones. -/
def EcdsaVector.matches (v : EcdsaVector) : Bool :=
  let pk := hex v.publicKey
  let sig := hex v.signature
  let digest := sha256 (hex v.message)
  Ecdsa.verifyEncoded true pk sig digest == v.strict &&
    Ecdsa.verifyEncoded false pk sig digest == v.lax

/-- Every hex field of the row is well formed. -/
def EcdsaVector.wellFormed (v : EcdsaVector) : Bool :=
  [v.publicKey, v.message, v.signature].all (fun s => (hexCharsBytes? s.toList).isSome)

/-! ## Wycheproof rows -/

/-- The sampled Wycheproof rows. -/
def wycheproofVectors : List EcdsaVector := [
  -- wycheproof tcId 1 [ValidSignature] pseudorandom signature
  { source := "wycheproof", tcId := 1,
    publicKey :=
      "04782c8ed17e3b2a783b5464f33b09652a71c678e05ec51e84e2bcfc663a3de9\
      63af9acb4280b8c7f7c42f4ef9aba6245ec1ec1712fd38a0fa96418d8cd6aa61\
      52",
    message := "",
    signature :=
      "3046022100f80ae4f96cdbc9d853f83d47aae225bf407d51c56b7776cd67d0dc\
      195d99a9dc022100b303e26be1f73465315221f0b331528807a1a9b6eb068ede\
      6eebeaaa49af8a36",
    strict := true, lax := true },
  -- wycheproof tcId 2 [ValidSignature] pseudorandom signature
  { source := "wycheproof", tcId := 2,
    publicKey :=
      "04782c8ed17e3b2a783b5464f33b09652a71c678e05ec51e84e2bcfc663a3de9\
      63af9acb4280b8c7f7c42f4ef9aba6245ec1ec1712fd38a0fa96418d8cd6aa61\
      52",
    message := "4d7367",
    signature :=
      "30450220109cd8ae0374358984a8249c0a843628f2835ffad1df1a9a69aa2fe7\
      2355545c022100ac6f00daf53bd8b1e34da329359b6e08019c5b037fed79ee38\
      3ae39f85a159c6",
    strict := true, lax := true },
  -- wycheproof tcId 5 [ValidSignature] signature malleability
  { source := "wycheproof", tcId := 5,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3046022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc9832365022100900e75ad233fcc908509dbff5922647db37c21f4afd3203a\
      e8dc4ae7794b0f87",
    strict := true, lax := true },
  -- wycheproof tcId 295 [EdgeCaseShamirMultiplication] Edge case for Shamir multiplication
  { source := "wycheproof", tcId := 295,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "3235353835",
    signature :=
      "3045022100dd1b7d09a7bd8218961034a39a87fecf5314f00c4d25eb58a07ac8\
      5e85eab516022035138c401ef8d3493d65c9002fe62b43aee568731b74454835\
      8996d9cc427e06",
    strict := true, lax := true },
  -- wycheproof tcId 296 [SpecialCaseHash] special case hash
  { source := "wycheproof", tcId := 296,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "343236343739373234",
    signature :=
      "304502210095c29267d972a043d955224546222bba343fc1d4db0fec262a33ac\
      61305696ae02206edfe96713aed56f8a28a6653f57e0b829712e5eddc67f3468\
      2b24f0676b2640",
    strict := true, lax := true },
  -- wycheproof tcId 350 [ArithmeticError] k*G has a large x-coordinate
  { source := "wycheproof", tcId := 350,
    publicKey :=
      "0407310f90a9eae149a08402f54194a0f7b4ac427bf8d9bd6c7681071dc47dc3\
      6226a6d37ac46d61fd600c0bf1bff87689ed117dda6b0e59318ae010a197a26c\
      a0",
    message := "313233343030",
    signature :=
      "30360211014551231950b75fc4402da1722fc9baeb022100ffffffffffffffff\
      fffffffffffffffebaaedce6af48a03bbfd25e8cd036413e",
    strict := true, lax := true },
  -- wycheproof tcId 352 [ArithmeticError] r,s are large
  { source := "wycheproof", tcId := 352,
    publicKey :=
      "04bc97e7585eecad48e16683bc4091708e1a930c683fc47001d4b383594f2c4e\
      22705989cf69daeadd4e4e4b8151ed888dfec20fb01728d89d56b3f38f2ae9c8\
      c5",
    message := "313233343030",
    signature :=
      "3046022100fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e\
      8cd036413f022100fffffffffffffffffffffffffffffffebaaedce6af48a03b\
      bfd25e8cd036413e",
    strict := true, lax := true },
  -- wycheproof tcId 355 [SmallRandS ArithmeticError] small r and s
  { source := "wycheproof", tcId := 355,
    publicKey :=
      "041877045be25d34a1d0600f9d5c00d0645a2a54379b6ceefad2e6bf5c2a3352\
      ce821a532cc1751ee1d36d41c3d6ab4e9b143e44ec46d73478ea6a79a5c0e541\
      59",
    message := "313233343030",
    signature := "3006020101020101",
    strict := true, lax := true },
  -- wycheproof tcId 363 [ArithmeticError] small r and s^-1
  { source := "wycheproof", tcId := 363,
    publicKey :=
      "0402ef4d6d6cfd5a94f1d7784226e3e2a6c0a436c55839619f38fb4472b5f9ee\
      777eb4acd4eebda5cd72875ffd2a2f26229c2dc6b46500919a432c86739f3ae8\
      66",
    message := "313233343030",
    signature :=
      "302702020101022100c58b162c58b162c58b162c58b162c58a1b242973853e16\
      db75c8a1a71da4d39d",
    strict := true, lax := true },
  -- wycheproof tcId 375 [ModularInverse ArithmeticError] edge case modular inverse
  { source := "wycheproof", tcId := 375,
    publicKey :=
      "0493591827d9e6713b4e9faea62c72b28dfefa68e0c05160b5d6aae88fd2e36c\
      36073f5545ad5af410af26afff68654cf72d45e493489311203247347a890f45\
      18",
    message := "313233343030",
    signature :=
      "3044022055555555555555555555555555555554e8e4f44ce51835693ff0ca2e\
      f01215c10220419d981c515af8cc82545aac0c85e9e308fbb2eab6acd7ed497e\
      0b4145a18fd9",
    strict := true, lax := true },
  -- wycheproof tcId 427 [PointDuplication] point duplication during verification
  { source := "wycheproof", tcId := 427,
    publicKey :=
      "042ea7133432339c69d27f9b267281bd2ddd5f19d6338d400a05cd3647b157a3\
      853547808298448edb5e701ade84cd5fb1ac9567ba5e8fb68a6b933ec4b5cc84\
      cc",
    message := "313233343030",
    signature :=
      "3045022032b0d10d8d0e04bc8d4d064d270699e87cffc9b49c5c20730e1c26f6\
      105ddcda022100d612c2984c2afa416aa7f2882a486d4a8426cb6cfc91ed5b73\
      7278f9fca8be68",
    strict := true, lax := true },
  -- wycheproof tcId 446 [EdgeCasePublicKey] y-coordinate of the public key is small
  { source := "wycheproof", tcId := 446,
    publicKey :=
      "046e823555452914099182c6b2c1d6f0b5d28d50ccd005af2ce1bba541aa40ca\
      ff00000001060492d5a5673e0f25d8d50fb7e58c49d86d46d4216955e0aa3d40\
      e1",
    message := "4d657373616765",
    signature :=
      "304402206d6a4f556ccce154e7fb9f19e76c3deca13d59cc2aeb4ecad968aab2\
      ded45965022053b9fa74803ede0fc4441bf683d56c564d3e274e09ccf47390ba\
      dd1471c05fb7",
    strict := true, lax := true },
  -- wycheproof tcId 449 [EdgeCasePublicKey] y-coordinate of the public key is large
  { source := "wycheproof", tcId := 449,
    publicKey :=
      "046e823555452914099182c6b2c1d6f0b5d28d50ccd005af2ce1bba541aa40ca\
      fffffffffef9fb6d2a5a98c1f0da272af0481a73b62792b92bde96aa1e55c2bb\
      4e",
    message := "4d657373616765",
    signature :=
      "304502203854a3998aebdf2dbc28adac4181462ccac7873907ab7f212c42db0e\
      69b56ed8022100c12c09475c772fd0c1b2060d5163e42bf71d727e4ae7c03eeb\
      a954bf50b43bb3",
    strict := true, lax := true },
  -- wycheproof tcId 152 [RangeCheck] replaced r by r + n
  { source := "wycheproof", tcId := 152,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3045022101813ef79ccefa9a56f7ba805f0e478583b90deabca4b05c4574e49b\
      5899b964a602206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 154 [RangeCheck] replaced r by r + 256 * n
  { source := "wycheproof", tcId := 154,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304602220100813ef79ccefa9a56f7ba805f0e47843fad3bf4853e07f7c98770\
      c99bffc4646502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000\
      d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 155 [ModifiedInteger] replaced r by -r
  { source := "wycheproof", tcId := 155,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30450221ff7ec10863310565a908457fa0f1b87a7b01a0f22a0a9843f64aedc3\
      34367cdc9b02206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 156 [ModifiedInteger] replaced r by n - r
  { source := "wycheproof", tcId := 156,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304402207ec10863310565a908457fa0f1b87a79bc4fcf10b9e0e4320ac021c1\
      06b31ddc02206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6f6\
      13a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 158 [IntegerOverflow] replaced r by r + 2**256
  { source := "wycheproof", tcId := 158,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3045022101813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 160 [RangeCheck] replaced s by s + n
  { source := "wycheproof", tcId := 160,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30450221016ff18a52dcc0336f7af62400a6dd9b7fc1e197d8aebe203c96c872\
      32272172fb02206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 161 [RangeCheck] replaced s by s - n
  { source := "wycheproof", tcId := 161,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30450221ff6ff18a52dcc0336f7af62400a6dd9b824c83de0b502cdfc51723b5\
      1886b4f07902206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 165 [IntegerOverflow] replaced s by s + 2**256
  { source := "wycheproof", tcId := 165,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30450221016ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6f613\
      a556eb31ba02206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 168 [InvalidSignature] Signature with special case values r=0 and s=0
  { source := "wycheproof", tcId := 168,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature := "3006020100020100",
    strict := false, lax := false },
  -- wycheproof tcId 171 [InvalidSignature] Signature with special case values r=0 and s=n
  { source := "wycheproof", tcId := 171,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3026020100022100fffffffffffffffffffffffffffffffebaaedce6af48a03b\
      bfd25e8cd0364141",
    strict := false, lax := false },
  -- wycheproof tcId 232 [InvalidTypesInSignature] Signature encoding contains incorrect types:
  --   r=0, s=0.25
  { source := "wycheproof", tcId := 232,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature := "3008020100090380fe01",
    strict := false, lax := false },
  -- wycheproof tcId 351 [ArithmeticError] r too large
  { source := "wycheproof", tcId := 351,
    publicKey :=
      "0407310f90a9eae149a08402f54194a0f7b4ac427bf8d9bd6c7681071dc47dc3\
      6226a6d37ac46d61fd600c0bf1bff87689ed117dda6b0e59318ae010a197a26c\
      a0",
    message := "313233343030",
    signature :=
      "3046022100ffffffffffffffffffffffffffffffffffffffffffffffffffffff\
      fefffffc2c022100fffffffffffffffffffffffffffffffebaaedce6af48a03b\
      bfd25e8cd036413e",
    strict := false, lax := false },
  -- wycheproof tcId 361 [ArithmeticError] r is larger than n
  { source := "wycheproof", tcId := 361,
    publicKey :=
      "04d30ca4a0ddb6616c851d30ced682c40f83c62758a1f2759988d6763a88f1c0\
      e503a80d5415650d41239784e8e2fb1235e9fe991d112ebb81186cbf0da2de3a\
      ff",
    message := "313233343030",
    signature :=
      "3026022100fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e\
      8cd0364143020103",
    strict := false, lax := false },
  -- wycheproof tcId 362 [ArithmeticError] s is larger than n
  { source := "wycheproof", tcId := 362,
    publicKey :=
      "0448969b39991297b332a652d3ee6e01e909b39904e71fa2354a7830c7750baf\
      24b4012d1b830d199ccb1fc972b32bfded55f09cd62d257e5e844e27e57a1594\
      ec",
    message := "313233343030",
    signature :=
      "3026020102022100fffffffffffffffffffffffffffffffebaaedce6af48a03b\
      bfd25e8cd04917c8",
    strict := false, lax := false },
  -- wycheproof tcId 374 [ArithmeticError] s == 0
  { source := "wycheproof", tcId := 374,
    publicKey :=
      "04bb79f61857f743bfa1b6e7111ce4094377256969e4e15159123d9548acc3be\
      6c1f9d9f8860dcffd3eb36dd6c31ff2e7226c2009c4c94d8d7d2b5686bf7abd6\
      77",
    message := "313233343030",
    signature :=
      "3025022055555555555555555555555555555554e8e4f44ce51835693ff0ca2e\
      f01215c1020100",
    strict := false, lax := false },
  -- wycheproof tcId 390 [PointDuplication ArithmeticError] point at infinity during verify
  { source := "wycheproof", tcId := 390,
    publicKey :=
      "04d533b789a4af890fa7a82a1fae58c404f9a62a50b49adafab349c513b41508\
      7401b4171b803e76b34a9861e10f7bc289a066fd01bd29f84c987a10a5fb18c2\
      d4",
    message := "313233343030",
    signature :=
      "304402207fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46\
      681b20a0022055555555555555555555555555555554e8e4f44ce51835693ff0\
      ca2ef01215c0",
    strict := false, lax := false },
  -- wycheproof tcId 428 [PointDuplication] duplication bug
  { source := "wycheproof", tcId := 428,
    publicKey :=
      "042ea7133432339c69d27f9b267281bd2ddd5f19d6338d400a05cd3647b157a3\
      85cab87f7d67bb7124a18fe5217b32a04e536a9845a1704975946cc13a4a3377\
      63",
    message := "313233343030",
    signature :=
      "3045022032b0d10d8d0e04bc8d4d064d270699e87cffc9b49c5c20730e1c26f6\
      105ddcda022100d612c2984c2afa416aa7f2882a486d4a8426cb6cfc91ed5b73\
      7278f9fca8be68",
    strict := false, lax := false },
  -- wycheproof tcId 429 [ArithmeticError] comparison with point at infinity 
  { source := "wycheproof", tcId := 429,
    publicKey :=
      "048aa2c64fa9c6437563abfbcbd00b2048d48c18c152a2a6f49036de7647ebe8\
      2e1ce64387995c68a060fa3bc0399b05cc06eec7d598f75041a4917e692b7f51\
      ff",
    message := "313233343030",
    signature :=
      "3044022055555555555555555555555555555554e8e4f44ce51835693ff0ca2e\
      f01215c0022033333333333333333333333333333332f222f8faefdb533f265d\
      461c29a47373",
    strict := false, lax := false },
  -- wycheproof tcId 442 [PointDuplication] public key shares x-coordinate with generator
  { source := "wycheproof", tcId := 442,
    publicKey :=
      "0479be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f817\
      98483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4\
      b8",
    message := "313233343030",
    signature :=
      "3045022100bb5a52f42f9c9261ed4361f59422a1e30036e7c32b270c8807a419\
      feca60502302202492492492492492492492492492492463cfd66a190a600889\
      1e0d81d49a0952",
    strict := false, lax := false },
  -- wycheproof tcId 468 [ArithmeticError] r = 2, x = 1 is invalid
  { source := "wycheproof", tcId := 468,
    publicKey :=
      "0415f0573de014498f1ee256977a7a21ce5663888d223f841b24495d599a2bd2\
      dfaec48b59fbc8ce644a8d0e5feae572a9dce6d94ab5c1cc04ca5b3d82591aa6\
      40",
    message := "68656c6c6f2c20776f726c64",
    signature :=
      "3026020102022100fffffffffffffffffffffffffffffffebaaedce6af48a03b\
      bfd25e8cd036413e",
    strict := false, lax := false },
  -- wycheproof tcId 19 [InvalidEncoding] incorrect length of sequence [r, s]
  { source := "wycheproof", tcId := 19,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30ff022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 21 [InvalidEncoding] removing sequence [r, s]
  { source := "wycheproof", tcId := 21,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature := "",
    strict := false, lax := false },
  -- wycheproof tcId 22 [InvalidEncoding] lonely sequence tag
  { source := "wycheproof", tcId := 22,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature := "30",
    strict := false, lax := false },
  -- wycheproof tcId 24 [ModifiedSignature] prepending 0's to sequence [r, s]
  { source := "wycheproof", tcId := 24,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30470000022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 30 [ModifiedSignature] including undefined tags
  { source := "wycheproof", tcId := 30,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304daa00bb00cd003045022100813ef79ccefa9a56f7ba805f0e478584fe5f0d\
      d5f567bc09b5123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b8107\
      32baf1ff758000d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 33 [InvalidEncoding] truncated length of sequence [r, s]
  { source := "wycheproof", tcId := 33,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature := "3081",
    strict := false, lax := false },
  -- wycheproof tcId 35 [ModifiedSignature] using composition with indefinite length for
  --   sequence [r, s]
  { source := "wycheproof", tcId := 35,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30803045022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba0000",
    strict := false, lax := false },
  -- wycheproof tcId 45 [InvalidEncoding] truncated sequence [r, s]
  { source := "wycheproof", tcId := 45,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3044022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31",
    strict := false, lax := false },
  -- wycheproof tcId 69 [InvalidEncoding] length of r uses 34 instead of 33
  { source := "wycheproof", tcId := 69,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3045022200813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 71 [InvalidEncoding] uint32 overflow in length of r
  { source := "wycheproof", tcId := 71,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304a0285010000002100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567\
      bc09b5123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1\
      ff758000d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 77 [InvalidEncoding] length of r = 2**64 - 1
  { source := "wycheproof", tcId := 77,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304d0288ffffffffffffffff00813ef79ccefa9a56f7ba805f0e478584fe5f0d\
      d5f567bc09b5123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b8107\
      32baf1ff758000d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 81 [InvalidEncoding] lonely integer tag
  { source := "wycheproof", tcId := 81,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30230202206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6f613\
      a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 89 [InvalidEncoding] appending garbage to r
  { source := "wycheproof", tcId := 89,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304d2223022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc98323650004deadbeef02206ff18a52dcc0336f7af62400a6dd9b8107\
      32baf1ff758000d6f613a556eb31ba",
    strict := false, lax := false },
  -- wycheproof tcId 6 [MissingZero] Legacy: ASN encoding of r misses leading 0
  --   strict/lax differ: lax reads integers unsigned (no sign check), so this r is the real r
  { source := "wycheproof", tcId := 6,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30440220813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123ccb\
      c983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6f6\
      13a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 8 [BerEncodedSignature] length of sequence [r, s] uses long form encoding
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 8,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "308145022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b512\
      3ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000\
      d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 9 [BerEncodedSignature] length of sequence [r, s] contains a leading 0
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 9,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30820045022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 10 [InvalidEncoding] length of sequence [r, s] uses 70 instead of 69
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 10,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3046022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 11 [InvalidEncoding] length of sequence [r, s] uses 68 instead of 69
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 11,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3044022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 12 [InvalidEncoding] uint32 overflow in length of sequence [r, s]
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 12,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30850100000045022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567\
      bc09b5123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1\
      ff758000d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 18 [InvalidEncoding] length of sequence [r, s] = 2**64 - 1
  --   strict/lax differ: lax skips the sequence length unread (pubkey.cpp 59-70)
  { source := "wycheproof", tcId := 18,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3088ffffffffffffffff022100813ef79ccefa9a56f7ba805f0e478584fe5f0d\
      d5f567bc09b5123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b8107\
      32baf1ff758000d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 20 [InvalidEncoding] replaced sequence [r, s] by an indefinite length tag
  --   without termination
  --   strict/lax differ: lax: 0x80 is long form with zero length bytes; sequence length
  --   unread, trailing bytes ignored
  { source := "wycheproof", tcId := 20,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3080022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 23 [ModifiedSignature] appending 0's to sequence [r, s]
  --   strict/lax differ: lax ignores bytes after s
  { source := "wycheproof", tcId := 23,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3047022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba0000",
    strict := false, lax := true },
  -- wycheproof tcId 26 [ModifiedSignature] appending null value to sequence [r, s]
  --   strict/lax differ: lax ignores bytes after s
  { source := "wycheproof", tcId := 26,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3047022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba0500",
    strict := false, lax := true },
  -- wycheproof tcId 48 [BerEncodedSignature] indefinite length
  --   strict/lax differ: lax: 0x80 is long form with zero length bytes; sequence length
  --   unread, trailing bytes ignored
  { source := "wycheproof", tcId := 48,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3080022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba0000",
    strict := false, lax := true },
  -- wycheproof tcId 53 [InvalidEncoding] indefinite length with nonempty EOC
  --   strict/lax differ: lax: 0x80 is long form with zero length bytes; sequence length
  --   unread, trailing bytes ignored
  { source := "wycheproof", tcId := 53,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3080022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba0002beef",
    strict := false, lax := true },
  -- wycheproof tcId 62 [ModifiedSignature] repeating element in sequence
  --   strict/lax differ: lax ignores bytes after s
  { source := "wycheproof", tcId := 62,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3067022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000d6\
      f613a556eb31ba02206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 67 [BerEncodedSignature] length of r uses long form encoding
  --   strict/lax differ: lax accepts long-form integer lengths and skips their leading zero
  --   bytes (83-101)
  { source := "wycheproof", tcId := 67,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "304602812100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b512\
      3ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000\
      d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 68 [BerEncodedSignature] length of r contains a leading 0
  --   strict/lax differ: lax accepts long-form integer lengths and skips their leading zero
  --   bytes (83-101)
  { source := "wycheproof", tcId := 68,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30470282002100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 84 [InvalidEncoding] prepending 0's to r
  --   strict/lax differ: lax strips leading zero content bytes (149-153, 161-165)
  { source := "wycheproof", tcId := 84,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "30470223000000813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5\
      123ccbc983236502206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 113 [BerEncodedSignature] length of s uses long form encoding
  --   strict/lax differ: lax accepts long-form integer lengths and skips their leading zero
  --   bytes (83-101)
  { source := "wycheproof", tcId := 113,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3046022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc98323650281206ff18a52dcc0336f7af62400a6dd9b810732baf1ff758000\
      d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 114 [BerEncodedSignature] length of s contains a leading 0
  --   strict/lax differ: lax accepts long-form integer lengths and skips their leading zero
  --   bytes (83-101)
  { source := "wycheproof", tcId := 114,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3047022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc9832365028200206ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof tcId 127 [InvalidEncoding] prepending 0's to s
  --   strict/lax differ: lax strips leading zero content bytes (149-153, 161-165)
  { source := "wycheproof", tcId := 127,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3047022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc9832365022200006ff18a52dcc0336f7af62400a6dd9b810732baf1ff7580\
      00d6f613a556eb31ba",
    strict := false, lax := true },
  -- wycheproof-bitcoin tcId 1 [SignatureMalleabilityBitcoin] Signature malleability
  --   strict/lax differ: consensus normalises s before verifying (pubkey.cpp 292); low-S is
  --   policy only
  { source := "wycheproof-bitcoin", tcId := 1,
    publicKey :=
      "04b838ff44e5bc177bf21189d0766082fc9d843226887fc9760371100b7ee20a\
      6ff0c9d75bfba7b31a6bca1974496eeb56de357071955d83c4b1badaa0b21832\
      e9",
    message := "313233343030",
    signature :=
      "3046022100813ef79ccefa9a56f7ba805f0e478584fe5f0dd5f567bc09b5123c\
      cbc9832365022100900e75ad233fcc908509dbff5922647db37c21f4afd3203a\
      e8dc4ae7794b0f87",
    strict := true, lax := true }
]

#guard wycheproofVectors.length == 66
#guard wycheproofVectors.all EcdsaVector.wellFormed
#guard (wycheproofVectors.filter (fun v => !v.matches)).map (·.tcId) == []
-- The literal BIP66 check (with any sighash byte) agrees with `isStrict`.
#guard wycheproofVectors.all fun v =>
  Der.isValidSignatureEncoding (hex v.signature ++ [0x01]) == Der.isStrict (hex v.signature)

/-! ## Lax parse spot checks -/

/-- The signature of the Wycheproof row with the given `tcId`. -/
def sigOf (tcId : Nat) : List UInt8 :=
  hex ((wycheproofVectors.find? (·.tcId == tcId)).map (·.signature) |>.getD "")

-- tcId 6 (r without its sign-padding zero) and tcId 84 (r with extra
-- leading zeros) are both built from the low-S twin of tcId 5: they parse
-- lax to tcId 5's `(r, n - s)`.
#guard (Der.parseLax (sigOf 6)).isSome &&
  Der.parseLax (sigOf 6) == (Der.parseLax (sigOf 5)).map fun (r, s) => (r, groupOrder - s)
#guard Der.parseLax (sigOf 84) == Der.parseLax (sigOf 6)
#guard Der.parseLax (sigOf 5) == Der.parseStrict (sigOf 5)
-- tcId 152 (r replaced by r + n) and tcId 158 (r + 2²⁵⁶) are strict DER but
-- overflow: the lax parser yields (0, 0).
#guard Der.isStrict (sigOf 152) && Der.parseLax (sigOf 152) == some (0, 0)
#guard Der.isStrict (sigOf 158) && Der.parseLax (sigOf 158) == some (0, 0)
#guard (Der.parseStrict (sigOf 152)).map (·.1) ==
  (Der.parseStrict (sigOf 5)).map (·.1 + groupOrder)

/-! ## High-S and low-S -/

/-- The public key of Wycheproof tcId 1, uncompressed. -/
def highLowKey : List UInt8 := hex 
    "04782c8ed17e3b2a783b5464f33b09652a71c678e05ec51e84e2bcfc663a3de9\
    63af9acb4280b8c7f7c42f4ef9aba6245ec1ec1712fd38a0fa96418d8cd6aa61\
    52"

/-- The same point, SEC1 compressed. -/
def highLowKeyCompressed : List UInt8 := hex 
    "02782c8ed17e3b2a783b5464f33b09652a71c678e05ec51e84e2bcfc663a3de9\
    63"

/-- The same point, SEC1 hybrid. -/
def highLowKeyHybrid : List UInt8 := hex 
    "06782c8ed17e3b2a783b5464f33b09652a71c678e05ec51e84e2bcfc663a3de9\
    63af9acb4280b8c7f7c42f4ef9aba6245ec1ec1712fd38a0fa96418d8cd6aa61\
    52"

/-- The SHA-256 of tcId 1's (empty) message. -/
def highLowDigest : List UInt8 := sha256 (hex "")

/-- Wycheproof tcId 1's signature, whose `s` is above `n/2`. -/
def highS : List UInt8 := hex 
    "3046022100f80ae4f96cdbc9d853f83d47aae225bf407d51c56b7776cd67d0dc\
    195d99a9dc022100b303e26be1f73465315221f0b331528807a1a9b6eb068ede\
    6eebeaaa49af8a36"

/-- The same signature with `s` replaced by `n - s`, re-encoded as DER. -/
def lowS : List UInt8 := hex 
    "3045022100f80ae4f96cdbc9d853f83d47aae225bf407d51c56b7776cd67d0dc\
    195d99a9dc02204cfc1d941e08cb9aceadde0f4ccead76b30d332fc442115d50\
    e673e28686b70b"

/-- The `r` of tcId 1 (as the transcription script read it from the DER). -/
def highLowR : Nat := 0xf80ae4f96cdbc9d853f83d47aae225bf407d51c56b7776cd67d0dc195d99a9dc

/-- The high `s` of tcId 1. -/
def highLowS : Nat := 0xb303e26be1f73465315221f0b331528807a1a9b6eb068ede6eebeaaa49af8a36

#guard Der.parseLax highS == some (highLowR, highLowS)
#guard Der.parseLax lowS == some (highLowR, groupOrder - highLowS)
#guard groupOrder / 2 < highLowS
#guard Ecdsa.normalizeS highLowS == groupOrder - highLowS
#guard Der.isStrict highS && Der.isStrict lowS
#guard [highLowKey, highLowKeyCompressed, highLowKeyHybrid].all fun pk =>
  [highS, lowS].all fun sig =>
    Ecdsa.verifyEncoded true pk sig highLowDigest && Ecdsa.verifyEncoded false pk sig highLowDigest
-- Textbook verification itself accepts both (r, s) and (r, n - s); the
-- normalisation matters only because libsecp256k1's verifier does not.
#guard match parseSec1 highLowKey with
  | some P => Ecdsa.verify P (natOfBytes highLowDigest) highLowR highLowS &&
      Ecdsa.verify P (natOfBytes highLowDigest) highLowR (groupOrder - highLowS)
  | none => false
-- A wrong digest fails.
#guard !Ecdsa.verifyEncoded false highLowKey highS (sha256 (hex "00"))
-- A digest that is not 32 bytes fails.
#guard !Ecdsa.verifyEncoded false highLowKey highS (highLowDigest ++ [0])

/-! ## BIP66 boundary encodings -/

/-- A hand-built encoding, its expected BIP66 verdict, and its expected lax
parse. -/
def bip66Cases : List (String × Bool × Option (Nat × Nat)) := [
  -- smallest strict signature: r = s = 1 (8 DER bytes, 9 with sighash)
  ("3006020101020101", true, some (1, 1)),
  -- a zero byte padding an r whose next byte has the sign bit clear
  ("300702020001020101", false, some (1, 1)),
  -- r = 0x81 without padding: negative in DER, unsigned to the lax parser
  ("3006020181020101", false, some (0x81, 1)),
  -- r = 0x81 with its required zero pad
  ("300702020081020101", true, some (0x81, 1)),
  -- r = 0 as the single byte 00 is strict (verification then rejects it)
  ("3006020100020101", true, some (0, 1)),
  -- zero-length r
  ("30050200020101", false, some (0, 1)),
  -- total length one too large
  ("3007020101020101", false, some (1, 1)),
  -- one trailing byte after s
  ("300602010102010100", false, some (1, 1)),
  -- s tag is not 0x02
  ("3006020101030101", false, none),
  -- empty
  ("", false, none),
  -- 72 DER bytes (73 with sighash), the BIP66 maximum: a 65-byte r; strict,
  -- but r overflows, so the lax parser yields (0, 0)
  ("30460241" ++ "01" ++ String.ofList (List.replicate 128 '0') ++ "020101", true, some (0, 0)),
  -- 73 DER bytes: one too many for BIP66
  ("30470242" ++ "01" ++ String.ofList (List.replicate 130 '0') ++ "020101", false, some (0, 0))
]

#guard bip66Cases.all fun (s, strict, lax) =>
  Der.isStrict (hex s) == strict && Der.parseLax (hex s) == lax &&
    Der.isValidSignatureEncoding (hex s ++ [0x01]) == strict &&
    Der.isValidSignatureEncoding (hex s ++ [0x81]) == strict
#guard (hex ("30460241" ++ "01" ++ String.ofList (List.replicate 128 '0') ++ "020101")).length == 72
#guard Der.parseStrict (hex ("30460241" ++ "01" ++ String.ofList (List.replicate 128 '0') ++
  "020101")) == some (256 ^ 64, 1)

end Tests.Ecdsa
