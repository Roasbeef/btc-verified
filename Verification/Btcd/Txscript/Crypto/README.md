# The spend path's cryptographic boundary

Decision D10 routes every cryptographic operation of the fork's Script engine
through `txscript/internal/scriptcrypto` (btcd fork, commit f437783). This
directory states what the proofs *assume* about that package, in one place,
and proves the rest of it. The assumptions are hypotheses, never axioms:
the fields of `ScriptCryptoContracts` ([Contracts.lean](Contracts.lean)),
which a theorem takes as one parameter `C`. Every theorem here depends only
on `propext`, `Classical.choice` and `Quot.sound`.

Go bytes are `w8`; the Lean rule's are `UInt8` (`toU8`, `ofU8`). Input slices
are owned at any fraction and given back; array results are returned by
value.

## Trusted contracts

The ten functions whose bodies the snapshot drops (they call btcec, dcrd
secp256k1 or `x/crypto/ripemd160`):

| Go function | Assumed | Lean definition |
| --- | --- | --- |
| `Ripemd160(data)` | returns the 20-byte digest | `Ripemd160.ripemd160` |
| `ECDSAPubKeyParses(pk)` | true exactly when the SEC1 key parses (compressed, uncompressed or hybrid) | `(parseSec1 pk).isSome` |
| `ECDSASignatureParsesBER(sig)` | true exactly when btcec's lax `parseSig` accepts | `(parseSignature false sig).isSome` |
| `ECDSASignatureParsesDER(sig)` | true exactly when btcec's strict `parseSig` accepts | `(parseSignature true sig).isSome` |
| `ecdsaVerify(pk, sig, hash, der)` | for a 32-byte hash: key parses, signature parses, textbook ECDSA accepts `(r, s)` without low-S normalisation | `ecdsaVerify der` (`parseSec1`, `parseSignature`, `Ecdsa.verify`) |
| `SchnorrPubKeyParse(pk)` | returns nil exactly when the x-only key lifts; else some non-nil error | `(parseXOnly pk).isSome` |
| `SchnorrSignatureParse(sig)` | returns nil exactly when 64 bytes, `r < p`, `s < n`; else some non-nil error | `schnorrSigParses` |
| `SchnorrVerify(pk, sig, hash)` | true exactly when `len(hash) = 32` and BIP340 verification accepts | `Schnorr.verify pk hash sig` |
| `TaprootOutputKey(k, root)` | key error (≠ `ErrTapTweakOutOfRange`) if `k` does not lift; `ErrTapTweakOutOfRange` if `t ≥ n`; else `bytes(x(P + t⋅G))`, `y` odd, nil; 32 zero bytes, even, nil at infinity | `parseXOnly`, `tapTweak`, `outputKeyOfPoint` (relation to `tweakPubKey`: `tweakPubKey_eq_some_iff`) |
| `taprootOutputKeyFromTweak(k, t)` | as `TaprootOutputKey` with the tweak given, range check first | same, with `natOfBytes t` |

`ErrTapTweakOutOfRange` is the value the package variable holds, taken from
its address in the precondition. `parseSignature`, `ecdsaVerify`,
`schnorrSigParses` and `outputKeyOfPoint` transcribe the Go doc comments
([Spec.lean](Spec.lean)); the fork's own test `specECDSASig` states the same
parser conditions.

Four functions outside `scriptcrypto` that the present bodies call:

| Go function | Assumed | Lean definition | Why assumed |
| --- | --- | --- | --- |
| `crypto/sha256.Sum256` | returns SHA-256 | `Sha256.sha256` | Perennial's trusted primitive is the opaque `sha256Hash`; the contract identifies it with FIPS 180-4 |
| `crypto/sha1.Sum` | returns SHA-1 | `Sha1.sha1` | Perennial proves it against its own `crypto.sha1.sha1` with `fips140` off; equality of the two pure SHA-1 definitions is not yet proved |
| `chainhash.DoubleHashH` | returns SHA-256d | `Sha256.sha256d` | body missing from the snapshot (`CHAINHASH_DECLS` omits it) |
| `chainhash.TaggedHash` | returns a fresh pointer to the BIP340 tagged hash of the tag and the concatenated messages | `taggedHashBytes` | calls `sha256.New` and `hash.Hash`, which Perennial does not translate, and the `precomputedTags` cache |

Perennial's proofs of `crypto/sha256` and `crypto/sha1` are not built in the
shared package directory, so these contracts restate them rather than import
them.

## Proved triples

The nine bodies the snapshot keeps, each with an explicit `FuncUnfold`:

| Function | Theorem | Result |
| --- | --- | --- |
| `ScalarBelowOrder` | `wpScalarBelowOrder` ([Scalar.lean](Scalar.lean)) | `scalarBelowOrder b`: 32 bytes and `natOfBytes b < n`; needs the initialized `groupOrder` variable |
| `Sha256` | `wpSha256` ([Hashes.lean](Hashes.lean)) | `Sha256.sha256` |
| `Sha1` | `wpSha1` | `Sha1.sha1` |
| `Hash256` | `wpHash256` | `Sha256.sha256d` |
| `Hash160` | `wpHash160` | `Hash160.hash160`, via `Sum256` and `Ripemd160` on the slice of the local digest |
| `TaggedHash` | `wpTaggedHash`, `wpTaggedHash_string` | `taggedHashBytes`; `Secp256k1.taggedHash` for a `String` tag |
| `TapTweakHash` | `wpTapTweakHash` | `Taproot.tapTweak`; needs `TagTapTweak` initialized and lengths summing below `2 ^ 63` |
| `ECDSAVerifyBER` | `wpECDSAVerifyBER`, `wpECDSAVerifyBER_verifyEncoded` ([Ecdsa.lean](Ecdsa.lean)) | `ecdsaVerify false`; `Ecdsa.verifyEncoded false` on BIP66-strict signatures |
| `ECDSAVerifyDER` | `wpECDSAVerifyDER`, `wpECDSAVerifyDER_verifyEncoded` | `ecdsaVerify true`; `Ecdsa.verifyEncoded true` on BIP66-strict signatures |

From the engine, the BIP62 low-S test: `isHighS` (`wpIsHighS`,
[HighS.lean](HighS.lean)) returns whether `⌊n / 2⌋ < natOfBytes s` for an
`s` of any length, owned read-only, given the initialized `halfOrder`
variable. The tap hash helpers `tapLeafHash` and `tapBranchHash` are not yet
proved: they go through `bytes.Buffer`, `wire.WriteVarBytes` and
`bytes.Compare`, whose Perennial proofs are not built here.

The `_verifyEncoded` forms take the group-law fact `VerifyNegSInvariant`
(ECDSA accepts `(r, s)` exactly when it accepts `(r, n - s)`) as a
hypothesis; it needs the group axioms and `n⋅P = O`, which `BtcVerified` does
not prove yet.

## Findings

Places where the documented Go behaviour and the Lean rule disagree. The
contracts follow the Go; `Spec.lean` proves where the two meet.

* **F1, BER long-form lengths.** btcd's BER parser reads only short-form
  lengths; Core's lax parser `Der.parseLax` accepts long forms.
  `30 81 06 02 01 01 02 01 01`: Lean `(1, 1)`, Go rejects
  (`parseLax_longForm`, `parseSignature_longForm`). An integer length byte
  `≥ 0x80` is likewise a length to btcd and a long-form prefix to Core.
  Only without `ScriptVerifyDERSignatures`.
* **F2, BER sequence length.** btcd requires the integers to end exactly at
  `sig[1] + 2`; Core ignores the sequence length and anything after `s`.
  `30 07 02 01 01 02 01 01 00`: Lean `(1, 1)`, Go rejects
  (`parseLax_seqLength`, `parseSignature_seqLength`). Only without
  `ScriptVerifyDERSignatures`. When `r` is the x-coordinate of a curve point,
  key recovery gives a key under which `(r, s)` verifies, so on such inputs
  the verdicts differ, for F1 as well.
* **F3, DER trailing bytes.** btcd's DER parser ignores bytes after
  `sig[1] + 2`; BIP66 rejects them. `30 06 02 01 01 02 01 01 00`: Go
  `(1, 1)`, `Der.isStrict` false (`parseSignature_der_trailing`,
  `isStrict_trailing`). The engine's `checkSignatureEncoding` rejects such a
  signature first under the strict flags, so `ECDSAVerifyDER` equals
  `verifyEncoded true` only on `isStrict` inputs, which is what the theorem
  states.
* **F4, low-S normalisation.** Go verifies `s` as given; the Lean rule
  normalises to `min(s, n - s)` first. Equal given `VerifyNegSInvariant`
  (`ecdsaVerify_eq_verifyEncoded_of_isStrict`); a proof obligation, not a
  behavioural difference.
* **F5, taproot tweak at infinity.** If `P + t⋅G = O`, Go returns 32 zero
  bytes, even `y`, nil; `Taproot.tweakPubKey` returns `none`. The engine
  then compares zeros with the witness program instead of failing. Reaching
  it needs `t = -log(P)` with `t` the TapTweak hash of `P`; no concrete input
  is known (`outputKeyOfPoint_infinity`, `tweakPubKey_eq_some_iff`).
* **F6, ECDSA hash length.** For a hash that is not 32 bytes dcrd's
  `SetByteSlice` reads the first `min(len, 32)` bytes; `verifyEncoded`
  rejects. The contract assumes a 32-byte hash, which the engine always
  passes.
* **F7, Schnorr message length.** Go rejects a message that is not 32 bytes;
  `Schnorr.verify` (BIP340, 2022 revision) accepts any length. The contract
  states the Go (`len(hash) == 32 &&`); the engine always passes 32 bytes.
* **F8, snapshot gap.** `chainhash.DoubleHashH` has no body in the
  snapshot, although `scriptcrypto.Hash256` calls it, so it is a contract
  here; adding it to `CHAINHASH_DECLS` would make it provable from
  `Sum256Contract`.

Not findings, but recorded: btcd's parsers reject `r` or `s` outside
`[1, n - 1]` where Core's map them to `(0, 0)`; the engine treats a parse
failure as a failed signature, so the verdict is the same. "Is a square
mod p" (Go) and the candidate-root test (Lean `liftX`) coincide because `p`
is a prime `≡ 3 (mod 4)`; primality is an open obligation in
`Secp256k1.Field`.

## Theorems for `ScriptAudit.lean`

`Perennial.TxscriptCrypto.`: `wpScalarBelowOrder`, `wpSha256`, `wpSha1`,
`wpHash256`, `wpHash160`, `wpTaggedHash`, `wpTaggedHash_string`,
`wpTapTweakHash`, `wpECDSAVerifyBER`, `wpECDSAVerifyDER`,
`wpECDSAVerifyBER_verifyEncoded`, `wpECDSAVerifyDER_verifyEncoded`,
`wpIsHighS`.

`BtcVerified.Btcd.ScriptCrypto.`: `parseSignature_of_isStrict`,
`ecdsaVerify_eq_verifyEncoded_of_isStrict`, `tweakPubKey_eq_some_iff`,
`schnorrSigParses_of_verify`, `parseXOnly_isSome_of_verify`,
`natOfBytes_lt_iff_of_getElem?`, `groupOrderBytes_eq`, `halfOrderBytes_eq`,
`natOfBytes_drop_of_zero_prefix`, and the finding
witnesses `parseLax_longForm`, `parseSignature_longForm`,
`parseLax_seqLength`, `parseSignature_seqLength`,
`parseSignature_der_trailing`, `isStrict_trailing`,
`outputKeyOfPoint_infinity`.
