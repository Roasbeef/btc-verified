# The spend path's cryptographic boundary

Decision D10 routes every cryptographic operation of the fork's Script engine
through `txscript/internal/scriptcrypto` (btcd fork, commit c0e786e). This
directory states what the proofs *assume* about that package, in one place,
and proves the rest of it. The assumptions are hypotheses, never axioms:
the fields of `ScriptCryptoContracts` ([Contracts.lean](Contracts.lean)),
which a theorem takes as one parameter `C`. Every theorem here depends only
on `propext`, `Classical.choice` and `Quot.sound`.

Go bytes are `w8`; the Lean rule's are `UInt8` (`toU8`, `ofU8`). Input slices
are owned at any fraction and given back; array results are returned by
value. Finding numbers below are those of the
[findings register](../../findings.md).

## Trusted contracts

The eight functions whose bodies the snapshot drops (they call btcec, dcrd
secp256k1 or `x/crypto/ripemd160`):

| Go function | Assumed | Lean definition |
| --- | --- | --- |
| `Ripemd160(data)` | returns the 20-byte digest | `Ripemd160.ripemd160` |
| `ECDSAPubKeyParses(pk)` | true exactly when the SEC1 key parses (compressed, uncompressed or hybrid) | `(parseSec1 pk).isSome` |
| `ECDSAVerifyRS(pk, hash, r, s)` | for a 32-byte hash and `r`, `s` in `[1, n - 1]`: the key parses and textbook ECDSA accepts `(r, s)`, `s` as given | `ecdsaVerifyRS` (`parseSec1`, `Ecdsa.verify`) |
| `SchnorrPubKeyParse(pk)` | returns nil exactly when the x-only key lifts; else some non-nil error | `(parseXOnly pk).isSome` |
| `SchnorrSignatureParse(sig)` | returns nil exactly when 64 bytes, `r < p`, `s < n`; else some non-nil error | `schnorrSigParses` |
| `SchnorrVerify(pk, sig, hash)` | true exactly when `len(hash) = 32` and BIP340 verification accepts | `Schnorr.verify pk hash sig` |
| `TaprootOutputKey(k, root)` | key error (neither package error) if `k` does not lift; `ErrTapTweakOutOfRange` if `t ≥ n`; `ErrTapTweakInfinity` if `P + t⋅G = O`; else `bytes(x(P + t⋅G))`, `y` odd, nil | `parseXOnly`, `tapTweak`, `outputKeyOfPoint` (`TweakOutcome`; relation to `tweakPubKey`: `tweakOutcome_iff_tweakPubKey`) |
| `taprootOutputKeyFromTweak(k, t)` | as `TaprootOutputKey` with the tweak given, range check first | same, with `natOfBytes t` |

The two taproot errors are the values the package variables hold, taken from
their addresses in the precondition.

Three functions outside `scriptcrypto` that the present bodies call:

| Go function | Assumed | Lean definition | Why assumed |
| --- | --- | --- | --- |
| `crypto/sha256.Sum256` | returns SHA-256 | `Sha256.sha256` | Perennial's trusted primitive is the opaque `sha256Hash`; the contract identifies it with FIPS 180-4 |
| `crypto/sha1.Sum` | returns SHA-1 | `Sha1.sha1` | Perennial proves it against its own `crypto.sha1.sha1` with `fips140` off; equality of the two pure SHA-1 definitions is not yet proved |
| `chainhash.TaggedHash` | returns a fresh pointer to the BIP340 tagged hash of the tag and the concatenated messages | `taggedHashBytes` | calls `sha256.New` and `hash.Hash`, which Perennial does not translate, and the `precomputedTags` cache |

Perennial's proofs of `crypto/sha256` and `crypto/sha1` are not built in the
shared package directory, so these contracts restate them rather than import
them.

Until the snapshot at c0e786e the trusted set also held btcec's two ECDSA
signature parsers, the ECDSA verifier with btcec's parsing, and
`chainhash.DoubleHashH` (whose body the snapshot then omitted). The parsers
are replaced by the proved `parseDERLax`; `DoubleHashH` is proved below.

## Proved triples

The bodies the snapshot keeps, each with an explicit `FuncUnfold`:

| Function | Theorem | Result |
| --- | --- | --- |
| `parseDERLax` | `wpParseDERLax` ([LaxDer.lean](LaxDer.lean)) | `laxSignatureOf (Der.parseLax input)`: exactly Core's lax parser, for every input |
| `ScalarBelowOrder` | `wpScalarBelowOrder` ([Scalar.lean](Scalar.lean)) | `scalarBelowOrder b`: 32 bytes and `natOfBytes b < n`; needs the initialized `groupOrder` variable |
| `ScalarInRange` | `wpScalarInRange` ([ScalarRange.lean](ScalarRange.lean)) | `scalarInRange b`: 32 bytes and `1 ≤ natOfBytes b < n` |
| `normalizeS` | `wpNormalizeS` ([NormalizeS.lean](NormalizeS.lean)) | the 32 bytes of `Ecdsa.normalizeS (natOfBytes s)`, for a 32-byte `s < n`; needs `halfOrder` and `groupOrder` |
| `ECDSASignatureParses` | `wpECDSASignatureParses` ([Ecdsa.lean](Ecdsa.lean)) | `ecdsaSignatureParses`: the lax parse succeeds with both values nonzero |
| `ECDSAVerify` | `wpECDSAVerify` | `Ecdsa.verifyEncoded false pk sig hash` for a 32-byte hash, from the `ECDSAVerifyRS` contract alone |
| `chainhash.DoubleHashH` | `wpDoubleHashH` ([Hashes.lean](Hashes.lean)) | `Sha256.sha256d`, from `Sum256Contract` |
| `Sha256` | `wpSha256` | `Sha256.sha256` |
| `Sha1` | `wpSha1` | `Sha1.sha1` |
| `Hash256` | `wpHash256` | `Sha256.sha256d` |
| `Hash160` | `wpHash160` | `Hash160.hash160`, via `Sum256` and `Ripemd160` on the slice of the local digest |
| `TaggedHash` | `wpTaggedHash`, `wpTaggedHash_string` | `taggedHashBytes`; `Secp256k1.taggedHash` for a `String` tag |
| `TapTweakHash` | `wpTapTweakHash` | `Taproot.tapTweak`; needs `TagTapTweak` initialized and lengths summing below `2 ^ 63` |

From the engine, the BIP62 low-S test: `isHighS` (`wpIsHighS`,
[HighS.lean](HighS.lean)) returns whether `⌊n / 2⌋ < natOfBytes s` for an
`s` of any length, owned read-only, given the initialized `halfOrder`
variable. The tap hash helpers `tapLeafHash` and `tapBranchHash` are not yet
proved: they go through `bytes.Buffer`, `wire.WriteVarBytes` and
`bytes.Compare`, whose Perennial proofs are not built here.

`wpECDSAVerify` needs no group-law hypothesis: the Go normalises `s` to the
low half itself (`normalizeS`) before the trusted leaf, as Core does, so the
earlier hypothesis `VerifyNegSInvariant` is gone.

## Findings

Status on the Lean side, by register number:

* **3, 4 (pre-BIP66 parsing).** Every signature goes through `parseDERLax`,
  a port of Bitcoin Core's `ecdsa_signature_parse_der_lax` (fork commit
  `d423ffd`), proved equal to `Der.parseLax` (`wpParseDERLax`).
* **5 (strict DER).** The strict path is the engine's BIP66 check in front of
  the same parser, as in Core.
* **6 (tweaked key at infinity).** The contracts state the fork's
  `ErrTapTweakInfinity`, per BIP341 (fork commit `ccd09aa`); the nil-error
  outcome is exactly `tweakPubKey` succeeding (`tweakOutcome_iff_tweakPubKey`).
* **7 (low-S normalisation).** Closed: `wpECDSAVerify` returns
  `Ecdsa.verifyEncoded false` without `VerifyNegSInvariant`.
* **8 (length preconditions).** `ECDSAVerifyRS` and `wpECDSAVerify` assume a
  32-byte hash; the Schnorr contract states the Go's length test. The engine
  always passes 32 bytes.

Also recorded: "is a square mod p" (Go) and the candidate-root test (Lean
`liftX`) coincide because `p` is a prime `≡ 3 (mod 4)`; primality is an open
obligation in `Secp256k1.Field`.

## Theorems for `ScriptAudit.lean`

`Perennial.TxscriptCrypto.`: `wpParseDERLax`, `wpScalarBelowOrder`,
`wpScalarInRange`, `wpNormalizeS`, `wpECDSASignatureParses`,
`wpECDSAVerify`, `wpDoubleHashH`, `wpSha256`, `wpSha1`, `wpHash256`,
`wpHash160`, `wpTaggedHash`, `wpTaggedHash_string`, `wpTapTweakHash`,
`wpIsHighS`, `tweakOutcome_iff_tweakPubKey`.

`BtcVerified.Btcd.ScriptCrypto.`: `verifyEncoded_false_eq`,
`ecdsaSignatureParses_eq`, `laxValues_eq_of_digits`,
`tweakPubKey_eq_some_iff`, `schnorrSigParses_of_verify`,
`parseXOnly_isSome_of_verify`, `natOfBytes_lt_iff_of_getElem?`,
`groupOrderBytes_eq`, `halfOrderBytes_eq`, `natOfBytes_drop_of_zero_prefix`.
