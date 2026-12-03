# The spend path's cryptographic boundary

Decision D10 routes every cryptographic operation of the fork's Script engine
through `txscript/internal/scriptcrypto` (btcd fork, commit c15308e). This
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

The seven functions whose bodies the txscript snapshot drops (they call btcec
or dcrd secp256k1). `Ripemd160`, the eighth until `x/crypto/ripemd160` was
added to the translation, is proved ([Hash leaves](#hash-leaves)).
None of the seven is assumed any more: each is proved from the secp256k1/v4
and btcec code below it, given contracts for the field, scalar and group
operations ([secp256k1 leaves](#secp256k1-leaves),
[Secp/README.md](Secp/README.md)). The table gives what each is proved to
return.

| Go function | Assumed | Lean definition |
| --- | --- | --- |
| `ECDSAPubKeyParses(pk)` | proved (`ScriptCryptoContracts.ecdsaPubKeyParses`, from the key parser contract in `secpEcdsa`): true exactly when the SEC1 key parses (compressed, uncompressed or hybrid) | `(parseSec1 pk).isSome` |
| `ECDSAVerifyRS(pk, hash, r, s)` | proved (`ScriptCryptoContracts.ecdsaVerifyRS`, from the field `secpEcdsa`): for a 32-byte hash and `r`, `s` in `[1, n - 1]`, the key parses and textbook ECDSA accepts `(r, s)`, `s` as given | `ecdsaVerifyRS` (`parseSec1`, `Ecdsa.verify`) |
| `SchnorrPubKeyParse(pk)` | proved (`ScriptCryptoContracts.schnorrPubKeyParse`): returns nil exactly when the x-only key lifts; else some non-nil error | `(parseXOnly pk).isSome` |
| `SchnorrSignatureParse(sig)` | proved (`ScriptCryptoContracts.schnorrSignatureParse`): returns nil exactly when 64 bytes, `r < p`, `s < n`; else some non-nil error | `schnorrSigParses` |
| `SchnorrVerify(pk, sig, hash)` | proved (`ScriptCryptoContracts.schnorrVerify`): true exactly when `len(hash) = 32` and BIP340 verification accepts | `Schnorr.verify pk hash sig` |
| `TaprootOutputKey(k, root)` | proved (`ScriptCryptoContracts.taprootOutputKey`, from `secpTaproot` with the other two): for a root shorter than `2^63 - 32` bytes (finding 31), a non-nil error if `k` does not lift (finding 32); `ErrTapTweakOutOfRange` if `t ≥ n`; `ErrTapTweakInfinity` if `P + t⋅G = O`; else `bytes(x(P + t⋅G))`, `y` odd, nil | `parseXOnly`, `tapTweak`, `outputKeyOfPoint` (`TweakOutcome`; relation to `tweakPubKey`: `tweakOutcome_iff_tweakPubKey`) |
| `taprootOutputKeyFromTweak(k, t)` | proved (`ScriptCryptoContracts.taprootOutputKeyFromTweak`): as `TaprootOutputKey` with the tweak given, range check first | same, with `natOfBytes t` |

The two taproot errors are the values the package variables hold, taken from
their addresses in the precondition.

Functions outside `scriptcrypto` that the present bodies call:

| Go function | Assumed | Lean definition | Why assumed |
| --- | --- | --- | --- |
| `crypto/sha256.Sum256` | returns SHA-256 | `Sha256.sha256` | Perennial's trusted primitive is the opaque `sha256Hash`; the contract identifies it with FIPS 180-4. Proved from Go's generic SHA-256 under named hypotheses, which replace it ([SHA-256](#sha-256)) |
| `chainhash.TaggedHash` | returns a fresh pointer to the BIP340 tagged hash of the tag and the concatenated messages | `taggedHashBytes` | Proved from the translated bodies of `TaggedHash` and `NewHash` and Go's generic SHA-256, given that the `precomputedTags` cache holds SHA-256 hashes, which the translated package initialisation is proved to establish ([SHA-256](#sha-256)) |
`crypto/internal/fips140only.Enforced` is no longer assumed to return
`false`. [Fips140.lean](Hash/Fips140.lean) proves it from Perennial's
translations of `crypto/internal/fips140only` and `crypto/fips140`
(`wpFips140OnlyEnforced_false`, `fips140OnlyOffContract_of`), given two
facts, fields of `ScriptCryptoResidual`:

* `godebugFips140NotOnly : GodebugFips140NotOnly`, the one fact about the
  process environment: the run's `fips140` GODEBUG setting,
  `crypto.fips140.godebugFips140` (Perennial's opaque value for the text of
  the last `fips140=` entry of the `GODEBUG` variable, else the binary's
  default GODEBUG, without a `#`-pattern), is not `only`. Perennial's own
  premise `GodebugFips140Off` (unset or `off`) implies it
  (`godebugFips140NotOnly_of_off`).
* `fips140Enabled : ⊢ Fips140EnabledInit`, package state: `crypto/fips140`'s
  variable `enabled` holds, read-only, a Boolean that is `true` only if the
  setting is `only`. `wpFips140EnabledInit` proves that the variable's
  initialiser (`var enabled = godebug.New("fips140").Value() == "only"`, in
  Perennial's trusted model) leaves it so; `enabled` is unexported and has no
  other write in Go 1.26.11, and `internal/godebugs` lists the setting as
  immutable. What stays trusted is that the runtime runs that initialiser
  before the spend path, as for the other package variables.

`crypto/sha1.Sum` is no longer assumed: it is proved from Go source
([Hash leaves](#hash-leaves)), given `Enforced` returning `false` (from the
two facts above) and the code assumptions `crypto.sha1.Assumptions`
(structure field `sha1Code`, which contains the `FuncUnfold` assumptions of
both `Enforced` bodies). `Ripemd160` is proved given the package
initialisation of `x/crypto/ripemd160`'s four tables `_n`, `_r`, `n_`, `r_`
(`ripemd160Tables`: read-only points-to facts with the values of their
initialisers) and the code assumptions (`ripemd160Code`). The tables'
initialisation is itself proved from the Go source: the generator copies
their initialiser expressions into ripemd160's `spendPathVarsInit`, part of
`TxscriptInit.spendPathInit`, and `wpSpendPathInit` leaves them in
`SpendPathGlobals` ([package initialisation](../Init/README.md)).
`ExecHyps` therefore takes `ScriptCryptoResidual`, the structure without
`ripemd160Tables`, and builds `ScriptCryptoContracts` with the tables from
`ExecHyps.globals` (`ExecHyps.crypto`).

Perennial's `crypto/sha256` is an opaque primitive, so the contract
`Sum256Contract` restates its specification with the identification
`sha256Hash = Sha256.sha256`. `sum256Contract_of` now proves the contract from
Go's generic SHA-256 under the hypotheses listed in [SHA-256](#sha-256), so a
caller can trade the identification for those hypotheses.

Until the snapshot at c15308e the trusted set also held btcec's two ECDSA
signature parsers, the ECDSA verifier with btcec's parsing, and
`chainhash.DoubleHashH` (whose body the snapshot then omitted). The parsers
are replaced by the proved `parseDERLax`; `DoubleHashH` is proved below.

## Hash leaves

[`Hash/`](Hash/) proves hash functions from Go source against the Lean hash
definitions of [`BtcLean/Crypto/`](../../../../BtcLean/Crypto/README.md).
[`Hash/Audit.lean`](Hash/Audit.lean) checks their axioms.

**`crypto/sha1.Sum` is `BtcLean.Sha1.sha1`.** `sha1SumContract_of`
([Hash/Sha1.lean](Hash/Sha1.lean)) proves `Sha1SumContract` and
`ScriptCryptoContracts.sha1Sum` derives it from the structure's fields:

* Perennial's proof of `crypto/sha1` (`blockGeneric`, `block`, `Reset`,
  `Write`, `checkSum`, `Sum`) against its own pure `crypto.sha1.sha1` is not
  built in the shared package directory. It is copied
  ([Sha1Block.lean](Hash/Sha1Block.lean),
  [Sha1Digest.lean](Hash/Sha1Digest.lean), [Sha1Base.lean](Hash/Sha1Base.lean),
  [Sha1Pure.lean](Hash/Sha1Pure.lean)), with Perennial's `isPkgInit`
  preconditions dropped and the `GodebugFips140Off` premise replaced by the
  specification of `Enforced` returning `false`, which
  [Fips140.lean](Hash/Fips140.lean) proves from `GodebugFips140NotOnly` and
  `Fips140EnabledInit`. The four standard-library
  leaves it calls (`math/bits.RotateLeft32`, `internal/byteorder.BEPutUint32`
  and `BEPutUint64`, `crypto/internal/boring.Unreachable`) are re-proved in
  [GoStd.lean](Hash/GoStd.lean).
* `Sha1Bridge.sha1_bv` ([Sha1Equiv.lean](Hash/Sha1Equiv.lean)) proves the two
  pure definitions equal on every byte string: padding, word packing, the
  80-word schedule, each round, the compression, the fold over blocks and
  the digest bytes.

The theorem is about the portable Go implementation as Goose translates it:
the standard library is translated with the `purego` build tag, so `block`
is `blockGeneric` (`sha1block.go`). On amd64, arm64 and other architectures
with an assembly block function, a binary built without `purego` links that
instead; the binary rung, not this one, would cover it.

**`scriptcrypto.Ripemd160` is `BtcLean.Ripemd160.ripemd160`.**
`ripemd160Contract_of` ([Hash/Ripemd160.lean](Hash/Ripemd160.lean)) proves
`Ripemd160Contract`, and `ScriptCryptoContracts.ripemd160` derives it from
the structure's fields. The generator translates every top-level declaration
of `golang.org/x/crypto/ripemd160` (v0.57.0, `ripemd160.go` and
`ripemd160block.go`) into `TxscriptGoose/Ripemd160.lean`; the package's
`init` (registration with `crypto`) and Goose's `initialize'` are dropped, so
the wrapper `Ripemd160` (`New`, `Write`, `Sum(out[:0])`) keeps its body.

* `RipeGo.wpBlock` ([Ripemd160Block.lean](Hash/Ripemd160Block.lean)):
  `_Block(md, p)` compresses `p`'s full blocks into `md.s` and returns their
  length; the five step loops share one iteration proof.
* `RipeGo.wpReset`, `wpNew`, `wpWrite`, `wpSum`
  ([Ripemd160Digest.lean](Hash/Ripemd160Digest.lean)): the buffer, the block
  compression, the padding and the 64-bit little-endian length, and the
  little-endian digest written into the caller's array by `append` within
  the slice's capacity. The wrapper's calls go through the `hash.Hash`
  interface value `New` returns.
* `Ripe.ripemd160_bv` ([Ripemd160Pure.lean](Hash/Ripemd160Pure.lean)):
  RIPEMD-160 written over Go words in the shape of the Go code equals
  `BtcLean.Ripemd160.ripemd160` on every byte string; `Ripe.goTables_eq`
  checks the four Go tables, as written in `ripemd160block.go`, against
  BtcLean's.

`x/crypto/ripemd160` has a single, portable Go implementation (no assembly),
so this theorem covers the code a build links, as Goose translates it.

**HASH160, and what remains.** `wpHash160` composes `Sum256Contract` with
`C.ripemd160`, now a theorem, so HASH160 rests only on the SHA-256 contract,
which is proved below under named hypotheses.

### SHA-256

**`crypto/sha256.Sum256` is `BtcLean.Sha256.sha256`.** Perennial models
`Sum256` as an opaque primitive (`sha256Hash`) and translates nothing else of
`crypto/sha256`. `generate_sha256.py` translates Go 1.26.11's generic SHA-256
with Goose and the `purego` build tag into
[`Hash/Sha256Goose.lean`](Hash/Sha256Goose.lean): of
`crypto/internal/fips140/sha256` the `Digest` type, its constants, `_K`,
`New`, `Reset`, `Write`, `Sum`, `checkSum`, `block` (`sha256block_noasm.go`)
and `blockGeneric`; of `crypto/internal/fips140deps/byteorder` the two
`BEPut` functions; of `crypto/sha256` the bodies of `New` and `Sum256`, put in
the namespace `crypto.sha256.generic` because Perennial's model already
defines `crypto.sha256.Sum256.impl`. The Go files are translated as they are
in the toolchain; nothing is vendored or edited. One function is added through
a Goose overlay: `spendPathVarsInit`, the statement `_K = <initialiser>` with
the literal copied verbatim, with `spendPathAlloc`, the allocation of `_K`
copied from Goose's `initialize'`. `crypto/internal/fips140` is
rejected by Goose (two `go:linkname` declarations without a body), so the
module declares only the name of `RecordApproved`. The proofgen instances of
`Digest` are in [`Hash/Sha256GooseProof.lean`](Hash/Sha256GooseProof.lean).

* `S256Go.wpBlockGeneric`, `wpBlock` ([Sha256Block.lean](Hash/Sha256Block.lean)):
  `blockGeneric(dig, p)` leaves `S256.compressAll h p` in `dig.h`: one
  loop of 64 rounds per block, which computes the schedule into `w` as it
  goes and reads the round constants from `_K`.
* `S256Go.wpReset`, `wpNew`, `wpWrite`, `wpCheckSum`, `wpSum`, `wpSumNil`,
  `wpSumInto` ([Sha256Digest.lean](Hash/Sha256Digest.lean)): the buffer,
  the 64 KiB pieces `Write` hands to `block`, the padding and the 64-bit
  big-endian length, and the eight big-endian words of the digest. `wpSum`
  states `Sum(in)` as `append(in, digest...)` for any `in`; `wpSumNil` and
  `wpSumInto` are its uses with `nil` and with `out[:0]` of a 32-byte array.
* `S256Go.wpHashNew`, `wpSum256`, `sum256Contract_of`
  ([Sha256.lean](Hash/Sha256.lean)): `crypto/sha256.New` and `Sum256`
  through the `hash.Hash` value, and `Sum256Contract`.
* `Sha256Bridge.sha256_bv` ([Sha256Equiv.lean](Hash/Sha256Equiv.lean)): the
  Go-shaped `S256.sha256` ([Sha256Pure.lean](Hash/Sha256Pure.lean)) equals
  `BtcLean.Sha256.sha256` on every byte string; `roundConstants_bv` checks
  Go's `_K` against BtcLean's constants.

The digest object of the sighash contracts is also proved, with the concrete
state `sha256Digest ii bs` in place of the abstract `digest`:
`sha256NewContract_of` gives `Sha256NewContract`, `digestSumNilContract_of`
gives `DigestSumNilContract`, and `digestWriteSpec`, `wpDigestReset` and
`wpDigestSum` give `Write`, `Reset` and `Sum` through the `hash.Hash` value
for a caller such as `chainhash.DoubleHashRaw`.
`ScriptCryptoSha256.residual` builds `ScriptCryptoResidual` (what
`ExecHyps.cryptoStd` takes) and `ScriptCryptoSha256.contracts` builds
`ScriptCryptoContracts`, each with `sum256` and `chainhashTaggedHash`
derived ([Sha256Contracts.lean](Hash/Sha256Contracts.lean)), from
`ScriptCryptoSha256` and the two package-state facts `sha256K` and
`precomputedTagsSha256`. `ExecHyps` takes `ScriptCryptoSha256` (field
`cryptoSha`) and the package state from `globals`, and builds the digest
object of the sighash contracts from them (`ExecHyps.sighashStd`).

What these theorems assume instead of the contract, each a hypothesis:

* `GenericSha256Executed`: the generic implementation is the one executed.
  The program's `crypto/sha256.Sum256` and `crypto/sha256.New` are Go's
  bodies (with the `boring.Enabled` branch not taken; Goose evaluates the
  constant, `false` without the `boringcrypto` experiment), not Perennial's
  primitive, and `crypto/internal/fips140/sha256.block` is
  `sha256block_noasm.go`'s, which calls `blockGeneric`. A build without
  `purego` on amd64, arm64, 386, loong64, ppc64, ppc64le, riscv64 or s390x
  links a `block` that can call assembly; in the Go 1.26.11 sources read for
  this change, amd64's `block` calls `blockSHANI` or `blockAVX2` when the CPU
  has those features and `blockGeneric` otherwise, and arm64's, ppc64x's
  and s390x's choose likewise; on 386, loong64 and riscv64 it is assembly. Which body runs is decided by the build
  tags and, where there is a fallback, by package variables set from CPU
  features, neither of which the translation models (finding 38).
* `RecordApprovedSpec`: `crypto/internal/fips140.RecordApproved()`, the
  FIPS 140 service indicator `Sum` sets, returns and touches no memory the
  proof owns.
* `⊢ sha256K`: the package variable `_K` holds its initialiser's values.
  This is package state, established like the RIPEMD-160 tables:
  `TxscriptInit.wpSha256VarsInit` ([HashInit.lean](../Init/HashInit.lean))
  proves that the translated store leaves `_K` holding `S256.goK`, and
  `wpSpendPathInit` puts `sha256K` in `SpendPathGlobals`, from which
  `ExecHyps.sha256K` takes it. `sha256K_eq_roundConstants` states it with
  BtcLean's FIPS 180-4 `Sha256.roundConstants` in place of `S256.goK`
  (finding 37, closed).
* `Sha256Code`: Goose's translation is the code that runs (`FuncUnfold`,
  `MethodUnfold` and type facts).

**`chainhash.TaggedHash` is the BIP340 tagged hash.**
`chainhashTaggedHashContract_of` ([TaggedHash.lean](Hash/TaggedHash.lean))
proves `ChainhashTaggedHashContract` from the translated body of
`TaggedHash`: the lookup of `string(tag)` in the package map
`precomputedTags`, `Sum256(tag)` on a miss, a `sha256.New()` digest written
with the tag hash twice and each message in a range loop, `Sum(nil)` and
`NewHash`. Beside the SHA-256 hypotheses above it uses (finding 39,
closed):

* `precomputedTagsSha256`: the package variable `precomputedTags` holds,
  read-only, a map each of whose entries is the SHA-256 of its key. The
  proof uses only this invariant, so it holds whichever tags the cache
  holds. It is package state: `generate_txscript.py` translates chainhash's
  initialiser of the seven tags and the map literal as `spendPathVarsInit`,
  and `TxscriptInit.wpChainhashVarsInit` proves that the store leaves the
  invariant, each entry computed by `Sum256` and proved by `wpSum256`, so no
  digest is evaluated. `wpSpendPathInit` puts it in `SpendPathGlobals`.
* `NewHashContract`: `chainhash.NewHash` on a 32-byte slice returns a fresh
  `Hash` holding those bytes. `newHashContract_of` proves it from the
  translated bodies of `NewHash` and `Hash.SetBytes` (`wpHashSetBytes`:
  the length check passes, `copy` stores the bytes, the error is nil).

`ScriptCryptoSha256` holds the `FuncUnfold`s of `TaggedHash` and `NewHash`
(the type facts of `chainhash.Hash`, which now include `SetBytes`'s
`MethodUnfold`, come from `secpSchnorr`), and `ScriptCryptoSha256.residual`
derives the contract from it and the two package-state facts.

## secp256k1 leaves

[`Secp/`](Secp/README.md) translates the secp256k1/v4 and btcec/v2 code
under the seven leaves (`generate_secp.py`, a separate snapshot under
`Secp/Goose/`) and works down from the contracts. For `ECDSAVerifyRS`,
`ecdsaVerifyRSContract_of` ([Secp/EcdsaVerifyRS.lean](Secp/EcdsaVerifyRS.lean))
proves `ECDSAVerifyRSContract` from `SecpEcdsaHyps`
([Secp/Hyps.lean](Secp/Hyps.lean)): the translated code of
`scriptcrypto.ECDSAVerifyRS`, btcec's wrappers and dcrd's
`Signature.Verify`, contracts for the field, scalar and group operations
stated over `fieldPrime`, `groupOrder` and `Secp256k1.Point`
([Secp/Arith.lean](Secp/Arith.lean)), `secp256k1.ParsePubKey` as `parseSec1`,
the translated `makeOrderAsFieldVal`, and `CurveFacts` (`Point.add` keeps
points on the curve). The verification algorithm itself (the scalar
inversion, `u₁G + u₂Q`, the infinity test on Jacobian coordinates, and the
`r·Z²` and `(r + n)·Z²` comparisons that stand for `x mod n = r`) is proved.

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
| `Sha1` | `wpSha1` | `Sha1.sha1`, via `C.sha1Sum` (proved) |
| `Hash256` | `wpHash256` | `Sha256.sha256d` |
| `Hash160` | `wpHash160` | `Hash160.hash160`, via `Sum256` and `C.ripemd160` (proved) on the slice of the local digest |
| `TaggedHash` | `wpTaggedHash`, `wpTaggedHash_string` | `taggedHashBytes`; `Secp256k1.taggedHash` for a `String` tag |
| `TapTweakHash` | `wpTapTweakHash` | `Taproot.tapTweak`; needs `TagTapTweak` initialized and lengths summing below `2 ^ 63` |

From the engine, the BIP62 low-S test: `isHighS` (`wpIsHighS`,
[HighS.lean](HighS.lean)) returns whether `⌊n / 2⌋ < natOfBytes s` for an
`s` of any length, owned read-only, given the initialized `halfOrder`
variable. The tap hash helpers `tapLeafHash` and `tapBranchHash` are proved
in [`../Taproot/`](../Taproot/README.md) (`wpTapLeafHash`,
`wpTapBranchHash`).

`wpECDSAVerify` needs no group-law hypothesis: the Go normalises `s` to the
low half itself (`normalizeS`) before the trusted leaf, as Core does, so the
earlier hypothesis `VerifyNegSInvariant` is gone.

## Findings

Status on the Lean side, by register number:

* **3, 4 (pre-BIP66 parsing).** Every signature goes through `parseDERLax`,
  a port of Bitcoin Core's `ecdsa_signature_parse_der_lax` (fork commit
  `06a0fee`), proved equal to `Der.parseLax` (`wpParseDERLax`).
* **5 (strict DER).** The strict path is the engine's BIP66 check in front of
  the same parser, as in Core.
* **6 (tweaked key at infinity).** The contracts state the fork's
  `ErrTapTweakInfinity`, per BIP341 (fork commit `fa77fb7`); the nil-error
  outcome is exactly `tweakPubKey` succeeding (`tweakOutcome_iff_tweakPubKey`).
* **7 (low-S normalisation).** Closed: `wpECDSAVerify` returns
  `Ecdsa.verifyEncoded false` without `VerifyNegSInvariant`.
* **8 (length preconditions).** `ECDSAVerifyRS` and `wpECDSAVerify` assume a
  32-byte hash; the Schnorr contract states the Go's length test. The engine
  always passes 32 bytes.

Also recorded: "is a square mod p" (Go) and the candidate-root test (Lean
`liftX`) coincide because `p` is a prime `≡ 3 (mod 4)`; primality is an open
obligation in `Secp256k1.Field`.

## Discharging the cryptographic contracts: an assessment

`crypto/sha1.Sum`, `Ripemd160` and `crypto/sha256.Sum256` are now proved
([Hash leaves](#hash-leaves)); the rows for them below record the assessment
that preceded the proofs. For
each other contract this section records where
the Go code is, whether Goose can translate it in this workspace, what Lean
specification it would be proved against, and a rough size. The sources were
read from the Go module cache at the versions `txscript/go.mod` names
(`btcec/v2` v2.5.0, `dcrd/dcrec/secp256k1/v4` v4.4.1, `x/crypto` v0.57.0)
and from the Go 1.26.11 toolchain.

| Contract | Go code | Translatable here | Lean specification | Rough size |
| --- | --- | --- | --- | --- |
| `crypto/sha1.Sum` | `crypto/sha1` (`sha1.go`, generic `sha1block.go`; assembly blocks per architecture) | Already translated and built (`Perennial.Code.crypto.sha1`); Perennial proves `Sum` against its own FIPS 180 definition (`Perennial/Proof/crypto/sha1/`, about 2,000 lines, not built in the shared package directory) | `BtcLean.Sha1.sha1` | Copy Perennial's proof as was done for `bytes.Buffer`, and prove the two pure SHA-1 definitions equal; small to medium |
| `Ripemd160` | `x/crypto/ripemd160` (290 lines of plain Go; `math/bits.RotateLeft32`, which Perennial models; `init` registers with `crypto`) | Yes, by adding the package to the generator; its `init` registration would be trusted as Perennial trusts `crypto/sha1`'s | `BtcLean.Ripemd160.ripemd160` | One block function and the padding; medium |
| `SchnorrSignatureParse` | `btcec/v2/schnorr.ParseSignature` over `secp256k1/v4` `FieldVal.SetByteSlice` and `ModNScalar.SetByteSlice` (overflow tests) | Yes (plain Go limb arithmetic) | `schnorrSigParses` | The two overflow tests on 10x26-bit and 8x32-bit limbs; medium |
| `ECDSAPubKeyParses`, `SchnorrPubKeyParse` | `secp256k1/v4` `ParsePubKey`, `DecompressY`, `FieldVal` square root (`field.go`, 1,700 lines, plain Go) | Yes | `parseSec1`, `parseXOnly` (`Secp256k1.PubKey`, `Field`) | Field representation lemmas (limbs to `ZMod p`), the square-root chain; large. The Lean side also needs the primality of `p` (open in `Secp256k1.Field`) |
| crypto/sha256 digest object, `Sum256`, `chainhash.TaggedHash`, `DoubleHashRaw` | `crypto/internal/fips140/sha256` (`sha256.go`, generic `sha256block.go`; assembly on amd64 and arm64) | Done for the digest object and `Sum256` (translated by `generate_sha256.py`, [SHA-256](#sha-256)); `TaggedHash` also needs the `precomputedTags` map | `BtcLean.Sha256.sha256`, `taggedHashBytes` | The tagged hash remains, given the `precomputedTags` table, which is package initialisation |
| `ECDSAVerifyRS`, `SchnorrVerify`, `TaprootOutputKey`, `taprootOutputKeyFromTweak` | `secp256k1/v4` `ScalarBaseMultNonConst`, `ScalarMultNonConst`, `AddNonConst` (`curve.go`, 1,300 lines; `math/bits.Mul64`/`Add64`), `ModNScalar` (`modnscalar.go`, 1,100 lines), `btcec/v2/schnorr` verify | Only in part: `ScalarBaseMultNonConst` reads a precomputed table that `loadprecomputed.go` decodes at first use from a base64, zlib-compressed string (`encoding/base64`, `compress/zlib`, `sync.Once`), which have no Lean model | `Ecdsa.verify`, `Schnorr.verify`, `tweakPubKey` (`Secp256k1.Point`, `Ecdsa`, `Schnorr`) | Jacobian point formulas, the endomorphism split and the window loops against the affine group law; the largest item |

Recommended order (the first two and SHA-256 done): `crypto/sha1.Sum` (a proof exists to copy), then
`Ripemd160`, then `SchnorrSignatureParse`, then the two key parsers (they
share the field layer the verifiers need), then SHA-256 and the tagged hash
once Perennial translates the generic block, and last the point arithmetic,
which first needs a model of the precomputed base-point table or a call path
that avoids it.

## Theorems for `ScriptAudit.lean`

`Perennial.TxscriptCrypto.`: `wpParseDERLax`, `wpScalarBelowOrder`,
`wpScalarInRange`, `wpNormalizeS`, `wpECDSASignatureParses`,
`wpECDSAVerify`, `wpDoubleHashH`, `wpSha256`, `wpSha1`, `wpHash256`,
`wpHash160`, `wpTaggedHash`, `wpTaggedHash_string`, `wpTapTweakHash`,
`wpIsHighS`, `tweakOutcome_iff_tweakPubKey`.

`BtcLean.Btcd.ScriptCrypto.`: `verifyEncoded_false_eq`,
`ecdsaSignatureParses_eq`, `laxValues_eq_of_digits`,
`tweakPubKey_eq_some_iff`, `schnorrSigParses_of_verify`,
`parseXOnly_isSome_of_verify`, `natOfBytes_lt_iff_of_getElem?`,
`groupOrderBytes_eq`, `halfOrderBytes_eq`, `natOfBytes_drop_of_zero_prefix`.
