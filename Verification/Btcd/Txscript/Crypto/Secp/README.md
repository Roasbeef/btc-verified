# secp256k1 under the `scriptcrypto` leaves

Seven functions of the fork's `txscript/internal/scriptcrypto` call btcec/v2
and decred's `dcrd/dcrec/secp256k1/v4`. The txscript snapshot keeps their
names but not their bodies, and `ScriptCryptoContracts`
([../Contracts.lean](../Contracts.lean)) states what they return. This
directory works down from those seven contracts to the Go code below them;
all seven are now proved from the hypothesis structures `SecpEcdsaHyps`,
`SecpSchnorrHyps` and `SecpTaprootHyps`.

Versions: btcec/v2 v2.5.0 (the version `txscript/go.mod` of the fork at
`4024e569` requires, read from the Go module cache), secp256k1/v4 from the
Roasbeef/dcrd fork at `0331d2c0` (v4.4.1 and six commits that let Goose
translate the verify path; the fork's go.mod files replace v4.4.1 with it, see
[Patched dcrd](#patched-dcrd)), Go 1.26.11, Goose of the pinned Perennial
commit.

## The call graph under the leaves

Line counts are of the Go function bodies.

### `ECDSAPubKeyParses(pk)` and `ECDSAVerifyRS(pk, hash, r, s)`

```
ECDSAPubKeyParses ── btcec.ParsePubKey ── secp.ParsePubKey (80)
ECDSAVerifyRS
├─ btcec.ParsePubKey ── secp.ParsePubKey (80)
│    ├─ 65 bytes: FieldVal.SetByteSlice ×2 (9, over SetBytes 52), FieldVal.IsOdd (4),
│    │            isOnCurve (6: SquareVal, Normalize, Mul, AddInt, Equals)
│    ├─ 33 bytes: FieldVal.SetByteSlice, DecompressY (16)
│    │            └─ SquareVal, Mul, AddInt, SquareRootVal (148), Normalize, IsOdd, Negate
│    ├─ errors: fmt.Sprintf, makeError
│    └─ NewPublicKey (6) ── FieldVal.Set ×2
├─ ModNScalar.SetBytes ×2 (19: overflows 25, reduce256 34), ModNScalar.IsZero ×2
├─ btcec/ecdsa.NewSignature ── secp/ecdsa.NewSignature (3)
└─ secp/ecdsa.Signature.Verify (126)
     ├─ ModNScalar.IsZero, SetByteSlice (hash), InverseValNonConst (checked math/big candidate,
     │  Fermat fallback), Mul2 ×2 (155)
     ├─ PublicKey.AsJacobian (5: FieldVal.Set ×2, SetInt)
     ├─ ScalarBaseMultNonConst ── scalarBaseMultNonConstFast (18)
     │    ├─ s256BytePoints (loadprecomputed.go: computeBytePoints behind
     │    │   sync.Once; computeWindow, windowToAffine, AddNonConst, ToAffine)
     │    ├─ ModNScalar.Bytes
     │    └─ AddNonConst ×32
     ├─ ScalarMultNonConst (164)
     │    ├─ JacobianPoint.Set, FieldVal.Negate, Normalize, Mul (endoBeta)
     │    ├─ splitK (146: mul512Rsh320Round 87, mulAdd64, endoZ1/Z2, endoNegB1/B2,
     │    │          endoNegLambda), ModNScalar.IsOverHalfOrder, Negate, Bytes
     │    ├─ naf (71), nafScalar.Pos/Neg
     │    └─ DoubleNonConst (22) and AddNonConst in a 2x128-step loop
     ├─ AddNonConst (35)
     │    ├─ addZ1AndZ2EqualsOne (59), addZ1EqualsZ2 (62), addZ2EqualsOne (72),
     │    │  addGeneric (74)
     │    └─ DoubleNonConst ── doubleZ1EqualsOne (47), doubleGeneric (47)
     ├─ FieldVal.IsZero ×3, SquareVal (214), Mul2 (261), Normalize (100), Equals
     ├─ modNScalarToField (7: ModNScalar.PutBytes, FieldVal.SetBytes)
     └─ FieldVal.IsGtOrEqPrimeMinusOrder (62), Add (18), makeOrderAsFieldVal (12)
```

Field operations (`FieldVal`, 10 limbs of 26 bits, the top one of 22 bits,
with spare bits for carries): `Normalize`, `Mul2`, `SquareVal`, `Add`,
`AddInt`, `MulInt`, `Negate`/`NegateVal`, `Inverse` (117, an addition chain
for `a^(p-2)`), `SquareRootVal` (148, an addition chain for `a^((p+1)/4)` and a
squaring check), `SetBytes`/`SetByteSlice`, `PutBytes`/`PutBytesUnchecked`,
`IsZero`, `IsOne`, `IsOdd`, `Equals`, `IsGtOrEqPrimeMinusOrder`. Every
operation documents a precondition on the inputs' *magnitude* (how far the
limbs may exceed their nominal width) and whether its output is
*normalized* (limbs in range and the value below `p`).

Scalar operations (`ModNScalar`, 8 limbs of 32 bits, always reduced modulo
`n`): `SetBytes`/`SetByteSlice` (reduce, return the overflow),
`PutBytes`/`Bytes`, `IsZero`, `IsOdd`, `Equals`, `Add`/`Add2`,
`Mul2` (155, over `reduce512` 157 and `reduce385` 125), `Negate`/`NegateVal`,
`IsOverHalfOrder`, `InverseValNonConst` (a `math/big.Int.ModInverse`
candidate, checked with one `Mul2` and replaced by `a^(n-2)` when wrong;
dcrd v4.4.1 used `ModInverse` unchecked).

### `SchnorrPubKeyParse`, `SchnorrSignatureParse`, `SchnorrVerify`

```
SchnorrPubKeyParse ── btcec/schnorr.ParsePubKey (19)
     ├─ fmt.Errorf (nil or wrong-length input)
     └─ btcec.ParsePubKey of 0x02 ‖ pk ── secp.ParsePubKey (compressed case)
SchnorrSignatureParse
├─ btcec/schnorr.ParseSignature (29)
│    ├─ fmt.Sprintf, signatureError
│    ├─ FieldVal.SetByteSlice (r), ModNScalar.SetByteSlice (s)
│    └─ NewSignature (6: FieldVal.Set, Normalize, ModNScalar.Set)
└─ ScalarBelowOrder (proved, ../Scalar.lean)
SchnorrVerify
├─ btcec/schnorr.ParsePubKey, SchnorrSignatureParse, ParseSignature
└─ btcec/schnorr.Signature.Verify (4)
     ├─ SerializePubKey (4: PublicKey.SerializeCompressed 13, PutBytesUnchecked)
     └─ schnorrVerify (111)
          ├─ ParsePubKey again, PublicKey.IsOnCurve (isOnCurve)
          ├─ FieldVal.PutBytesUnchecked (r), chainhash.TaggedHash (BIP0340/challenge)
          ├─ ModNScalar.SetBytes, Negate
          ├─ PublicKey.AsJacobian, ScalarBaseMultNonConst, ScalarMultNonConst, AddNonConst
          ├─ FieldVal.IsZero ×3, JacobianPoint.ToAffine (16: Inverse, SquareVal, Mul,
          │  SetInt, Normalize)
          └─ FieldVal.IsOdd, Equals
```

### `TaprootOutputKey`, `taprootOutputKeyFromTweak`

```
TaprootOutputKey ── btcec/schnorr.ParsePubKey, TapTweakHash (proved),
                    taprootOutputKeyFromTweak
taprootOutputKeyFromTweak
├─ ScalarBelowOrder (proved), btcec/schnorr.ParsePubKey
├─ ModNScalar.SetBytes, PublicKey.AsJacobian
├─ ScalarBaseMultNonConst, AddNonConst, FieldVal.IsZero ×3, JacobianPoint.ToAffine
└─ btcec.NewPublicKey, schnorr.SerializePubKey, PublicKey.SerializeCompressed
```

No verify path uses a nonce: signing (`sign`, `schnorrSign`, RFC 6979) is
never reached from the engine.

### Package state

The verify paths read package variables set by initialisers: `endoBeta`,
`endoNegLambda`, `endoNegB1`, `endoNegB2`, `endoZ1`, `endoZ2` (from
`hexToFieldVal`/`hexToModNScalar`, which decode hex strings), and the
`sync.Once` and the pointer behind `s256BytePoints`, the precomputed table of
`scalarBaseMultNonConstFast`: 32 x 256 affine points `bytePoints[i][b] =
(b·256^(31-i))·G`. Since dcrd fork commit `0331d2c0` the table is computed on
first use by the translated `computeBytePoints` (finding 41) instead of being
decoded from a base64, zlib-compressed string constant (700 KB of Go source,
now only in a test file). Since `61b34b6d`, `n` as a field value and `G` are
built where they are used by `makeOrderAsFieldVal` and `makeJacobianG`; the
package variables `ecdsa.orderAsFieldVal` and `jacobianG` are gone (finding
40). The build used here has no `tinygo` tag, so `curve_precompute.go`
selects the table path; the `tinygo` build would instead compute `k·G` with
`ScalarMultNonConst` on the generator.

## What Goose translates

`generate_secp.py` translates the files `field.go`, `modnscalar.go`,
`curve.go`, `curve_precompute.go`, `loadprecomputed.go`, `pubkey.go` and
`error.go` of secp256k1/v4, the ECDSA signature type and verifier of
`secp256k1/v4/ecdsa`, the error kinds of `secp256k1/v4/schnorr`, the
`pubkey.go`, `field.go`, `modnscalar.go`, `curve.go` and `error.go` wrappers
of btcec/v2, btcec's ECDSA signature type and its Schnorr key parser,
signature parser and verifier, and the bodies of the seven `scriptcrypto`
functions ([Goose/](Goose/), [Dropped.txt](Goose/Dropped.txt)). Goose's
own model check rejects nothing else. Left without a body:

| Declaration | Why | Consequence |
| --- | --- | --- |
| `FieldVal.String`, `ModNScalar.String`, `hexToFieldVal`, `hexToModNScalar` | `encoding/hex` | not on a verify path; the `endo*` constants become package state |
| `inverseCandidate` | `math/big` | assumed only to return 32 bytes (finding 35) |
| package initialisation (`initialize'`) | the generator never translates package initialisation | the `endo*` constants are package state; the zero values of `s256BytePointsOnce` and `s256BytePointsData` are what connecting the table proof to `s256BytePoints` would assume (finding 41) |

### Patched dcrd

dcrd v4.4.1 had more constructs Goose rejects on the verify path. The
btcd fork builds against the Roasbeef/dcrd fork (branch `secp256k1-goose`, at
`0331d2c0`) that changes them, each with a test against the code it replaces
(`goose_equiv_test.go`; finding 34 describes the patches as a whole, findings
40 and 41 the last two):

| Change | Was | Effect here |
| --- | --- | --- |
| `FieldVal.Set`, `ModNScalar.Set` copy through a local (`v := *val; *f = v`) | `*f = *val`, a struct copy between two memory places | translated; proved from their bodies (`wpFieldSet`, `wpScalarSet`, [Copy.lean](Copy.lean)), no longer contracts |
| `ModNScalar.InverseValNonConst` takes a candidate from `inverseCandidate` (`math/big.Int.ModInverse`, as before), keeps it when `w·a = 1` (`inverseValChecked`), and otherwise computes `a^(n-2)` (`inverseFermat`, every `Mul2` into a temporary); the same result for every input, 0 included | `math/big.Int.ModInverse`, unchecked | `inverseValChecked` and `inverseFermat` translated and proved (`wpInverseValNonConst`, [ScalarInverse.lean](ScalarInverse.lean)); `inverseCandidate` untranslated, assumed only to return 32 bytes (`InverseCandidateContract`) |
| `G` and `n` as a field value are built by `makeJacobianG()` and `makeOrderAsFieldVal()` from the bytes of `Gx`, `Gy` and `n`, where they are used (`61b34b6d`; `af55f957` first set the package variables `jacobianG` and `ecdsa.orderAsFieldVal` with them) | package variables set by called function literals over the `math/big` curve parameters | both functions proved from their bodies (`wpMakeJacobianG`, `wpMakeOrderAsFieldVal`, [Init.lean](Init.lean)); no package variable left to assume |
| the byte-point table is computed on first use by `computeBytePoints` (`computeWindow`, `windowToAffine`) under the same `sync.Once` (`0331d2c0`); the old constant stays in a test file, and the computed table is compared with it entry for entry | a base64, zlib-compressed string constant decoded on first use | translated; the table is proved relative to `AddNonConst` and the field contracts (`wpComputeBytePoints`, [Table.lean](Table.lean)) |

A type's `TypeAssumptions` lists its whole method set, including methods in
files that are not translated (`PublicKey.ToECDSA` names `crypto/ecdsa`);
the generator leaves those fields out of the class, so `PublicKey` keeps its
field and method-body facts.

## Status

**Protocol layer, ECDSA.** `ECDSAVerifyRS` is proved
(`ecdsaVerifyRSContract_of`, [EcdsaVerifyRS.lean](EcdsaVerifyRS.lean)) from
`SecpEcdsaHyps` ([Hyps.lean](Hyps.lean)), and `ScriptCryptoContracts` holds
that structure in place of the contract. The steps:

| Go | Theorem | Result |
| --- | --- | --- |
| `secp256k1/v4/ecdsa.Signature.Verify` | `wpVerify` ([EcdsaVerify.lean](EcdsaVerify.lean)) | `Ecdsa.verify P z r s` for a key representing `P` on the curve, `z` the first 32 bytes of the hash |
| `modNScalarToField`, `PublicKey.AsJacobian`, `ecdsa.NewSignature`, btcec's `ParsePubKey` and `ecdsa.NewSignature` | `wpModNScalarToField`, `wpAsJacobian`, `wpNewSignature`, `wpBtcecParsePubKey`, `wpBtcecNewSignature` | from their bodies |
| `scriptcrypto.ECDSAVerifyRS` | `wpECDSAVerifyRS` | `ecdsaVerifyRS` for a 32-byte hash and `r`, `s` in `[1, n - 1]` |
| `scriptcrypto.ECDSAPubKeyParses` | `wpECDSAPubKeyParses` ([KeyParse.lean](KeyParse.lean)) | `(parseSec1 pk).isSome`, from `ParsePubKeyContract` |

Pure steps ([EcdsaFacts.lean](EcdsaFacts.lean), [Math.lean](Math.lean)):
`verify_eq_ofR` (the spec's last step), `ofR_eq_false_of_test` and
`affine_of_not_test` (Go's infinity test `(X = 0 ∧ Y = 0) ∨ Z = 0` on a
represented point on the curve), `ecdsa_xCheck`/`ofR_eq_check` (comparing
`r·Z²` with `X`, and `(r + n)·Z²` when `r < p - n`, decides `x mod n = r`,
since `p < 2n`), `smul_onCurve` (from `CurveFacts`).

`SecpEcdsaHyps` assumes:

* the translated code: the type assumptions of `FieldVal`, `ModNScalar`,
  `JacobianPoint`, `PublicKey` and `ecdsa.Signature` (with their method
  bodies), and the bodies of `scriptcrypto.ECDSAVerifyRS` and
  `ECDSAPubKeyParses`, btcec's
  `ParsePubKey` and `ecdsa.NewSignature`, dcrd's `ecdsa.NewSignature`,
  `modNScalarToField` and `makeOrderAsFieldVal`;
* `SecpArith` ([Arith.lean](Arith.lean)), one contract per operation:
  `FieldVal.SetInt`, `SetBytes`, `IsZero`, `Equals`, `IsGtOrEqPrimeMinusOrder`, `Normalize` (magnitude at most 32),
  `SquareVal` and `Mul2` (magnitude at most 8, result of magnitude 2), `Add`
  (magnitudes summing to at most 32); `ModNScalar.SetBytes`,
  `SetByteSlice`, `IsZero`, `Mul2`, `PutBytes`; and `inverseCandidate`
  returns some 32 bytes (`InverseCandidateContract`, the one assumption about
  the `math/big` helper; `InverseValNonConst` is proved);
* `SecpGroup`: `ScalarBaseMultNonConst` represents `k⋅G`,
  `ScalarMultNonConst` represents `k⋅Q` for an affine `Q` on the curve,
  `AddNonConst` represents `P₁ + P₂` for points on the curve (`JacRep`:
  normalized coordinates; `Z = 0` for the point at infinity, else `Z`
  invertible with `X ≡ x·Z²`, `Y ≡ y·Z³`);
* `ParsePubKeyContract`: `secp256k1.ParsePubKey` returns a key representing
  the `parseSec1` point, or a non-nil error;
* no package state: `Signature.Verify` builds `n` as a field value with
  `makeOrderAsFieldVal`, proved from its body (`wpMakeOrderAsFieldVal`);
* `CurveFacts`, no longer assumed: `Point.add` keeps points on the curve.
  `curveFacts` ([Math.lean](Math.lean)) proves it from `Point.add_onCurve`
  in `BtcLean/Crypto/Secp256k1/`, and `SecpEcdsaHyps.curve` is that theorem.

**Protocol layer, Schnorr.** `SchnorrPubKeyParse`, `SchnorrSignatureParse`
and `SchnorrVerify` are proved (`ScriptCryptoContracts.schnorrPubKeyParse`,
`schnorrSignatureParse`, `schnorrVerify`; `ScriptCryptoContracts` holds
`SecpSchnorrHyps` as `secpSchnorr` in place of the three contracts) ([KeyParse.lean](KeyParse.lean),
[Schnorr.lean](Schnorr.lean)) from `SecpEcdsaHyps`, `SecpSchnorrHyps`
([SchnorrHyps.lean](SchnorrHyps.lean)) and, for the verifier, the tagged-hash
contract `ChainhashTaggedHashContract`:

| Go | Theorem | Result |
| --- | --- | --- |
| btcec `schnorr.ParsePubKey` | `wpSchnorrParsePubKey` | `parsedXKey`: a key for the `parseXOnly` point and a nil error, or a non-nil error (nil slice and wrong length through `fmt.Errorf`; else `0x02 ‖ x` through btcec's `ParsePubKey`) |
| btcec `schnorr.ParseSignature`, `NewSignature`, `signatureError` | `wpSchnorrParseSignature`, `wpSchnorrNewSignature`, `wpSignatureError` | `parsedSchnorrSig`: for 64 bytes with `r < p`, a signature holding `r` normalized and `s mod n`; else a non-nil error |
| `secp256k1/v4.isOnCurve`, `PublicKey.IsOnCurve` | `wpIsOnCurveFn`, `wpIsOnCurve` | true for a key of a point on the curve |
| `JacobianPoint.ToAffine` | `wpToAffine` | normalized `x`, `y` of the represented affine point (needs `p` prime) |
| `PublicKey.SerializeCompressed`, btcec `schnorr.SerializePubKey` | `wpSerializeCompressed`, `wpSchnorrSerializePubKey` | the tag and the 32 bytes of `x`; the 32 bytes of `x` |
| btcec `schnorrVerify` | `wpSchnorrVerifyInner` | a nil error exactly when `schnorrCore P r s m` (32-byte `m`, and the BIP340 nonce check on `s⋅G + ((n - e) mod n)⋅P`) |
| btcec `Signature.Verify` | `wpSchnorrSigVerify` | `schnorrCore` on the key's point |
| `scriptcrypto.SchnorrSignatureParse`, `SchnorrVerify` | `wpSchnorrSignatureParseLeaf`, `wpSchnorrVerifyLeaf` | `schnorrSigParses`; `len(hash) = 32 ∧ Schnorr.verify` (`verify_eq_core`) |
| the three leaves | `schnorrPubKeyParseContract_of`, `schnorrSignatureParseContract_of`, `schnorrVerifyContract_of` | the contracts of `Contracts.lean` |

`SecpSchnorrHyps` assumes the translated code (the bodies above, btcec's
`ScalarBaseMultNonConst`, `ScalarMultNonConst` and `AddNonConst` wrappers, and
the type assumptions of btcec's schnorr `Signature`, the schnorr `Error` and
`ErrorKind`, and `chainhash.Hash`); `SecpSchnorrArith`
([SchnorrArith.lean](SchnorrArith.lean)): `FieldVal.Mul` (in place),
`AddInt`, `Inverse` (`a^(p-2)`), `PutBytesUnchecked`, `SetByteSlice`,
`ModNScalar.Negate`, `fmt.Errorf` (a non-nil error) and
`fmt.Sprintf` (a string); package state:
`scriptcrypto.groupOrder` holds the bytes of `n`,
`scriptcrypto.errSchnorrSTooBig` holds a value, and
`chainhash.TagBIP0340Challenge` holds the bytes of `"BIP0340/challenge"`.
`SchnorrFacts`, `n⋅P = O` for every `P` on the curve (cofactor 1,
[issue 21](https://github.com/Roasbeef/btclean/issues/21)), is no longer
assumed: `schnorrFacts` ([SchnorrArith.lean](SchnorrArith.lean)) proves it
from `Point.smul_groupOrder_of_onCurve` in `BtcLean/Crypto/Secp256k1/`, and
`SecpSchnorrHyps.facts` is that theorem. `p` prime is `fieldPrime_prime`,
and `((n - e) mod n)⋅P = -(e⋅P)` for `P` on the curve and `e < n` follows
from `n⋅P = O` by `Point.smul_groupOrder_sub` (`SchnorrFacts.prime`,
`SchnorrFacts.smul_neg`). The Schnorr proofs assume no fact about the curve.

**Protocol layer, Taproot.** `TaprootOutputKey` and
`taprootOutputKeyFromTweak` are proved
(`ScriptCryptoContracts.taprootOutputKey`, `taprootOutputKeyFromTweak`;
`ScriptCryptoContracts` holds `SecpTaprootHyps` as `secpTaproot` in place of
the two contracts) ([Taproot.lean](Taproot.lean)) from `SecpEcdsaHyps`,
`SecpSchnorrHyps`, `SecpTaprootHyps` ([TaprootHyps.lean](TaprootHyps.lean))
and the tagged-hash contract. With these two, none of the seven leaves is
assumed.

| Go | Theorem | Result |
| --- | --- | --- |
| `scriptcrypto.taprootOutputKeyFromTweak` | `wpTaprootOutputKeyFromTweak` | `ErrTapTweakOutOfRange` for `t ≥ n` (`ScalarBelowOrder`); a non-nil error for a key `parseXOnly` rejects; for the lifted `P`, `ErrTapTweakInfinity` when `P + t⋅G` is the point at infinity, else the 32 bytes of `x(P + t⋅G)` and the parity of `y` (`TweakOutcome`) |
| `scriptcrypto.TaprootOutputKey` | `wpTaprootOutputKey` | a non-nil error for a key `parseXOnly` rejects, else `TweakOutcome` under `t = int(tapTweak(key, root))` (`wpTapTweakHash`) |
| btcec's and secp256k1/v4's `NewPublicKey` | `wpBtcecNewPublicKey`, `wpSecpNewPublicKey` ([Copy.lean](Copy.lean)) | a fresh key holding the two coordinates, from their bodies and `wpFieldSet` |
| the two leaves | `taprootOutputKeyFromTweakContract_of`, `taprootOutputKeyContract_of` | the contracts of `Contracts.lean` |

Pure steps: `eq_infinity_of_test` (Go's infinity test on a represented point
of the curve holds only at the point at infinity, since `(0, 0)` is not on
the curve), `tweakOutcome_infinity` and `tweakOutcome_affine` (the two
in-range outcomes).

`SecpTaprootHyps` assumes the translated bodies of `TaprootOutputKey`,
`taprootOutputKeyFromTweak`, `TapTweakHash`, `TaggedHash` and btcec's and
secp256k1/v4's `NewPublicKey`, and package state: `chainhash.TagTapTweak`
holds the bytes of `"TapTweak"`. Two changes to the contracts came with the
proofs. When the key does not parse, the contracts now state only that the
error is not nil (finding 32); they no longer state that it differs from the
two package errors, which no caller uses and which would need facts about
where `fmt.Errorf` and btcec's `makeError` allocate.
`TaprootOutputKeyContract` gains the precondition
`len(merkleRoot) + 32 < 2^63` (finding 31), which the one caller discharges
with its 32-byte root.

**Field and scalar layer.** Started: `FieldVal.IsOdd` meets its contract
from its body (`wpFieldIsOdd`, [FieldBasic.lean](FieldBasic.lean)), and
`FieldVal.Set` and `ModNScalar.Set` meet theirs (`wpFieldSet`,
`wpScalarSet`, [Copy.lean](Copy.lean)), so neither is a field of
`SecpArith` or `SecpSchnorrArith` any more. `ModNScalar.InverseValNonConst`
is proved for every input (`wpInverseValNonConst`,
[ScalarInverse.lean](ScalarInverse.lean)): the checked candidate by
uniqueness of inverses modulo the prime `n` (`eq_scalarInv_of_mul`), the
fallback `inverseFermat` by a loop invariant over the bits of `n - 2`
(`wpInverseFermat`; the word and bit Go reads at each of the 256 steps are
checked by kernel evaluation), with `ModNScalar.Equals`, `Zero` and `SetInt`
from their bodies. `SecpArith` holds `InverseCandidateContract` in place of
`ScalarInverseValNonConstContract`: the `math/big` helper returns some 32
bytes and gives its argument back, nothing about their value.
`makeJacobianG` and `makeOrderAsFieldVal` are proved from their bodies
(`wpMakeJacobianG`: a point with normalized coordinates and `Z = 1`
representing `Point.generator`; `wpMakeOrderAsFieldVal`: `n`, normalized;
[Init.lean](Init.lean)), and the dcrd fork calls them where the values are
used, so no package variable stands in for them. The
limb lemmas of [Limbs.lean](Limbs.lean) (`limbsNat_inj`: a normalized value
is its canonical representation; `limbsNat_eq_zero_iff`; `limbsNat_mod_two`)
are what the comparisons need. `Arith.lean` also states `FieldSetByteSliceContract` and `FieldIsOddContract`;
the first is assumed through `SecpSchnorrArith`, the second is proved
(`wpFieldIsOdd`).

**Precomputed table.** The byte-point table is proved from the translated
code ([Table.lean](Table.lean)), relative to `AddNonConstContract` and the
field contracts (`Mul`, `Mul2`, `SquareVal`, `Inverse`, `Normalize`, `SetInt`,
`SetBytes`), which stay assumed:

| Go | Theorem | Result |
| --- | --- | --- |
| `computeBytePoints(t)` on a zero table | `wpComputeBytePoints` | `TableRep`: entry `i` of window `w` is Go's affine form (normalized coordinates, `Z = 1`) of `(i·256^(31-w))⋅G`; entry `0` is `X = Y = 0`, `Z = 1` |
| `computeWindow(w, &B)` on a zero window | `wpComputeWindow` | `WindowRep`: entry `i` is Go's affine form of `i⋅B`, for `B` on the curve with no multiple `1⋅B` to `255⋅B` at infinity |
| `windowToAffine(w)` | `wpWindowToAffine` | entries 2 to 255 in Go's affine form of the points they represented (one inversion: prefix products of the `Z` values, `prodZ`, and a backward pass); entries 0 and 1 unchanged |
| `JacobianPoint.ToAffine`, `JacobianPoint.Set` | `wpToAffineZ`, `wpJacobianSet` | Go's affine form, `Z = 1` included; a copy |

The group facts are `smul_add`, `smul_one` and `smul_mul` of
`BtcLean/Crypto/Secp256k1/GroupLaw.lean`; no multiple in the table is the
point at infinity because it is positive and below `n`
(`window_ne_infinity`, through `smul_generator_eq_infinity_iff`). The theorem
is not yet connected to the verify path: `ScalarBaseMultNonConst` is still
`SecpGroup.scalarBaseMult`. Connecting it needs (1) `s256BytePoints`'s
`sync.Once` (Perennial proves `Once.Do` from `isOnce`, which needs the zero
values the untranslated package initialisation leaves) and (2) a contract for
`AddNonConst(result, pt, result)` with the result aliasing the first argument
and for entry 0 read as the point at infinity, neither covered by
`AddNonConstContract` (finding 41).

## Plan

1. **Protocol layer.** Prove the `scriptcrypto` contracts from the bodies of
   `scriptcrypto`, btcec and the secp256k1 verifiers and parsers, given
   contracts for the field, scalar and group operations stated over
   `fieldPrime`, `groupOrder` and `Secp256k1.Point` (`Spec.lean`,
   `Arith.lean`).
2. **Field and scalar arithmetic.** Prove those contracts from `field.go` and
   `modnscalar.go`: the limb representation, magnitudes and normalisation.
3. **Group law and scalar multiplication.** Jacobian addition and doubling
   against `Point.add`/`Point.double`, the windowed and GLV scalar
   multiplications against `Point.smul`. The precomputed table is proved
   relative to `AddNonConst` (`wpComputeBytePoints`); the lookups in
   `scalarBaseMultNonConstFast` and the `sync.Once` behind `s256BytePoints`
   are what remains between it and `ScalarBaseMultContract`.
