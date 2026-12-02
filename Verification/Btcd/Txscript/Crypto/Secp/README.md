# secp256k1 under the `scriptcrypto` leaves

Seven functions of the fork's `txscript/internal/scriptcrypto` call btcec/v2
and decred's `dcrd/dcrec/secp256k1/v4`. The txscript snapshot keeps their
names but not their bodies, and `ScriptCryptoContracts`
([../Contracts.lean](../Contracts.lean)) assumes what they return. This
directory works down from those seven contracts to the Go code below them.

Versions: btcec/v2 v2.5.0 and secp256k1/v4 v4.4.1 (the versions
`txscript/go.mod` of the fork at `28648f33` requires, read from the Go module
cache), Go 1.26.11, Goose of the pinned Perennial commit.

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
     ├─ ModNScalar.IsZero, SetByteSlice (hash), InverseValNonConst (9, math/big), Mul2 ×2 (155)
     ├─ PublicKey.AsJacobian (5: FieldVal.Set ×2, SetInt)
     ├─ ScalarBaseMultNonConst ── scalarBaseMultNonConstFast (18)
     │    ├─ s256BytePoints (loadprecomputed.go: base64 + zlib decode of the
     │    │   precomputed table, behind sync.Once)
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
     └─ FieldVal.IsGtOrEqPrimeMinusOrder (62), Add (18), orderAsFieldVal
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
`IsOverHalfOrder`, `InverseValNonConst` (through `math/big.Int.ModInverse`).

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
`hexToFieldVal`/`hexToModNScalar`, which decode hex strings),
`ecdsa.orderAsFieldVal` (`n` as a field value), and the precomputed table of
`scalarBaseMultNonConstFast`: 32 x 256 affine points `bytePoints[i][b] =
(b·256^(31-i))·G`, decoded on first use from the base64, zlib-compressed
string `compressedBytePoints` (700 KB of Go source). The build used here
has no `tinygo` tag, so `curve_precompute.go` selects the table path; the
`tinygo` build would instead compute `k·G` with `ScalarMultNonConst` on the
generator.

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
| `FieldVal.Set`, `ModNScalar.Set` | `*f = *val` copies a struct between two memory places, which Goose's model check rejects | a contract each (a copy) |
| `ModNScalar.InverseValNonConst` | goes through `math/big`, which has no built model here | a contract (`a^(n-2) mod n`) |
| `FieldVal.String`, `ModNScalar.String`, `hexToFieldVal`, `hexToModNScalar` | `encoding/hex` | not on a verify path; the `endo*` constants become package state |
| `jacobianG`, `ecdsa.orderAsFieldVal` initialisers | a function literal called in a variable's initialiser | package state |
| package initialisation (`initialize'`) | `compress/zlib`, `encoding/base64`, `crypto/elliptic`, `math/big` | the `endo*` constants, `orderAsFieldVal` and the byte-point table are package state |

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
  `ParsePubKey` and `ecdsa.NewSignature`, dcrd's `ecdsa.NewSignature` and
  `modNScalarToField`;
* `SecpArith` ([Arith.lean](Arith.lean)), one contract per operation:
  `FieldVal.Set`, `SetInt`, `SetBytes`, `IsZero`, `Equals`, `IsGtOrEqPrimeMinusOrder`, `Normalize` (magnitude at most 32),
  `SquareVal` and `Mul2` (magnitude at most 8, result of magnitude 2), `Add`
  (magnitudes summing to at most 32); `ModNScalar.SetBytes`,
  `SetByteSlice`, `IsZero`, `Mul2`, `InverseValNonConst` (`a^(n-2) mod n`),
  `PutBytes`;
* `SecpGroup`: `ScalarBaseMultNonConst` represents `k⋅G`,
  `ScalarMultNonConst` represents `k⋅Q` for an affine `Q` on the curve,
  `AddNonConst` represents `P₁ + P₂` for points on the curve (`JacRep`:
  normalized coordinates; `Z = 0` for the point at infinity, else `Z`
  invertible with `X ≡ x·Z²`, `Y ≡ y·Z³`);
* `ParsePubKeyContract`: `secp256k1.ParsePubKey` returns a key representing
  the `parseSec1` point, or a non-nil error;
* package state: `ecdsa.orderAsFieldVal` holds `n`, normalized;
* `CurveFacts`: `Point.add` keeps points on the curve (true because `p` is
  prime; the Lean group law has no proof of it yet).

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
`ModNScalar.Set` and `Negate`, `fmt.Errorf` (a non-nil error) and
`fmt.Sprintf` (a string); `SchnorrFacts`: `p` is prime, and
`((n - e) mod n)⋅P = -(e⋅P)` for `P` on the curve and `e < n`; package state:
`scriptcrypto.groupOrder` holds the bytes of `n`,
`scriptcrypto.errSchnorrSTooBig` holds a value, and
`chainhash.TagBIP0340Challenge` holds the bytes of `"BIP0340/challenge"`.

**Field and scalar layer.** Started: `FieldVal.IsOdd` meets its contract
from its body (`wpFieldIsOdd`, [FieldBasic.lean](FieldBasic.lean)), and the
limb lemmas of [Limbs.lean](Limbs.lean) (`limbsNat_inj`: a normalized value
is its canonical representation; `limbsNat_eq_zero_iff`; `limbsNat_mod_two`)
are what the comparisons need. `Arith.lean` also states `FieldSetByteSliceContract` and `FieldIsOddContract`;
the first is assumed through `SecpSchnorrArith`, the second is proved
(`wpFieldIsOdd`).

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
   multiplications against `Point.smul`, with the precomputed table as
   package state.
