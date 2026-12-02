# BtcLean/Crypto

The hashing layer: the abstract 256-bit digest type, a concrete computable
SHA-256, the collision vocabulary that lets proofs consume collision
resistance soundly, and Bitcoin's merkle tree.

## `Hash256` and the collision vocabulary

`Hash256` is the digest type everything downstream states commitments against.
`Collision h a b` states that the two specified inputs are distinct and have the
same image. `CollisionAt h f g` locates such a collision at a common position in
two indexed hashing runs. Binding theorems retain these inputs or positions, so
an unrelated collision cannot discharge their conclusions. `CollisionResistant h`
states that no pair of distinct inputs has the same image under `h`.

Checked claims:

- `Collision.comp`: a collision in a composite on specified inputs gives an
  inner collision on those inputs or an outer collision on their images.
- `Collision.comp_inner`: a collision in the inner function is a collision in
  the composite on the same inputs.
- `CollisionResistant.injective`: a collision-resistant function is injective.

Why it matters: consumers can rule out collisions at the compared inputs or
positions to derive equality from the binding theorems.

## `BtcLean.Sha256`

A concrete, computable SHA-256 (FIPS 180-4) and Bitcoin's double-SHA-256
(`sha256d = sha256 ∘ sha256`) over byte strings. These are ordinary reducible
`def`s — not abstract, not `opaque` — so a digest *computes*: txids, merkle
roots, and block hashes can be evaluated and checked by reduction against real
data, which is what consensus consistency checks require.

Checked claims:

- Golden-vector known-answer tests (`Tests`): `sha256`/`sha256d` match the
  published FIPS 180-4 and Bitcoin vectors — including the empty string, `"abc"`,
  double-SHA of empty, and the 55/56/64-byte padding boundaries — evaluated at
  build time.
- Axiom audit: `sha256d` depends on no axiom beyond the standard three — no
  `sorry`, no `native_decide`.

Why it matters: collision-resistance is deliberately *not* asserted here. For a
concrete hash it is provably false (an infinite domain into 256 bits collides by
pigeonhole), so it can never be an axiom over this function — it lives as a
hypothesis over an abstract hash where a soundness proof needs it. What the
concrete function buys instead is computation: a verified decoder plus a
computable hash is what lets a real block's merkle root or a header's
proof-of-work be checked, not just asserted.

## `BtcLean.Merkle`

Bitcoin's merkle tree, as a tree — the platonic spec, with the root computation
and canonicality factored apart. The root is a structural tree fold: the tree is
built top-down by bisection, procedural duplication an explicit `pad` constructor
rather than an artifact of iteration order. Canonicality is a first-class
decidable property of the leaf list, constraining exactly what threatens the
root's binding: padding only duplicates trailing power-of-two-aligned blocks, so
only a right-spine duplication can materialize a shorter list's padding
(CVE-2012-2459). The bottom-up vector computation of this root, and the clients
that run it, live under `Impl/`.

Checked claims:

- `combine_binding`: equal parent digests imply equal child pairs, or the two
  specified 64-byte node inputs collide under double-SHA-256.
- `root_binding_of_length_eq`: between equal-length lists, the root identifies
  the list — or inputs at a common tree path collide under double-SHA-256.
- `root_binding_of_canonical`: between nonempty canonical lists of equal enclosing
  width, the root identifies the list — or inputs at a common tree path collide.
  This is the binding the canonicality rule exists to restore.
- `Block.merkleCommits` (in `Block/Commitment.lean`): the consensus condition —
  a canonical txid list whose root is the header's. Checked on the genesis
  block and block 170 at build time, and on all 1866 transactions of block
  481824 under `lake test`, which with the header-hash check pins every
  transaction byte of the fixture (txids → merkle root → header →
  proof-of-work hash).

Why it matters: this is the first consensus-validity leaf — the commitment
that ties a block's body to the header that proof of work covers. The known
residual is documented rather than papered over: equal enclosing widths are a
hypothesis because a 64-byte transaction can confuse a leaf with an interior
node across heights (the ambiguity the Great Consensus Cleanup proposes to
close); for block validity the transaction count is in hand, so the hypothesis
is free.

## SHA-1, RIPEMD-160 and HASH160

Computable SHA-1 (FIPS 180-4) and RIPEMD-160 (from the original
specification), and Bitcoin's `hash160 = ripemd160 ∘ sha256`. Script's
`OP_SHA1`, `OP_RIPEMD160` and `OP_HASH160` call these and nothing else.

Checked claims:

- `Sha1.sha1_length`, `Ripemd160.ripemd160_length` and
  `Hash160.hash160_length`: each digest is exactly 20 bytes for every message.

Why it matters: pay-to-pubkey-hash, pay-to-script-hash and the SegWit v0
programs all commit to keys and scripts through these digests, so the
independent spend rule needs its own definitions of them.
[SHA-1](Sha1.lean) · [RIPEMD-160](Ripemd160.lean) · [HASH160](Hash160.lean) · [Vectors](../../Tests/ScriptHashes.lean)

## `BtcLean.Secp256k1`

The secp256k1 curve as a readable, executable specification: field
arithmetic on reduced naturals, affine points with a point at infinity, the
chord-and-tangent operations, public-key parsing as consensus accepts it
(x-only, compressed, uncompressed and hybrid), BIP340 tagged hashes and
BIP340 Schnorr verification.

Checked claims:

- `Point.generator_onCurve`, `liftX_onCurve` and `parseSec1_onCurve`: the
  generator, every lifted x coordinate and every parsed public key satisfy
  the curve equation with reduced coordinates.
- `liftX_hasEvenY`: lifting an x coordinate returns the point with even y.
- `parseSec1_serializeUncompressed`: parsing the uncompressed encoding of an
  on-curve point returns that point.
- `Schnorr.verify_eq_false_of_pubkey_length_ne` and
  `Schnorr.verify_eq_false_of_sig_length_ne`: verification rejects any key
  that is not 32 bytes and any signature that is not 64 bytes.

The official BIP340 verification vectors pass. The group structure of these
definitions is proved in the next section.

Why it matters: signature checks decide most spends, and the Go-source proof
of btcd's Script engine treats its cryptographic calls as trusted against
exactly these definitions.
[Curve and keys](Secp256k1/) · [Vectors](../../Tests/Secp256k1.lean) · [BIP340](https://bips.dev/340/)

## secp256k1 is an elliptic-curve group over a prime field

The executable definitions above are proved to be the elliptic-curve group
of `y² = x³ + 7` over a proved-prime field. `p` and `n` are prime by Pratt
certificates that the kernel checks (`decide +kernel` over a fuelled
`powMod`, no `native_decide`). The `Nat` field operations are the field
operations of `ZMod p` under the cast. On-curve points map injectively to
mathlib's Weierstrass points, and the map carries the hand-written
chord-and-tangent `add`, `neg` and double-and-add `smul` to mathlib's group
operations, so the group axioms transfer. The kernel evaluates
`n • G = O`. Finally, the curve has exactly `n` points (cofactor 1), without
Hasse's bound: the group has at most `2p + 1` points (two per `x`, plus `O`),
`n` divides its order, `2p + 1 < 3n`, and the order is not `2n` because no
point has order 2 (`-7` is not a cube modulo `p`, one modular power checked
by the kernel).

Checked claims:

- `fieldPrime_prime` and `groupOrder_prime`: `p` and `n` are prime.
- `Field.natCast_add`, `Field.natCast_mul`, `Field.natCast_sub`,
  `Field.natCast_inv` and `Field.natCast_inj`: the cast to `ZMod p` carries
  each field operation to the field operation and is injective on `[0, p)`;
  the Fermat inverse is the field inverse.
- `Field.mul_sqrtCandidate`: `c ^ ((p + 1) / 4)` squares to `c` whenever `c`
  has a square root.
- `Point.toMathlib_injective`, `Point.toMathlib_add`, `Point.toMathlib_neg`
  and `Point.toMathlib_smul`: on the curve, the map to mathlib's
  `WeierstrassCurve.Affine.Point` is injective and a homomorphism.
- `Point.add_onCurve` and `Point.smul_onCurve`: addition and scalar
  multiplication keep points on the curve.
- `Point.add_comm`, `Point.add_assoc`, `Point.add_neg_self`, `Point.smul_add`
  and `Point.smul_mul`: the group axioms and the scalar action, for points on
  the curve.
- `Point.smul_groupOrder_generator` and `Point.smul_generator_eq_infinity_iff`:
  `n • G = O`, and `k • G = O` exactly when `n ∣ k`.
- `Point.smul_groupOrder_sub`: for a point with `n • P = O`, such as any
  multiple of `G`, `((n - e) mod n) • P = -(e • P)`.
- `natCard_point`: mathlib's point group of the curve over `ZMod p` has
  exactly `n` elements (from `natCard_point_le`, `|E| ≤ 2p + 1`, and
  `addOrderOf_ne_two`, which rests on `neg_seven_not_cube`).
- `Point.smul_groupOrder_of_onCurve`: `n • P = O` for every point `P` on the
  curve.
- `Point.exists_smul_generator_eq`: every point on the curve is `k • G` for
  some `k`.
- `Ecdsa.mul_scalarInv`: `scalarInv a` is the inverse of `a` modulo `n`.

Why it matters: the Go-source proofs of btcd's ECDSA and Schnorr checks
assumed the closure of `add`, the primality of `p` and the cofactor fact as
hypotheses. They are now theorems here, and correctness arguments about
signatures (that a signature made with the private key verifies) can be
stated over a real group instead of a formula. The Go-source hypothesis
structures use them (in `Verification/Btcd/Txscript/Crypto/Secp/`):
`CurveFacts` is proved from `Point.add_onCurve`, `SchnorrFacts` from
`Point.smul_groupOrder_of_onCurve`, `SchnorrFacts.prime` from
`fieldPrime_prime`, and `SchnorrFacts.smul_neg` from
`Point.smul_groupOrder_sub`, so those proofs assume no fact about the curve
([issue 21](https://github.com/Roasbeef/btclean/issues/21)).
[Primality](Secp256k1/Primality.lean) · [Field bridge](Secp256k1/FieldBridge.lean) · [Weierstrass bridge](Secp256k1/Weierstrass.lean) · [Group law](Secp256k1/GroupLaw.lean) · [Order of G](Secp256k1/Order.lean) · [Cofactor](Secp256k1/Cofactor.lean)

## ECDSA verification and DER signature parsing

Legacy and SegWit v0 signatures are ECDSA over secp256k1, encoded in DER.
Consensus parses them two ways: every signature goes through the tolerant
parser Bitcoin Core calls `ecdsa_signature_parse_der_lax`, and after BIP66 a
signature must first pass the strict encoding check. `Der.isStrict` and
`Der.parseLax` are those two rules, and `Ecdsa.verifyEncoded` is the whole
check from key, signature and digest bytes, including the normalisation of
`s` that makes consensus accept both `s` and `n - s`.

Checked claims:

- `Der.isValidSignatureEncoding_append_singleton`: BIP66's check on a
  signature with its hash-type byte equals `isStrict` on the signature
  without it, for every hash-type byte.
- `Der.parseLax_eq_parseStrict`: on a strict encoding whose integers are
  below the group order, the tolerant parser returns the same pair.
- `Der.parseLax_lt`: the tolerant parser never returns a value at or above
  the group order; an overflowing integer yields zero.
- `Ecdsa.verify_eq_false_of_r_eq_zero` and its three companions:
  verification rejects `r` or `s` equal to zero or at or above the order.
- `Ecdsa.verifyLowS_sub` and `Ecdsa.verifyEncoded_eq_of_parseLax_sub`: the
  verdict is the same for `s` and `n - s`.

Sixty-six Wycheproof rows covering every flag in its secp256k1 file pass
with strict checking on and off. On all 476 rows (all run by `lake test`) the strict verdict equals
Wycheproof's; 35 rows it marks invalid are accepted by the tolerant parser,
each for a documented encoding reason. The inverse property of `scalarInv`
is proved (`Ecdsa.mul_scalarInv`); correctness against signing is not yet
stated, though the group law it needs now is.

Why it matters: the difference between the two parsers is consensus
history, and a rule that got either wrong would disagree with the chain
before or after BIP66.
[DER](Secp256k1/Der.lean) · [ECDSA](Secp256k1/Ecdsa.lean) · [Vectors](../../Tests/Ecdsa.lean) · [BIP66](https://bips.dev/66/)
