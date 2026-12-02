import BtcLean.Crypto.Secp256k1.Weierstrass
/-!
  # The group law of secp256k1 points

  The points on the curve form an abelian group under the chord-and-tangent
  `add` of `Secp256k1.Point`, with `O` as identity and `neg` as inverse, and
  `smul` is the scalar action of `ℕ`. Each axiom is read back from mathlib's
  `AddCommGroup` on `curve.toAffine.Point` through `toMathlib`, which is
  injective on the curve and carries `add`, `neg` and `smul` to the group
  operations (`Secp256k1.Weierstrass`).

  Every statement assumes its points are on the curve (`OnCurve`, which
  includes reduced coordinates); off the curve `add` is just a formula and
  the axioms need not hold.

  Checked claims:
  - `Point.add_comm`: `P + Q = Q + P`.
  - `Point.add_assoc`: `(P + Q) + R = P + (Q + R)`.
  - `add_neg_self`, `neg_add_self`: `P + (-P) = O = (-P) + P`.
  - `smul_one`: `1 • P = P`.
  - `smul_add`: `(a + b) • P = a • P + b • P`.
  - `smul_mul`: `(a * b) • P = a • (b • P)`.
  - `smul_neg`: `k • (-P) = -(k • P)`.
-/

namespace BtcLean.Secp256k1

namespace Point

/-- Addition of points on the curve is commutative: `add P Q = add Q P`. -/
protected theorem add_comm {P Q : Point} (hP : P.OnCurve) (hQ : Q.OnCurve) :
    add P Q = add Q P :=
  toMathlib_injective (add_onCurve hP hQ) (add_onCurve hQ hP) <| by
    rw [toMathlib_add hP hQ, toMathlib_add hQ hP, add_comm]

/-- Addition of points on the curve is associative:
`add (add P Q) R = add P (add Q R)`. -/
protected theorem add_assoc {P Q R : Point} (hP : P.OnCurve) (hQ : Q.OnCurve)
    (hR : R.OnCurve) : add (add P Q) R = add P (add Q R) := by
  have hPQ := add_onCurve hP hQ
  have hQR := add_onCurve hQ hR
  refine toMathlib_injective (add_onCurve hPQ hR) (add_onCurve hP hQR) ?_
  rw [toMathlib_add hPQ hR, toMathlib_add hP hQ, toMathlib_add hP hQR, toMathlib_add hQ hR,
    add_assoc]

/-- A point on the curve plus its negation is the point at infinity. -/
theorem add_neg_self {P : Point} (hP : P.OnCurve) : add P P.neg = infinity := by
  have hN := neg_onCurve hP
  refine (toMathlib_eq_zero_iff (add_onCurve hP hN)).1 ?_
  rw [toMathlib_add hP hN, toMathlib_neg hP, add_neg_cancel]

/-- The negation of a point on the curve plus the point is the point at
infinity. -/
theorem neg_add_self {P : Point} (hP : P.OnCurve) : add P.neg P = infinity := by
  rw [Point.add_comm (neg_onCurve hP) hP, add_neg_self hP]

/-- Multiplying a point on the curve by one returns it. -/
theorem smul_one {P : Point} (hP : P.OnCurve) : smul 1 P = P :=
  toMathlib_injective (smul_onCurve hP 1) hP <| by rw [toMathlib_smul hP, one_nsmul]

/-- Scalar multiplication of a point on the curve is additive in the scalar:
`smul (a + b) P = add (smul a P) (smul b P)`. -/
theorem smul_add {P : Point} (hP : P.OnCurve) (a b : Nat) :
    smul (a + b) P = add (smul a P) (smul b P) := by
  have ha := smul_onCurve hP a
  have hb := smul_onCurve hP b
  refine toMathlib_injective (smul_onCurve hP _) (add_onCurve ha hb) ?_
  rw [toMathlib_add ha hb, toMathlib_smul hP, toMathlib_smul hP, toMathlib_smul hP, add_nsmul]

/-- Scalar multiplication of a point on the curve is multiplicative in the
scalar: `smul (a * b) P = smul a (smul b P)`. -/
theorem smul_mul {P : Point} (hP : P.OnCurve) (a b : Nat) :
    smul (a * b) P = smul a (smul b P) := by
  have hb := smul_onCurve hP b
  refine toMathlib_injective (smul_onCurve hP _) (smul_onCurve hb a) ?_
  rw [toMathlib_smul hP, toMathlib_smul hb, toMathlib_smul hP, mul_comm, mul_nsmul]

/-- Multiplying the negation of a point on the curve by `k` is the negation
of multiplying the point by `k`: `smul k (neg P) = neg (smul k P)`. -/
theorem smul_neg {P : Point} (hP : P.OnCurve) (k : Nat) :
    smul k P.neg = (smul k P).neg := by
  have hN := neg_onCurve hP
  have hk := smul_onCurve hP k
  refine toMathlib_injective (smul_onCurve hN k) (neg_onCurve hk) ?_
  rw [toMathlib_smul hN, toMathlib_neg hP, toMathlib_neg hk, toMathlib_smul hP]
  exact neg_nsmul _ _

end Point

end BtcLean.Secp256k1
