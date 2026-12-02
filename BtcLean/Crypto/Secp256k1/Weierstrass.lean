import BtcLean.Crypto.Secp256k1.FieldBridge
import BtcLean.Crypto.Secp256k1.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
/-!
  # secp256k1 points are mathlib's Weierstrass points

  `curve` is `y² = x³ + 7` as a mathlib `WeierstrassCurve` over `ZMod p`
  (`a₁ = a₂ = a₃ = a₄ = 0`, `a₆ = 7`), and `Point.toMathlib` sends a point of
  `Secp256k1.Point` to `curve.toAffine.Point`: `O` to `0`, and a point on the
  curve to the affine point with the cast coordinates. A point that is not on
  the curve also goes to `0`; every theorem below assumes `OnCurve`, which
  includes reduced coordinates.

  The bridge is exact on the curve: `toMathlib` is injective there and
  carries the hand-written chord-and-tangent `add` (including its special
  cases: doubling, `P + (-P)`, and doubling a point with `y = 0`) to
  mathlib's group addition, and `neg` to negation. Mathlib proves that its
  points form an `AddCommGroup` (via the class group of the coordinate ring),
  so `Secp256k1.GroupLaw` reads the group axioms back through this bridge.

  Checked claims:
  - `onCurve_affine_iff`: `OnCurve (x, y)` is reduced coordinates satisfying
    mathlib's `Equation` for `curve`.
  - `nonsingular_of_equation`: every point of `curve` is nonsingular (the
    discriminant `-21168` is nonzero in `ZMod p`).
  - `toMathlib_injective`, `toMathlib_eq_zero_iff`: on the curve, `toMathlib`
    is injective and sends only `O` to `0`.
  - `toMathlib_neg`: `toMathlib (-P) = -toMathlib P`.
  - `add_onCurve`, `toMathlib_add`: `add` keeps points on the curve and
    `toMathlib (P + Q) = toMathlib P + toMathlib Q`.
  - `double_eq_add`: `double P = add P P`.
  - `smul_onCurve`, `toMathlib_smul`: `smul k` keeps points on the curve and
    `toMathlib (k • P) = k • toMathlib P`.
-/

namespace BtcLean.Secp256k1

open WeierstrassCurve

/-- secp256k1 as a mathlib Weierstrass curve over `ZMod p`: `y² = x³ + 7`, that
is `a₁ = a₂ = a₃ = a₄ = 0` and `a₆ = 7`. -/
def curve : WeierstrassCurve (ZMod fieldPrime) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := 7

namespace Point

/-- The point at infinity is on the curve. -/
@[simp] theorem onCurve_infinity : infinity.OnCurve := trivial

/-- A point `(x, y)` of `ZMod p` satisfies the Weierstrass equation of `curve`
exactly when `y ^ 2 = x ^ 3 + 7`. -/
theorem curve_equation_iff (x y : ZMod fieldPrime) :
    curve.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [Affine.equation_iff]
  simp [curve]

/-- The discriminant of `curve` is nonzero in `ZMod p`. -/
theorem curve_Δ_ne_zero : curve.Δ ≠ 0 := by
  have h : curve.Δ = -((21168 : Nat) : ZMod fieldPrime) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
    push_cast
    ring
  rw [h, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  decide

/-- Every point satisfying the equation of `curve` is nonsingular. -/
theorem nonsingular_of_equation {x y : ZMod fieldPrime} (h : curve.toAffine.Equation x y) :
    curve.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).1 h

/-- The affine point `(x, y)` is on the curve exactly when both coordinates
are below `p` and their casts satisfy the equation of `curve`. -/
theorem onCurve_affine_iff (x y : Nat) :
    (affine x y).OnCurve ↔
      x < fieldPrime ∧ y < fieldPrime ∧
        curve.toAffine.Equation (x : ZMod fieldPrime) (y : ZMod fieldPrime) := by
  simp only [OnCurve, curve_equation_iff, curveB]
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [pow_two, pow_three, mul_assoc]

/-- A point on the curve, viewed in mathlib: the point at infinity is `0`, an
affine point on the curve is the mathlib point with the cast coordinates, and
a point off the curve is sent to `0`. -/
noncomputable def toMathlib : Point → curve.toAffine.Point
  | infinity => 0
  | affine x y =>
    if h : (affine x y).OnCurve then
      .some (x : ZMod fieldPrime) (y : ZMod fieldPrime)
        (nonsingular_of_equation ((onCurve_affine_iff x y).1 h).2.2)
    else 0

/-- The point at infinity is sent to `0`. -/
@[simp] theorem toMathlib_infinity : toMathlib infinity = 0 := rfl

/-- An affine point on the curve is sent to the mathlib point with the cast
coordinates. -/
theorem toMathlib_affine {x y : Nat} (h : (affine x y).OnCurve) :
    toMathlib (affine x y) =
      .some (x : ZMod fieldPrime) (y : ZMod fieldPrime)
        (nonsingular_of_equation ((onCurve_affine_iff x y).1 h).2.2) := by
  simp [toMathlib, h]

/-- An affine point with coordinates below `p` whose casts are a nonsingular
point `(x', y')` of `curve` is on the curve and is sent to that mathlib
point. -/
theorem toMathlib_affine_of_cast {x y : Nat} {x' y' : ZMod fieldPrime}
    (hx : x < fieldPrime) (hy : y < fieldPrime) (hx' : (x : ZMod fieldPrime) = x')
    (hy' : (y : ZMod fieldPrime) = y') (h : curve.toAffine.Nonsingular x' y') :
    (affine x y).OnCurve ∧ toMathlib (affine x y) = .some x' y' h := by
  subst hx' hy'
  have hon : (affine x y).OnCurve := (onCurve_affine_iff x y).2 ⟨hx, hy, h.1⟩
  exact ⟨hon, toMathlib_affine hon⟩

/-- On the curve, `toMathlib P = 0` exactly when `P` is the point at
infinity. -/
theorem toMathlib_eq_zero_iff {P : Point} (hP : P.OnCurve) :
    toMathlib P = 0 ↔ P = infinity := by
  cases P with
  | infinity => simp
  | affine x y =>
    rw [toMathlib_affine hP]
    exact ⟨fun h => absurd h (Affine.Point.some_ne_zero _), fun h => nomatch h⟩

/-- On the curve, `toMathlib` is injective: two points on the curve with the
same image are equal. -/
theorem toMathlib_injective {P Q : Point} (hP : P.OnCurve) (hQ : Q.OnCurve)
    (h : toMathlib P = toMathlib Q) : P = Q := by
  cases P with
  | infinity => exact ((toMathlib_eq_zero_iff hQ).1 h.symm).symm
  | affine x₁ y₁ =>
    cases Q with
    | infinity => exact (toMathlib_eq_zero_iff hP).1 h
    | affine x₂ y₂ =>
      rw [toMathlib_affine hP, toMathlib_affine hQ, Affine.Point.some.injEq] at h
      rw [(Field.natCast_inj hP.1 hQ.1).1 h.1, (Field.natCast_inj hP.2.1 hQ.2.1).1 h.2]

/-- On the curve, `toMathlib` commutes with negation:
`toMathlib (neg P) = -toMathlib P`. -/
theorem toMathlib_neg {P : Point} (hP : P.OnCurve) : toMathlib P.neg = -toMathlib P := by
  cases P with
  | infinity => rfl
  | affine x y =>
    rw [toMathlib_affine hP, Affine.Point.neg_some]
    refine (toMathlib_affine_of_cast hP.1 (Field.neg_lt y) rfl ?_ _).2
    rw [Field.natCast_neg hP.2.1.le]
    simp [curve]

/-- Doubling a point is adding it to itself. -/
theorem double_eq_add (P : Point) : double P = add P P := by
  cases P with
  | infinity => rfl
  | affine x y => simp [add]

/-- The chord-and-tangent result `ofSlope ℓ x₁ y₁ x₂`, for reduced
`x₁, y₁, x₂` and a slope whose cast is `L`, is on the curve and is sent to the
mathlib point `(addX x₁ x₂ L, addY x₁ x₂ y₁ L)`, provided that point is
nonsingular. -/
theorem toMathlib_ofSlope {ℓ x₁ y₁ x₂ : Nat} (hx₁ : x₁ < fieldPrime) (hy₁ : y₁ < fieldPrime)
    (hx₂ : x₂ < fieldPrime) {L : ZMod fieldPrime} (hL : (ℓ : ZMod fieldPrime) = L)
    (h : curve.toAffine.Nonsingular (curve.toAffine.addX x₁ x₂ L)
      (curve.toAffine.addY x₁ x₂ y₁ L)) :
    (ofSlope ℓ x₁ y₁ x₂).OnCurve ∧ toMathlib (ofSlope ℓ x₁ y₁ x₂) = .some _ _ h := by
  have hX : ((Field.sub (Field.sub (Field.mul ℓ ℓ) x₁) x₂ : Nat) : ZMod fieldPrime) =
      curve.toAffine.addX x₁ x₂ L := by
    rw [Field.natCast_sub _ hx₂.le, Field.natCast_sub _ hx₁.le, Field.natCast_mul, hL]
    simp [curve, pow_two]
  refine toMathlib_affine_of_cast (Field.sub_lt _ _) (Field.sub_lt _ _) hX ?_ h
  rw [Field.natCast_sub _ hy₁.le, Field.natCast_mul, Field.natCast_sub _ (Field.sub_lt _ _).le,
    hX, hL]
  simp [Affine.addY, curve]
  ring

/-- Adding two points on the curve gives a point on the curve, and `toMathlib`
carries the sum to mathlib's sum: `toMathlib (P + Q) = toMathlib P + toMathlib Q`. -/
theorem add_spec {P Q : Point} (hP : P.OnCurve) (hQ : Q.OnCurve) :
    (add P Q).OnCurve ∧ toMathlib (add P Q) = toMathlib P + toMathlib Q := by
  cases P with
  | infinity => simpa using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity => simpa using hP
    | affine x₂ y₂ =>
      have h₁ := nonsingular_of_equation ((onCurve_affine_iff _ _).1 hP).2.2
      have h₂ := nonsingular_of_equation ((onCurve_affine_iff _ _).1 hQ).2.2
      rw [toMathlib_affine hP, toMathlib_affine hQ]
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ = y₂
        · subst hy
          rw [show add (affine x₁ y₁) (affine x₁ y₁) = double (affine x₁ y₁) by simp [add]]
          by_cases hy0 : y₁ = 0
          · subst hy0
            refine ⟨by simp [double], ?_⟩
            rw [Affine.Point.add_of_Y_eq rfl (by simp [curve])]
            simp [double]
          · have hyF : (y₁ : ZMod fieldPrime) ≠ 0 := by
              rwa [Ne, ← Nat.cast_zero, Field.natCast_inj hP.2.1 fieldPrime_pos]
            have hneg : (y₁ : ZMod fieldPrime) ≠ curve.toAffine.negY x₁ y₁ := by
              intro h
              have h2 : (2 : ZMod fieldPrime) * y₁ = 0 := by
                simp [curve] at h
                linear_combination h
              rcases mul_eq_zero.1 h2 with h2 | h2
              · have : ((2 : Nat) : ZMod fieldPrime) ≠ 0 := by
                  rw [Ne, ZMod.natCast_eq_zero_iff]; decide
                exact this (by exact_mod_cast h2)
              · exact hyF h2
            rw [Affine.Point.add_of_Y_ne hneg]
            simp only [double, hy0, ↓reduceIte]
            refine toMathlib_ofSlope hP.1 hP.2.1 hP.1 ?_ _
            rw [Affine.slope_of_Y_ne rfl hneg, Field.natCast_mul, Field.natCast_mul,
              Field.natCast_inv, Field.natCast_mul, Field.natCast_mul]
            simp [curve]
            ring
        · have hyF : (y₁ : ZMod fieldPrime) ≠ y₂ := by
            rwa [Ne, Field.natCast_inj hP.2.1 hQ.2.1]
          have hneg := (Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl).resolve_left hyF
          rw [Affine.Point.add_of_Y_eq rfl hneg]
          simp [add, hy]
      · have hxF : (x₁ : ZMod fieldPrime) ≠ x₂ := by
          rwa [Ne, Field.natCast_inj hP.1 hQ.1]
        rw [Affine.Point.add_of_X_ne hxF]
        simp only [add, hx, ↓reduceIte]
        refine toMathlib_ofSlope hP.1 hP.2.1 hQ.1 ?_ _
        rw [Affine.slope_of_X_ne hxF, Field.natCast_mul, Field.natCast_inv,
          Field.natCast_sub _ hP.2.1.le, Field.natCast_sub _ hP.1.le, div_eq_mul_inv,
          ← neg_sub (y₂ : ZMod fieldPrime), ← neg_sub (x₂ : ZMod fieldPrime), inv_neg,
          neg_mul_neg]

/-- Adding two points on the curve gives a point on the curve. -/
theorem add_onCurve {P Q : Point} (hP : P.OnCurve) (hQ : Q.OnCurve) : (add P Q).OnCurve :=
  (add_spec hP hQ).1

/-- For points on the curve, `toMathlib (add P Q) = toMathlib P + toMathlib Q`. -/
theorem toMathlib_add {P Q : Point} (hP : P.OnCurve) (hQ : Q.OnCurve) :
    toMathlib (add P Q) = toMathlib P + toMathlib Q :=
  (add_spec hP hQ).2

/-- For a point on the curve, `smul k P` is on the curve and
`toMathlib (smul k P) = k • toMathlib P`. -/
theorem smul_spec {P : Point} (hP : P.OnCurve) (k : Nat) :
    (smul k P).OnCurve ∧ toMathlib (smul k P) = k • toMathlib P := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [smul]
    split_ifs with hk hodd
    · simp [hk]
    all_goals
      obtain ⟨hhalf, hhalf'⟩ := ih (k / 2) (by omega)
      have hd := add_spec hhalf hhalf
      rw [← double_eq_add] at hd
    · refine ⟨add_onCurve hd.1 hP, ?_⟩
      rw [toMathlib_add hd.1 hP, hd.2, hhalf', ← add_nsmul, ← succ_nsmul]
      congr 1
      omega
    · refine ⟨hd.1, ?_⟩
      rw [hd.2, hhalf', ← add_nsmul]
      congr 1
      omega

/-- Multiplying a point on the curve by any scalar gives a point on the
curve. -/
theorem smul_onCurve {P : Point} (hP : P.OnCurve) (k : Nat) : (smul k P).OnCurve :=
  (smul_spec hP k).1

/-- For a point on the curve, `toMathlib (smul k P) = k • toMathlib P`. -/
theorem toMathlib_smul {P : Point} (hP : P.OnCurve) (k : Nat) :
    toMathlib (smul k P) = k • toMathlib P :=
  (smul_spec hP k).2

end Point

end BtcLean.Secp256k1
