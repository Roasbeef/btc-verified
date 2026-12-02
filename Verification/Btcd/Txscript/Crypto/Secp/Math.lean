import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Crypto.Secp256k1.Order
import Mathlib.Data.ZMod.Basic

/-!
  # Pure facts the secp256k1 protocol proofs use

  * `CurveFacts`: the fact about the Lean group law the protocol proofs use,
    that `Point.add` keeps points on the curve. `curveFacts` proves it from
    `BtcLean.Secp256k1.Point.add_onCurve`, so it is no longer a hypothesis of
    `SecpEcdsaHyps`.
  * dcrd's final ECDSA check. `Signature.Verify` does not compute the affine
    `x` of `R = u₁G + u₂Q`: it compares `r·Z²` with the Jacobian `X`, and, when
    `r < p - n`, also `(r + n)·Z²`. `ecdsa_xCheck` proves this is the Lean
    rule's `x mod n = r` for an `R` with `x < p` and `Z` invertible.

  Checked claims:
  * `curveFacts`: `Point.add` keeps points on the curve.
  * `smul_onCurve`: under `CurveFacts`, `Point.smul` keeps points on the curve.
  * `fieldPrime_lt_two_groupOrder`: `p < 2n`.
  * `ecdsa_xCheck`: the two comparisons of dcrd's check decide `x mod n = r`.
-/

namespace BtcLean.Btcd.Secp

open BtcLean.Secp256k1 BtcLean.Secp256k1.Point

/-- The group-law fact the protocol proofs assume: the chord-and-tangent
addition of two points on the curve is on the curve. -/
structure CurveFacts : Prop where
  /-- `Point.add` keeps points on the curve. -/
  add_onCurve : ∀ {P Q : Point}, P.OnCurve → Q.OnCurve → (Point.add P Q).OnCurve

/-- `CurveFacts` holds: `Point.add` keeps points on the curve
(`BtcLean.Secp256k1.Point.add_onCurve`). -/
theorem curveFacts : CurveFacts := ⟨fun hP hQ => Point.add_onCurve hP hQ⟩

/-- Doubling an affine point is adding it to itself. -/
theorem double_eq_add (P : Point) : Point.double P = Point.add P P := by
  cases P with
  | infinity => rfl
  | affine x y => simp [Point.add]

/-- Under `CurveFacts`, doubling keeps points on the curve. -/
theorem double_onCurve (F : CurveFacts) {P : Point} (h : P.OnCurve) :
    (Point.double P).OnCurve := by
  rw [double_eq_add]; exact F.add_onCurve h h

/-- Under `CurveFacts`, every multiple of a point on the curve is on the curve. -/
theorem smul_onCurve (F : CurveFacts) {P : Point} (h : P.OnCurve) (k : Nat) :
    (Point.smul k P).OnCurve := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [Point.smul]
    split_ifs with hk hodd
    · trivial
    · exact F.add_onCurve (double_onCurve F (ih _ (by omega))) h
    · exact double_onCurve F (ih _ (by omega))

/-- The field prime is below twice the group order. -/
theorem fieldPrime_lt_two_groupOrder : fieldPrime < 2 * groupOrder := by decide

/-- The group order is positive. -/
theorem groupOrder_pos : 0 < groupOrder := by decide

/-- Two values below `p` that are equal in `ZMod p` are equal. -/
theorem eq_of_zmod_eq {a b : Nat} (ha : a < fieldPrime) (hb : b < fieldPrime)
    (h : (a : ZMod fieldPrime) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- With `X ≡ x·Z²` and `Z²` invertible modulo `p`, `c·Z² ≡ X` exactly when
`c ≡ x`. -/
theorem mul_sq_check {x c zsq X : Nat} (hu : IsUnit (zsq : ZMod fieldPrime))
    (hX : (X : ZMod fieldPrime) = x * zsq) :
    (c * zsq % fieldPrime = X % fieldPrime) ↔ (c : ZMod fieldPrime) = x := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hX]
  exact hu.mul_left_inj

/-- dcrd's ECDSA `x` check. For `R` with affine `x < p`, Jacobian `X ≡ x·Z²`
and `Z²` invertible, and `1 ≤ r < n`: comparing `r·Z²` with `X`, and when that
fails and `r < p - n` also `(r + n)·Z²`, decides `x mod n = r`. -/
theorem ecdsa_xCheck {x r zsq X : Nat} (hx : x < fieldPrime) (hrn : r < groupOrder)
    (hu : IsUnit (zsq : ZMod fieldPrime)) (hX : (X : ZMod fieldPrime) = x * zsq) :
    (decide (r * zsq % fieldPrime = X % fieldPrime) ||
      (!decide (fieldPrime - groupOrder ≤ r) &&
        decide ((r + groupOrder) * zsq % fieldPrime = X % fieldPrime))) =
      (x % groupOrder == r) := by
  have hnp := groupOrder_lt_fieldPrime
  have h2n := fieldPrime_lt_two_groupOrder
  have hr : r < fieldPrime := by omega
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_true_iff, beq_iff_eq,
    mul_sq_check hu hX, mul_sq_check hu hX]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · rw [← eq_of_zmod_eq hr hx h, Nat.mod_eq_of_lt hrn]
    · rw [← eq_of_zmod_eq (by omega) hx h2, Nat.add_mod_right, Nat.mod_eq_of_lt hrn]
  · intro h
    by_cases hlt : x < groupOrder
    · left; rw [Nat.mod_eq_of_lt hlt] at h; rw [h]
    · right
      have hx' : x = r + groupOrder := by
        have := Nat.mod_add_div x groupOrder
        have hq : x / groupOrder = 1 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul groupOrder_pos).2 (by omega))
          · exact (Nat.le_div_iff_mul_le groupOrder_pos).2 (by omega)
        rw [hq, Nat.mul_one] at this
        omega
      exact ⟨by omega, by rw [hx']⟩

end BtcLean.Btcd.Secp
