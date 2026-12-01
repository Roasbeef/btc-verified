import Txscript.Crypto.Secp.Repr

/-!
  # The pure steps of dcrd's ECDSA verifier

  `Signature.Verify` computes `R = u₁G + u₂Q` as a Jacobian point, rejects it
  when Go's infinity test `(X = 0 ∧ Y = 0) ∨ Z = 0` holds, and otherwise
  compares `r·Z²` and possibly `(r + n)·Z²` with `X`. These lemmas connect each
  step with `Ecdsa.verify`.

  Checked claims:
  * `verify_eq_ofR`: for `r`, `s` in `[1, n - 1]`, `Ecdsa.verify` is
    `ofR` of `R`: false at infinity, else `x mod n = r`.
  * `ofR_eq_false_of_test`: when Go's infinity test holds on a representation
    of a point on the curve, `ofR` is false (for `r ≠ 0`).
  * `affine_of_not_test`: when it fails, the point is affine with `x < p`,
    `Z` invertible and `X ≡ x·Z²`.
  * `ofR_eq_check`: then dcrd's comparisons decide `ofR`.
-/

namespace Perennial
namespace TxscriptSecp

open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open _root_.BtcLean.Btcd.Secp
open github_com.decred.dcrd.dcrec

/-- The last step of `Ecdsa.verify` on `R`: false at infinity, else `x mod n = r`. -/
def ofR (R : Point) (r : Nat) : Bool :=
  match R with
  | .infinity => false
  | .affine x _ => x % groupOrder == r

/-- For `r`, `s` in `[1, n - 1]`, `Ecdsa.verify` is `ofR` of
`(z·s⁻¹)·G + (r·s⁻¹)·Q`. -/
theorem verify_eq_ofR (P : Point) (z r s : Nat) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hrn : r < groupOrder) (hsn : s < groupOrder) :
    Ecdsa.verify P z r s =
      ofR (Point.add (Point.smul (z % groupOrder * Ecdsa.scalarInv s % groupOrder) generator)
        (Point.smul (r * Ecdsa.scalarInv s % groupOrder) P)) r := by
  unfold Ecdsa.verify
  rw [if_pos ⟨by omega, hrn, by omega, hsn⟩]
  rfl

section
variable [GooseExts]

/-- When Go's infinity test holds on a representation of a point on the
curve, `ofR` is false for `r ≠ 0`. -/
theorem ofR_eq_false_of_test {J : secp256k1.v4.JacobianPoint} {R : Point} {r : Nat}
    (hJ : JacRep J R) (hR : R.OnCurve) (hr0 : r ≠ 0)
    (ht : (fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) : ofR R r = false := by
  cases R with
  | infinity => rfl
  | affine x y =>
    obtain ⟨rfl, rfl⟩ := (jacRep_affine_isZero hJ hR.1 hR.2.1).mp ht
    simp only [ofR, Nat.zero_mod, beq_eq_false_iff_ne]
    exact fun h => hr0 h.symm

/-- When Go's infinity test fails on a representation of a point on the
curve, the point is affine with `x < p`, `Z` invertible and `X ≡ x·Z²`. -/
theorem affine_of_not_test {J : secp256k1.v4.JacobianPoint} {R : Point}
    (hJ : JacRep J R) (hR : R.OnCurve)
    (ht : ¬((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0)) :
    ∃ x y, R = .affine x y ∧ x < fieldPrime ∧ IsUnit (fvNat J.Z' : ZMod fieldPrime) ∧
      (fvNat J.X' : ZMod fieldPrime) = x * (fvNat J.Z' : ZMod fieldPrime) ^ 2 := by
  cases R with
  | infinity => exact absurd (Or.inr hJ.2.2.2) ht
  | affine x y => exact ⟨x, y, rfl, hR.1, hJ.2.2.2.1, hJ.2.2.2.2.1⟩

/-- A represented point has normalized coordinates. -/
theorem jacRep_norm {J : secp256k1.v4.JacobianPoint} {R : Point} (h : JacRep J R) :
    FvNorm J.X' ∧ FvNorm J.Y' ∧ FvNorm J.Z' := by
  cases R with
  | infinity => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | affine x y => exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A public key's coordinates with `Z = 1` represent its point. -/
theorem jacRep_of_pubKey {k : secp256k1.v4.PublicKey} {P : Point} (hk : PubKeyRep k P)
    {z : secp256k1.v4.FieldVal} (hz : FvNorm z) (hz1 : fvNat z = 1) :
    JacRep ⟨k.x', k.y', z⟩ P := by
  obtain ⟨hx, hy, rfl⟩ := hk
  refine ⟨hx, hy, hz, ?_, ?_, ?_⟩ <;> simp [hz1]

end

/-- dcrd's comparisons decide `ofR` for an affine `R` with `x < p`: with
`zsq ≡ Z²`, `Z` invertible and `X ≡ x·Z²` (`X < p`), and `1 ≤ r < n`. -/
theorem ofR_eq_check {x y r Z zsq X : Nat} (hx : x < fieldPrime) (hrn : r < groupOrder)
    (hX : X < fieldPrime) (hu : IsUnit (Z : ZMod fieldPrime))
    (hXe : (X : ZMod fieldPrime) = x * (Z : ZMod fieldPrime) ^ 2)
    (hz : zsq % fieldPrime = Z * Z % fieldPrime) :
    (decide (r * zsq % fieldPrime = X) ||
      (!decide (fieldPrime - groupOrder ≤ r) &&
        decide ((r + groupOrder) * zsq % fieldPrime = X))) = ofR (.affine x y) r := by
  have hzc : (zsq : ZMod fieldPrime) = (Z : ZMod fieldPrime) ^ 2 := by
    rw [← ZMod.natCast_eq_natCast_iff'] at hz; rw [hz]; push_cast; ring
  have h := ecdsa_xCheck (x := x) (r := r) (zsq := zsq) (X := X) hx hrn
    (by rw [hzc]; exact hu.pow 2) (by rw [hzc, hXe])
  rw [Nat.mod_eq_of_lt hX] at h
  exact h

end TxscriptSecp
end Perennial
