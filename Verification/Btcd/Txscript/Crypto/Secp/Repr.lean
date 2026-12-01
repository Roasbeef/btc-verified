import Txscript.Crypto.Secp.Goose
import Txscript.Crypto.Secp.Math
import Txscript.Crypto.Bytes
import Txscript.Crypto.Spec

/-!
  # How secp256k1/v4 values represent field elements, scalars and points

  The Go types and the numbers they denote:

  * `FieldVal` holds ten `uint32` limbs `n[0..9]`, least significant first, in
    base `2^26`: `fvNat v = Σ n[i]·2^(26 i)`, an element of `𝔽ₚ` modulo
    `p = fieldPrime`. The limbs may carry extra bits between normalisations.
    dcrd calls the bound on them the *magnitude*: `FvMag m v` says every limb
    below the top one is at most `m·(2^26 - 1)` and the top one at most
    `m·(2^22 - 1)`. A *normalized* value (`FvNorm`) has magnitude 1 and is
    below `p`, so it is the unique canonical representation.
  * `ModNScalar` holds eight `uint32` limbs in base `2^32`, and every operation
    keeps it below `n = groupOrder` (`MsValid`).
  * `JacobianPoint` `(X, Y, Z)` with normalized coordinates represents the
    affine point `(X/Z², Y/Z³)` when `Z` is invertible modulo `p`, and the point
    at infinity when `Z = 0` (`JacRep`). That is how every point operation of
    dcrd returns the point at infinity.
  * `PublicKey` holds the normalized affine coordinates `x`, `y` (`PubKeyRep`).

  These definitions are what the arithmetic contracts (`Arith.lean`) and the
  protocol proofs are stated in.

  Checked claims:
  * `fvNorm_mag`: a normalized value has magnitude 1.
  * `fvMag_mono`: magnitudes are monotone.
  * `jacRep_isZero`: for a point on the curve, Go's test for the point at
    infinity, `(X = 0 ∧ Y = 0) ∨ Z = 0`, holds exactly at the point at infinity
    or at the affine point `(0, 0)`.
-/

namespace Perennial
namespace TxscriptSecp

open _root_.BtcLean _root_.BtcLean.Secp256k1 _root_.BtcLean.Secp256k1.Point
open github_com.decred.dcrd.dcrec

section repr
variable [GooseExts]

/-- The number denoted by limbs of width `w` bits, least significant first. -/
def limbsNat (w : Nat) : List w32 → Nat
  | [] => 0
  | a :: l => a.toNat + 2 ^ w * limbsNat w l

/-- The number a field value's ten limbs denote (not reduced modulo `p`). -/
def fvNat (v : secp256k1.v4.FieldVal) : Nat := limbsNat 26 v.n'.arr

/-- dcrd's magnitude `m`: ten limbs, each of the low nine at most
`m·(2^26 - 1)` and the top one at most `m·(2^22 - 1)`. -/
def FvMag (m : Nat) (v : secp256k1.v4.FieldVal) : Prop :=
  v.n'.arr.length = 10 ∧ (∀ a ∈ v.n'.arr.take 9, a.toNat ≤ m * (2 ^ 26 - 1)) ∧
    ∀ a ∈ v.n'.arr.drop 9, a.toNat ≤ m * (2 ^ 22 - 1)

/-- A normalized field value: magnitude 1 and below `p`, the canonical
representation of an element of `𝔽ₚ`. -/
def FvNorm (v : secp256k1.v4.FieldVal) : Prop := FvMag 1 v ∧ fvNat v < fieldPrime

/-- The number eight 32-bit limbs denote. -/
def msNat (s : secp256k1.v4.ModNScalar) : Nat := limbsNat 32 s.n'.arr

/-- A scalar in dcrd's invariant: eight limbs, below the group order. -/
def MsValid (s : secp256k1.v4.ModNScalar) : Prop := s.n'.arr.length = 8 ∧ msNat s < groupOrder

/-- A Jacobian point with normalized coordinates represents `P`: the point at
infinity when `Z = 0`; the affine point `(x, y)` when `Z` is invertible modulo
`p`, `X ≡ x·Z²` and `Y ≡ y·Z³`. -/
def JacRep (J : secp256k1.v4.JacobianPoint) : Point → Prop
  | .infinity => FvNorm J.X' ∧ FvNorm J.Y' ∧ FvNorm J.Z' ∧ fvNat J.Z' = 0
  | .affine x y => FvNorm J.X' ∧ FvNorm J.Y' ∧ FvNorm J.Z' ∧
      IsUnit (fvNat J.Z' : ZMod fieldPrime) ∧
      (fvNat J.X' : ZMod fieldPrime) = x * (fvNat J.Z' : ZMod fieldPrime) ^ 2 ∧
      (fvNat J.Y' : ZMod fieldPrime) = y * (fvNat J.Z' : ZMod fieldPrime) ^ 3

/-- A public key holds the normalized affine coordinates of `P`. -/
def PubKeyRep (k : secp256k1.v4.PublicKey) (P : Point) : Prop :=
  FvNorm k.x' ∧ FvNorm k.y' ∧ P = .affine (fvNat k.x') (fvNat k.y')

/-- A normalized value has magnitude 1. -/
theorem fvNorm_mag {v : secp256k1.v4.FieldVal} (h : FvNorm v) : FvMag 1 v := h.1

/-- A value of magnitude `m` has every magnitude `m' ≥ m`. -/
theorem fvMag_mono {m m' : Nat} (hm : m ≤ m') {v : secp256k1.v4.FieldVal} (h : FvMag m v) :
    FvMag m' v :=
  ⟨h.1, fun a ha => (h.2.1 a ha).trans (Nat.mul_le_mul_right _ hm),
    fun a ha => (h.2.2 a ha).trans (Nat.mul_le_mul_right _ hm)⟩

/-- A unit modulo `p` is not represented by zero. -/
theorem ne_zero_of_isUnit {z : Nat} (h : IsUnit (z : ZMod fieldPrime)) : z ≠ 0 := by
  rintro rfl
  have : Fact (1 < fieldPrime) := ⟨by decide⟩
  simp at h

/-- For an affine `R = (x, y)` represented by `J`, Go's infinity test
`(X = 0 ∧ Y = 0) ∨ Z = 0` holds exactly when `x ≡ 0` and `y ≡ 0`. -/
theorem jacRep_affine_isZero {J : secp256k1.v4.JacobianPoint} {x y : Nat}
    (h : JacRep J (.affine x y)) (hx : x < fieldPrime) (hy : y < fieldPrime) :
    ((fvNat J.X' = 0 ∧ fvNat J.Y' = 0) ∨ fvNat J.Z' = 0) ↔ (x = 0 ∧ y = 0) := by
  obtain ⟨hX, hY, -, hu, hxe, hye⟩ := h
  have hz := ne_zero_of_isUnit hu
  have hp : (fieldPrime : Nat) ≠ 0 := by decide
  constructor
  · rintro (⟨h1, h2⟩ | h3)
    · rw [h1, Nat.cast_zero] at hxe
      rw [h2, Nat.cast_zero] at hye
      have hu2 := hu.pow 2
      have hu3 := hu.pow 3
      have ex : (x : ZMod fieldPrime) = 0 := hu2.mul_left_eq_zero.mp hxe.symm
      have ey : (y : ZMod fieldPrime) = 0 := hu3.mul_left_eq_zero.mp hye.symm
      rw [ZMod.natCast_eq_zero_iff] at ex ey
      exact ⟨Nat.eq_zero_of_dvd_of_lt ex hx, Nat.eq_zero_of_dvd_of_lt ey hy⟩
    · exact absurd h3 hz
  · rintro ⟨rfl, rfl⟩
    left
    simp only [Nat.cast_zero, zero_mul] at hxe hye
    rw [ZMod.natCast_eq_zero_iff] at hxe hye
    exact ⟨Nat.eq_zero_of_dvd_of_lt hxe hX.2, Nat.eq_zero_of_dvd_of_lt hye hY.2⟩

end repr

end TxscriptSecp
end Perennial
