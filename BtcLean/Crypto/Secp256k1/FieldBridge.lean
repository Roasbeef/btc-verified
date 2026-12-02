import BtcLean.Crypto.Secp256k1.PowMod
import BtcLean.Crypto.Secp256k1.Primality
import Mathlib.FieldTheory.Finite.Basic
/-!
  # The `Nat` field operations are the field `ZMod p`

  `Secp256k1.Field` computes in `𝔽ₚ` with `Nat`s in `[0, p)`. This module
  shows that the cast `ℕ → ZMod p` carries each operation to the field
  operation of `ZMod p`, which is a field because `p` is prime
  (`instFactPrimeFieldPrime`). Two reduced values are equal exactly when their
  casts are, so a `Nat` identity between reduced results can be proved in the
  field and read back.

  Checked claims:
  - `natCast_inj`: on `[0, p)` the cast to `ZMod p` is injective.
  - `natCast_add`, `natCast_mul`, `natCast_sub`, `natCast_powMod`: addition,
    multiplication, subtraction (of a reduced subtrahend) and modular powers
    are the `ZMod p` operations (`natCast_neg` in `Field` covers negation).
  - `natCast_inv`: `inv a` is the field inverse `a⁻¹` (with `0⁻¹ = 0`), by
    Fermat's little theorem; `mul_inv`: `a * inv a ≡ 1` for `a ≢ 0`.
  - `natCast_sqrtCandidate_sq`, `mul_sqrtCandidate`: if `c` has a square root
    in `𝔽ₚ`, then `sqrtCandidate c` is one (`p ≡ 3 (mod 4)`).
-/

namespace BtcLean.Secp256k1

namespace Field

/-- Two values below `p` are equal exactly when their casts to `ZMod p` are
equal. -/
theorem natCast_inj {a b : Nat} (ha : a < fieldPrime) (hb : b < fieldPrime) :
    (a : ZMod fieldPrime) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The field sum `add a b`, cast to `ZMod p`, is `a + b`. -/
theorem natCast_add (a b : Nat) :
    ((add a b : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime) + b := by
  rw [add, ZMod.natCast_mod, Nat.cast_add]

/-- The field product `mul a b`, cast to `ZMod p`, is `a * b`. -/
theorem natCast_mul (a b : Nat) :
    ((mul a b : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime) * b := by
  rw [mul, ZMod.natCast_mod, Nat.cast_mul]

/-- For `b ≤ p`, the field difference `sub a b`, cast to `ZMod p`, is
`a - b`. -/
theorem natCast_sub (a : Nat) {b : Nat} (hb : b ≤ fieldPrime) :
    ((sub a b : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime) - b := by
  rw [sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self, zero_sub,
    sub_eq_add_neg]

/-- The modular power `powMod a e p`, cast to `ZMod p`, is `a ^ e`. -/
theorem natCast_powMod (a e : Nat) :
    ((powMod a e fieldPrime : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime) ^ e := by
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- In `ZMod p`, every element raised to the power `p - 2` is its inverse
(with `0⁻¹ = 0`). -/
theorem pow_fieldPrime_sub_two (a : ZMod fieldPrime) : a ^ (fieldPrime - 2) = a⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, zero_pow (by decide)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show fieldPrime - 2 + 1 = fieldPrime - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one ha

/-- The field inverse `inv a`, cast to `ZMod p`, is the inverse `a⁻¹` of `a`
in `ZMod p` (which sends `0` to `0`). -/
theorem natCast_inv (a : Nat) :
    ((inv a : Nat) : ZMod fieldPrime) = (a : ZMod fieldPrime)⁻¹ := by
  rw [inv, natCast_powMod, pow_fieldPrime_sub_two]

/-- For `a` not divisible by `p`, the field product of `a` and `inv a` is
`1`. -/
theorem mul_inv {a : Nat} (ha : a % fieldPrime ≠ 0) : mul a (inv a) = 1 := by
  have hp : 1 < fieldPrime := by decide
  have hne : (a : ZMod fieldPrime) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [← natCast_inj (mul_lt _ _) hp, natCast_mul, natCast_inv, Nat.cast_one,
    mul_inv_cancel₀ hne]

/-- If `c` is a square in `ZMod p`, then the cast of `sqrtCandidate c` squares
to `c`. -/
theorem natCast_sqrtCandidate_sq {c : Nat} (h : ∃ r : ZMod fieldPrime, r ^ 2 = c) :
    ((sqrtCandidate c : Nat) : ZMod fieldPrime) ^ 2 = c := by
  obtain ⟨r, hr⟩ := h
  rw [sqrtCandidate, natCast_powMod, ← hr, ← pow_mul, ← pow_mul,
    show 2 * ((fieldPrime + 1) / 4 * 2) = fieldPrime + 1 by decide, pow_succ,
    ZMod.pow_card, pow_two]

/-- If some `r` has `r * r ≡ c (mod p)`, then the field square of
`sqrtCandidate c` is `c mod p`. -/
theorem mul_sqrtCandidate {c : Nat} (h : ∃ r : Nat, r * r % fieldPrime = c % fieldPrime) :
    mul (sqrtCandidate c) (sqrtCandidate c) = c % fieldPrime := by
  obtain ⟨r, hr⟩ := h
  have hsq : ∃ s : ZMod fieldPrime, s ^ 2 = c := by
    refine ⟨r, ?_⟩
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', hr]
  rw [← natCast_inj (mul_lt _ _) (Nat.mod_lt _ fieldPrime_pos), natCast_mul, ← pow_two,
    natCast_sqrtCandidate_sq hsq, ZMod.natCast_mod]

end Field

end BtcLean.Secp256k1
