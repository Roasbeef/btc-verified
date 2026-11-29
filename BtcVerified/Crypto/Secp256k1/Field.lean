import Mathlib.Data.ZMod.Basic
/-!
  # The secp256k1 base field and scalar group order

  The curve secp256k1 (SEC 2, §2.4.1) lives over the prime field `𝔽ₚ` with
  `p = 2²⁵⁶ - 2³² - 977`; its generator has prime order
  `n = 0xFFFF…D036_4141`. This module fixes both constants and the field
  arithmetic the curve specification uses.

  Representation. A field element is a `Nat` in `[0, p)`. The operations below
  reduce their result modulo `p`, so they map reduced inputs to reduced
  outputs. `Nat` is the deliberate choice over `ZMod p`: compiled and
  interpreted evaluation run it on GMP, which keeps the BIP340 test vectors
  fast, while `ZMod` only enters through the bridge lemmas (in proofs, never in
  execution). Inversion is Fermat's little theorem, `a⁻¹ = a^(p-2)`, computed
  by square-and-multiply (`powMod`). That is the plainest statement of the
  inverse, and it is exactly the inverse *because `p` is prime*.

  Primality. Neither `p` nor `n` is proved prime here (a Pratt/Pocklington
  certificate is an open obligation). No theorem in this packet needs it: the
  checked claims below hold for any modulus, and the claims that would need
  it (e.g. that `inv` is a two-sided inverse, or that SEC1 decompression finds
  every square root) are not yet stated. When they are, primality enters as an
  explicit `Nat.Prime p` hypothesis or a proved certificate — never an axiom.

  Checked claims:
  - `fieldPrime_mod_four`: `p ≡ 3 (mod 4)`, which is what makes the square
    root a single exponentiation `c^((p+1)/4)`.
  - `fieldPrime_odd`: `p` is odd, so negation flips the parity of a nonzero
    coordinate.
  - `powMod_lt`, `add_lt`, `sub_lt`, `mul_lt`, `neg_lt`: every operation lands
    in `[0, p)` (for any positive modulus).
  - `natCast_neg`: `neg` is negation in `ZMod p` for a reduced input.
-/

namespace BtcVerified.Secp256k1

/-- The field prime `p = 2²⁵⁶ - 2³² - 977` of secp256k1 (SEC 2, §2.4.1). -/
def fieldPrime : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The order `n` of the secp256k1 generator (SEC 2, §2.4.1). -/
def groupOrder : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The curve constant `b = 7` in `y² = x³ + 7` (`a = 0`). -/
def curveB : Nat := 7

/-- The field prime written in hex is `2²⁵⁶ - 2³² - 977`. -/
theorem fieldPrime_eq : fieldPrime = 2 ^ 256 - 2 ^ 32 - 977 := by decide

/-- The field prime is congruent to 3 modulo 4. -/
theorem fieldPrime_mod_four : fieldPrime % 4 = 3 := by decide

/-- The field prime is odd. -/
theorem fieldPrime_odd : fieldPrime % 2 = 1 := by decide

/-- The field prime is positive. -/
theorem fieldPrime_pos : 0 < fieldPrime := by decide

/-- The group order is smaller than the field prime. -/
theorem groupOrder_lt_fieldPrime : groupOrder < fieldPrime := by decide

/-- `base ^ exp mod m`, by right-to-left square-and-multiply on the bits of
`exp`. -/
def powMod (base exp m : Nat) : Nat :=
  if exp = 0 then 1 % m
  else
    let half := powMod (base * base % m) (exp / 2) m
    if exp % 2 = 1 then base % m * half % m else half
termination_by exp
decreasing_by omega

/-- A modular power is below its (positive) modulus. -/
theorem powMod_lt (base exp m : Nat) (hm : 0 < m) : powMod base exp m < m := by
  unfold powMod
  split
  · exact Nat.mod_lt _ hm
  · split
    · exact Nat.mod_lt _ hm
    · exact powMod_lt _ _ _ hm
termination_by exp
decreasing_by omega

namespace Field

/-- Field addition: `(a + b) mod p`. -/
def add (a b : Nat) : Nat := (a + b) % fieldPrime

/-- Field negation of a reduced element: `(p - a) mod p`, so `neg 0 = 0`. -/
def neg (a : Nat) : Nat := (fieldPrime - a) % fieldPrime

/-- Field subtraction of reduced elements: `a + (p - b)`, reduced. -/
def sub (a b : Nat) : Nat := (a + (fieldPrime - b)) % fieldPrime

/-- Field multiplication: `(a * b) mod p`. -/
def mul (a b : Nat) : Nat := a * b % fieldPrime

/-- Field inverse by Fermat's little theorem: `a^(p-2) mod p`. It sends `0`
to `0`; for nonzero `a` it is the inverse because `p` is prime. -/
def inv (a : Nat) : Nat := powMod a (fieldPrime - 2) fieldPrime

/-- Field square root candidate `c^((p+1)/4) mod p`. Because `p ≡ 3 (mod 4)`
this is a square root of `c` whenever `c` has one; callers must check the
result squares back to `c`. -/
def sqrtCandidate (c : Nat) : Nat := powMod c ((fieldPrime + 1) / 4) fieldPrime

/-- A field sum is reduced. -/
theorem add_lt (a b : Nat) : add a b < fieldPrime := Nat.mod_lt _ fieldPrime_pos

/-- A field negation is reduced. -/
theorem neg_lt (a : Nat) : neg a < fieldPrime := Nat.mod_lt _ fieldPrime_pos

/-- A field difference is reduced. -/
theorem sub_lt (a b : Nat) : sub a b < fieldPrime := Nat.mod_lt _ fieldPrime_pos

/-- A field product is reduced. -/
theorem mul_lt (a b : Nat) : mul a b < fieldPrime := Nat.mod_lt _ fieldPrime_pos

/-- A field inverse is reduced. -/
theorem inv_lt (a : Nat) : inv a < fieldPrime := powMod_lt _ _ _ fieldPrime_pos

/-- A square-root candidate is reduced. -/
theorem sqrtCandidate_lt (c : Nat) : sqrtCandidate c < fieldPrime :=
  powMod_lt _ _ _ fieldPrime_pos

/-- For `a ≤ p`, the field negation of `a`, cast to `ZMod p`, is `-a`. -/
theorem natCast_neg {a : Nat} (ha : a ≤ fieldPrime) :
    ((neg a : Nat) : ZMod fieldPrime) = -(a : ZMod fieldPrime) := by
  rw [neg, ZMod.natCast_mod, Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

end Field

end BtcVerified.Secp256k1
