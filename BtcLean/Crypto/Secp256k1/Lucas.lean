import BtcLean.Crypto.Secp256k1.PowMod
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
/-!
  # Lucas primality certificates checked by the kernel

  Lucas's test (mathlib's `lucas_primality`): `p` is prime if some `a`
  satisfies `a ^ (p - 1) ≡ 1 (mod p)` and `a ^ ((p - 1) / q) ≢ 1 (mod p)` for
  every prime `q` dividing `p - 1`. A certificate for `p` is the witness `a`
  and the prime factorization of `p - 1` as a list with multiplicity; each
  factor needs its own primality proof, by a further certificate or, when it
  is small, by `norm_num`. Nesting certificates this way is a Pratt
  certificate.

  `lucasCheck` is the computable half: it checks that the factors multiply to
  `p - 1` and the modular powers, using the kernel-reducible `powModFuel`.
  `decide +kernel` evaluates it on numerals in the kernel, without
  `native_decide` and without any axiom beyond the standard three.

  Checked claims:
  - `prime_of_lucasCheck`: a passing `lucasCheck p a factors` whose factors
    are all prime proves `p` prime.
-/

namespace BtcLean.Secp256k1

/-- The exponent bound `powModFuel` gets inside `lucasCheck`: exponents below
`2 ^ 512`, which covers every modulus up to 512 bits. -/
def lucasFuel : Nat := 512

/-- The computable part of a Lucas certificate for `p` with witness `a` and
`factors` (the prime factors of `p - 1`, with multiplicity): `p ≥ 2`, the
factors multiply to `p - 1`, `p - 1 < 2 ^ 512`, `a ^ (p - 1) % p = 1`, and
`a ^ ((p - 1) / q) % p ≠ 1` for every listed factor `q`. -/
def lucasCheck (p a : Nat) (factors : List Nat) : Bool :=
  decide (2 ≤ p) && factors.prod == p - 1 && decide (p - 1 < 2 ^ lucasFuel) &&
    powModFuel lucasFuel a (p - 1) p == 1 &&
    factors.all fun q => powModFuel lucasFuel a ((p - 1) / q) p != 1

/-- For `p ≥ 2`, a natural number is `1` in `ZMod p` exactly when it is `1`
modulo `p`. -/
theorem natCast_eq_one_iff_mod {p x : Nat} (hp : 2 ≤ p) :
    (x : ZMod p) = 1 ↔ x % p = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- If `lucasCheck p a factors` passes and every listed factor is prime, then
`p` is prime. -/
theorem prime_of_lucasCheck {p a : Nat} {factors : List Nat}
    (hcheck : lucasCheck p a factors = true) (hprime : ∀ q ∈ factors, q.Prime) :
    p.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne, ne_eq] at hcheck
  obtain ⟨⟨⟨⟨hp, hprod⟩, hbound⟩, hpow⟩, hfactors⟩ := hcheck
  have hle : ∀ q, (p - 1) / q < 2 ^ lucasFuel := fun q =>
    lt_of_le_of_lt (Nat.div_le_self _ _) hbound
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← Nat.cast_pow, natCast_eq_one_iff_mod hp, ← powModFuel_eq a p hbound, hpow]
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).1 hqr, ← Nat.cast_pow,
      Ne, natCast_eq_one_iff_mod hp, ← powModFuel_eq a p (hle r)]
    exact hfactors r hr

end BtcLean.Secp256k1
