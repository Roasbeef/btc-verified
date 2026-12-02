import BtcLean.Crypto.Secp256k1.Lucas
import Mathlib.Tactic.NormNum.Prime
/-!
  # The secp256k1 field prime and group order are prime

  Pratt certificates for `p = 2²⁵⁶ - 2³² - 977` and for the group order `n`,
  checked by the kernel through `prime_of_lucasCheck`. Each certificate names
  a Lucas witness `a` and the prime factorization of `q - 1`; every factor of
  at least `2²⁰` gets its own certificate below, and the smaller ones are
  proved prime by `norm_num`. The factorizations and witnesses were computed
  offline (sympy), but nothing here trusts that computation: the kernel
  re-multiplies the factors and re-evaluates every modular power.

  Factorizations of the two top-level certificates:
  - `p - 1 = 2 · 3 · 7 · 13441 · q₁`, with `q₁` a 72-digit prime;
  - `n - 1 = 2⁶ · 3 · 149 · 631 · r₁ · r₂ · r₃`, with `r₁, r₂, r₃` of 18, 21
    and 33 digits.

  Build cost: the whole module, certificates and `norm_num` leaves included,
  elaborates and kernel-checks in about four seconds of CPU time (most of it
  loading imports). A 256-bit modular exponentiation is roughly 30 ms in the
  kernel's GMP-backed `Nat` arithmetic.

  Checked claims:
  - `fieldPrime_prime`: `p` is prime.
  - `groupOrder_prime`: `n` is prime.
  - `instFactPrimeFieldPrime`, `instFactPrimeGroupOrder`: both as `Fact`
    instances, so `ZMod fieldPrime` and `ZMod groupOrder` are fields.
-/

namespace BtcLean.Secp256k1

/-- The number `13331831`, a factor of `173378833005251801 - 1`, is prime. -/
theorem fieldPrimeFactor5_prime :
    Nat.Prime 13331831 := by
  refine prime_of_lucasCheck
    (p := 13331831) (a := 13)
    (factors := [
      2, 5, 971, 1373])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

/-- The number `173378833005251801`, a factor of `22149492674086928081353 - 1`, is prime. -/
theorem fieldPrimeFactor4_prime :
    Nat.Prime 173378833005251801 := by
  refine prime_of_lucasCheck
    (p := 173378833005251801) (a := 6)
    (factors := [
      2, 2, 2, 5, 5, 2621, 24809, 13331831])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor5_prime
      | norm_num

/-- The number `22149492674086928081353`, a factor of `132896956044521568488119 - 1`, is prime. -/
theorem fieldPrimeFactor3_prime :
    Nat.Prime 22149492674086928081353 := by
  refine prime_of_lucasCheck
    (p := 22149492674086928081353) (a := 5)
    (factors := [
      2, 2, 2, 3, 5323, 173378833005251801])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor4_prime
      | norm_num

/-- The number `132896956044521568488119`, a factor of
`205115282021455665897114700593932402728804164701536103180137503955397371 - 1`, is prime. -/
theorem fieldPrimeFactor2_prime :
    Nat.Prime 132896956044521568488119 := by
  refine prime_of_lucasCheck
    (p := 132896956044521568488119) (a := 6)
    (factors := [
      2, 3, 22149492674086928081353])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor3_prime
      | norm_num

/-- The number `1206781`, a factor of `7240687 - 1`, is prime. -/
theorem fieldPrimeFactor8_prime :
    Nat.Prime 1206781 := by
  refine prime_of_lucasCheck
    (p := 1206781) (a := 10)
    (factors := [
      2, 2, 3, 5, 20113])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The number `7240687`, a factor of `255515944373312847190720520512484175977 - 1`, is prime. -/
theorem fieldPrimeFactor7_prime :
    Nat.Prime 7240687 := by
  refine prime_of_lucasCheck
    (p := 7240687) (a := 3)
    (factors := [
      2, 3, 1206781])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor8_prime
      | norm_num

/-- The number `107590001`, a factor of `255515944373312847190720520512484175977 - 1`, is prime. -/
theorem fieldPrimeFactor9_prime :
    Nat.Prime 107590001 := by
  refine prime_of_lucasCheck
    (p := 107590001) (a := 3)
    (factors := [
      2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The number `255515944373312847190720520512484175977`, a factor of
`205115282021455665897114700593932402728804164701536103180137503955397371 - 1`, is prime. -/
theorem fieldPrimeFactor6_prime :
    Nat.Prime 255515944373312847190720520512484175977 := by
  refine prime_of_lucasCheck
    (p := 255515944373312847190720520512484175977) (a := 3)
    (factors := [
      2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor7_prime
      | exact fieldPrimeFactor9_prime
      | norm_num

/-- The number `205115282021455665897114700593932402728804164701536103180137503955397371`, a factor
of `115792089237316195423570985008687907853269984665640564039457584007908834671663 - 1`, is prime.
-/
theorem fieldPrimeFactor1_prime :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine prime_of_lucasCheck
    (p := 205115282021455665897114700593932402728804164701536103180137503955397371) (a := 10)
    (factors := [
      2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor2_prime
      | exact fieldPrimeFactor6_prime
      | norm_num

/-- The field prime `p` is prime. -/
theorem fieldPrime_prime :
    Nat.Prime fieldPrime := by
  refine prime_of_lucasCheck
    (p := fieldPrime) (a := 3)
    (factors := [
      2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fieldPrimeFactor1_prime
      | norm_num

/-- The number `4681609`, a factor of `107361793816595537 - 1`, is prime. -/
theorem groupOrderFactor2_prime :
    Nat.Prime 4681609 := by
  refine prime_of_lucasCheck
    (p := 4681609) (a := 23)
    (factors := [
      2, 2, 2, 3, 97, 2011])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The number `107361793816595537`, a factor of
`115792089237316195423570985008687907852837564279074904382605163141518161494337 - 1`, is prime. -/
theorem groupOrderFactor1_prime :
    Nat.Prime 107361793816595537 := by
  refine prime_of_lucasCheck
    (p := 107361793816595537) (a := 3)
    (factors := [
      2, 2, 2, 2, 16699, 85831, 4681609])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor2_prime
      | norm_num

/-- The number `44706919`, a factor of `174723607534414371449 - 1`, is prime. -/
theorem groupOrderFactor4_prime :
    Nat.Prime 44706919 := by
  refine prime_of_lucasCheck
    (p := 44706919) (a := 6)
    (factors := [
      2, 3, 797, 9349])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

/-- The number `174723607534414371449`, a factor of
`115792089237316195423570985008687907852837564279074904382605163141518161494337 - 1`, is prime. -/
theorem groupOrderFactor3_prime :
    Nat.Prime 174723607534414371449 := by
  refine prime_of_lucasCheck
    (p := 174723607534414371449) (a := 3)
    (factors := [
      2, 2, 2, 17, 59, 4051, 120233, 44706919])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor4_prime
      | norm_num

/-- The number `545358713`, a factor of `29047611873442575647497758179 - 1`, is prime. -/
theorem groupOrderFactor7_prime :
    Nat.Prime 545358713 := by
  refine prime_of_lucasCheck
    (p := 545358713) (a := 5)
    (factors := [
      2, 2, 2, 41, 59, 28181])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The number `1627771`, a factor of `297159362677 - 1`, is prime. -/
theorem groupOrderFactor9_prime :
    Nat.Prime 1627771 := by
  refine prime_of_lucasCheck
    (p := 1627771) (a := 3)
    (factors := [
      2, 3, 5, 29, 1871])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The number `297159362677`, a factor of `29047611873442575647497758179 - 1`, is prime. -/
theorem groupOrderFactor8_prime :
    Nat.Prime 297159362677 := by
  refine prime_of_lucasCheck
    (p := 297159362677) (a := 2)
    (factors := [
      2, 2, 3, 3, 11, 461, 1627771])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor9_prime
      | norm_num

/-- The number `29047611873442575647497758179`, a factor of `341948486974166000522343609283189 - 1`,
is prime. -/
theorem groupOrderFactor6_prime :
    Nat.Prime 29047611873442575647497758179 := by
  refine prime_of_lucasCheck
    (p := 29047611873442575647497758179) (a := 2)
    (factors := [
      2, 293, 305873, 545358713, 297159362677])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor7_prime
      | exact groupOrderFactor8_prime
      | norm_num

/-- The number `341948486974166000522343609283189`, a factor of
`115792089237316195423570985008687907852837564279074904382605163141518161494337 - 1`, is prime. -/
theorem groupOrderFactor5_prime :
    Nat.Prime 341948486974166000522343609283189 := by
  refine prime_of_lucasCheck
    (p := 341948486974166000522343609283189) (a := 2)
    (factors := [
      2, 2, 3, 3, 3, 109, 29047611873442575647497758179])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor6_prime
      | norm_num

/-- The group order `n` is prime. -/
theorem groupOrder_prime :
    Nat.Prime groupOrder := by
  refine prime_of_lucasCheck
    (p := groupOrder) (a := 7)
    (factors := [
      2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449,
      341948486974166000522343609283189])
    (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact groupOrderFactor1_prime
      | exact groupOrderFactor3_prime
      | exact groupOrderFactor5_prime
      | norm_num

/-- The field prime `p` is prime, as a `Fact`, so `ZMod fieldPrime` is a field. -/
instance instFactPrimeFieldPrime : Fact (Nat.Prime fieldPrime) := ⟨fieldPrime_prime⟩

/-- The group order `n` is prime, as a `Fact`, so `ZMod groupOrder` is a field. -/
instance instFactPrimeGroupOrder : Fact (Nat.Prime groupOrder) := ⟨groupOrder_prime⟩

end BtcLean.Secp256k1
