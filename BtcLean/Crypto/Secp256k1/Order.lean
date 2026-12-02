import BtcLean.Crypto.Secp256k1.GroupLaw
import BtcLean.Crypto.Secp256k1.Ecdsa
/-!
  # The secp256k1 generator has order `n`

  `smul_groupOrder_generator`, `n • G = O`, is a concrete computation: about
  256 doublings and 128 additions of 256-bit affine points, each with a
  Fermat inverse. The kernel does not reduce `smul`, `powMod` or `Field.inv`
  (they recurse by well-founded recursion), so this module restates the three
  with structural recursion on a fuel argument (`smulFuel`, `doubleFuel`,
  `addFuel`, `invFuel`), proves each equal to the original, and lets
  `decide +kernel` evaluate the fuelled form. The copies exist only for this
  proof; the specification keeps using `smul`.

  Build cost: the module checks in about 15 seconds of CPU time, nearly all
  of it the kernel evaluation of `n • G`.

  With `n` prime (`groupOrder_prime`), `n • G = O` and `G ≠ O` make the order
  of `G` exactly `n`. The scalar facts that ECDSA verification relies on
  follow from the primality of `n`: `scalarInv` is the inverse modulo `n`.

  Not proved here: that every point on the curve has order dividing `n`
  (the curve has `n` points, cofactor 1). That is a point count, which needs
  more than the group law and this computation (e.g. Hasse's bound); the
  multiples of `G` are covered by `smul_generator_groupOrder`.

  Checked claims:
  - `smul_groupOrder_generator`: `n • G = O`.
  - `addOrderOf_toMathlib_generator`: the mathlib image of `G` has additive
    order `n`.
  - `smul_generator_eq_infinity_iff`: `k • G = O` exactly when `n ∣ k`.
  - `smul_infinity`: `k • O = O`.
  - `smul_mod_groupOrder`, `smul_groupOrder_sub`: for a point `P` on the curve
    with `n • P = O`, scalars act modulo `n` and `((n - e) mod n) • P = -(e • P)`.
  - `smul_generator_groupOrder`: every multiple of `G` has `n • (k • G) = O`.
  - `Ecdsa.natCast_scalarInv`, `Ecdsa.mul_scalarInv`: `scalarInv a` is the
    inverse of `a` modulo `n` (and `scalarInv 0 = 0` in `ZMod n`).
-/

namespace BtcLean.Secp256k1

namespace Point

/-- The field inverse `a ^ (p - 2) mod p` computed by the kernel-reducible
`powModFuel`. -/
def invFuel (a : Nat) : Nat := powModFuel 256 a (fieldPrime - 2) fieldPrime

/-- `double`, with the field inverse computed by `invFuel`. -/
def doubleFuel : Point → Point
  | infinity => infinity
  | affine x y =>
    if y = 0 then infinity
    else
      let slope := Field.mul (Field.mul 3 (Field.mul x x)) (invFuel (Field.mul 2 y))
      ofSlope slope x y x

/-- `add`, with the field inverse computed by `invFuel`. -/
def addFuel : Point → Point → Point
  | infinity, Q => Q
  | P, infinity => P
  | affine x₁ y₁, affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ = y₂ then doubleFuel (affine x₁ y₁) else infinity
    else
      let slope := Field.mul (Field.sub y₂ y₁) (invFuel (Field.sub x₂ x₁))
      ofSlope slope x₁ y₁ x₂

/-- `smul`, recursing structurally on `fuel` and using `doubleFuel` and
`addFuel`. -/
def smulFuel : Nat → Nat → Point → Point
  | 0, _, _ => infinity
  | fuel + 1, k, P =>
    if k = 0 then infinity
    else
      let half := doubleFuel (smulFuel fuel (k / 2) P)
      if k % 2 = 1 then addFuel half P else half

/-- `invFuel` is the field inverse `Field.inv`. -/
theorem invFuel_eq (a : Nat) : invFuel a = Field.inv a :=
  powModFuel_eq_powMod _ _ (by decide)

/-- `doubleFuel` is `double`. -/
theorem doubleFuel_eq (P : Point) : doubleFuel P = double P := by
  cases P <;> simp [doubleFuel, double, invFuel_eq]

/-- `addFuel` is `add`. -/
theorem addFuel_eq (P Q : Point) : addFuel P Q = add P Q := by
  cases P <;> cases Q <;> simp [addFuel, add, invFuel_eq, doubleFuel_eq]

/-- With enough fuel (`k < 2 ^ fuel`), `smulFuel fuel k P` is `smul k P`. -/
theorem smulFuel_eq {fuel k : Nat} (P : Point) (hk : k < 2 ^ fuel) :
    smulFuel fuel k P = smul k P := by
  induction fuel generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [smulFuel, this]
  | succ fuel ih =>
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    rw [smulFuel, smul, ih hhalf, doubleFuel_eq]
    simp only [addFuel_eq]

/-- Multiplying the generator by the group order `n` gives the point at
infinity. -/
theorem smul_groupOrder_generator : smul groupOrder generator = infinity := by
  rw [← smulFuel_eq (fuel := 256) _ (by decide)]
  decide +kernel

/-- The mathlib image of the generator is not `0`. -/
theorem toMathlib_generator_ne_zero : toMathlib generator ≠ 0 := by
  rw [Ne, toMathlib_eq_zero_iff generator_onCurve]
  exact fun h => nomatch h

/-- The mathlib image of the generator has additive order `n`. -/
theorem addOrderOf_toMathlib_generator : addOrderOf (toMathlib generator) = groupOrder := by
  refine addOrderOf_eq_prime ?_ toMathlib_generator_ne_zero
  rw [← toMathlib_smul generator_onCurve, smul_groupOrder_generator, toMathlib_infinity]

/-- Multiplying the generator by `k` gives the point at infinity exactly when
`n` divides `k`. -/
theorem smul_generator_eq_infinity_iff (k : Nat) :
    smul k generator = infinity ↔ groupOrder ∣ k := by
  rw [← toMathlib_eq_zero_iff (smul_onCurve generator_onCurve k),
    toMathlib_smul generator_onCurve, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    addOrderOf_toMathlib_generator]

/-- Multiplying the point at infinity by any scalar gives the point at
infinity. -/
theorem smul_infinity (k : Nat) : smul k infinity = infinity :=
  (toMathlib_eq_zero_iff (smul_onCurve onCurve_infinity k)).1
    (by rw [toMathlib_smul onCurve_infinity, toMathlib_infinity, nsmul_zero])

/-- For a point on the curve with `n • P = O`, multiplying by `k mod n` is
multiplying by `k`. -/
theorem smul_mod_groupOrder {P : Point} (hP : P.OnCurve) (hn : smul groupOrder P = infinity)
    (k : Nat) : smul (k % groupOrder) P = smul k P := by
  conv_rhs => rw [← Nat.mod_add_div k groupOrder]
  rw [smul_add hP, mul_comm, smul_mul hP, hn, smul_infinity, add_infinity_right]

/-- For a point on the curve with `n • P = O` and `e < n`, multiplying by
`(n - e) mod n` is the negation of multiplying by `e`. -/
theorem smul_groupOrder_sub {P : Point} (hP : P.OnCurve) (hn : smul groupOrder P = infinity)
    {e : Nat} (he : e < groupOrder) :
    smul ((groupOrder - e) % groupOrder) P = (smul e P).neg := by
  rw [smul_mod_groupOrder hP hn]
  have he' := smul_onCurve hP e
  refine toMathlib_injective (smul_onCurve hP _) (neg_onCurve he') ?_
  rw [toMathlib_neg he', eq_neg_iff_add_eq_zero, ← toMathlib_add (smul_onCurve hP _) he',
    ← smul_add hP, Nat.sub_add_cancel he.le, hn, toMathlib_infinity]

/-- Every multiple of the generator has `n • (k • G) = O`. -/
theorem smul_generator_groupOrder (k : Nat) :
    smul groupOrder (smul k generator) = infinity := by
  rw [← smul_mul generator_onCurve, mul_comm, smul_mul generator_onCurve,
    smul_groupOrder_generator, smul_infinity]

end Point

namespace Ecdsa

/-- The scalar inverse `scalarInv a`, cast to `ZMod n`, is the inverse `a⁻¹`
of `a` in `ZMod n` (which sends `0` to `0`). -/
theorem natCast_scalarInv (a : Nat) :
    ((scalarInv a : Nat) : ZMod groupOrder) = (a : ZMod groupOrder)⁻¹ := by
  rw [scalarInv, powMod_eq, ZMod.natCast_mod, Nat.cast_pow]
  rcases eq_or_ne (a : ZMod groupOrder) 0 with h | h
  · rw [h, inv_zero, zero_pow (by decide)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show groupOrder - 2 + 1 = groupOrder - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one h

/-- For `a` not divisible by `n`, `a * scalarInv a ≡ 1 (mod n)`. -/
theorem mul_scalarInv {a : Nat} (ha : a % groupOrder ≠ 0) :
    a * scalarInv a % groupOrder = 1 := by
  have hne : (a : ZMod groupOrder) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have h : ((a * scalarInv a : Nat) : ZMod groupOrder) = ((1 : Nat) : ZMod groupOrder) := by
    rw [Nat.cast_mul, natCast_scalarInv, Nat.cast_one, mul_inv_cancel₀ hne]
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h]
  decide

end Ecdsa

end BtcLean.Secp256k1
