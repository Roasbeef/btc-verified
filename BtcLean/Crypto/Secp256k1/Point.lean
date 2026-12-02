import BtcLean.Crypto.Secp256k1.Field
/-!
  # secp256k1 points and the group law

  A point of `E : y² = x³ + 7` over `𝔽ₚ` in affine coordinates, with the point
  at infinity `O` as a separate constructor. Coordinates are `Nat`s that the
  operations keep reduced modulo `p` (see `Secp256k1.Field`).

  The group law is the textbook chord-and-tangent rule (SEC 1 v2, §2.2.1),
  specialised to `a = 0`:
  - `O` is the identity; `-(x, y) = (x, -y)`.
  - `P + (-P) = O`.
  - for `x₁ ≠ x₂`: `λ = (y₂ - y₁)/(x₂ - x₁)`;
    for `P = Q`, `y ≠ 0`: `λ = 3x²/(2y)`;
    then `x₃ = λ² - x₁ - x₂`, `y₃ = λ(x₁ - x₃) - y₁`.

  Scalar multiplication `k • P` is double-and-add over the binary digits of
  `k` (most significant first). It is defined for every `k : Nat`, with
  `0 • P = O`.

  Every inverse is a Fermat exponentiation, so one affine addition costs about
  256 field squarings. That is slow next to production code but plenty for
  running test vectors, and it keeps the specification free of projective
  coordinates. An optimized implementation can be proved equal to this one
  later.

  The group axioms are proved downstream, so this module stays executable
  and light: `Secp256k1.Weierstrass` maps points on the curve injectively to
  mathlib's `WeierstrassCurve.Affine` points and shows that `add`, `neg` and
  `smul` become the group operations there (closure included), and
  `Secp256k1.GroupLaw` reads commutativity, associativity and inverses back.
  `Secp256k1.Order` proves `n • G = O` and that `G` has order exactly `n`.

  Checked claims:
  - `generator_onCurve`: `G` satisfies the curve equation (by `decide`).
  - `neg_onCurve`: negation preserves being on the curve.
  - `neg_neg`: negation is an involution on reduced points.
  - `add_infinity_left`, `add_infinity_right`: `O` is a two-sided identity of
    `add`.
  - `smul_zero`: `0 • P = O`.
-/

namespace BtcLean.Secp256k1

/-- A point of secp256k1 in affine coordinates, or the point at infinity. -/
inductive Point where
  /-- The point at infinity `O`, the group identity. -/
  | infinity
  /-- The affine point `(x, y)`; the coordinates are field elements in `[0, p)`. -/
  | affine (x y : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Point

/-- The point satisfies the curve equation `y² = x³ + 7` with both
coordinates reduced. The point at infinity counts as on the curve. -/
def OnCurve : Point → Prop
  | infinity => True
  | affine x y =>
    x < fieldPrime ∧ y < fieldPrime ∧ y * y % fieldPrime = (x * x * x + curveB) % fieldPrime

/-- Being on the curve is decidable by evaluating the equation. -/
instance instDecidableOnCurve : (P : Point) → Decidable P.OnCurve
  | infinity => instDecidableTrue
  | affine _ _ => instDecidableAnd

/-- The generator `G` of secp256k1 (SEC 2, §2.4.1), in affine coordinates. -/
def generator : Point :=
  affine 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- The generator lies on the curve. -/
theorem generator_onCurve : generator.OnCurve := by decide

/-- The point has even `y` (BIP340 `has_even_y`). The point at infinity does
not: every BIP340 check that asks for an even `y` fails on it. -/
def HasEvenY : Point → Prop
  | infinity => False
  | affine _ y => y % 2 = 0

/-- Having even `y` is decidable. -/
instance instDecidableHasEvenY : (P : Point) → Decidable P.HasEvenY
  | infinity => instDecidableFalse
  | affine _ _ => Nat.decEq _ _

/-- Point negation: `-O = O` and `-(x, y) = (x, -y)`. -/
def neg : Point → Point
  | infinity => infinity
  | affine x y => affine x (Field.neg y)

/-- The chord-and-tangent result `(λ² - x₁ - x₂, λ(x₁ - x₃) - y₁)` for a
given slope `λ`. -/
def ofSlope (slope x₁ y₁ x₂ : Nat) : Point :=
  let x₃ := Field.sub (Field.sub (Field.mul slope slope) x₁) x₂
  let y₃ := Field.sub (Field.mul slope (Field.sub x₁ x₃)) y₁
  affine x₃ y₃

/-- Point doubling: `2O = O`, a point with `y = 0` doubles to `O`, and
otherwise the tangent slope is `λ = 3x²/(2y)`. -/
def double : Point → Point
  | infinity => infinity
  | affine x y =>
    if y = 0 then infinity
    else
      let slope := Field.mul (Field.mul 3 (Field.mul x x)) (Field.inv (Field.mul 2 y))
      ofSlope slope x y x

/-- Point addition by the chord-and-tangent rule. -/
def add : Point → Point → Point
  | infinity, Q => Q
  | P, infinity => P
  | affine x₁ y₁, affine x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ = y₂ then double (affine x₁ y₁) else infinity
    else
      let slope := Field.mul (Field.sub y₂ y₁) (Field.inv (Field.sub x₂ x₁))
      ofSlope slope x₁ y₁ x₂

/-- Scalar multiplication `k • P` by double-and-add on the binary digits of
`k`: `k • P = 2 • (⌊k/2⌋ • P) + (k mod 2) • P`. -/
def smul (k : Nat) (P : Point) : Point :=
  if k = 0 then infinity
  else
    let half := double (smul (k / 2) P)
    if k % 2 = 1 then add half P else half
termination_by k
decreasing_by omega

/-- The point at infinity is a left identity of addition. -/
@[simp] theorem add_infinity_left (P : Point) : add infinity P = P := rfl

/-- The point at infinity is a right identity of addition. -/
@[simp] theorem add_infinity_right (P : Point) : add P infinity = P := by
  cases P <;> rfl

/-- Multiplying any point by zero gives the point at infinity. -/
@[simp] theorem smul_zero (P : Point) : smul 0 P = infinity := by
  rw [smul]; rfl

/-- Negating a point on the curve gives a point on the curve. -/
theorem neg_onCurve {P : Point} (h : P.OnCurve) : P.neg.OnCurve := by
  cases P with
  | infinity => trivial
  | affine x y =>
    obtain ⟨hx, hy, heq⟩ := h
    refine ⟨hx, Field.neg_lt y, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Field.natCast_neg hy.le]
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul] at heq
    rw [neg_mul_neg, heq]

/-- Negating a reduced point twice returns it. -/
theorem neg_neg {x y : Nat} (hy : y < fieldPrime) :
    (affine x y).neg.neg = affine x y := by
  simp only [neg, affine.injEq, true_and, Field.neg]
  rcases Nat.eq_zero_or_pos y with rfl | hpos
  · simp
  · rw [Nat.mod_eq_of_lt (by omega : fieldPrime - y < fieldPrime),
      Nat.mod_eq_of_lt (by omega : fieldPrime - (fieldPrime - y) < fieldPrime)]
    omega

end Point

end BtcLean.Secp256k1
