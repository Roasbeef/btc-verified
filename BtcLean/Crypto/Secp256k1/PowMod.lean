import BtcLean.Crypto.Secp256k1.Field
/-!
  # Modular exponentiation: the closed form and a kernel-reducible copy

  `powMod` (in `Secp256k1.Field`) is the square-and-multiply exponentiation
  the curve specification runs. It recurses on the exponent by well-founded
  recursion, which compiled and interpreted code evaluate well but the kernel
  does not reduce. This module proves its closed form, `b ^ e % m`, and adds
  `powModFuel`, the same algorithm by structural recursion on a fuel
  argument. The kernel reduces `powModFuel` on numerals with its GMP-backed
  `Nat` arithmetic, so concrete facts such as `3 ^ (p - 1) % p = 1` for the
  256-bit field prime check by `decide +kernel` in tens of milliseconds.
  `powModFuel` exists only for such proofs; the specification keeps using
  `powMod`.

  Checked claims:
  - `powMod_eq`: `powMod b e m = b ^ e % m`.
  - `powModFuel_eq`: `powModFuel fuel b e m = b ^ e % m` when `e < 2 ^ fuel`.
  - `powModFuel_eq_powMod`: the two exponentiations agree when `e < 2 ^ fuel`.
-/

namespace BtcLean.Secp256k1

/-- One square-and-multiply step in closed form: for `e ≠ 0`, `b ^ e % m` is
`b % m * ((b * b % m) ^ (e / 2) % m) % m` when `e` is odd and
`(b * b % m) ^ (e / 2) % m` when it is even. -/
theorem pow_mod_step (b e m : Nat) :
    (if e % 2 = 1 then b % m * ((b * b % m) ^ (e / 2) % m) % m
      else (b * b % m) ^ (e / 2) % m) = b ^ e % m := by
  rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
  split_ifs with h
  · rw [← Nat.mul_mod, ← pow_succ']
    congr 2
    omega
  · congr 2
    omega

/-- The square-and-multiply exponentiation `powMod b e m` is `b ^ e % m`. -/
theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on generalizing b with
  | _ e ih =>
    rw [powMod]
    split_ifs with h0 hodd
    · simp [h0]
    · rw [ih _ (by omega), ← pow_mod_step b e m, ite_eq_left hodd]
    · rw [ih _ (by omega), ← pow_mod_step b e m, ite_eq_right hodd]

/-- `b ^ e % m` by square-and-multiply, recursing structurally on `fuel`.
It agrees with `powMod` whenever `e < 2 ^ fuel`; unlike `powMod`, the kernel
reduces it, so it is the form concrete proofs evaluate. -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b % m * powModFuel fuel (b * b % m) (e / 2) m % m
    else powModFuel fuel (b * b % m) (e / 2) m

/-- With enough fuel (`e < 2 ^ fuel`), `powModFuel fuel b e m` is
`b ^ e % m`. -/
theorem powModFuel_eq {fuel e : Nat} (b m : Nat) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing b e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [powModFuel, this]
  | succ fuel ih =>
    have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    rw [powModFuel]
    split_ifs with h0 hodd
    · simp [h0]
    · rw [ih _ hhalf, ← pow_mod_step b e m, ite_eq_left hodd]
    · rw [ih _ hhalf, ← pow_mod_step b e m, ite_eq_right hodd]

/-- With enough fuel (`e < 2 ^ fuel`), `powModFuel` and `powMod` agree. -/
theorem powModFuel_eq_powMod {fuel e : Nat} (b m : Nat) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = powMod b e m := by
  rw [powModFuel_eq b m he, powMod_eq]

end BtcLean.Secp256k1
