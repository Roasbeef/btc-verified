import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.NormNum
/-!
  # Big-endian byte strings as natural numbers

  BIP340's `int(x)` and `bytes(x)` and SEC1's field-element encoding both read
  a byte string as an unsigned big-endian integer. `natOfBytes` is that
  reading; `bytesOfNat len x` is the fixed-width encoding of `x` into `len`
  bytes (the most significant byte first, truncating anything at or above
  `256 ^ len`).

  Checked claims:
  - `bytesOfNat_length`: the fixed-width encoding has exactly `len` bytes.
  - `natOfBytes_bytesOfNat`: reading back a fixed-width encoding of
    `x < 256 ^ len` returns `x`.
  - `natOfBytes_lt`: a `k`-byte string reads as a number below `256 ^ k`.
-/

namespace BtcVerified.Secp256k1

/-- The unsigned big-endian integer a byte string denotes (BIP340 `int`). -/
def natOfBytes (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `len`-byte big-endian encoding of `x` (BIP340 `bytes` with
`len = 32`), keeping only the low `len` bytes. -/
def bytesOfNat : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, x => bytesOfNat len (x / 256) ++ [UInt8.ofNat (x % 256)]

/-- The `len`-byte encoding of any number has exactly `len` bytes. -/
@[simp] theorem bytesOfNat_length (len x : Nat) : (bytesOfNat len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ len ih => simp [bytesOfNat, ih]

/-- Reading a byte string with one more byte appended multiplies the previous
value by 256 and adds the new byte. -/
theorem natOfBytes_append_singleton (bytes : List UInt8) (b : UInt8) :
    natOfBytes (bytes ++ [b]) = natOfBytes bytes * 256 + b.toNat := by
  simp [natOfBytes, List.foldl_append]

/-- Reading back the `len`-byte encoding of `x < 256 ^ len` returns `x`. -/
theorem natOfBytes_bytesOfNat {len x : Nat} (hx : x < 256 ^ len) :
    natOfBytes (bytesOfNat len x) = x := by
  induction len generalizing x with
  | zero => simp_all [natOfBytes, bytesOfNat]
  | succ len ih =>
    have hdiv : x / 256 < 256 ^ len := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hx
    rw [bytesOfNat, natOfBytes_append_singleton, ih hdiv]
    simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.dvd_refl, Nat.mod_mod_of_dvd]
    omega

/-- Folding further bytes onto an accumulator `acc` stays below
`(acc + 1) * 256 ^ k`, where `k` is the number of bytes folded. -/
theorem foldl_natOfBytes_lt (bytes : List UInt8) (acc : Nat) :
    bytes.foldl (fun acc b => acc * 256 + b.toNat) acc < (acc + 1) * 256 ^ bytes.length := by
  induction bytes generalizing acc with
  | nil => simp
  | cons b bytes ih =>
    have hb := b.toNat_lt
    refine lt_of_lt_of_le (ih _) ?_
    rw [List.length_cons, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by beta_reduce; omega)

/-- A `k`-byte string reads as a number below `256 ^ k`. -/
theorem natOfBytes_lt (bytes : List UInt8) : natOfBytes bytes < 256 ^ bytes.length := by
  simpa [natOfBytes] using foldl_natOfBytes_lt bytes 0

end BtcVerified.Secp256k1
