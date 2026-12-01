import Perennial.Golang.Theory
import Perennial.Proof.ProofPrelude
import Perennial.Std.Word.LittleEndian
import Perennial.Code.math.bits
import Perennial.Code.internal.byteorder
import Perennial.Code.crypto.internal.boring
import Perennial.Code.crypto.internal.fips140only

/-!
  # Standard-library leaves of the hash proofs

  The Go hash code calls four small standard-library functions:
  `math/bits.RotateLeft32` (SHA-1's and RIPEMD-160's rotations),
  `internal/byteorder.BEPutUint32` and `BEPutUint64` (SHA-1's digest and
  length encoding) and `crypto/internal/boring.Unreachable` (a no-op without
  BoringCrypto). Their bodies are those of Perennial's translations
  (`Perennial.Code.math.bits`, `internal.byteorder`, `crypto.internal.boring`,
  built); Perennial proves their specifications in
  `Perennial/Proof/math/bits/RotateLeft32.lean`,
  `Perennial/Proof/internal/byteorder/BEPutUint32.lean`, `BEPutUint64.lean`
  and `Perennial/Proof/crypto/internal/boring/Unreachable.lean`, modules not
  built in the shared package directory. This module re-proves them, with the
  proofs copied and the statements restated without Perennial's `isPkgInit`
  precondition (none of the four bodies reads package state). The bit-vector
  lemmas are copied from `Perennial/Proof/encoding/binary/Base.lean` and
  `Perennial/Proof/math/bits/RotateLeft32.lean`.

  The function bodies are reached through the `FuncUnfold` instances of
  Perennial's `math.bits.Assumptions`, `internal.byteorder.Assumptions`,
  `crypto.internal.boring.Assumptions` and `crypto.internal.boring.sig.Assumptions`.

  `EnforcedSpec` is the shape the SHA-1 proofs use for
  `crypto/internal/fips140only.Enforced()`; it is not proved here (it reads
  `crypto/fips140`'s package variable `enabled`, set from the run's
  `GODEBUG`). `Txscript.Crypto.Contracts` derives it from
  `Fips140OnlyOffContract`, which `Fips140.lean` proves from the setting not
  being `only`.

  Checked claims:
  * `toNat_or_shl`, `leToU32_4`, `u64Le_8`, `u32Le_4`, `sint_W64_lit`: the
    little-endian packing lemmas.
  * `rotl32_shifts`, `and31_toNat`: Go's two-shift rotation is `rotateLeft`.
  * `wpRotateLeft32`, `wpBEPutUint32`, `wpBEPutUint64`, `wpStandardCrypto`,
    `wpUnreachable`: the five specifications hold.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash

/-- `x ||| (b <<< k)` is `x + b * 2^k` when `x` fits in `k` bits. -/
theorem toNat_or_shl {n m : Nat} (x : BitVec n) (b : BitVec m) (k : Nat) (hx : x.toNat < 2 ^ k)
    (hk : k + m ≤ n) : (x ||| (b.setWidth n <<< k)).toNat = x.toNat + b.toNat * 2 ^ k := by
  have hb := b.isLt
  have hkm : b.toNat * 2 ^ k < 2 ^ n :=
    calc b.toNat * 2 ^ k < 2 ^ m * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
      _ = 2 ^ (k + m) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  have hmn : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ n), Nat.mod_eq_of_lt hkm, Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.mul_comm, Nat.add_comm]

/-- The 8 little-endian bytes of a `w64`, as Go's shifts compute them. -/
theorem u64Le_8 (v : w64) :
    u64Le v = [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)), W8 (uint.Z (v >>> W64 16)),
      W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 40)),
      W8 (uint.Z (v >>> W64 48)), W8 (uint.Z (v >>> W64 56))] := by
  simp only [u64Le, u64LeDef, LittleEndian.split, W8, uint.Z, BitVec.ofInt_natCast,
    List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | trivial | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- The 4 little-endian bytes of a `w32`, as Go's shifts compute them. -/
theorem u32Le_4 (v : w32) :
    u32Le v = [W8 (uint.Z v), W8 (uint.Z (v >>> W64 8)), W8 (uint.Z (v >>> W64 16)),
      W8 (uint.Z (v >>> W64 24))] := by
  simp only [u32Le, u32LeDef, LittleEndian.split, W8, uint.Z, BitVec.ofInt_natCast,
    List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- Little-endian decoding of 4 bytes is Go's `b0 | b1<<8 | b2<<16 | b3<<24`. -/
theorem leToU32_4 (w0 w1 w2 w3 : w8) :
    leToU32 [w0, w1, w2, w3] =
      W32 (uint.Z w0) ||| (W32 (uint.Z w1) <<< W64 8) ||| (W32 (uint.Z w2) <<< W64 16) |||
      (W32 (uint.Z w3) <<< W64 24) := by
  simp only [leToU32, leToU32Def, LittleEndian.combine, W32, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow,
    Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have h0 : (w0.setWidth 32).toNat = w0.toNat := by simp; omega
  have h1 := toNat_or_shl (w0.setWidth 32) w1 8 (by omega) (by omega)
  have h2 := toNat_or_shl (w0.setWidth 32 ||| w1.setWidth 32 <<< 8) w2 16 (by omega) (by omega)
  rw [toNat_or_shl _ w3 24 (by omega) (by omega), BitVec.toNat_ofNat]
  omega

/-- A literal in `[0, 2^63)` read as a signed 64-bit word is itself. -/
theorem sint_W64_lit (z : Int) (h : 0 ≤ z ∧ z < 2 ^ 63) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

/-- Discharge the bounds check of a constant `IndexRef`. -/
scoped macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [sint_W64_lit]
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

/-- `x<<s | x>>(32-s)` is the rotation by `s`, for `s < 32` (`x >> 32` is `0`). -/
theorem rotl32_shifts (x : w32) (s : w64) (hs : s.toNat < 32) :
    (x <<< s ||| x >>> (W64 32 - s)) = x.rotateLeft s.toNat := by
  have h32 : (W64 32 - s).toNat = 32 - s.toNat := by
    rw [BitVec.toNat_sub]; simp; omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h32, BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt hs]

/-- `k & 31` is `k mod 32`. -/
theorem and31_toNat (k : w64) : (k &&& W64 31).toNat = k.toNat % 32 := by
  rw [BitVec.toNat_and]
  show k.toNat &&& 31 = k.toNat % 32
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 5

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `RotateLeft32(x, k)` is `x` rotated left by `k mod 32` bits (`k` as a `uint`, so a negative
`k` rotates right). Perennial's `math.bits.RotateLeft32.spec` without `isPkgInit`. -/
abbrev RotateLeft32Spec : Prop :=
  ∀ (x : w32) (k : w64),
    {{ (True : IProp GF) }}
      (App (App (Val (@! math.bits.RotateLeft32)) (Val #x)) (Val #k))
    {{ RET #(x.rotateLeft (k.toNat % 32)); True }}

/-- `BEPutUint32(b, v)` writes `v`'s 4 bytes, big-endian, at the start of `b` (Go's bounds check
`_ = b[3]` panics on a shorter `b`, which the premise excludes). -/
abbrev BEPutUint32Spec : Prop :=
  ∀ (b : GoSlice) (space rem : List w8) (v : w32),
  space.length = 4 →
  {{ (b ↦* (space ++ rem) : IProp GF) }}
    (App (App (Val (@! internal.byteorder.BEPutUint32)) (Val #b)) (Val #v))
  {{ RET #(); b ↦* ((u32Le v).reverse ++ rem) }}

/-- `BEPutUint64(b, v)` writes `v`'s 8 bytes, big-endian, at the start of `b` (Go's bounds check
`_ = b[7]` panics on a shorter `b`, which the premise excludes). -/
abbrev BEPutUint64Spec : Prop :=
  ∀ (b : GoSlice) (space rem : List w8) (v : w64),
  space.length = 8 →
  {{ (b ↦* (space ++ rem) : IProp GF) }}
    (App (App (Val (@! internal.byteorder.BEPutUint64)) (Val #b)) (Val #v))
  {{ RET #(); b ↦* ((u64Le v).reverse ++ rem) }}

/-- `StandardCrypto()` (the trusted model of an assembly marker) returns. -/
abbrev StandardCryptoSpec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! crypto.internal.boring.sig.StandardCrypto)) (Val #()))
  {{ RET #(); True }}

/-- `Unreachable()` (without BoringCrypto, `sig.StandardCrypto()`) returns. -/
abbrev UnreachableSpec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! crypto.internal.boring.Unreachable)) (Val #()))
  {{ RET #(); True }}

/-- `crypto/internal/fips140only.Enforced()` returns `false`: the run is not in FIPS 140-only
mode. -/
abbrev EnforcedSpec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! crypto.internal.fips140only.Enforced)) (Val #()))
  {{ (b : Bool), RET #b; ⌜b = false⌝ }}

end specs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `RotateLeft32Spec` holds. -/
theorem wpRotateLeft32 [math.bits.Assumptions] : RotateLeft32Spec (GF := GF) (hG := hG) :=
    fun x k => by
  wp_start
  wp_auto
  have hs : (k &&& W64 31).toNat < 32 := by rw [and31_toNat]; omega
  rw [rotl32_shifts x _ hs, and31_toNat]
  wp_end

/-- `StandardCryptoSpec` holds. -/
theorem wpStandardCrypto [crypto.internal.boring.sig.Assumptions] :
    StandardCryptoSpec (GF := GF) (hG := hG) := by
  wp_start
  wp_end

/-- `UnreachableSpec` holds. -/
theorem wpUnreachable [crypto.internal.boring.Assumptions] :
    UnreachableSpec (GF := GF) (hG := hG) := by
  wp_start
  wp_apply wpStandardCrypto
  wp_end

/-- `BEPutUint32Spec` holds. -/
theorem wpBEPutUint32 [internal.byteorder.Assumptions] :
    BEPutUint32Spec (GF := GF) (hG := hG) := fun b space rem v Hlen_space => by
  obtain ⟨w0, w1, w2, w3, rfl⟩ :
      ∃ w0 w1 w2 w3, space = [w0, w1, w2, w3] := by
    match space, Hlen_space with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  rw [u32Le_4]
  simp only [Int.reduceToNat, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.singleton_append, List.set_cons_succ, List.set_cons_zero]
  iexact Hb

/-- `BEPutUint64Spec` holds. -/
theorem wpBEPutUint64 [internal.byteorder.Assumptions] :
    BEPutUint64Spec (GF := GF) (hG := hG) := fun b space rem v Hlen_space => by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, space = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match space, Hlen_space with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w7 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  iterate 8
    (try wp_auto)
    idx_if
    wp_pures
    wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
    · iframe Hb; ipureintro
      simp (disch := decide) only [sint_W64_lit]
      simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
      omega
  iapply HΦ
  rw [u64Le_8]
  simp only [Int.reduceToNat, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.singleton_append, List.set_cons_succ, List.set_cons_zero]
  iexact Hb

end proofs

end TxscriptHash
end Perennial
