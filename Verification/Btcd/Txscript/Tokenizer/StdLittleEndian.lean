import Txscript.Tokenizer.State
import Txscript.Sighash.Writer

/-!
  # `binary.LittleEndian.Uint16` and `Uint32`, from the standard library's bodies

  The tokenizer reads the length field of `OP_PUSHDATA2` and `OP_PUSHDATA4`
  with `binary.LittleEndian.Uint16` and `Uint32`, called through the package
  variable `LittleEndian`: the pointer method loads the variable and calls the
  value method. `LittleEndianUint16Spec` and `LittleEndianUint32Spec`
  (`State.lean`) state the result as `LittleEndian.combine` of the bytes.

  The value methods' bodies are those of Perennial's translation of
  `encoding/binary` (`Perennial.Code.encoding.binary`, built), reached through
  the `MethodUnfold` instances of `littleEndian.TypeAssumptions`. The proofs
  follow Perennial's `littleEndian.Uint32.wp_proof` and
  `wp_LittleEndian_Uint32_of` (in `Perennial/Proof/encoding/binary/`, a module
  not built here), with the bit arithmetic re-proved locally. The one premise
  left is the persistent points-to of the variable `LittleEndian`, the fact
  `ownSigGlobals` also carries; `Init/LittleEndian.lean` reduces it to the
  variable's address being non-null.

  Checked claims:
  * `toNat_or_shl`: `x ||| (b <<< k)` is `x + b * 2 ^ k` when `x` fits in
    `k` bits.
  * `leToU16_2`, `leToU32_4`: the little-endian value of two (four) bytes is
    the shift-and-or expression of the Go body.
  * `littleEndianUint16Spec_of_global`, `littleEndianUint32Spec_of_global`:
    given the points-to of `LittleEndian`, both specifications hold.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptTokenizer
open github_com.btcsuite.btcd

/-- Discharge the bounds check of a constant `IndexRef`. -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [TxscriptSighash.sint_W64_lit']
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

/-- For `x` below `2 ^ k` and `k + m ≤ n`, the natural value of
`x ||| (b.setWidth n <<< k)` is `x + b * 2 ^ k` (Perennial's
`encoding.binary.toNat_or_shl`). -/
theorem toNat_or_shl {n m : Nat} (x : BitVec n) (b : BitVec m) (k : Nat)
    (hx : x.toNat < 2 ^ k) (hk : k + m ≤ n) :
    (x ||| (b.setWidth n <<< k)).toNat = x.toNat + b.toNat * 2 ^ k := by
  have hb := b.isLt
  have hkm : b.toNat * 2 ^ k < 2 ^ n :=
    calc b.toNat * 2 ^ k < 2 ^ m * 2 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
      _ = 2 ^ (k + m) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  have hmn : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ n), Nat.mod_eq_of_lt hkm, Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.mul_comm, Nat.add_comm]

/-- The 16-bit little-endian value of `[w0, w1]` is `w0 ||| (w1 <<< 8)`. -/
theorem leToU16_2 (w0 w1 : w8) :
    BitVec.ofNat 16 (LittleEndian.combine [w0, w1]) =
      W16 (uint.Z w0) ||| (W16 (uint.Z w1) <<< W64 8) := by
  simp only [LittleEndian.combine, W16, W64, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow,
    Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt
  have h0 : (w0.setWidth 16).toNat = w0.toNat := by simp; omega
  rw [toNat_or_shl (w0.setWidth 16) w1 8 (by omega) (by omega), BitVec.toNat_ofNat]
  omega

/-- The 32-bit little-endian value of `[w0, w1, w2, w3]` is
`w0 ||| (w1 <<< 8) ||| (w2 <<< 16) ||| (w3 <<< 24)`. -/
theorem leToU32_4 (w0 w1 w2 w3 : w8) :
    BitVec.ofNat 32 (LittleEndian.combine [w0, w1, w2, w3]) =
      W32 (uint.Z w0) ||| (W32 (uint.Z w1) <<< W64 8) ||| (W32 (uint.Z w2) <<< W64 16) |||
      (W32 (uint.Z w3) <<< W64 24) := by
  simp only [LittleEndian.combine, W32, W64, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow,
    Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have h0 : (w0.setWidth 32).toNat = w0.toNat := by simp; omega
  have h1 := toNat_or_shl (w0.setWidth 32) w1 8 (by omega) (by omega)
  have h2 := toNat_or_shl (w0.setWidth 32 ||| w1.setWidth 32 <<< 8) w2 16 (by omega) (by omega)
  rw [toNat_or_shl _ w3 24 (by omega) (by omega), BitVec.toNat_ofNat]
  omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [encoding.binary.littleEndian.TypeAssumptions]

/-- If the package variable `LittleEndian` holds some value read-only, then
`LittleEndian.Uint16(b)` on a slice of exactly two bytes returns their
little-endian value and gives the slice back (`LittleEndianUint16Spec`). -/
theorem littleEndianUint16Spec_of_global (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF)) :
    LittleEndianUint16Spec (GF := GF) := by
  intro b bs dq hlen
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, bs = [w0, w1] := by
    match bs, hlen with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  wp_start as Hb
  ihave #Hle := hle
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_method_call
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [← leToU16_2]
  iapply HΦ $$ Hb

/-- If the package variable `LittleEndian` holds some value read-only, then
`LittleEndian.Uint32(b)` on a slice of exactly four bytes returns their
little-endian value and gives the slice back (`LittleEndianUint32Spec`). -/
theorem littleEndianUint32Spec_of_global (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF)) :
    LittleEndianUint32Spec (GF := GF) := by
  intro b bs dq hlen
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, bs = [w0, w1, w2, w3] := by
    match bs, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave #Hle := hle
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_method_call
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w2 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [← leToU32_4]
  iapply HΦ $$ Hb

end
end TxscriptTokenizer
end Perennial
