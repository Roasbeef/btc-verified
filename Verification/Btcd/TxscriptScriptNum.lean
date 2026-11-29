import TxscriptGooseProof
import Perennial.Golang.Theory
import BtcVerified.Script.Num

/-!
  # btcd's Script number decoding computes `ScriptNum.read`

  The fork's `MakeScriptNum` rejects an operand longer than its length limit,
  then, under `requireMinimal`, calls `checkMinimalDataEncoding`, and decodes
  the remaining bytes as a little-endian sign-magnitude integer in an `int64`.
  The Lean rule `ScriptNum.read` makes the same two checks and returns
  `ScriptNum.decode` of the bytes.

  The decoding loop ORs each byte, shifted left by eight times its index, into
  the accumulator. Its invariant: after `n` bytes the accumulator is the
  little-endian value of the first `n` bytes. The counter's distance to the
  slice length decreases on each backedge, as in the other range loops. After
  the loop a set sign bit is cleared with a mask and the result negated. The
  triple requires a length limit of at most eight bytes, where every shift
  stays below 64 and the magnitude below `2 ^ 63`; consensus uses four and
  five.

  Failures return the Go error from `scriptError`, which is a non-nil
  interface. The error code itself is not part of the claim.

  Checked claims:
  * Byte masks with `0x7f` and `0x80` test the magnitude bits and the sign bit.
  * `checkMinimalDataEncoding` returns nil exactly when `IsMinimal` holds.
  * `MakeScriptNum` returns `(n, nil)` with `n` equal to the decoded value
    when `ScriptNum.read` succeeds, and `(0, err)` with a non-nil `err`
    when it fails.
-/

namespace BtcVerified.Script.ScriptNum

/-- A byte masked with `0x7f` is zero exactly when its value is a multiple of 128. -/
theorem and_127_eq_zero_iff (b : BitVec 8) : b &&& 127 = 0 ↔ b.toNat % 128 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  rw [show (127 : BitVec 8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

/-- A byte masked with `0x80` is zero exactly when its value is below 128. -/
theorem and_128_eq_zero_iff (b : BitVec 8) : b &&& 128 = 0 ↔ b.toNat < 128 := by
  have h := b.isLt
  have key : (b &&& 128 = 0) ↔ b.toNat.testBit 7 = false := by
    constructor
    · intro hz
      have := congrArg (fun x : BitVec 8 => x.toNat.testBit 7) hz
      simp only [BitVec.toNat_and, Nat.testBit_and,
        show (128 : BitVec 8).toNat.testBit 7 = true from rfl, Bool.and_true] at this
      exact this
    · intro ht
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, show (128 : BitVec 8).toNat = 2 ^ 7 from rfl, Nat.testBit_two_pow]
      by_cases hi : 7 = i
      · subst hi; simp [ht]
      · simp [hi]
  rw [key, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

/-- A nonempty machine byte string is minimal exactly when its last byte has a
nonzero magnitude part, or the byte before it has its high bit set. -/
theorem isMinimal_map_append_singleton_iff (low : List (BitVec 8)) (last : BitVec 8) :
    IsMinimal ((low ++ [last]).map UInt8.ofBitVec) = true ↔
      (last &&& 127 ≠ 0 ∨ ∃ prev ∈ low.getLast?, prev &&& 128 ≠ 0) := by
  rw [List.map_append, List.map_singleton, isMinimal_append_singleton, List.getLast?_map]
  simp only [ne_eq, and_127_eq_zero_iff, and_128_eq_zero_iff, not_lt]
  simp

/-- Indexed form of the minimality test: with `last` at the final position, the
bytes are minimal exactly when `last &&& 0x7f` is nonzero, or there is a byte
before it whose `0x80` bit is set. -/
theorem isMinimal_map_iff_getElem (bytes : List (BitVec 8)) (last : BitVec 8)
    (at_last : bytes[bytes.length - 1]? = some last) :
    IsMinimal (bytes.map UInt8.ofBitVec) = true ↔
      (last &&& 127 ≠ 0 ∨ ∃ prev, bytes[bytes.length - 2]? = some prev ∧ 2 ≤ bytes.length ∧
        prev &&& 128 ≠ 0) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at_last
  have nonempty : bytes ≠ [] := List.ne_nil_of_length_pos (by omega)
  have split := List.dropLast_concat_getLast nonempty
  rw [List.getLast_eq_getElem] at split
  conv => lhs; rw [← split]
  rw [isMinimal_map_append_singleton_iff]
  apply or_congr_right
  rw [List.getLast?_eq_getElem?, List.length_dropLast]
  constructor
  · rintro ⟨prev, hp, hne⟩
    have hp' := Option.mem_def.mp hp
    rw [List.getElem?_dropLast] at hp'
    split_ifs at hp' with hlt
    · refine ⟨prev, ?_, ?_, hne⟩
      · rw [show bytes.length - 2 = bytes.length - 1 - 1 by omega]; exact hp'
      · omega
  · rintro ⟨prev, hp, two, hne⟩
    refine ⟨prev, ?_, hne⟩
    rw [Option.mem_def, List.getElem?_dropLast,
      show bytes.length - 1 - 1 = bytes.length - 2 by omega]
    simp only [show bytes.length - 2 < bytes.length - 1 by omega, ↓reduceIte]
    exact hp

/-- ORing a byte shifted left by `k` onto a 64-bit value below `2 ^ k` adds
`2 ^ k` times the byte, when the shifted byte fits in 64 bits. -/
theorem ofNat_or_shiftLeft (a t k : Nat) (ha : a < 2 ^ k) (ht : t < 256) (hk : k + 8 ≤ 64) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 t <<< k) = BitVec.ofNat 64 (a + 2 ^ k * t) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ k * t < 2 ^ 64 := by
    calc 2 ^ k * t < 2 ^ k * 256 := by
          apply Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos k)
      _ = 2 ^ (k + 8) := by rw [pow_add]; rfl
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hk' : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : a + 2 ^ k * t < 2 ^ 64 := by
    have : a + 2 ^ k * t < 2 ^ k * 256 := by nlinarith
    calc a + 2 ^ k * t < 2 ^ k * 256 := this
      _ = 2 ^ (k + 8) := by rw [pow_add]; rfl
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : t < 2 ^ 64), Nat.mod_eq_of_lt hsum, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by rw [mul_comm]; exact hpow), mul_comm t,
    show 2 ^ k * t = t <<< k by rw [Nat.shiftLeft_eq, mul_comm],
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.add_comm]

/-- Extending a prefix by the byte `b` at position `n` adds `2 ^ (8 * n)` times
`b` to its little-endian value. -/
theorem littleEndianValue_take_succ (bytes : List (BitVec 8)) (n : Nat) (b : BitVec 8)
    (at_n : bytes[n]? = some b) :
    littleEndianValue ((bytes.take (n + 1)).map UInt8.ofBitVec) =
      littleEndianValue ((bytes.take n).map UInt8.ofBitVec) + 2 ^ (8 * n) * b.toNat := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at_n
  rw [List.take_add_one, List.getElem?_eq_getElem bound, Option.toList_some, List.map_append,
    littleEndianValue_append]
  simp [littleEndianValue, List.length_take, Nat.min_eq_left (by omega : n ≤ bytes.length),
    pow_mul]

/-- The little-endian value of bytes ending in `last` is the value of the
initial bytes plus `2 ^ (8 * length)` times `last`. -/
theorem littleEndianValue_map_append (low : List (BitVec 8)) (last : BitVec 8) :
    littleEndianValue ((low ++ [last]).map UInt8.ofBitVec) =
      littleEndianValue (low.map UInt8.ofBitVec) + 2 ^ (8 * low.length) * last.toNat := by
  rw [List.map_append, littleEndianValue_append]
  simp [littleEndianValue, pow_mul]

/-- A natural number below `2 ^ 63` keeps its value as a signed 64-bit word. -/
theorem toInt_ofNat_of_lt (v : Nat) (h : v < 2 ^ 63) : (BitVec.ofNat 64 v).toInt = v := by
  rw [← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- A 64-bit word below `2 ^ j` has bit `j` clear. -/
theorem and_ofNat_two_pow_eq_zero (y : BitVec 64) (j : Nat) (hy : y.toNat < 2 ^ j) (hj : j < 64) :
    y &&& BitVec.ofNat 64 (2 ^ j) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.zero_testBit]
  by_cases hi : j = i
  · subst hi; simp [Nat.testBit_lt_two_pow hy]
  · simp [hi]

/-- Clearing the bits of `m` leaves `y` unchanged when `y` and `m` share no bits. -/
theorem and_not_eq_self_of_and_eq_zero (y m : BitVec 64) (h : y &&& m = 0) : y &&& ~~~m = y := by
  ext i hi
  have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and] at this
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hy : y.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

end BtcVerified.Script.ScriptNum

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptNum
open _root_.BtcVerified.Script.ScriptNum

/-- One iteration of Go's decoding loop: ORing byte `n`, converted and shifted
as the translation does, onto the value of the first `n` bytes gives the value
of the first `n + 1` bytes. -/
theorem or_shiftLeft_eq_littleEndianValue_take_succ (bytes : List (BitVec 8)) (n : w64) (b : w8)
    (nonneg : 0 ≤ sint.Z n) (live : (sint.Z n).toNat < bytes.length) (short : bytes.length ≤ 8)
    (at_n : bytes[(sint.Z n).toNat]? = some b) :
    W64 (littleEndianValue ((bytes.take (sint.Z n).toNat).map UInt8.ofBitVec) : Int) |||
        W64 (uint.Z b) <<< W64 (uint.Z (W8 (sint.Z (W64 8 * n)))) =
      W64 (littleEndianValue ((bytes.take ((sint.Z n).toNat + 1)).map UInt8.ofBitVec) : Int) := by
  have shift : W64 (uint.Z (W8 (sint.Z (W64 8 * n)))) = BitVec.ofNat 64 (8 * (sint.Z n).toNat) := by
    word
  have hlen : ((bytes.take (sint.Z n).toNat).map UInt8.ofBitVec).length = (sint.Z n).toNat := by
    simp; omega
  have hlt := littleEndianValue_lt ((bytes.take (sint.Z n).toNat).map UInt8.ofBitVec)
  rw [hlen, show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul] at hlt
  rw [shift, littleEndianValue_take_succ bytes _ b at_n, BitVec.shiftLeft_eq',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : W64 (uint.Z b) = BitVec.ofNat 64 b.toNat := by word
  rw [hb]
  unfold W64
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  exact ofNat_or_shiftLeft _ _ _ hlt b.isLt (by omega)

/-- When the last byte's sign bit is clear, the accumulated word read as a
signed integer is the decoded Script number. -/
theorem sint_eq_decode_of_sign_clear (low : List (BitVec 8)) (last : BitVec 8)
    (short : low.length < 8)
    (clear : last &&& 128 = 0) :
    sint.Z (W64 (littleEndianValue ((low ++ [last]).map UInt8.ofBitVec) : Int)) =
      decode ((low ++ [last]).map UInt8.ofBitVec) := by
  have small := (and_128_eq_zero_iff last).mp clear
  have hlt := littleEndianValue_lt (low.map UInt8.ofBitVec)
  rw [List.length_map, show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul] at hlt
  have bound : littleEndianValue (low.map UInt8.ofBitVec) + 2 ^ (8 * low.length) * last.toNat <
      2 ^ 63 := by
    have : 2 ^ (8 * low.length) * 128 ≤ 2 ^ 63 := by
      rw [show (128 : Nat) = 2 ^ 7 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  rw [littleEndianValue_map_append, List.map_append, List.map_singleton, decode_append_singleton]
  simp only [UInt8.toNat_ofBitVec, List.length_map, Nat.not_le.mpr small, ↓reduceIte,
    Nat.mod_eq_of_lt small]
  unfold W64
  rw [BitVec.ofInt_natCast]
  rw [show (256 : Nat) ^ low.length = 2 ^ (8 * low.length) by rw [pow_mul]; rfl]
  exact toInt_ofNat_of_lt _ bound

/-- When the last byte's sign bit is set, clearing that bit with Go's mask and
negating gives a word whose signed value is the decoded Script number. -/
theorem sint_neg_eq_decode_of_sign_set (low : List (BitVec 8)) (last : BitVec 8)
    (short : low.length < 8)
    (set : last &&& 128 ≠ 0) :
    sint.Z (-(W64 (littleEndianValue ((low ++ [last]).map UInt8.ofBitVec) : Int) &&&
        ~~~(W64 128 <<< BitVec.ofNat 64 (8 * low.length)))) =
      decode ((low ++ [last]).map UInt8.ofBitVec) := by
  have large : 128 ≤ last.toNat := Nat.not_lt.mp (mt (and_128_eq_zero_iff last).mpr set)
  have top := last.isLt
  have hlt := littleEndianValue_lt (low.map UInt8.ofBitVec)
  rw [List.length_map, show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul] at hlt
  generalize ha : littleEndianValue (low.map UInt8.ofBitVec) = a at hlt
  generalize hk : 8 * low.length = k at hlt ⊢
  have hk56 : k + 8 ≤ 64 := by omega
  have pow7 : 2 ^ (k + 7) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have magnitude : a + 2 ^ k * (last.toNat - 128) < 2 ^ (k + 7) := by
    have : 2 ^ k * (last.toNat - 128) + 2 ^ k ≤ 2 ^ k * 128 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [pow_add]; omega
  have mask : (W64 128 <<< BitVec.ofNat 64 k : w64) = BitVec.ofNat 64 (2 ^ (k + 7)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt pow7, Nat.shiftLeft_eq]
    rw [show (W64 128 : w64).toNat = 2 ^ 7 from rfl, pow_add, mul_comm]
    exact Nat.mod_eq_of_lt (by rw [← pow_add]; exact pow7)
  let y : w64 := BitVec.ofNat 64 (a + 2 ^ k * (last.toNat - 128))
  have hy : y.toNat = a + 2 ^ k * (last.toNat - 128) :=
    by simp only [y, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have disjoint : y &&& BitVec.ofNat 64 (2 ^ (k + 7)) = 0 :=
    and_ofNat_two_pow_eq_zero y (k + 7) (by rw [hy]; exact magnitude) (by omega)
  have whole : (W64 (a + 2 ^ k * last.toNat : Nat) : w64) =
      y ||| BitVec.ofNat 64 (2 ^ (k + 7)) := by
    have split : a + 2 ^ k * last.toNat = (a + 2 ^ k * (last.toNat - 128)) + 2 ^ (k + 7) := by
      have : 2 ^ k * last.toNat = 2 ^ k * (last.toNat - 128) + 2 ^ k * 128 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel large]
      rw [pow_add, show (2 : Nat) ^ 7 = 128 from rfl, this]
      omega
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, BitVec.ofNat_add_ofNat]
    unfold W64
    rw [BitVec.ofInt_natCast, split]
  have cleared :
      (y ||| BitVec.ofNat 64 (2 ^ (k + 7))) &&& ~~~BitVec.ofNat 64 (2 ^ (k + 7)) = y := by
    simp [BitVec.and_or_distrib_right, and_not_eq_self_of_and_eq_zero _ _ disjoint]
  have nonneg : y.toInt = (a + 2 ^ k * (last.toNat - 128) : Nat) := by
    rw [toInt_ofNat_of_lt _ (lt_of_lt_of_le magnitude
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  have notMin : y ≠ BitVec.intMin 64 := by
    intro h
    have := congrArg BitVec.toInt h
    rw [nonneg, show (BitVec.intMin 64).toInt = -2 ^ 63 from rfl] at this
    omega
  rw [littleEndianValue_map_append, ha, hk, whole, mask, cleared, List.map_append,
    List.map_singleton, decode_append_singleton]
  simp only [UInt8.toNat_ofBitVec, List.length_map, large, ↓reduceIte, ha]
  rw [show (256 : Nat) ^ low.length = 2 ^ k by rw [← hk, pow_mul]; rfl,
    show last.toNat % 128 = last.toNat - 128 by omega]
  change (-y).toInt = _
  rw [BitVec.toInt_neg_of_ne_intMin notMin, nonneg]

end TxscriptNum

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]

omit [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl] in
/-- The translated `scriptError` builds the `Error` struct holding its two
arguments. -/
theorem wpScriptError (code : w64) (description : GoString) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions txscript.v2.scriptError [])) (Val #code)) (Val #description))
    {{ RET #(txscript.v2.Error.mk code description); True }} := by
  wp_start as Htrue
  wp_auto
  iapply HΦ $$ Htrue

/-- Given ownership of a byte slice holding `bs`, the translated
`checkMinimalDataEncoding` returns the nil error exactly when `bs` is a minimal
Script number encoding, and returns the ownership. -/
theorem wpCheckMinimalDataEncoding (sl : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ (sl ↦*{dq} bs : IProp GF) }}
      (App (Val #(functions txscript.v2.checkMinimalDataEncoding [])) (Val #sl))
    {{ (err : GoInterface), RET #err; sl ↦*{dq} bs ∗
       ⌜err = interface.nil ↔
         _root_.BtcVerified.Script.ScriptNum.IsMinimal (bs.map UInt8.ofBitVec) = true⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  wp_if_destruct
  · have empty : bs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst empty
    iapply HΦ
    iframe
    ipureintro
    simp
  · have Hpos : 0 < sint.Z sl.len := by word
    have Hlast : (sint.Z (sl.len - W64 1)).toNat < bs.length := by word
    obtain ⟨last, Hl⟩ : ∃ b, bs[(sint.Z (sl.len - W64 1)).toNat]? = some b :=
      ⟨_, List.getElem?_eq_getElem Hlast⟩
    have HlastIndex : (sint.Z (sl.len - W64 1)).toNat = bs.length - 1 := by word
    have Hminimal := _root_.BtcVerified.Script.ScriptNum.isMinimal_map_iff_getElem bs last
      (by rw [← HlastIndex]; exact Hl)
    have Hbound : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
      constructor <;> word
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ bs dq last Hbound.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hl
    wp_if_destruct
    · have Hzero : last &&& 127 = 0 := by simpa using Hif
      wp_if_destruct
      · -- A single byte with zero magnitude bits (`0x00`, `0x80`) is not minimal.
        simp only [txscript.v2.ErrMinimalData]
        wp_apply wpScriptError
        iapply HΦ
        iframe
        ipureintro
        simp only [interface.mkOk, reduceCtorEq, _root_.false_iff, Hminimal, Hzero, ne_eq,
          not_true_eq_false, _root_.false_or, not_exists, not_and]
        intro prev _ two
        have : bs.length = 1 := by rw [Hlen.1, Hif]; rfl
        omega
      · have Hprev : (sint.Z (sl.len - W64 2)).toNat < bs.length := by word
        obtain ⟨prev, Hp⟩ : ∃ b, bs[(sint.Z (sl.len - W64 2)).toNat]? = some b :=
          ⟨_, List.getElem?_eq_getElem Hprev⟩
        have HprevIndex : (sint.Z (sl.len - W64 2)).toNat = bs.length - 2 := by word
        have Hbound2 : 0 ≤ sint.Z (sl.len - W64 2) ∧ sint.Z (sl.len - W64 2) < sint.Z sl.len := by
          constructor <;> word
        simp only [Hbound2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl _ bs dq prev Hbound2.1 $$ [Hs] with Hs
        · iframe; ipureintro; exact Hp
        have Htwo : 2 ≤ bs.length := by word
        have HprevAt : bs[bs.length - 2]? = some prev := by rw [← HprevIndex]; exact Hp
        wp_if_destruct
        · -- The sign byte is redundant: the byte before it leaves its high bit clear.
          have Hclear : prev &&& 128 = 0 := by simpa using Hif
          simp only [txscript.v2.ErrMinimalData]
          wp_apply wpScriptError
          iapply HΦ
          iframe
          ipureintro
          simp only [interface.mkOk, reduceCtorEq, _root_.false_iff, Hminimal, Hzero, ne_eq,
            not_true_eq_false, _root_.false_or, not_exists, not_and]
          intro other hother _
          rw [HprevAt] at hother
          cases hother
          exact not_not_intro Hclear
        · iapply HΦ
          iframe
          ipureintro
          simp only [_root_.true_iff]
          exact Hminimal.mpr (Or.inr ⟨prev, HprevAt, Htwo, by simpa using Hif⟩)
    · iapply HΦ
      iframe
      ipureintro
      simp only [_root_.true_iff]
      exact Hminimal.mpr (Or.inl (by simpa using Hif))

variable [txscript.v2.scriptNum.TypeAssumptions]

-- `irename` below names an inaccessible Iris hypothesis; the unused-tactic
-- linter cannot see that change and reports it as doing nothing.
set_option linter.unusedTactic false in
/-- Given ownership of a byte slice holding `bs` and a length limit of at most
eight bytes, the translated `MakeScriptNum` returns `(n, nil)` with the signed
value of `n` equal to `k` when `ScriptNum.read` returns `some k`, and returns
`(0, err)` with a non-nil `err` when it returns `none`. The ownership is
returned either way. -/
theorem wpMakeScriptNum (sl : GoSlice) (bs : List w8) (dq : DFrac) (requireMinimal : Bool)
    (maxLength : w64) (small : 0 ≤ sint.Z maxLength ∧ sint.Z maxLength ≤ 8) :
    {{ (sl ↦*{dq} bs : IProp GF) }}
      (App (App (App (Val txscript.v2.MakeScriptNum.impl) (Val #sl)) (Val #requireMinimal))
        (Val #maxLength))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); sl ↦*{dq} bs ∗
       ⌜match _root_.BtcVerified.Script.ScriptNum.read requireMinimal (sint.Z maxLength).toNat
           (bs.map UInt8.ofBitVec) with
         | some k => err = interface.nil ∧ sint.Z n = k
         | none => n = 0 ∧ err ≠ interface.nil⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have HmaxNat : ((sint.Z maxLength).toNat : Int) = sint.Z maxLength := by omega
  have HlenNat : (bs.length : Int) = sint.Z sl.len := by word
  wp_if_destruct
  · -- Too long: `read` rejects before looking at the bytes.
    simp only [txscript.v2.ErrNumberTooBig]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    ipureintro
    have tooLong : (sint.Z maxLength).toNat < bs.length := by omega
    simp [_root_.BtcVerified.Script.ScriptNum.read, tooLong, interface.mkOk]
  have fits : (bs.map UInt8.ofBitVec).length ≤ (sint.Z maxLength).toNat := by
    rw [List.length_map]; omega
  -- After the length check, `read` fails exactly on a non-minimal string under `requireMinimal`.
  have readFits : _root_.BtcVerified.Script.ScriptNum.read requireMinimal (sint.Z maxLength).toNat
      (bs.map UInt8.ofBitVec) =
      if requireMinimal && !_root_.BtcVerified.Script.ScriptNum.IsMinimal (bs.map UInt8.ofBitVec)
      then none else some (_root_.BtcVerified.Script.ScriptNum.decode (bs.map UInt8.ofBitVec)) := by
    rw [List.length_map] at fits
    simp [_root_.BtcVerified.Script.ScriptNum.read, Nat.not_lt.mpr fits]
  rw [readFits]
  wp_if_destruct
  on_goal 2 =>
    wp_apply wpCheckMinimalDataEncoding sl bs dq $$ [$Hs] as %err ⟨Hs, %Herr⟩
    cases err
    on_goal 1 =>
      -- A non-minimal encoding under `requireMinimal` returns the checker's error.
      wp_auto
      have notMinimal : _root_.BtcVerified.Script.ScriptNum.IsMinimal
          (bs.map UInt8.ofBitVec) = false := by
        cases h : _root_.BtcVerified.Script.ScriptNum.IsMinimal (bs.map UInt8.ofBitVec)
        · rfl
        · exact absurd (Herr.mpr h) (by simp)
      iapply HΦ
      iframe
      ipureintro
      simp [notMinimal]
    have minimal := Herr.mp rfl
    wp_auto
    simp only [minimal, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  on_goal 1 => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Both branches continue with the same decoding code.
  all_goals
    wp_if_destruct
    · have empty : bs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
      subst empty
      iapply HΦ
      iframe
      ipureintro
      simp
    have Hpos : 0 < bs.length := by word
    rename_i key_ptr
    irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
    ihave IH : iprop(∃ (n k : w64) (b : w8) (r : w64),
        "i" ∷ i_ptr ↦ n ∗
        "key" ∷ key_ptr ↦ k ∗
        "val" ∷ val_ptr ↦ b ∗
        "result" ∷ result_ptr ↦ r ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
        "%Hr" ∷ ⌜r = W64 (_root_.BtcVerified.Script.ScriptNum.littleEndianValue
          ((bs.take (sint.Z n).toNat).map UInt8.ofBitVec))⌝) $$ [i key val result]
    · iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      simp [_root_.BtcVerified.Script.ScriptNum.littleEndianValue]
      rfl
    wp_for IH
    wp_if_destruct
    · have Hlt : (sint.Z n).toNat < bs.length := by word
      obtain ⟨b, Hb⟩ : ∃ b, bs[(sint.Z n).toNat]? = some b :=
        ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbound : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl (sint.Z n) bs dq b Hn.1 $$ [Hs] with Hs
      · iframe; ipureintro; exact Hb
      -- The byte at the counter joins the little-endian prefix.
      have short : bs.length ≤ 8 := by rw [List.length_map] at fits; omega
      have advance : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by word
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      rw [Hr, advance]
      exact TxscriptNum.or_shiftLeft_eq_littleEndianValue_take_succ bs n b Hn.1 Hlt short Hb
    · -- After the loop the prefix is the whole string.
      have Hend : (sint.Z n).toNat = bs.length := by word
      rw [Hend, List.take_length] at Hr
      subst Hr
      have short : bs.length ≤ 8 := by rw [List.length_map] at fits; omega
      have nonempty : bs ≠ [] := List.ne_nil_of_length_pos Hpos
      have HposZ : 0 < sint.Z sl.len := by omega
      have HlastIndex : (sint.Z (sl.len - W64 1)).toNat = bs.length - 1 := by word
      have Hbound : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
        constructor <;> word
      have shift : W64 (uint.Z (W8 (sint.Z (W64 8 * (sl.len - W64 1))))) =
          BitVec.ofNat 64 (8 * (bs.length - 1)) := by word
      have split := List.dropLast_concat_getLast nonempty
      rw [List.getLast_eq_getElem] at split
      generalize hlast : bs[bs.length - 1] = last at split
      have Hl : bs[(sint.Z (sl.len - W64 1)).toNat]? = some last := by
        rw [HlastIndex, List.getElem?_eq_getElem (by omega), hlast]
      simp only [Hbound, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl _ bs dq last Hbound.1 $$ [Hs] with Hs
      · iframe; ipureintro; exact Hl
      have lowShort : bs.dropLast.length < 8 := by rw [List.length_dropLast]; omega
      wp_if_destruct
      · iapply HΦ
        iframe
        ipureintro
        refine ⟨rfl, ?_⟩
        generalize bs.dropLast = low at split lowShort
        subst split
        exact TxscriptNum.sint_eq_decode_of_sign_clear _ _ lowShort (by simpa using Hif)
      · -- Sign bit set: clear it and negate.
        rw [shift, show bs.length - 1 = bs.dropLast.length by rw [List.length_dropLast]]
        iapply HΦ
        iframe
        ipureintro
        refine ⟨rfl, ?_⟩
        generalize bs.dropLast = low at split lowShort ⊢
        subst split
        have set : last &&& 128 ≠ 0 := by simpa using Hif
        have := TxscriptNum.sint_neg_eq_decode_of_sign_set low last lowShort set
        exact this

end
end Perennial
