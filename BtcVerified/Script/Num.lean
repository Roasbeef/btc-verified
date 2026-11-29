import BtcVerified.Script.Bool
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
  # Bitcoin Script numbers

  Arithmetic opcodes read stack items as integers. A Script number is stored
  little-endian in sign-magnitude form: the high bit of the final byte is the
  sign and the remaining bits hold the magnitude. The empty string is zero;
  `0x80` alone is negative zero, which also decodes to zero. Padding with
  `0x00` bytes, or moving the sign into an extra `0x80` byte, gives other
  encodings of the same value.

  Each nonzero value has exactly one minimal encoding. Its last byte is
  nonzero in its low seven bits, unless that byte only carries the sign
  because the byte before it already uses its high bit. Opcode operands are
  read with a length limit and, under the relevant script flags, a minimality
  requirement. Bitcoin Core's `CScriptNum` behaviour is the reference. The
  decoder here has no length limit; `read` adds the limit.

  Checked claims:
  * Decoding inverts encoding for every integer.
  * Every encoding passes the minimal-encoding test.
  * A byte string that passes the minimal-encoding test is the encoding of its
    decoded value, so minimal strings are exactly the encodings.
  * A value whose magnitude is below `2 ^ (8 * k - 1)` encodes in at most
    `k` bytes. A string of at most `k` bytes decodes below that bound.
  * The Script Boolean value of a stack item is true exactly when it decodes
    to a nonzero number, including negative zero and zero padding.
  * `read` succeeds exactly when the length limit and any minimality
    requirement hold, and then returns the decoded value.
-/

namespace BtcVerified.Script

namespace ScriptNum

/-! ## Unsigned little-endian bytes -/

/-- The natural number denoted by little-endian bytes: the first byte is the
least significant. -/
def littleEndianValue : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * littleEndianValue rest

/-- The shortest little-endian bytes of a natural number, with no trailing zero
byte. Zero has the empty encoding. -/
def magnitudeBytes (n : Nat) : List UInt8 :=
  if n = 0 then [] else UInt8.ofNat (n % 256) :: magnitudeBytes (n / 256)
termination_by n
decreasing_by omega

/-- The little-endian value of a concatenation is the value of the first part
plus the value of the second part scaled by `256` to the first part's length. -/
theorem littleEndianValue_append (low high : List UInt8) :
    littleEndianValue (low ++ high) =
      littleEndianValue low + 256 ^ low.length * littleEndianValue high := by
  induction low with
  | nil => simp [littleEndianValue]
  | cons byte rest ih =>
    simp only [List.cons_append, littleEndianValue, ih, List.length_cons, pow_succ]
    ring

/-- Little-endian bytes denote a value below `256` to the number of bytes. -/
theorem littleEndianValue_lt (bytes : List UInt8) :
    littleEndianValue bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [littleEndianValue]
  | cons byte rest ih =>
    have := byte.toNat_lt
    simp only [littleEndianValue, List.length_cons, pow_succ]
    omega

/-- Little-endian bytes denote zero exactly when every byte is zero. -/
theorem littleEndianValue_eq_zero_iff (bytes : List UInt8) :
    littleEndianValue bytes = 0 ↔ ∀ byte ∈ bytes, byte = 0 := by
  induction bytes with
  | nil => simp [littleEndianValue]
  | cons byte rest ih =>
    have := byte.toNat_lt
    rw [List.forall_mem_cons, ← ih, UInt8.ext_iff]
    simp only [littleEndianValue, UInt8.toNat_zero]
    omega

private theorem toNat_ofNat_byte (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp

/-- The bytes produced for zero are empty. -/
@[simp] theorem magnitudeBytes_zero : magnitudeBytes 0 = [] := by
  rw [magnitudeBytes]; simp

/-- A nonzero number's bytes start with its low byte, followed by the bytes of
the quotient by `256`. -/
theorem magnitudeBytes_of_ne_zero {n : Nat} (h : n ≠ 0) :
    magnitudeBytes n = UInt8.ofNat (n % 256) :: magnitudeBytes (n / 256) := by
  rw [magnitudeBytes]; simp [h]

/-- The bytes of a number denote that number. -/
theorem littleEndianValue_magnitudeBytes (n : Nat) :
    littleEndianValue (magnitudeBytes n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · simp [h, littleEndianValue]
    · rw [magnitudeBytes_of_ne_zero h, littleEndianValue,
        ih (n / 256) (by omega), toNat_ofNat_byte]
      omega

/-- A nonzero number's bytes end in a nonzero byte. -/
theorem magnitudeBytes_eq_append {n : Nat} (h : n ≠ 0) :
    ∃ low top, magnitudeBytes n = low ++ [top] ∧ top ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [magnitudeBytes_of_ne_zero h]
    by_cases hq : n / 256 = 0
    · refine ⟨[], UInt8.ofNat (n % 256), by simp [hq], ?_⟩
      rw [ne_eq, UInt8.ext_iff, toNat_ofNat_byte, UInt8.toNat_zero]
      omega
    · obtain ⟨low, top, eq, ne⟩ := ih (n / 256) (by omega) hq
      exact ⟨UInt8.ofNat (n % 256) :: low, top, by simp [eq], ne⟩

/-- Bytes with no trailing zero byte are the bytes of the number they denote. -/
theorem magnitudeBytes_littleEndianValue (bytes : List UInt8)
    (h : ∀ top ∈ bytes.getLast?, top ≠ 0) :
    magnitudeBytes (littleEndianValue bytes) = bytes := by
  induction bytes with
  | nil => simp [littleEndianValue]
  | cons byte rest ih =>
    have hrest : ∀ top ∈ rest.getLast?, top ≠ 0 := by
      intro top htop
      cases rest with
      | nil => simp at htop
      | cons x xs => exact h top (by simpa [List.getLast?_cons_cons] using htop)
    have ih := ih hrest
    have hbyte := byte.toNat_lt
    by_cases hz : littleEndianValue (byte :: rest) = 0
    · -- Only the one-byte zero string could denote zero; it has a trailing zero.
      simp only [littleEndianValue] at hz
      have h0 : littleEndianValue rest = 0 := by omega
      have hr : rest = [] := by rw [← ih, h0, magnitudeBytes_zero]
      subst hr
      exact absurd (UInt8.ext_iff.mpr (by simp only [UInt8.toNat_zero]; omega))
        (h byte (by simp))
    · rw [magnitudeBytes_of_ne_zero hz]
      simp only [littleEndianValue] at hz ⊢
      have hd : (byte.toNat + 256 * littleEndianValue rest) / 256 =
          littleEndianValue rest := by omega
      have hm : UInt8.ofNat ((byte.toNat + 256 * littleEndianValue rest) % 256) =
          byte := by
        rw [UInt8.ext_iff, toNat_ofNat_byte]; omega
      rw [hd, hm, ih]

/-- A number below `256 ^ k` has at most `k` bytes. -/
theorem magnitudeBytes_length_le {n k : Nat} (h : n < 256 ^ k) :
    (magnitudeBytes n).length ≤ k := by
  induction k generalizing n with
  | zero => simp at h; simp [h]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [magnitudeBytes_of_ne_zero hn, List.length_cons]
      have : n / 256 < 256 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
      have := ih this
      omega

/-! ## Signed Script numbers -/

/-- Decode a Script number: little-endian magnitude, with the high bit of the
last byte as the sign. The empty string is zero. -/
def decode (bytes : List UInt8) : Int :=
  match bytes.reverse with
  | [] => 0
  | last :: higherFirst =>
      let magnitude := littleEndianValue higherFirst.reverse +
        256 ^ higherFirst.length * (last.toNat % 128)
      if 128 ≤ last.toNat then -(magnitude : Int) else magnitude

/-- Encode an integer as its minimal Script number. If the top magnitude byte
already uses its high bit, a separate `0x00` or `0x80` sign byte follows. -/
def encode (n : Int) : List UInt8 :=
  match (magnitudeBytes n.natAbs).reverse with
  | [] => []
  | top :: lowerFirst =>
      if top.toNat < 128 then
        lowerFirst.reverse ++ [if n < 0 then top + 0x80 else top]
      else
        lowerFirst.reverse ++ [top, if n < 0 then 0x80 else 0]

/-- The consensus minimal-encoding test. The empty string is minimal. A
nonempty string is minimal when its last byte has a nonzero low seven bits,
or when there are at least two bytes and the byte before the last has its high
bit set. -/
def IsMinimal (bytes : List UInt8) : Bool :=
  match bytes.reverse with
  | [] => true
  | last :: rest =>
      last.toNat % 128 != 0 ||
        match rest with
        | [] => false
        | previous :: _ => 128 ≤ previous.toNat

/-- Read a Script number operand. Reading fails when the string is longer than
`maxLength`, or when minimality is required and the string is not minimal. -/
def read (requireMinimal : Bool) (maxLength : Nat) (bytes : List UInt8) :
    Option Int :=
  if maxLength < bytes.length then none
  else if requireMinimal && !IsMinimal bytes then none
  else some (decode bytes)

/-- The empty string decodes to zero. -/
@[simp] theorem decode_nil : decode [] = 0 := rfl

/-- A nonempty string decodes as the magnitude of the initial bytes and the low
seven bits of the last byte, negated when the last byte has its high bit set. -/
theorem decode_append_singleton (low : List UInt8) (last : UInt8) :
    decode (low ++ [last]) =
      if 128 ≤ last.toNat then
        -((littleEndianValue low + 256 ^ low.length * (last.toNat % 128) : Nat) : Int)
      else ((littleEndianValue low + 256 ^ low.length * (last.toNat % 128) : Nat) : Int) := by
  simp [decode]

/-- Every byte string is empty or splits into initial bytes and a last byte. -/
private theorem eq_nil_or_append_singleton (bytes : List UInt8) :
    bytes = [] ∨ ∃ low last, bytes = low ++ [last] := by
  rcases List.eq_nil_or_concat bytes with h | ⟨low, last, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨low, last, by simpa using h⟩

/-- The empty string is minimal. -/
@[simp] theorem isMinimal_nil : IsMinimal [] = true := rfl

/-- A nonempty string is minimal exactly when its last byte has a nonzero low
seven bits, or the byte before it exists and has its high bit set. -/
theorem isMinimal_append_singleton (low : List UInt8) (last : UInt8) :
    IsMinimal (low ++ [last]) =
      (last.toNat % 128 != 0 || ∃ previous ∈ low.getLast?, 128 ≤ previous.toNat) := by
  rcases List.eq_nil_or_concat low with rfl | ⟨init, previous, rfl⟩
  · simp [IsMinimal]
  · simp [IsMinimal]

/-- Zero encodes as the empty string. -/
@[simp] theorem encode_zero : encode 0 = [] := by
  simp [encode]

private theorem uint8_add_0x80_toNat {top : UInt8} (h : top.toNat < 128) :
    (top + 0x80).toNat = top.toNat + 128 := by
  rw [UInt8.toNat_add]; simp; omega

/-- Decoding the encoding of an integer returns that integer. -/
theorem decode_encode (n : Int) : decode (encode n) = n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨low, top, eq, ne⟩ := magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr hn)
  have hval := littleEndianValue_magnitudeBytes n.natAbs
  rw [eq, littleEndianValue_append] at hval
  simp only [littleEndianValue, Nat.mul_zero, Nat.add_zero] at hval
  have htop := top.toNat_lt
  have hne : top.toNat ≠ 0 := by
    rwa [ne_eq, ← UInt8.toNat_inj, UInt8.toNat_zero] at ne
  have hcases := Int.natAbs_eq n
  simp only [encode, eq, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  split_ifs with hsmall hneg hneg
  · rw [decode_append_singleton, uint8_add_0x80_toNat hsmall]
    simp only [show 128 ≤ top.toNat + 128 by omega, ite_true,
      show (top.toNat + 128) % 128 = top.toNat by omega, hval]
    omega
  · rw [decode_append_singleton]
    simp only [show ¬ 128 ≤ top.toNat by omega, ite_false,
      show top.toNat % 128 = top.toNat by omega, hval]
    omega
  · rw [show low ++ [top, 0x80] = (low ++ [top]) ++ [0x80] by simp,
      decode_append_singleton, ite_eq_left (by decide), littleEndianValue_append]
    simp only [littleEndianValue, UInt8.reduceToNat, Nat.reduceMod,
      Nat.mul_zero, Nat.add_zero]
    omega
  · rw [show low ++ [top, 0] = (low ++ [top]) ++ [0] by simp,
      decode_append_singleton, ite_eq_right (by decide), littleEndianValue_append]
    simp only [littleEndianValue, UInt8.toNat_zero, Nat.zero_mod, Nat.mul_zero,
      Nat.add_zero]
    omega

/-- The encoding of every integer passes the minimal-encoding test. -/
theorem isMinimal_encode (n : Int) : IsMinimal (encode n) = true := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨low, top, eq, ne⟩ := magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr hn)
  have htop := top.toNat_lt
  have hne : top.toNat ≠ 0 := by
    rwa [ne_eq, ← UInt8.toNat_inj, UInt8.toNat_zero] at ne
  simp only [encode, eq, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  split_ifs with hsmall hneg hneg
  · rw [isMinimal_append_singleton, uint8_add_0x80_toNat hsmall]
    simp; omega
  · rw [isMinimal_append_singleton]
    simp; omega
  · rw [show low ++ [top, 0x80] = (low ++ [top]) ++ [0x80] by simp,
      isMinimal_append_singleton]
    simp; omega
  · rw [show low ++ [top, 0] = (low ++ [top]) ++ [0] by simp,
      isMinimal_append_singleton]
    simp; omega

/-- A byte string that passes the minimal-encoding test is the encoding of the
number it decodes to. -/
theorem encode_decode_of_isMinimal {bytes : List UInt8}
    (h : IsMinimal bytes = true) : encode (decode bytes) = bytes := by
  rcases eq_nil_or_append_singleton bytes with rfl | ⟨low, last, rfl⟩
  · simp
  rw [isMinimal_append_singleton] at h
  have hlast := last.toNat_lt
  rw [decode_append_singleton]
  by_cases hbits : last.toNat % 128 = 0
  · -- The last byte only carries the sign; the byte before it is the top byte.
    simp only [hbits, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h
    obtain ⟨previousByte, hprev, hhigh⟩ := h
    rcases eq_nil_or_append_singleton low with rfl | ⟨init, previous, rfl⟩
    · simp at hprev
    rw [List.getLast?_concat, Option.mem_some_iff] at hprev
    subst hprev
    have hpos : 0 < littleEndianValue (init ++ [previous]) := by
      rw [littleEndianValue_append]
      simp only [littleEndianValue]
      have := Nat.one_le_pow init.length 256 (by norm_num)
      nlinarith
    have hmag : magnitudeBytes (littleEndianValue (init ++ [previous])) =
        init ++ [previous] := by
      apply magnitudeBytes_littleEndianValue
      intro top htop
      rw [List.getLast?_concat, Option.mem_some_iff] at htop
      subst htop
      rintro rfl
      simp at hhigh
    simp only [hbits, mul_zero, add_zero]
    have hlast' : last = 0 ∨ last = 0x80 := by
      rcases (show last.toNat = 0 ∨ last.toNat = 128 by omega) with e | e
      · exact Or.inl (UInt8.toNat_inj.mp (by simpa using e))
      · exact Or.inr (UInt8.toNat_inj.mp (by simpa using e))
    rcases hlast' with rfl | rfl
    · simp only [UInt8.toNat_zero, show ¬ 128 ≤ 0 by omega, ite_false]
      simp only [encode, Int.natAbs_natCast, hmag, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.reverse_reverse, show ¬ previous.toNat < 128 by omega, ite_false]
      simp
    · simp only [UInt8.reduceToNat, le_refl, ite_true]
      simp only [encode, Int.natAbs_neg, Int.natAbs_natCast, hmag, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.reverse_reverse, show ¬ previous.toNat < 128 by omega, ite_false]
      simp only [Left.neg_neg_iff, Nat.cast_pos, hpos, ite_true]
      simp
  · -- The low seven bits of the last byte are the top magnitude byte.
    set top : UInt8 := UInt8.ofNat (last.toNat % 128) with htopdef
    have htop : top.toNat = last.toNat % 128 := by
      rw [htopdef, toNat_ofNat_byte]; omega
    have hmag : magnitudeBytes (littleEndianValue low + 256 ^ low.length *
        (last.toNat % 128)) = low ++ [top] := by
      have := magnitudeBytes_littleEndianValue (low ++ [top]) (by
        intro t ht
        rw [List.getLast?_concat, Option.mem_some_iff] at ht
        subst ht
        rw [ne_eq, UInt8.ext_iff, htop, UInt8.toNat_zero]
        exact hbits)
      simpa only [littleEndianValue_append, littleEndianValue, htop, Nat.mul_zero,
        Nat.add_zero] using this
    have hpos : 0 < littleEndianValue low + 256 ^ low.length * (last.toNat % 128) := by
      have := Nat.one_le_pow low.length 256 (by norm_num)
      have : 0 < last.toNat % 128 := Nat.pos_of_ne_zero hbits
      nlinarith
    split_ifs with hneg
    · simp only [encode, Int.natAbs_neg, Int.natAbs_natCast, hmag, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.reverse_reverse, htop, show last.toNat % 128 < 128 by omega, ite_true,
        Left.neg_neg_iff, Nat.cast_pos, hpos, List.append_cancel_left_eq,
        List.cons.injEq, and_true]
      rw [← UInt8.toNat_inj, uint8_add_0x80_toNat (by omega), htop]
      omega
    · simp only [encode, Int.natAbs_natCast, hmag, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.reverse_reverse, htop, show last.toNat % 128 < 128 by omega, ite_true,
        Nat.cast_nonneg, not_lt.mpr, ite_false, List.append_cancel_left_eq,
        List.cons.injEq, and_true]
      rw [← UInt8.toNat_inj, htop]
      omega

/-- A byte string passes the minimal-encoding test exactly when it is the
encoding of some integer. -/
theorem isMinimal_iff_exists_encode (bytes : List UInt8) :
    IsMinimal bytes = true ↔ ∃ n, encode n = bytes :=
  ⟨fun h => ⟨decode bytes, encode_decode_of_isMinimal h⟩,
    fun ⟨n, h⟩ => h ▸ isMinimal_encode n⟩

/-- Encoding is injective: two integers with the same encoding are equal. -/
theorem encode_injective : Function.Injective encode := fun a b h => by
  rw [← decode_encode a, h, decode_encode]

private theorem two_pow_eight_mul (a : Nat) : (256 : Nat) ^ a = 2 ^ (8 * a) := by
  rw [pow_mul]; norm_num

/-- An integer whose magnitude is below `2 ^ (8 * k - 1)` has an encoding of at
most `k` bytes. -/
theorem encode_length_le {n : Int} {k : Nat} (h : |n| < 2 ^ (8 * k - 1)) :
    (encode n).length ≤ k := by
  rw [Int.abs_eq_natAbs] at h
  have h' : n.natAbs < 2 ^ (8 * k - 1) := by exact_mod_cast h
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨low, top, eq, ne⟩ := magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr hn)
  have hval := littleEndianValue_magnitudeBytes n.natAbs
  rw [eq, littleEndianValue_append] at hval
  simp only [littleEndianValue, Nat.mul_zero, Nat.add_zero] at hval
  have hlen : (magnitudeBytes n.natAbs).length ≤ k := by
    apply magnitudeBytes_length_le
    rw [two_pow_eight_mul]
    exact lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [eq, List.length_append, List.length_singleton] at hlen
  simp only [encode, eq, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  by_cases hsmall : top.toNat < 128
  · simp only [hsmall, ite_true]
    simpa using hlen
  · -- A top byte with its high bit set puts the magnitude at or above
    -- `2 ^ (8 * low.length + 7)`, which leaves room for the sign byte.
    have hbig : 2 ^ (8 * low.length + 7) ≤ n.natAbs := by
      rw [pow_add, ← two_pow_eight_mul]
      have : 2 ^ 7 ≤ top.toNat := by
        change 128 ≤ top.toNat
        omega
      calc 256 ^ low.length * 2 ^ 7 ≤ 256 ^ low.length * top.toNat :=
            Nat.mul_le_mul_left _ this
        _ ≤ n.natAbs := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hbig h')
    simp only [hsmall, ite_false]
    simp
    omega

/-- A byte string of at most `k` bytes decodes to an integer whose magnitude is
below `2 ^ (8 * k - 1)`. -/
theorem abs_decode_lt {bytes : List UInt8} {k : Nat} (h : bytes.length ≤ k) :
    |decode bytes| < 2 ^ (8 * k - 1) := by
  rcases eq_nil_or_append_singleton bytes with rfl | ⟨low, last, rfl⟩
  · simp
  rw [List.length_append, List.length_singleton] at h
  have hlow := littleEndianValue_lt low
  have hmag : littleEndianValue low + 256 ^ low.length * (last.toNat % 128) <
      2 ^ (8 * k - 1) := by
    have hm : last.toNat % 128 ≤ 127 := by omega
    calc littleEndianValue low + 256 ^ low.length * (last.toNat % 128)
        < 256 ^ low.length + 256 ^ low.length * 127 := by nlinarith
      _ = 2 ^ (8 * low.length + 7) := by rw [pow_add, ← two_pow_eight_mul]; ring
      _ ≤ 2 ^ (8 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [decode_append_singleton]
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact_mod_cast hmag

/-! ## Boolean value -/

private theorem castToBool_append_singleton_eq_false_iff (low : List UInt8)
    (last : UInt8) :
    castToBool (low ++ [last]) = false ↔
      (∀ byte ∈ low, byte = 0) ∧ last.toNat % 128 = 0 := by
  induction low with
  | nil =>
    simp only [List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      true_and]
    have hl := last.toNat_lt
    have key : last.toNat % 128 = 0 ↔ last = 0 ∨ last = 0x80 := by
      rw [UInt8.ext_iff, UInt8.ext_iff]
      simp only [UInt8.toNat_zero, UInt8.reduceToNat]
      omega
    rw [key]
    by_cases h0 : last = 0 <;> by_cases h8 : last = 0x80 <;> simp [castToBool, h0, h8]
  | cons byte rest ih =>
    by_cases hz : byte = 0
    · subst hz
      simp [castToBool_zero_cons, ih]
    · simp [castToBool, hz]

/-- A stack item's Script Boolean value is true exactly when it decodes to a
nonzero Script number. -/
theorem castToBool_eq_decide_decode_ne_zero (bytes : List UInt8) :
    castToBool bytes = decide (decode bytes ≠ 0) := by
  rcases eq_nil_or_append_singleton bytes with rfl | ⟨low, last, rfl⟩
  · rfl
  have hdecode : decode (low ++ [last]) = 0 ↔
      (∀ byte ∈ low, byte = 0) ∧ last.toNat % 128 = 0 := by
    rw [decode_append_singleton, ← littleEndianValue_eq_zero_iff]
    have := Nat.one_le_pow low.length 256 (by norm_num)
    constructor
    · intro h
      have h0 : littleEndianValue low + 256 ^ low.length * (last.toNat % 128) = 0 := by
        split_ifs at h <;> omega
      constructor
      · omega
      · rcases Nat.eq_zero_of_add_eq_zero h0 with ⟨_, h2⟩
        rcases Nat.mul_eq_zero.mp h2 with h3 | h3
        · omega
        · exact h3
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  cases hb : castToBool (low ++ [last])
  · rw [castToBool_append_singleton_eq_false_iff] at hb
    simp [hdecode.mpr hb]
  · symm
    rw [decide_eq_true_iff]
    intro h
    rw [hdecode, ← castToBool_append_singleton_eq_false_iff] at h
    simp [h] at hb

/-! ## Reading operands -/

/-- Reading returns a value exactly when the string fits the length limit and,
if minimality is required, passes the minimal-encoding test; the value is the
decoded number. -/
theorem read_eq_some_iff (requireMinimal : Bool) (maxLength : Nat)
    (bytes : List UInt8) (n : Int) :
    read requireMinimal maxLength bytes = some n ↔
      bytes.length ≤ maxLength ∧ (requireMinimal = true → IsMinimal bytes = true) ∧
        decode bytes = n := by
  unfold read
  cases requireMinimal <;> cases hm : IsMinimal bytes <;>
    by_cases hl : maxLength < bytes.length <;> simp [hl] <;> omega

/-- Reading fails exactly when the string exceeds the length limit, or
minimality is required and the string fails the minimal-encoding test. -/
theorem read_eq_none_iff (requireMinimal : Bool) (maxLength : Nat)
    (bytes : List UInt8) :
    read requireMinimal maxLength bytes = none ↔
      maxLength < bytes.length ∨
        (requireMinimal = true ∧ IsMinimal bytes = false) := by
  unfold read
  cases requireMinimal <;> cases hm : IsMinimal bytes <;>
    by_cases hl : maxLength < bytes.length <;> simp [hl]

/-- Without the minimality requirement, reading returns the decoded value
exactly when the string fits the length limit. -/
theorem read_false (maxLength : Nat) (bytes : List UInt8) :
    read false maxLength bytes =
      if bytes.length ≤ maxLength then some (decode bytes) else none := by
  unfold read
  by_cases hl : maxLength < bytes.length
  · simp [hl]
  · simp [hl, show bytes.length ≤ maxLength by omega]

/-- An encoding that fits the length limit reads back as the encoded integer,
whether or not minimality is required. -/
theorem read_encode (requireMinimal : Bool) {maxLength : Nat} {n : Int}
    (h : (encode n).length ≤ maxLength) :
    read requireMinimal maxLength (encode n) = some n :=
  (read_eq_some_iff _ _ _ _).mpr ⟨h, fun _ => isMinimal_encode n, decode_encode n⟩

/-- A value read under length limit `maxLength` has magnitude below
`2 ^ (8 * maxLength - 1)`. -/
theorem abs_lt_of_read_eq_some {requireMinimal : Bool} {maxLength : Nat}
    {bytes : List UInt8} {n : Int}
    (h : read requireMinimal maxLength bytes = some n) :
    |n| < 2 ^ (8 * maxLength - 1) := by
  obtain ⟨hl, -, rfl⟩ := (read_eq_some_iff _ _ _ _).mp h
  exact abs_decode_lt hl

/-- When reading with the minimality requirement returns a value, the string
read is that value's encoding. -/
theorem encode_eq_of_read_true_eq_some {maxLength : Nat} {bytes : List UInt8}
    {n : Int} (h : read true maxLength bytes = some n) : encode n = bytes := by
  obtain ⟨-, hmin, rfl⟩ := (read_eq_some_iff _ _ _ _).mp h
  exact encode_decode_of_isMinimal (hmin rfl)

end ScriptNum

end BtcVerified.Script
