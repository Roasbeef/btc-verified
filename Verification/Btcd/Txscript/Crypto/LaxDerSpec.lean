import Txscript.Crypto.HighS

/-!
  # `Der.parseLax` at positions of the input

  The Go port `parseDERLax` walks its input with an index; `Der.parseLax`
  consumes a list. This module restates each clause of `Der.parseLax` on the
  suffix `L.drop pos`, in the order the Go tests them, and proves the list
  facts the Go loops need. The triple itself is in `LaxDer.lean`.

  Checked claims:
  * `parseLax_eq_none_of_length`, `parseLax_eq_none_of_ne`,
    `parseLax_eq_of_eq`: the sequence tag.
  * `skipSequenceLength_eq_none_of_le`, `skipSequenceLength_short`,
    `skipSequenceLength_long_none`, `skipSequenceLength_long`: the sequence
    length field at a position.
  * `readInteger_eq_none_of_le`, `readInteger_eq_none_of_ne`,
    `readInteger_eq_none_of_length`, `readInteger_eq_of_length`,
    `readThen_eq_none`, `readThen_of_length`: an integer at a position.
  * `readIntegerLength_eq_none_of_le`, `readIntegerLength_short`,
    `readIntegerLength_long_none`, `readIntegerLength_long`: an integer's
    length field at a position.
  * `dropWhile_window_of_zeros`, `dropWhile_window_of_exit`: the
    zero-skipping loops compute the window without its leading zeros.
  * `natOfBytes_window_succ`, `length_window`, `copy_step`: one more byte
    read big-endian; a window's length; one more byte copied into the
    32-byte buffer.
  * `replicate_append_eq_bytesOfNat`, `laxScalar_eq_of_digits`,
    `laxValues_eq_of_digits`, `groupOrder_le_of_length`: the buffer is the
    32-byte encoding of the window's value, and the lax pair in terms of the
    two windows.
-/

namespace BtcVerified.Btcd.ScriptCrypto

open BtcVerified.Secp256k1

/-! ### `Der.parseLax` read at positions of the input

The Go parser walks the input with an index `pos`; `Der.parseLax` consumes a
list. These lemmas restate each clause of `Der.parseLax` on the suffix
`L.drop pos`, in the order the Go code tests them. -/

/-- The lax parse after the `r` integer: read the `s` integer and combine. -/
def afterR (rBytes : List UInt8) (rest : List UInt8) : Option (Nat × Nat) :=
  match Der.readInteger rest with
  | none => none
  | some (sBytes, _) => some (Der.laxValues rBytes sBytes)

/-- The lax parse after the sequence header: read the `r` integer, then
`afterR`. -/
def afterSeq (rest : List UInt8) : Option (Nat × Nat) :=
  match Der.readInteger rest with
  | none => none
  | some (rBytes, afterRBytes) => afterR rBytes afterRBytes

variable {L : List UInt8}

/-- The suffix at a position holding `b` is `b` followed by the next suffix. -/
theorem drop_eq_cons_of_getElem? {q : Nat} {b : UInt8} (hb : L[q]? = some b) :
    L.drop q = b :: L.drop (q + 1) := by
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.drop_eq_getElem_cons hq

/-- The empty input does not parse. -/
theorem parseLax_eq_none_of_length (h : L.length = 0) : Der.parseLax L = none := by
  rw [List.eq_nil_of_length_eq_zero h]; rfl

/-- An input whose first byte is not `0x30` does not parse. -/
theorem parseLax_eq_none_of_ne {b : UInt8} (hb : L[0]? = some b) (h : b ≠ 0x30) :
    Der.parseLax L = none := by
  rw [← List.drop_zero (l := L), drop_eq_cons_of_getElem? hb]
  simp [Der.parseLax, h]

/-- An input starting with `0x30` parses as its sequence length followed by
`afterSeq`. -/
theorem parseLax_eq_of_eq (hb : L[0]? = some 0x30) :
    Der.parseLax L = match Der.skipSequenceLength (L.drop 1) with
      | none => none
      | some rest => afterSeq rest := by
  rw [← List.drop_zero (l := L), drop_eq_cons_of_getElem? hb]
  rfl

/-- No sequence length past the end of the input. -/
theorem skipSequenceLength_eq_none_of_le {q : Nat} (h : L.length ≤ q) :
    Der.skipSequenceLength (L.drop q) = none := by
  rw [List.drop_of_length_le h]; rfl

/-- A short-form sequence length is skipped alone. -/
theorem skipSequenceLength_short {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : b.toNat < 0x80) : Der.skipSequenceLength (L.drop q) = some (L.drop (q + 1)) := by
  rw [drop_eq_cons_of_getElem? hb]
  simp [Der.skipSequenceLength, h]

/-- A long-form sequence length `0x80 + k` with fewer than `k` bytes left fails. -/
theorem skipSequenceLength_long_none {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : 0x80 ≤ b.toNat) (hc : L.length - (q + 1) < b.toNat - 0x80) :
    Der.skipSequenceLength (L.drop q) = none := by
  rw [drop_eq_cons_of_getElem? hb]
  simp only [Der.skipSequenceLength, List.length_drop]
  split_ifs <;> first | rfl | omega

/-- A long-form sequence length `0x80 + k` skips the next `k` bytes. -/
theorem skipSequenceLength_long {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : 0x80 ≤ b.toNat) (hc : b.toNat - 0x80 ≤ L.length - (q + 1)) :
    Der.skipSequenceLength (L.drop q) = some (L.drop (q + 1 + (b.toNat - 0x80))) := by
  rw [drop_eq_cons_of_getElem? hb]
  have h1 : ¬ b.toNat < 0x80 := by omega
  simp only [Der.skipSequenceLength, h1, ↓reduceIte, List.length_drop, hc, List.drop_drop]

/-- No integer past the end of the input. -/
theorem readInteger_eq_none_of_le {p : Nat} (h : L.length ≤ p) :
    Der.readInteger (L.drop p) = none := by
  rw [List.drop_of_length_le h]; rfl

/-- An integer must start with the tag `0x02`. -/
theorem readInteger_eq_none_of_ne {p : Nat} {b : UInt8} (hb : L[p]? = some b) (h : b ≠ 0x02) :
    Der.readInteger (L.drop p) = none := by
  rw [drop_eq_cons_of_getElem? hb]
  simp [Der.readInteger, h]

/-- An integer whose length field fails does not parse. -/
theorem readInteger_eq_none_of_length {p : Nat} (hb : L[p]? = some 0x02)
    (hl : Der.readIntegerLength (L.drop (p + 1)) = none) :
    Der.readInteger (L.drop p) = none := by
  rw [drop_eq_cons_of_getElem? hb]
  simp [Der.readInteger, hl]

/-- An integer with tag `0x02` and length field `len` ending at `q` parses
when the `len` content bytes are present, as those bytes and the rest. -/
theorem readInteger_eq_of_length {p q len : Nat} (hb : L[p]? = some 0x02)
    (hl : Der.readIntegerLength (L.drop (p + 1)) = some (len, L.drop q)) :
    Der.readInteger (L.drop p) =
      if len ≤ L.length - q then some ((L.drop q).take len, L.drop (q + len)) else none := by
  rw [drop_eq_cons_of_getElem? hb]
  simp only [Der.readInteger, ↓reduceIte, hl, List.length_drop, List.drop_drop]

/-- No length field past the end of the input. -/
theorem readIntegerLength_eq_none_of_le {q : Nat} (h : L.length ≤ q) :
    Der.readIntegerLength (L.drop q) = none := by
  rw [List.drop_of_length_le h]; rfl

/-- A short-form length is the byte itself. -/
theorem readIntegerLength_short {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : b.toNat < 0x80) : Der.readIntegerLength (L.drop q) = some (b.toNat, L.drop (q + 1)) := by
  rw [drop_eq_cons_of_getElem? hb]
  simp [Der.readIntegerLength, h]

/-- A long-form length `0x80 + k` with fewer than `k` bytes left fails. -/
theorem readIntegerLength_long_none {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : 0x80 ≤ b.toNat) (hc : L.length - (q + 1) < b.toNat - 0x80) :
    Der.readIntegerLength (L.drop q) = none := by
  rw [drop_eq_cons_of_getElem? hb]
  simp only [Der.readIntegerLength, List.length_drop]
  split_ifs <;> first | rfl | omega

/-- A long-form length `0x80 + k` reads the next `k` bytes without their
leading zeros, which must be fewer than four, big-endian. -/
theorem readIntegerLength_long {q : Nat} {b : UInt8} (hb : L[q]? = some b)
    (h : 0x80 ≤ b.toNat) (hc : b.toNat - 0x80 ≤ L.length - (q + 1)) :
    Der.readIntegerLength (L.drop q) =
      if (((L.drop (q + 1)).take (b.toNat - 0x80)).dropWhile (· == 0)).length < 4 then
        some (natOfBytes (((L.drop (q + 1)).take (b.toNat - 0x80)).dropWhile (· == 0)),
          L.drop (q + 1 + (b.toNat - 0x80)))
      else none := by
  rw [drop_eq_cons_of_getElem? hb]
  have h1 : ¬ b.toNat < 0x80 := by omega
  simp only [Der.readIntegerLength, h1, ↓reduceIte, List.length_drop, hc, List.drop_drop]

/-- Read one integer, then continue with `G` on its content bytes and the rest
(`afterSeq` is `readThen afterR`; `afterR r` is `readThen` with the final
combination). -/
def readThen (G : List UInt8 → List UInt8 → Option (Nat × Nat)) (b : List UInt8) :
    Option (Nat × Nat) :=
  match Der.readInteger b with
  | none => none
  | some (content, rest) => G content rest

/-- `afterSeq` reads the `r` integer and continues with `afterR`. -/
theorem afterSeq_eq_readThen : afterSeq = readThen afterR := rfl

/-- `afterR` reads the `s` integer and combines the two contents. -/
theorem afterR_eq_readThen (rBytes : List UInt8) :
    afterR rBytes = readThen (fun sBytes _ => some (Der.laxValues rBytes sBytes)) := rfl

/-- `readThen` fails when its integer fails. -/
theorem readThen_eq_none {G : List UInt8 → List UInt8 → Option (Nat × Nat)} {b : List UInt8}
    (h : Der.readInteger b = none) : readThen G b = none := by
  rw [readThen, h]

/-- `readThen` on an integer with tag `0x02` and length field `len` ending at
`q`: `G` on the `len` content bytes and the rest, when they are present. -/
theorem readThen_of_length {G : List UInt8 → List UInt8 → Option (Nat × Nat)} {p q len : Nat}
    (hb : L[p]? = some 0x02)
    (hl : Der.readIntegerLength (L.drop (p + 1)) = some (len, L.drop q)) :
    readThen G (L.drop p) =
      if len ≤ L.length - q then G ((L.drop q).take len) (L.drop (q + len)) else none := by
  rw [readThen, readInteger_eq_of_length hb hl]
  split_ifs <;> rfl

/-! ### The loops -/

/-- Skipping zero bytes at the front of a window: if the window `[q, q + c)`
has zeros at `[q, pos)` and `pos + lb = q + c`, dropping its leading zeros is
dropping the leading zeros of the window `[pos, pos + lb)`. -/
theorem dropWhile_window_of_zeros {q pos lb c : Nat} (hq : q ≤ pos) (hsum : pos + lb = q + c)
    (hz : ∀ j, q ≤ j → j < pos → L[j]? = some 0) :
    ((L.drop q).take c).dropWhile (· == 0) = ((L.drop pos).take lb).dropWhile (· == 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, pos = q + k := ⟨pos - q, by omega⟩
  induction k generalizing q c with
  | zero => simp only [Nat.add_zero] at hsum ⊢; rw [show c = lb by omega]
  | succ k ih =>
    by_cases hc : c = 0
    · subst hc; omega
    · have hq' : q < L.length := by
        have := hz q le_rfl (by omega)
        exact (List.getElem?_eq_some_iff.mp this).1
      have hzero : L[q] = 0 := by
        have := hz q le_rfl (by omega)
        rw [List.getElem?_eq_getElem hq'] at this
        exact Option.some.inj this
      rw [List.drop_eq_getElem_cons hq', show c = (c - 1) + 1 by omega, List.take_succ_cons,
        hzero, List.dropWhile_cons_of_pos (p := (· == (0 : UInt8))) rfl]
      rw [show q + (k + 1) = (q + 1) + k by omega]
      exact ih (by omega) (by omega) (fun j hj hj' => hz j (by omega) (by omega))

/-- At the zero-skipping loop's exit (nothing left, or a nonzero byte), the
window has no leading zeros. -/
theorem dropWhile_window_of_exit {pos lb : Nat}
    (hexit : lb = 0 ∨ ∃ x, L[pos]? = some x ∧ x ≠ 0) :
    ((L.drop pos).take lb).dropWhile (· == 0) = (L.drop pos).take lb := by
  rcases hexit with rfl | ⟨x, hx, hne⟩
  · simp
  · have hp : pos < L.length := (List.getElem?_eq_some_iff.mp hx).1
    have hxe : L[pos] = x := by
      rw [List.getElem?_eq_getElem hp] at hx; exact Option.some.inj hx
    cases lb with
    | zero => simp
    | succ lb =>
      rw [List.drop_eq_getElem_cons hp, List.take_succ_cons, hxe,
        List.dropWhile_cons_of_neg (by simpa using hne)]

/-- Reading one more byte of a window big-endian. -/
theorem natOfBytes_window_succ {pos t : Nat} (h : pos + t < L.length) :
    natOfBytes ((L.drop pos).take (t + 1)) =
      natOfBytes ((L.drop pos).take t) * 256 + (L[pos + t]).toNat := by
  rw [List.take_add_one, natOfBytes_append, List.getElem?_drop,
    List.getElem?_eq_getElem h]
  simp [natOfBytes]

/-- The window `[pos, pos + n)` of a list has `n` elements when it fits. -/
theorem length_window {pos n : Nat} {l : List α} (h : pos + n ≤ l.length) :
    ((l.drop pos).take n).length = n := by
  simp; omega

/-- Writing the window's next byte into the 32-byte buffer: the buffer
`zeros ++ window.take i ++ zeros` becomes `zeros ++ window.take (i + 1) ++ zeros`. -/
theorem copy_step {α : Type} (z : α) (w : List α) {a n i : Nat} (hn : w.length = n) (hi : i < n) :
    (List.replicate a z ++ w.take i ++ List.replicate (n - i) z).set (a + i) (w[i]'(by omega)) =
      List.replicate a z ++ w.take (i + 1) ++ List.replicate (n - (i + 1)) z := by
  have hlen : (List.replicate a z ++ w.take i).length = a + i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self,
    show n - i = (n - (i + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero,
    List.take_add_one, List.getElem?_eq_getElem (show i < w.length by omega), Option.toList_some,
    List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append]

/-- A 32-byte buffer of leading zeros followed by at most 32 bytes is the
32-byte encoding of those bytes' value. -/
theorem replicate_append_eq_bytesOfNat {d : List UInt8} (h : d.length ≤ 32) :
    List.replicate (32 - d.length) 0 ++ d = bytesOfNat 32 (natOfBytes d) := by
  have hval : natOfBytes (List.replicate (32 - d.length) 0 ++ d) = natOfBytes d := by
    rw [natOfBytes_append, natOfBytes_eq_zero_of_forall (by simp)]; simp
  have hl : (List.replicate (32 - d.length) 0 ++ d).length = 32 := by simp; omega
  have := bytesOfNat_natOfBytes (List.replicate (32 - d.length) 0 ++ d)
  rw [hl, hval] at this
  exact this.symm

/-- A byte string with a nonzero first byte and more than 32 bytes reads at or
above `n`. -/
theorem groupOrder_le_of_length {c : List UInt8} (hc : ∀ x ∈ c.head?, x ≠ 0)
    (hlen : 32 < c.length) : groupOrder ≤ natOfBytes c := by
  match c, hc with
  | x :: rest, hc =>
    have hx : x ≠ 0 := hc x rfl
    have hle := Der.le_natOfBytes_cons hx rest
    have : 256 ^ 32 ≤ 256 ^ rest.length :=
      Nat.pow_le_pow_right (by norm_num) (by simp at hlen; omega)
    have hn : groupOrder < 256 ^ 32 := by decide
    omega

/-- The lax scalar of an integer's content, through its leading-zero-free
digits `d`: `d` is the scalar's value when it has at most 32 bytes and reads
below `n`. -/
theorem laxScalar_eq_of_digits {content d : List UInt8} (hd : content.dropWhile (· == 0) = d) :
    Der.laxScalar content =
      if d.length ≤ 32 ∧ natOfBytes d < groupOrder then some (natOfBytes d) else none := by
  unfold Der.laxScalar; rw [hd]

/-- The lax pair from the two integers' leading-zero-free contents `dR`, `dS`:
their values when both have at most 32 bytes and read below `n`, else
`(0, 0)`. -/
theorem laxValues_eq_of_digits {rBytes sBytes dR dS : List UInt8}
    (hR : rBytes.dropWhile (· == 0) = dR) (hS : sBytes.dropWhile (· == 0) = dS) :
    Der.laxValues rBytes sBytes =
      if dR.length ≤ 32 ∧ dS.length ≤ 32 ∧ natOfBytes dR < groupOrder ∧
          natOfBytes dS < groupOrder then (natOfBytes dR, natOfBytes dS) else (0, 0) := by
  unfold Der.laxValues
  rw [laxScalar_eq_of_digits hR, laxScalar_eq_of_digits hS]
  by_cases h : dR.length ≤ 32 ∧ dS.length ≤ 32 ∧ natOfBytes dR < groupOrder ∧
      natOfBytes dS < groupOrder
  · rw [ite_eq_left ⟨h.1, h.2.2.1⟩, ite_eq_left ⟨h.2.1, h.2.2.2⟩, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h1 : dR.length ≤ 32 ∧ natOfBytes dR < groupOrder
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1.1, h2.1, h1.2, h2.2⟩)]
    · rw [ite_eq_right h1]

end BtcVerified.Btcd.ScriptCrypto
