import BtcVerified.Crypto.Secp256k1.Bytes
import BtcVerified.Crypto.Secp256k1.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
  # DER-encoded ECDSA signatures: the strict (BIP66) and lax (Core) parsers

  A Bitcoin ECDSA signature on the stack is a DER `SEQUENCE { INTEGER r,
  INTEGER s }` followed by one sighash-type byte. **Every function in this
  module takes the DER bytes only, without the trailing sighash-type byte**;
  splitting that byte off is the script interpreter's job. Two parsers reach
  consensus, and they accept different sets of encodings:

  - **Strict** (`isStrict`, `parseStrict`): BIP66's `IsValidSignatureEncoding`
    (bip-0066.mediawiki, "DER encoding reference"; the same function is
    `IsValidSignatureEncoding` in Core's `script/interpreter.cpp`). Enforced
    for every signature since BIP66 activated (and always under the
    `SCRIPT_VERIFY_DERSIG` flag).
  - **Lax** (`parseLax`): Core's `ecdsa_signature_parse_der_lax`
    (`src/pubkey.cpp` at tag `v28.0`, lines 33–183), which every ECDSA
    verification runs after the optional strict check. Before BIP66 it was
    the only parser, so it decides the validity of historical signatures.

  ## The off-by-one against BIP66

  BIP66 states its rules on the signature *including* the sighash-type byte:
  sizes `9..73`, `sig[1] = size - 3`, `lenR + lenS + 7 = size`, and the
  check `5 + lenR < size`. Over the DER bytes alone (one byte shorter) these
  read: sizes `8..72`, `der[1] = length - 2`, `lenR + lenS + 6 = length`. The
  BIP's own `5 + lenR < size` still lets `der[5 + lenR]` be the sighash byte
  itself, but then `lenR + lenS + 7 = size` cannot hold, so the rule over the
  DER bytes is simply that `der[4 + lenR]`, `der[5 + lenR]` lie inside the DER
  bytes. `isValidSignatureEncoding` transcribes BIP66 literally (index for
  index, on the signature *with* its sighash byte), and
  `isValidSignatureEncoding_append_singleton` proves that, whatever the
  sighash byte, it agrees with the structural `isStrict` on the DER part.
  BIP66 additionally exempts the empty signature (the function is never
  called on it); that, too, is the interpreter's concern.

  ## The lax parser

  `parseLax` is a functional specification of the C function, clause by
  clause (each helper cites its lines):

  1. `0x30`, then a sequence length that is *ignored*: a short-form byte
     (`< 0x80`) is skipped, a long-form byte `0x80 + k` skips `k` more bytes
     (failing only if fewer than `k` remain). Lines 53–70.
  2. Each integer: tag `0x02`, then a length. Short form is the byte itself;
     long form `0x80 + k` takes `k` bytes, ignores their leading zeros, fails
     if four or more remain, and reads the rest big-endian. The content must
     fit in the remaining input. Lines 72–147.
  3. Anything after `s` is ignored (trailing garbage).
  4. Leading zero bytes of each integer are dropped; an integer with more
     than 32 bytes left, or (via `secp256k1_ecdsa_signature_parse_compact`)
     one at or above the group order `n`, *overflows*. Then the parse still
     succeeds but yields `(0, 0)`, which verification rejects. Lines 149–182.

  So negative integers (high bit set) are read as unsigned, and a parse
  failure (`none`) is distinct from the overflow `(0, 0)`. At the consensus
  level the two have the same effect (the signature does not verify).

  Checked claims:
  - `isValidSignatureEncoding_append_singleton`: BIP66's literal check on
    `der ++ [hashType]` equals `isStrict der`, for every sighash byte.
  - `length_le_of_isStrict`, `le_length_of_isStrict`: a strict encoding has
    between 8 and 72 bytes (BIP66's 9..73 minus the sighash byte).
  - `isStrict_iff_parseStrict_isSome`: the strict parser succeeds exactly on
    strict encodings.
  - `parseLax_of_parseStrict`: on a strict encoding, the lax parser returns
    the strict parser's `(r, s)` when both are below `n`, and `(0, 0)`
    otherwise; `parseLax_eq_parseStrict` is the in-range case.
  - `parseLax_lt`: every pair the lax parser returns is below `n`.
  - `eq_of_strictParts_eq_some`: strict framing is exactly
    `30 total 02 lenR r 02 lenS s` with matching lengths.
  - `laxScalar_eq`: the lax overflow rule (more than 32 significant bytes,
    or a value `≥ n`) is just "the big-endian value is `≥ n`".

  Not modelled here: Core reaches the lax parser only for a non-empty
  signature after removing its sighash byte, and the BIP66 gate is applied
  to the signature *with* that byte; both are the interpreter's steps.
-/

namespace BtcVerified.Secp256k1.Der

/-! ### BIP66, literally -/

/-- BIP66 `IsValidSignatureEncoding`, transcribed check for check on a
signature **including** its trailing sighash-type byte (as the BIP states
it). Indices read with `getD … 0`; every read the BIP performs is in bounds
by the preceding checks, so the default is never observed. A set sign bit
(`b & 0x80`) is written `0x80 ≤ b`. -/
def isValidSignatureEncoding (sig : List UInt8) : Bool :=
  let at_ (i : Nat) : Nat := (sig.getD i 0).toNat
  let size := sig.length
  if size < 9 then false
  else if size > 73 then false
  else if at_ 0 ≠ 0x30 then false
  else if at_ 1 ≠ size - 3 then false
  else
    let lenR := at_ 3
    if 5 + lenR ≥ size then false
    else
      let lenS := at_ (5 + lenR)
      if lenR + lenS + 7 ≠ size then false
      else if at_ 2 ≠ 0x02 then false
      else if lenR = 0 then false
      else if 0x80 ≤ at_ 4 then false
      else if lenR > 1 ∧ at_ 4 = 0 ∧ at_ 5 < 0x80 then false
      else if at_ (lenR + 4) ≠ 0x02 then false
      else if lenS = 0 then false
      else if 0x80 ≤ at_ (lenR + 6) then false
      else if lenS > 1 ∧ at_ (lenR + 6) = 0 ∧ at_ (lenR + 7) < 0x80 then false
      else true

/-! ### The strict parser, structurally -/

/-- The content bytes of a DER integer are its shortest encoding as a
non-negative number: non-empty, sign bit clear, and no leading `0x00` unless
the next byte has its sign bit set (BIP66's per-integer rules). -/
def minimalInteger : List UInt8 → Bool
  | [] => false
  | [b] => b.toNat < 0x80
  | b :: c :: _ => b.toNat < 0x80 && (b.toNat != 0 || 0x80 ≤ c.toNat)

/-- The framing of a strict DER signature (sighash byte excluded): `0x30`,
a one-byte total length equal to the number of bytes after it, `0x02`,
`lenR`, the `lenR` content bytes of `r`, `0x02`, `lenS`, and exactly `lenS`
content bytes of `s` ending the input; at most 72 bytes in all. Returns the
content bytes of `r` and `s`. -/
def strictParts (der : List UInt8) : Option (List UInt8 × List UInt8) :=
  match der with
  | seqTag :: total :: rTag :: lenR :: body =>
    if seqTag.toNat = 0x30 ∧ rTag.toNat = 0x02 ∧ body.length + 4 ≤ 72 ∧
        total.toNat = body.length + 2 then
      match body.drop lenR.toNat with
      | sTag :: lenS :: sBytes =>
        if sTag.toNat = 0x02 ∧ sBytes.length = lenS.toNat then
          some (body.take lenR.toNat, sBytes)
        else none
      | _ => none
    else none
  | _ => none

/-- The DER bytes of a signature (sighash byte excluded) satisfy BIP66:
strict framing (`strictParts`) and both integers minimally encoded and
non-negative. -/
def isStrict (der : List UInt8) : Bool :=
  match strictParts der with
  | some (rBytes, sBytes) => minimalInteger rBytes && minimalInteger sBytes
  | none => false

/-- The `(r, s)` of a strict DER signature (sighash byte excluded), read as
big-endian numbers; `none` unless `isStrict`. The values are not reduced or
range-checked. -/
def parseStrict (der : List UInt8) : Option (Nat × Nat) :=
  match strictParts der with
  | some (rBytes, sBytes) =>
    if minimalInteger rBytes && minimalInteger sBytes then
      some (natOfBytes rBytes, natOfBytes sBytes)
    else none
  | none => none

/-! ### The lax parser -/

/-- Lax sequence length (pubkey.cpp lines 59–70): from the bytes after the
`0x30` tag, skip the length field and return what follows. A short-form byte
is skipped alone; a long-form byte `0x80 + k` also skips the next `k` bytes,
failing if fewer remain. The length's value is never used. -/
def skipSequenceLength : List UInt8 → Option (List UInt8)
  | [] => none
  | lenByte :: rest =>
    if lenByte.toNat < 0x80 then some rest
    else if lenByte.toNat - 0x80 ≤ rest.length then some (rest.drop (lenByte.toNat - 0x80))
    else none

/-- Lax integer length (pubkey.cpp lines 78–104 for `r`, 117–143 for `s`):
a short-form byte is the length; a long-form byte `0x80 + k` takes the next
`k` bytes (failing if fewer remain), ignores their leading zeros, fails if
four or more bytes are left, and reads those big-endian. Returns the length
and the bytes after the length field. -/
def readIntegerLength : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | lenByte :: rest =>
    if lenByte.toNat < 0x80 then some (lenByte.toNat, rest)
    else
      let count := lenByte.toNat - 0x80
      if count ≤ rest.length then
        let digits := (rest.take count).dropWhile (· == 0)
        if digits.length < 4 then some (natOfBytes digits, rest.drop count) else none
      else none

/-- Lax integer (pubkey.cpp lines 72–109 for `r`, 111–147 for `s`): tag
`0x02`, a lax length (`readIntegerLength`), and that many content bytes,
which must all be present. Returns the content bytes and what follows. -/
def readInteger : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | tag :: rest =>
    if tag = 0x02 then
      match readIntegerLength rest with
      | some (len, rest) =>
        if len ≤ rest.length then some (rest.take len, rest.drop len) else none
      | none => none
    else none

/-- The scalar a lax integer's content denotes, or `none` if it overflows
(pubkey.cpp lines 149–174): leading zero bytes are dropped; more than 32
remaining bytes overflow (lines 155–156, 167–168), and so does a value at or
above `n` (`secp256k1_ecdsa_signature_parse_compact`, line 174). -/
def laxScalar (content : List UInt8) : Option Nat :=
  let digits := content.dropWhile (· == 0)
  if digits.length ≤ 32 ∧ natOfBytes digits < groupOrder then some (natOfBytes digits) else none

/-- The `(r, s)` the lax parser returns for the content bytes of `r` and `s`
(pubkey.cpp lines 173–181): both lax scalars if neither overflows, otherwise
`(0, 0)` — a well-formed signature that never verifies. -/
def laxValues (rBytes sBytes : List UInt8) : Nat × Nat :=
  match laxScalar rBytes, laxScalar sBytes with
  | some r, some s => (r, s)
  | _, _ => (0, 0)

/-- Core's `ecdsa_signature_parse_der_lax` (pubkey.cpp lines 43–183) as a
functional specification, on the DER bytes without the sighash byte: `none`
where the C function returns 0; otherwise `(r, s)`, or `(0, 0)` if either
integer overflows (lines 176–181). Trailing bytes after `s` are ignored. -/
def parseLax : List UInt8 → Option (Nat × Nat)
  | [] => none
  | tag :: rest =>
    if tag = 0x30 then
      match skipSequenceLength rest with
      | none => none
      | some body =>
        match readInteger body with
        | none => none
        | some (rBytes, afterR) =>
          match readInteger afterR with
          | none => none
          | some (sBytes, _) => some (laxValues rBytes sBytes)
    else none

/-! ### Lemmas about big-endian reading -/

/-- Folding bytes onto an accumulator adds `acc * 256 ^ length` to the plain
reading. -/
theorem foldl_natOfBytes_eq (bytes : List UInt8) (acc : Nat) :
    bytes.foldl (fun acc b => acc * 256 + b.toNat) acc =
      acc * 256 ^ bytes.length + natOfBytes bytes := by
  induction bytes generalizing acc with
  | nil => simp [natOfBytes]
  | cons b bytes ih =>
    simp only [List.foldl_cons, natOfBytes, List.length_cons] at *
    rw [ih, ih (0 * 256 + b.toNat), pow_succ]
    ring

/-- Reading `b :: bytes` big-endian gives `b * 256 ^ length bytes` plus the
reading of `bytes`. -/
theorem natOfBytes_cons (b : UInt8) (bytes : List UInt8) :
    natOfBytes (b :: bytes) = b.toNat * 256 ^ bytes.length + natOfBytes bytes := by
  rw [natOfBytes, List.foldl_cons, foldl_natOfBytes_eq]
  simp

/-- Dropping leading zero bytes does not change the big-endian reading. -/
theorem natOfBytes_dropWhile_zero (bytes : List UInt8) :
    natOfBytes (bytes.dropWhile (· == 0)) = natOfBytes bytes := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    by_cases hb : b = 0
    · subst hb
      simp [ih, natOfBytes_cons]
    · simp [hb]

/-- A byte string whose first byte is nonzero reads as at least
`256 ^ (length - 1)`. -/
theorem le_natOfBytes_cons {b : UInt8} (hb : b ≠ 0) (bytes : List UInt8) :
    256 ^ bytes.length ≤ natOfBytes (b :: bytes) := by
  rw [natOfBytes_cons]
  have : 1 ≤ b.toNat := by
    rcases Nat.eq_zero_or_pos b.toNat with h | h
    · exact absurd (UInt8.toNat_inj.mp (by simpa using h)) hb
    · exact h
  have := Nat.mul_le_mul_right (256 ^ bytes.length) this
  omega

/-- The first byte left after dropping leading zero bytes is nonzero. -/
theorem ne_zero_of_dropWhile_eq_cons {bytes rest : List UInt8} {d : UInt8}
    (h : bytes.dropWhile (· == 0) = d :: rest) : d ≠ 0 := by
  induction bytes with
  | nil => simp at h
  | cons b bytes ih =>
    by_cases hb : b = 0
    · subst hb
      exact ih (by simpa [List.dropWhile_cons] using h)
    · simp only [List.dropWhile_cons, beq_iff_eq, hb, ite_false, List.cons.injEq] at h
      exact h.1 ▸ hb

/-- A lax integer's content denotes a scalar exactly when its big-endian
value is below `n`, and then it is that value: the 32-byte bound is implied
by the range check. -/
theorem laxScalar_eq (content : List UInt8) :
    laxScalar content =
      if natOfBytes content < groupOrder then some (natOfBytes content) else none := by
  unfold laxScalar
  dsimp only
  rw [natOfBytes_dropWhile_zero]
  by_cases hlt : natOfBytes content < groupOrder
  · rw [ite_eq_left hlt]
    refine ite_eq_left ⟨?_, hlt⟩
    by_contra hlen
    rw [Nat.not_le] at hlen
    obtain ⟨d, rest, hcons⟩ : ∃ d rest, content.dropWhile (· == 0) = d :: rest := by
      cases hd : content.dropWhile (· == 0) with
      | nil => simp [hd] at hlen
      | cons d rest => exact ⟨d, rest, rfl⟩
    have hd := ne_zero_of_dropWhile_eq_cons hcons
    have hval := le_natOfBytes_cons hd rest
    rw [← hcons, natOfBytes_dropWhile_zero] at hval
    rw [hcons, List.length_cons] at hlen
    have : 256 ^ 32 ≤ 256 ^ rest.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn : groupOrder < 256 ^ 32 := by decide
    omega
  · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.2)]

/-! ### Strict encodings -/

private theorem eq_of_toNat_eq {b c : UInt8} (h : b.toNat = c.toNat) : b = c :=
  UInt8.toNat_inj.mp h

/-- A successful strict framing splits the DER bytes as `0x30`, a total
length, `0x02`, `lenR`, the `r` content, `0x02`, `lenS`, the `s` content,
with the length bytes matching and at most 72 bytes in all. -/
theorem eq_of_strictParts_eq_some {der rBytes sBytes : List UInt8}
    (h : strictParts der = some (rBytes, sBytes)) :
    ∃ total lenR lenS : UInt8,
      der = 0x30 :: total :: 0x02 :: lenR :: (rBytes ++ 0x02 :: lenS :: sBytes) ∧
      rBytes.length = lenR.toNat ∧ sBytes.length = lenS.toNat ∧
      total.toNat = rBytes.length + sBytes.length + 4 ∧
      rBytes.length + sBytes.length + 6 ≤ 72 := by
  match der with
  | seqTag :: total :: rTag :: lenR :: body =>
    simp only [strictParts] at h
    split_ifs at h with h₁
    obtain ⟨h30, h02, hlen, htotal⟩ := h₁
    obtain rfl : seqTag = 0x30 := eq_of_toNat_eq h30
    obtain rfl : rTag = 0x02 := eq_of_toNat_eq h02
    split at h
    · rename_i sTag lenS rest hdrop
      split_ifs at h with h₂
      obtain ⟨hs02, hs⟩ := h₂
      obtain rfl : sTag = 0x02 := eq_of_toNat_eq hs02
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hbody : body = body.take lenR.toNat ++ 0x02 :: lenS :: rest := by
        rw [← hdrop, List.take_append_drop]
      have hrlen : (body.take lenR.toNat).length = lenR.toNat := by
        rw [List.length_take]
        have : lenR.toNat < body.length := by
          by_contra hc
          rw [List.drop_eq_nil_of_le (by omega)] at hdrop
          simp at hdrop
        omega
      have hblen := congrArg List.length hbody
      rw [List.length_append, hrlen] at hblen
      simp only [List.length_cons] at hblen
      refine ⟨total, lenR, lenS, by rw [← hbody], hrlen, hs, ?_, ?_⟩ <;> omega
    · simp at h
  | [] | [_] | [_, _] | [_, _, _] => simp [strictParts] at h

/-- A minimally encoded integer has at least one content byte. -/
theorem length_pos_of_minimalInteger {bytes : List UInt8} (h : minimalInteger bytes = true) :
    0 < bytes.length := by
  cases bytes with
  | nil => simp [minimalInteger] at h
  | cons _ _ => simp

/-- On bytes with the strict framing, the lax parser reads the same content
bytes for `r` and `s` and returns their lax scalars, or `(0, 0)` if either
overflows. -/
theorem parseLax_of_strictParts {der rBytes sBytes : List UInt8}
    (h : strictParts der = some (rBytes, sBytes)) :
    parseLax der = some (laxValues rBytes sBytes) := by
  obtain ⟨total, lenR, lenS, rfl, hr, hs, htotal, hmax⟩ := eq_of_strictParts_eq_some h
  have ht : total.toNat < 0x80 := by omega
  have hlr : rBytes.length < 0x80 := by omega
  have hls : sBytes.length < 0x80 := by omega
  simp [parseLax, skipSequenceLength, readInteger, readIntegerLength, ht, hlr, hls, ← hr, ← hs]

/-- On a strict encoding with values `(r, s)`, the lax parser returns
`(r, s)` if both are below `n`, and `(0, 0)` otherwise. -/
theorem parseLax_of_parseStrict {der : List UInt8} {r s : Nat}
    (h : parseStrict der = some (r, s)) :
    parseLax der = some (if r < groupOrder ∧ s < groupOrder then (r, s) else (0, 0)) := by
  unfold parseStrict at h
  split at h
  · rename_i rBytes sBytes hparts
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [parseLax_of_strictParts hparts, laxValues, laxScalar_eq, laxScalar_eq]
    by_cases hr : natOfBytes rBytes < groupOrder <;>
      by_cases hs : natOfBytes sBytes < groupOrder <;> simp [hr, hs]
  · simp at h

/-- On a strict encoding whose values `r` and `s` are both below `n`, the
lax parser returns the same `(r, s)` as the strict one. -/
theorem parseLax_eq_parseStrict {der : List UInt8} {r s : Nat}
    (h : parseStrict der = some (r, s)) (hr : r < groupOrder) (hs : s < groupOrder) :
    parseLax der = parseStrict der := by
  rw [parseLax_of_parseStrict h, ite_eq_left ⟨hr, hs⟩, h]

/-- Every lax scalar is below `n`. -/
theorem laxScalar_lt {content : List UInt8} {x : Nat} (h : laxScalar content = some x) :
    x < groupOrder := by
  rw [laxScalar_eq] at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  exact h ▸ hlt

/-- Both components of a lax pair are below `n`. -/
theorem laxValues_lt (rBytes sBytes : List UInt8) :
    (laxValues rBytes sBytes).1 < groupOrder ∧ (laxValues rBytes sBytes).2 < groupOrder := by
  have hn : 0 < groupOrder := by decide
  unfold laxValues
  split
  · rename_i r s hr hs
    exact ⟨laxScalar_lt hr, laxScalar_lt hs⟩
  · exact ⟨hn, hn⟩

/-- Every pair the lax parser returns has both components below `n`. -/
theorem parseLax_lt {der : List UInt8} {sig : Nat × Nat} (h : parseLax der = some sig) :
    sig.1 < groupOrder ∧ sig.2 < groupOrder := by
  unfold parseLax at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (rw [Option.some.injEq] at h; exact h ▸ laxValues_lt _ _)

/-- The strict parser succeeds exactly on strict encodings. -/
theorem isStrict_iff_parseStrict_isSome (der : List UInt8) :
    isStrict der = true ↔ (parseStrict der).isSome := by
  unfold isStrict parseStrict
  split <;> simp

/-- A strict encoding (sighash byte excluded) has at most 72 bytes. -/
theorem length_le_of_isStrict {der : List UInt8} (h : isStrict der = true) :
    der.length ≤ 72 := by
  unfold isStrict at h
  split at h
  · rename_i rBytes sBytes hparts
    obtain ⟨_, _, _, rfl, -, -, -, hmax⟩ := eq_of_strictParts_eq_some hparts
    simp; omega
  · simp at h

/-- A strict encoding (sighash byte excluded) has at least 8 bytes. -/
theorem le_length_of_isStrict {der : List UInt8} (h : isStrict der = true) :
    8 ≤ der.length := by
  unfold isStrict at h
  split at h
  · rename_i rBytes sBytes hparts
    obtain ⟨_, _, _, rfl, -, -, -, -⟩ := eq_of_strictParts_eq_some hparts
    simp only [Bool.and_eq_true] at h
    have := length_pos_of_minimalInteger h.1
    have := length_pos_of_minimalInteger h.2
    simp; omega
  · simp at h


/-- BIP66 rejects anything shorter than five bytes with the sighash byte. -/
private theorem isValidSignatureEncoding_short (der : List UInt8) (hashType : UInt8)
    (h : der.length < 4) :
    isValidSignatureEncoding (der ++ [hashType]) = false := by
  unfold isValidSignatureEncoding
  simp only [List.length_append, List.length_singleton]
  rw [ite_eq_left (by omega)]

/-- An early `false` exit is a negated guard conjoined with the rest. -/
private theorem ite_false_else (p : Prop) [Decidable p] (q : Bool) :
    (if p then false else q) = (!decide p && q) := by
  by_cases hp : p <;> simp [hp]

/-- BIP66 rejects a signature whose `lenR` leaves no room for `0x02 lenS`
inside the DER bytes. -/
private theorem isValidSignatureEncoding_of_not_le (a b c d : UInt8) (body : List UInt8)
    (hashType : UInt8) (hk : ¬ d.toNat + 2 ≤ body.length) :
    isValidSignatureEncoding (a :: b :: c :: d :: body ++ [hashType]) = false := by
  unfold isValidSignatureEncoding
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
    Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, Nat.add_comm 5 d.toNat, List.getD_cons_succ,
    List.getD_cons_zero, ite_false_else]
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-- Reading `l ++ l'` at `l.length + k` reads `l'` at `k`. -/
private theorem getD_append_length_add {l l' : List UInt8} (k : Nat) (d : UInt8) :
    (l ++ l').getD (l.length + k) d = l'.getD k d := by
  induction l with
  | nil => simp
  | cons b l ih => simpa [Nat.add_right_comm] using ih

/-- Reading `l ++ l'` at `l.length` reads the head of `l'`. -/
private theorem getD_append_length {l l' : List UInt8} (d : UInt8) :
    (l ++ l').getD l.length d = l'.getD 0 d := getD_append_length_add 0 d

/-- On bytes split as `r` content, `0x02 lenS`, `s` content, BIP66 on the
signature with its sighash byte agrees with `isStrict`. -/
private theorem isValidSignatureEncoding_split (a b c d x y : UInt8) (rBytes sBytes : List UInt8)
    (hashType : UInt8) (hk : d.toNat = rBytes.length) :
    isValidSignatureEncoding (a :: b :: c :: d :: (rBytes ++ x :: y :: sBytes) ++ [hashType]) =
      isStrict (a :: b :: c :: d :: (rBytes ++ x :: y :: sBytes)) := by
  unfold isValidSignatureEncoding isStrict strictParts
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
    Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, hk, Nat.add_comm 5 rBytes.length,
    List.getD_cons_succ, List.getD_cons_zero, ite_false_else, List.drop_left', List.take_left',
    List.append_assoc, getD_append_length_add, getD_append_length]
  rcases rBytes with _ | ⟨r0, _ | ⟨r1, rRest⟩⟩ <;>
    rcases sBytes with _ | ⟨s0, _ | ⟨s1, sRest⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at hk
  all_goals rw [Bool.eq_iff_iff]
  all_goals split_ifs <;> simp [minimalInteger] at * <;> omega

/-- BIP66's literal `IsValidSignatureEncoding`, applied to the DER bytes
followed by any sighash-type byte, gives the same verdict as `isStrict` on
the DER bytes alone. -/
theorem isValidSignatureEncoding_append_singleton (der : List UInt8) (hashType : UInt8) :
    isValidSignatureEncoding (der ++ [hashType]) = isStrict der := by
  match der with
  | a :: b :: c :: d :: body =>
    by_cases hk : d.toNat + 2 ≤ body.length
    · obtain ⟨x, y, sBytes, hdrop⟩ : ∃ x y sBytes, body.drop d.toNat = x :: y :: sBytes := by
        match hd : body.drop d.toNat with
        | x :: y :: sBytes => exact ⟨x, y, sBytes, rfl⟩
        | [] | [_] =>
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil, List.length_cons] at this
          omega
      have hbody : body = body.take d.toNat ++ x :: y :: sBytes := by
        rw [← hdrop, List.take_append_drop]
      rw [hbody]
      exact isValidSignatureEncoding_split a b c d x y _ sBytes hashType
        (by rw [List.length_take]; omega)
    · rw [isValidSignatureEncoding_of_not_le a b c d body hashType hk]
      unfold isStrict strictParts
      match hd : body.drop d.toNat with
      | [] | [_] => simp only [hd]; split_ifs <;> rfl
      | _ :: _ :: _ =>
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_cons] at this
        omega
  | [] | [_] | [_, _] | [_, _, _] =>
    rw [isValidSignatureEncoding_short _ _ (by simp)]
    rfl


end BtcVerified.Secp256k1.Der
