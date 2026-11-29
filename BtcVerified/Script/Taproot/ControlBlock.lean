import Mathlib.Data.List.Basic
import Mathlib.Data.UInt
/-!
  # The BIP341 control block

  A Taproot script-path spend reveals, as the last witness element (after any
  annex is removed), a control block `c` (BIP341, "Script validation rules"):

  * its length is `33 + 32m` for some `0 ≤ m ≤ 128` — anything else fails;
  * `c[0] & 0xfe` is the leaf version `v`;
  * `c[0] & 1` is the parity of the output key's `y` coordinate;
  * `c[1:33]` is the x-only internal key `p`;
  * `c[33 + 32j : 65 + 32j]` for `0 ≤ j < m` is the `j`-th merkle path
    element `e_j`, ordered from the leaf towards the root.

  `ControlBlock.parse` is that layout; nothing about the key (whether it lifts
  to a curve point) is checked here — that belongs to script-path
  verification.

  Checked claims:

  * `parse_isSome_iff`: a control block parses exactly when its length is
    `33 + 32m` with `m ≤ 128`.
  * `parse_eq_none_of_length`: every other length is rejected.
  * `parse_internalKey_length`, `parse_path_length`,
    `parse_path_element_length`: a parsed block has a 32-byte internal key and
    `m` path elements of 32 bytes each.
-/

namespace BtcVerified.Script.Taproot

/-- The fields of a parsed BIP341 control block. -/
structure ControlBlock where
  /-- The leaf version `c[0] & 0xfe` of the revealed script. -/
  leafVersion : UInt8
  /-- Whether the output key's `y` is odd: the bit `c[0] & 1`. -/
  outputKeyOddY : Bool
  /-- The 32-byte x-only internal key `c[1:33]`. -/
  internalKey : List UInt8
  /-- The merkle path `e_0, …, e_{m-1}`, 32 bytes each, leaf to root. -/
  path : List (List UInt8)
  deriving DecidableEq, Repr

namespace ControlBlock

/-- The largest number of merkle path elements a control block may carry
(BIP341's maximum tree depth). -/
def maxPathLength : Nat := 128

/-- Whether a byte length is a valid control-block length `33 + 32m` with
`m ≤ 128`. -/
def ValidLength (length : Nat) : Prop :=
  33 ≤ length ∧ (length - 33) % 32 = 0 ∧ (length - 33) / 32 ≤ maxPathLength

/-- Valid control-block length is decidable by arithmetic. -/
instance instDecidableValidLength (length : Nat) : Decidable (ValidLength length) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Parse a BIP341 control block; `none` exactly when its length is not
`33 + 32m` with `m ≤ 128`. -/
def parse (bytes : List UInt8) : Option ControlBlock :=
  if ValidLength bytes.length then
    match bytes with
    | [] => none
    | first :: rest =>
      some
        { leafVersion := first &&& 0xfe
          outputKeyOddY := first &&& 1 == 1
          internalKey := rest.take 32
          path := (List.range ((bytes.length - 33) / 32)).map
            fun j => ((rest.drop 32).drop (32 * j)).take 32 }
  else none

/-- A length is valid exactly when it is `33 + 32m` for some `m ≤ 128`. -/
theorem validLength_iff (length : Nat) :
    ValidLength length ↔ ∃ m, m ≤ maxPathLength ∧ length = 33 + 32 * m := by
  unfold ValidLength
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(length - 33) / 32, h₃, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [show 33 + 32 * m - 33 = 32 * m by omega, Nat.mul_div_cancel_left _ (by omega)]
    exact hm

/-- A control block parses exactly when its length is `33 + 32m` for some
`m ≤ 128`. -/
theorem parse_isSome_iff (bytes : List UInt8) :
    (parse bytes).isSome ↔ ∃ m, m ≤ maxPathLength ∧ bytes.length = 33 + 32 * m := by
  rw [← validLength_iff]
  unfold parse
  split_ifs with h
  · rcases bytes with _ | ⟨first, rest⟩
    · simp [ValidLength] at h
    · simpa using h
  · simp [h]

/-- A byte string whose length is not `33 + 32m` for any `m ≤ 128` does not
parse as a control block. -/
theorem parse_eq_none_of_length {bytes : List UInt8}
    (h : ∀ m, m ≤ maxPathLength → bytes.length ≠ 33 + 32 * m) : parse bytes = none := by
  rw [← Option.not_isSome_iff_eq_none, parse_isSome_iff]
  rintro ⟨m, hm, hlen⟩
  exact h m hm hlen

/-- A parsed control block's byte length is 33 plus 32 times the number of
its merkle path elements. -/
theorem parse_path_length {bytes : List UInt8} {cb : ControlBlock}
    (h : parse bytes = some cb) : 33 + 32 * cb.path.length = bytes.length := by
  unfold parse at h
  split_ifs at h with hv
  rcases bytes with _ | ⟨first, rest⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [List.length_map, List.length_range]
    obtain ⟨h₁, h₂, -⟩ := hv
    omega

/-- The internal key of a parsed control block is 32 bytes. -/
theorem parse_internalKey_length {bytes : List UInt8} {cb : ControlBlock}
    (h : parse bytes = some cb) : cb.internalKey.length = 32 := by
  unfold parse at h
  split_ifs at h with hv
  rcases bytes with _ | ⟨first, rest⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨h₁, -, -⟩ := hv
    simp only [List.length_cons] at h₁
    simp only [List.length_take]
    omega

/-- Every merkle path element of a parsed control block is 32 bytes. -/
theorem parse_path_element_length {bytes : List UInt8} {cb : ControlBlock}
    (h : parse bytes = some cb) {e : List UInt8} (he : e ∈ cb.path) : e.length = 32 := by
  unfold parse at h
  split_ifs at h with hv
  rcases bytes with _ | ⟨first, rest⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    obtain ⟨h₁, h₂, -⟩ := hv
    simp only [List.length_cons] at h₁ h₂ hj
    simp only [List.length_take, List.length_drop]
    have : 32 * j + 32 ≤ rest.length - 32 := by
      have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h₂)
      have : j + 1 ≤ (rest.length + 1 - 33) / 32 := hj
      omega
    omega

end ControlBlock

end BtcVerified.Script.Taproot
