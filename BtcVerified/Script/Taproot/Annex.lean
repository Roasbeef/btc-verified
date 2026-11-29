import Mathlib.Data.List.Basic
import Mathlib.Data.UInt
/-!
  # The BIP341 annex

  BIP341 ("Script validation rules"): if a Taproot witness has at least two
  elements and the first byte of the last element is `0x50`, that last
  element is the **annex**. It is removed before the rest of the witness is
  interpreted (key-path signature, or script inputs, script and control
  block), and its hash is committed to by every signature on the input
  (`sha_annex`). A witness with one element never has an annex — that
  element is a key-path signature whatever its first byte.

  Witness elements are taken as raw byte lists; `WitnessStack` users pass
  `stack.val.map Subtype.val`.

  Checked claims:

  * `annex?_eq_none_of_length_lt_two`: a witness with fewer than two elements
    has no annex.
  * `annex?_eq_some_iff`: the annex is present exactly when the witness has
    at least two elements and its last element starts with `0x50`, and then
    it is that last element.
  * `stripAnnex_of_annex?_eq_some`, `stripAnnex_of_annex?_eq_none`: stripping
    removes exactly the last element when there is an annex and nothing
    otherwise.
-/

namespace BtcVerified.Script.Taproot

/-- The byte `0x50` that marks a witness element as an annex. -/
def annexTag : UInt8 := 0x50

/-- The annex of a Taproot witness: its last element, when the witness has
at least two elements and that element begins with `0x50`. -/
def annex? (witness : List (List UInt8)) : Option (List UInt8) :=
  if 2 ≤ witness.length then
    match witness.getLast? with
    | some (b :: rest) => if b = annexTag then some (b :: rest) else none
    | _ => none
  else none

/-- The witness with its annex (if any) removed. -/
def stripAnnex (witness : List (List UInt8)) : List (List UInt8) :=
  if (annex? witness).isSome then witness.dropLast else witness

/-- A witness with fewer than two elements has no annex. -/
theorem annex?_eq_none_of_length_lt_two {witness : List (List UInt8)}
    (h : witness.length < 2) : annex? witness = none := by
  simp [annex?, show ¬ 2 ≤ witness.length by omega]

/-- A witness has annex `a` exactly when it has at least two elements, its
last element is `a`, and `a` begins with `0x50`. -/
theorem annex?_eq_some_iff (witness : List (List UInt8)) (a : List UInt8) :
    annex? witness = some a ↔
      2 ≤ witness.length ∧ witness.getLast? = some a ∧ a.head? = some annexTag := by
  unfold annex?
  split_ifs with hlen
  · simp only [hlen, true_and]
    split
    · rename_i b rest hlast
      split_ifs with hb
      · subst hb
        simp only [Option.some.injEq, hlast]
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, -⟩; rfl
      · simp only [hlast, Option.some.injEq, false_iff, not_and]
        rintro rfl
        simpa using hb
    · rename_i hlast
      simp only [reduceCtorEq, false_iff, not_and]
      intro h
      rcases a with _ | ⟨b, rest⟩
      · simp
      · exact absurd h (hlast b rest)
  · simp [hlen]

/-- When a witness has an annex, stripping it drops exactly the last
element. -/
theorem stripAnnex_of_annex?_eq_some {witness : List (List UInt8)} {a : List UInt8}
    (h : annex? witness = some a) : stripAnnex witness = witness.dropLast := by
  simp [stripAnnex, h]

/-- When a witness has no annex, stripping leaves it unchanged. -/
theorem stripAnnex_of_annex?_eq_none {witness : List (List UInt8)}
    (h : annex? witness = none) : stripAnnex witness = witness := by
  simp [stripAnnex, h]

end BtcVerified.Script.Taproot
