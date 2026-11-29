import Mathlib.Data.List.Basic
import Iris.BI.BigOp.BigSepList

/-!
  # List facts for the stack triples

  The Go stack keeps its items bottom first; the Lean interpreter keeps them
  top first. Removing the item `i` places below the top is `eraseIdx` at
  `length - 1 - i` in the Go order and `eraseIdx i` in the Lean order. The
  stack predicate pairs the two orders with `zip`, and owns each pair's bytes
  persistently, so dropping a pair from the big separating conjunction is
  free.

  Checked claims:
  * Erasing index `k` and reversing is erasing index `length - 1 - k` of the
    reversed list.
  * Zipping two equally long lists commutes with erasing the same index from
    both.
  * A big separating conjunction of affine resources entails the one over any
    sublist.
-/

namespace List

/-- For `k` below the length, reversing `l` with its element `k` erased is
erasing element `length - 1 - k` of the reversed list. -/
theorem reverse_eraseIdx_of_lt {α : Type _} (l : List α) (k : Nat) (h : k < l.length) :
    (l.eraseIdx k).reverse = l.reverse.eraseIdx (l.length - 1 - k) := by
  rw [eraseIdx_eq_take_drop_succ, eraseIdx_eq_take_drop_succ, reverse_append, take_reverse,
    drop_reverse]
  congr 3 <;> omega

/-- Erasing index `i` from two lists of equal length and zipping them is
zipping them and erasing index `i`. -/
theorem zip_eraseIdx_eraseIdx {α β : Type _} (l₁ : List α) (l₂ : List β) (i : Nat)
    (h : l₁.length = l₂.length) :
    (l₁.eraseIdx i).zip (l₂.eraseIdx i) = (l₁.zip l₂).eraseIdx i := by
  induction l₁ generalizing l₂ i with
  | nil => simp
  | cons a t ih =>
    cases l₂ with
    | nil => simp at h
    | cons b u =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [eraseIdx_cons_succ, zip_cons_cons]
        rw [ih u i (by simpa using h)]

end List

namespace Iris.BI.BigSepL
open Iris.BI

/-- For affine resources, the big separating conjunction over a list entails
the one over any of its sublists. -/
theorem bigSepL_of_sublist {PROP : Type _} [BI PROP] {A : Type _} {Φ : A → PROP}
    [∀ x, Affine (Φ x)] {l₁ l₂ : List A} (h : l₁.Sublist l₂) :
    ([∗list] x ∈ l₂, Φ x) ⊢ [∗list] x ∈ l₁, Φ x :=
  let ⟨_, p⟩ := h.exists_perm_append
  bigSepL_submseteq p.symm

end Iris.BI.BigSepL
