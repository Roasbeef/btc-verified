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
  * `DupN n`'s loop step: the item it reads after `k` iterations, and the
    stack one push later (`OverN` is the same step on the top `2n` items).
  * The nip-and-push step of `RotN`/`SwapN` (a rotation of the top `m`
    items): the item it reads after `k` iterations, the stack one step later,
    and its unchanged length.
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

/-- After `k < n` of `DupN n`'s iterations on a stack with at least `n` items,
the item `n - 1` places below the top is the original item `n - 1 - k`. -/
theorem getElem?_dupPrefix {α : Type _} (items : List α) (n k : Nat) (hk : k < n)
    (hn : n ≤ items.length) :
    ((items.take n).drop (n - k) ++ items)[n - 1]? = some (items[n - 1 - k]'(by omega)) := by
  rw [getElem?_append_right (by simp; omega)]
  simp only [length_drop, length_take, Nat.min_eq_left hn]
  rw [show n - 1 - (n - (n - k)) = n - 1 - k by omega]
  exact getElem?_eq_getElem _

/-- One iteration of `DupN n`: pushing the original item `n - 1 - k` onto the
stack after `k < n` iterations gives the stack after `k + 1` iterations. -/
theorem cons_dupPrefix {α : Type _} (items : List α) (n k : Nat) (hk : k < n)
    (hn : n ≤ items.length) :
    items[n - 1 - k]'(by omega) :: ((items.take n).drop (n - k) ++ items) =
      (items.take n).drop (n - (k + 1)) ++ items := by
  have h1 : n - (k + 1) < (items.take n).length := by rw [length_take]; omega
  rw [drop_eq_getElem_cons h1, getElem_take, cons_append,
    show n - (k + 1) + 1 = n - k by omega]
  simp only [show n - (k + 1) = n - 1 - k by omega]

/-- After `k < m` of the nip-and-push iterations that rotate the top `m`
items (`RotN`, `SwapN`), on a stack with at least `m` items, the item `m - 1`
places below the top is the original item `m - 1 - k`. -/
theorem getElem?_rotatePrefix {α : Type _} (items : List α) (m k : Nat) (hk : k < m)
    (hm : m ≤ items.length) :
    ((items.take m).drop (m - k) ++ (items.take (m - k) ++ items.drop m))[m - 1]? =
      some (items[m - 1 - k]'(by omega)) := by
  rw [getElem?_append_right (by simp; omega)]
  simp only [length_drop, length_take, Nat.min_eq_left hm]
  rw [show m - 1 - (m - (m - k)) = m - 1 - k by omega,
    getElem?_append_left (by simp; omega), getElem?_take_of_lt (by omega)]
  exact getElem?_eq_getElem _

/-- One nip-and-push iteration of a rotation of the top `m` items: erasing the
item `m - 1` places below the top after `k < m` iterations and pushing it
(the original item `m - 1 - k`) gives the stack after `k + 1` iterations. -/
theorem cons_eraseIdx_rotatePrefix {α : Type _} (items : List α) (m k : Nat) (hk : k < m)
    (hm : m ≤ items.length) :
    items[m - 1 - k]'(by omega) ::
        ((items.take m).drop (m - k) ++ (items.take (m - k) ++ items.drop m)).eraseIdx (m - 1) =
      (items.take m).drop (m - (k + 1)) ++ (items.take (m - (k + 1)) ++ items.drop m) := by
  have hA : ((items.take m).drop (m - k)).length = k := by simp; omega
  rw [eraseIdx_append_of_length_le (by omega), hA,
    eraseIdx_append_of_lt_length (by simp; omega),
    eraseIdx_eq_dropLast (by simp; omega), dropLast_take (by omega),
    show m - k - 1 = m - (k + 1) by omega]
  have h1 : m - (k + 1) < (items.take m).length := by rw [length_take]; omega
  rw [drop_eq_getElem_cons h1, getElem_take, cons_append,
    show m - (k + 1) + 1 = m - k by omega]
  simp only [show m - (k + 1) = m - 1 - k by omega]

/-- The length of a stack during a rotation of its top `m` items. -/
theorem length_rotatePrefix {α : Type _} (items : List α) (m k : Nat) (hk : k ≤ m)
    (hm : m ≤ items.length) :
    ((items.take m).drop (m - k) ++ (items.take (m - k) ++ items.drop m)).length =
      items.length := by
  simp; omega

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
