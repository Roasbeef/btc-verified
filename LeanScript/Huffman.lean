import LeanScript.TapTree
import Mathlib.Data.List.Sort

/-!
  # Weight-ordered tree shapes

  BIP341 suggests placing likely leaves near the root: a Huffman tree over
  leaf weights (probabilities of use) minimises the expected control-block
  size. `TapTree.huffman` builds one: repeatedly merge the two lightest
  subtrees until one remains. Since every tree theorem of the output layer
  holds for every shape, the builder only has to keep the leaves; its
  output's leaves are a permutation of its input's.

  Checked claims:
  * `TapTree.leaves_huffman`: the leaves of the built tree are a
    permutation of the given leaves.
  * `TapTree.huffman_isSome`: a tree is built from every non-empty list.
-/

namespace LeanScript

namespace TapTree

variable {α : Type}

/-- Merge the two lightest weighted subtrees until one remains. -/
def huffmanMerge : List (Nat × TapTree α) → Option (TapTree α)
  | [] => none
  | [(_, t)] => some t
  | x :: y :: rest =>
    match _h : (x :: y :: rest).mergeSort (fun a b => decide (a.1 ≤ b.1)) with
    | a :: b :: more => huffmanMerge ((a.1 + b.1, branch a.2 b.2) :: more)
    | _ => none
termination_by xs => xs.length
decreasing_by
  have := congrArg List.length ‹_ = _ :: _ :: _›
  simp only [List.length_mergeSort, List.length_cons] at this
  simp only [List.length_cons]
  omega

/-- A Huffman-shaped tree over weighted leaves: lighter leaves deeper. -/
def huffman (weighted : List (Nat × α)) : Option (TapTree α) :=
  huffmanMerge (weighted.map fun p => (p.1, leaf p.2))

/-- Merging keeps every leaf: the merged tree's leaves are a permutation of
all the subtrees' leaves. -/
theorem leaves_huffmanMerge :
    ∀ {xs : List (Nat × TapTree α)} {t : TapTree α}, huffmanMerge xs = some t →
      (leaves t).Perm (xs.flatMap fun p => leaves p.2)
  | [], t, h => by simp [huffmanMerge] at h
  | [(_, s)], t, h => by
    simp only [huffmanMerge, Option.some.injEq] at h
    subst h; simp
  | x :: y :: rest, t, h => by
    rw [huffmanMerge] at h
    split at h
    · rename_i a b more hs
      have ih := leaves_huffmanMerge h
      have hp : (x :: y :: rest).Perm (a :: b :: more) := by
        rw [← hs]; exact (List.mergeSort_perm _ _).symm
      refine ih.trans ?_
      refine List.Perm.trans ?_ (List.Perm.flatMap_right _ hp).symm
      simp [leaves, List.append_assoc]
    · cases h
termination_by xs => xs.length
decreasing_by
  all_goals
    have := congrArg List.length ‹_ = _ :: _ :: _›
    simp only [List.length_mergeSort, List.length_cons] at this
    simp only [List.length_cons]
    omega

/-- The leaves of a Huffman-built tree are a permutation of the given
leaves. -/
theorem leaves_huffman {weighted : List (Nat × α)} {t : TapTree α}
    (h : huffman weighted = some t) : (leaves t).Perm (weighted.map Prod.snd) := by
  have := leaves_huffmanMerge h
  have hflat : ∀ ws : List (Nat × α),
      (ws.map fun p => (p.1, leaf p.2)).flatMap (fun p => leaves p.2) = ws.map Prod.snd := by
    intro ws; induction ws <;> simp_all [leaves]
  rwa [hflat] at this

/-- Merging a non-empty list of subtrees always builds a tree. -/
theorem huffmanMerge_isSome :
    ∀ {xs : List (Nat × TapTree α)}, xs ≠ [] → (huffmanMerge xs).isSome = true
  | [], h => absurd rfl h
  | [(_, s)], _ => by simp [huffmanMerge]
  | x :: y :: rest, _ => by
    rw [huffmanMerge]
    split
    · exact huffmanMerge_isSome (List.cons_ne_nil _ _)
    · rename_i hne
      have hl := List.length_mergeSort (x :: y :: rest) (le := fun a b => decide (a.1 ≤ b.1))
      generalize (x :: y :: rest).mergeSort (fun a b => decide (a.1 ≤ b.1)) = l at hne hl
      rcases l with _ | ⟨a, _ | ⟨b, more⟩⟩
      · simp at hl
      · simp at hl
      · exact absurd rfl (hne a b more)
termination_by xs => xs.length
decreasing_by
  all_goals
    have := congrArg List.length ‹_ = _ :: _ :: _›
    simp only [List.length_mergeSort, List.length_cons] at this
    simp only [List.length_cons]
    omega

/-- A Huffman tree is built from every non-empty list of weighted leaves. -/
theorem huffman_isSome {weighted : List (Nat × α)} (h : weighted ≠ []) :
    (huffman weighted).isSome = true :=
  huffmanMerge_isSome (by simpa using h)

end TapTree

end LeanScript
