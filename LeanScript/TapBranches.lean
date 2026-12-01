import LeanScript.CondLeaf
import LeanScript.TapOutput

/-!
  # Taproot outputs with named branches

  The `taproot` command (`Surface/Command.lean`) writes an output as a key
  line and a list of named branches, one tap leaf per branch. Everything it
  generates rests on the generic definitions here, proved once for any list
  of branch names:

  * `TapTree.balanced`: a balanced tree over a non-empty list of leaves,
    whose leaves are the list, in order (`leaves_balanced`);
  * `policyLeaves`: one `LeafSpec.policy` per policy, when all are well
    formed (checked by computation);
  * `TapOutput.ofBranches key f b bs`: the output with internal key `key`
    and a balanced tree of the leaves `f b`, `f c` for `c ∈ bs`.

  Checked claims:
  * `TapTree.leaves_balanced`, `TapTree.balanced_isSome`: the balanced tree
    has exactly the given leaves, and exists for every non-empty list.
  * `TapOutput.leaves_ofBranches`: the leaves of an output built from
    branches are, in order, the branches' policies as tapscript leaves.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Taproot

/-- Pairwise related lists: every element of the second list is related to
some element of the first. -/
theorem exists_of_forall₂_mem {α γ : Type} {R : α → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → ∀ {y}, y ∈ l₂ → ∃ x ∈ l₁, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hxy hrest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hxy⟩
    · obtain ⟨x, hx, hr⟩ := exists_of_forall₂_mem hrest h
      exact ⟨x, by simp [hx], hr⟩

namespace TapTree

variable {α : Type}

/-- A balanced tree over a list of leaves with at most `n` halvings: split
the list in two halves and build each. -/
def build : Nat → List α → Option (TapTree α)
  | _, [] => none
  | _, [a] => some (leaf a)
  | 0, _ :: _ :: _ => none
  | n + 1, xs@(_ :: _ :: _) => do
    let l ← build n (xs.take (xs.length / 2))
    let r ← build n (xs.drop (xs.length / 2))
    pure (branch l r)

/-- The balanced tree over a non-empty list of leaves: the list split in
halves, recursively. -/
def balanced (xs : List α) : Option (TapTree α) := build xs.length xs

/-- A built tree's leaves are the given list, in order. -/
theorem leaves_build : ∀ {n : Nat} {xs : List α} {t : TapTree α}, build n xs = some t →
    t.leaves = xs
  | _, [], _, h => by simp [build] at h
  | _, [a], t, h => by
    simp only [build, Option.some.injEq] at h
    subst h; rfl
  | 0, _ :: _ :: _, _, h => by simp [build] at h
  | n + 1, a :: b :: rest, t, h => by
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    change l.leaves ++ r.leaves = _
    rw [leaves_build hl, leaves_build hr, List.take_append_drop]

/-- A tree is built from every non-empty list no longer than the number of
halvings allowed. -/
theorem build_isSome : ∀ {n : Nat} {xs : List α}, xs ≠ [] → xs.length ≤ n →
    (build n xs).isSome = true
  | _, [], h, _ => absurd rfl h
  | 0, [_], _, _ => rfl
  | _ + 1, [_], _, _ => rfl
  | 0, _ :: _ :: _, _, hlen => by simp at hlen
  | n + 1, a :: b :: rest, _, hlen => by
    have hl := build_isSome (n := n) (xs := (a :: b :: rest).take ((a :: b :: rest).length / 2))
      (by simp) (by simp at hlen ⊢; omega)
    have hr := build_isSome (n := n) (xs := (a :: b :: rest).drop ((a :: b :: rest).length / 2))
      (by simp; omega) (by simp at hlen ⊢; omega)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    change (do
      let l ← build n ((a :: b :: rest).take ((a :: b :: rest).length / 2))
      let r ← build n ((a :: b :: rest).drop ((a :: b :: rest).length / 2))
      pure (branch l r)).isSome = true
    rw [hl, hr]
    rfl

/-- The balanced tree's leaves are the given list, in order. -/
theorem leaves_balanced {xs : List α} {t : TapTree α} (h : balanced xs = some t) :
    t.leaves = xs :=
  leaves_build h

/-- A balanced tree is built from every non-empty list. -/
theorem balanced_isSome {xs : List α} (h : xs ≠ []) : (balanced xs).isSome = true :=
  build_isSome h le_rfl

end TapTree

/-- One tapscript leaf per policy, in order, when every policy is well
formed (checked by computation). -/
def policyLeaves : List (Policy .bool) → Option (List (LeafSpec stockExec))
  | [] => some []
  | c :: cs => do
    let l ← LeafSpec.policy? c
    let ls ← policyLeaves cs
    pure (l :: ls)

/-- The leaves `policyLeaves` returns are, position by position, the given
policies as tapscript leaves. -/
theorem forall₂_policyLeaves : ∀ {cs : List (Policy .bool)} {ls : List (LeafSpec stockExec)},
    policyLeaves cs = some ls →
      List.Forall₂ (fun c l => ∃ hwf, l = LeafSpec.policy c hwf) cs ls
  | [], ls, h => by
    simp only [policyLeaves, Option.some.injEq] at h
    subst h; exact .nil
  | c :: cs, ls, h => by
    simp only [policyLeaves, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, rest, hrest, rfl⟩ := h
    refine .cons ?_ (forall₂_policyLeaves hrest)
    simp only [LeafSpec.policy?, LeafSpec.cond?] at hl
    split at hl
    · rename_i hwf
      exact ⟨hwf, (Option.some.inj hl).symm⟩
    · cases hl

namespace TapOutput

variable {β : Type}

/-- The output with an internal key (none when the key could not be
computed) and a balanced tree with one tapscript leaf per branch, in order,
when every branch is well formed. -/
def ofBranches (key : Option (List UInt8)) (f : β → Policy .bool) (b : β) (bs : List β) :
    Option (TapOutput stockExec) := do
  let k ← key
  let leaves ← policyLeaves ((b :: bs).map f)
  let tree ← TapTree.balanced leaves
  pure ⟨k, some tree⟩

/-- The leaves of an output built from branches are, in order, the branches'
policies as tapscript leaves. -/
theorem leaves_ofBranches {key : Option (List UInt8)} {f : β → Policy .bool} {b : β}
    {bs : List β} {d : TapOutput stockExec} (h : ofBranches key f b bs = some d) :
    List.Forall₂ (fun c l => ∃ hwf, l = LeafSpec.policy (f c) hwf) (b :: bs) d.leaves := by
  simp only [ofBranches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨k, -, ls, hls, t, ht, rfl⟩ := h
  have h₂ := forall₂_policyLeaves hls
  rw [List.forall₂_map_left_iff] at h₂
  simpa [leaves, TapTree.leaves_balanced ht] using h₂

end TapOutput

end LeanScript
