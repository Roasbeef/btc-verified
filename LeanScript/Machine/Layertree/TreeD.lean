import LeanScript.Machine.Layertree.Path

/-!
  # The dense tree of depth `d`, and its `EXIT_1` machine

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  A dense tree of depth `d` is a function from positions to leaves, empty
  from `2 ^ d` on. `nodeAt t h i` is the node of the subtree of height `h`
  at index `i` (positions `i * 2 ^ h` to `(i + 1) * 2 ^ h - 1`), so the
  root is `nodeAt t d 0` (`rootD`). Position `p`'s path is its sibling at
  each height with its side (`pathOf`); folding the path with `up` from the
  position's node gives the root (`rootD_path`), and from the empty leaf
  gives the root after emptying the position (`rootD_remove_path`).

  `exitMachineD d` is `exitMachine` at depth `d`: states are well-formed
  trees (`WellFormedD`: well-formed leaves, empty beyond `2 ^ d`), the
  argument is a position below `2 ^ d` and the evict flag.

  Checked claims:
  * `rootD_path`, `rootD_remove_path`, `foldPath_sum`: the root as a path.
  * `nodeAt_hash_eq_empty`: a subtree whose hash is the empty subtree's is
    empty, or a hash event occurred.
  * `nodeAt_of_empty`: an empty subtree is `emptyAt`.
  * `wellFormedD_remove`, `exit_conservationD`, `reachable_totalD`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- The node of the subtree of height `h` at index `i`. -/
def nodeAt (t : Nat → Option Leaf) : Nat → Nat → Node
  | 0, i => Node.ofSlot (t i)
  | h + 1, i => Node.parent (nodeAt t h (2 * i)) (nodeAt t h (2 * i + 1))

/-- The root of a depth-`d` tree. -/
def rootD (d : Nat) (t : Nat → Option Leaf) : Node := nodeAt t d 0

/-- The total of a depth-`d` tree. -/
def totalD (d : Nat) (t : Nat → Option Leaf) : Nat := (rootD d t).sum

/-- The tree with position `p` emptied. -/
def removeD (t : Nat → Option Leaf) (p : Nat) : Nat → Option Leaf :=
  fun q => if q = p then none else t q

/-- Every position below `2 ^ d` is empty. -/
def IsEmptyD (d : Nat) (t : Nat → Option Leaf) : Prop := ∀ q < 2 ^ d, t q = none

/-- Emptiness below `2 ^ d` is decidable. -/
instance instDecidableIsEmptyD (d : Nat) (t : Nat → Option Leaf) : Decidable (IsEmptyD d t) :=
  inferInstanceAs (Decidable (∀ q < 2 ^ d, t q = none))

/-- A depth-`d` tree with well-formed leaves, empty from `2 ^ d` on. -/
def WellFormedD (d : Nat) (t : Nat → Option Leaf) : Prop :=
  (∀ q l, t q = some l → l.WellFormed) ∧ ∀ q, 2 ^ d ≤ q → t q = none

/-- Emptying a position keeps a tree well formed. -/
theorem wellFormedD_remove {d : Nat} {t : Nat → Option Leaf} (h : WellFormedD d t) (p : Nat) :
    WellFormedD d (removeD t p) := by
  refine ⟨fun q l hq => ?_, fun q hq => ?_⟩
  · unfold removeD at hq; split_ifs at hq; exact h.1 q l hq
  · unfold removeD; split_ifs; · rfl
    exact h.2 q hq

/-! ## Paths -/

/-- Position `p`'s index among the subtrees of height `h`. -/
def idxAt (p h : Nat) : Nat := p / 2 ^ h

/-- Whether position `p`'s subtree of height `h` is a right child. -/
def bitAt (p h : Nat) : Bool := idxAt p h % 2 == 1

/-- The index of the sibling of position `p`'s subtree of height `h`. -/
def sibIdx (p h : Nat) : Nat := if bitAt p h then idxAt p h - 1 else idxAt p h + 1

/-- Position `p`'s path, bottom first: its sibling at each height below `d`
and its side. -/
def pathOf (t : Nat → Option Leaf) (p d : Nat) : List (Node × Bool) :=
  (List.range d).map fun h => (nodeAt t h (sibIdx p h), bitAt p h)

/-- A node folded with a path, bottom first. -/
def foldPath (n : Node) (path : List (Node × Bool)) : Node :=
  path.foldl (fun acc sb => up sb.2 acc sb.1) n

/-- Folding one more level. -/
theorem foldPath_append (n : Node) (path : List (Node × Bool)) (x : Node × Bool) :
    foldPath n (path ++ [x]) = up x.2 (foldPath n path) x.1 := by
  simp [foldPath, List.foldl_append]

/-- Folding a path from its first level. -/
theorem foldPath_cons (n : Node) (x : Node × Bool) (path : List (Node × Bool)) :
    foldPath n (x :: path) = foldPath (up x.2 n x.1) path := rfl

/-- The path to height `h + 1` is the path to height `h` and one more
level. -/
theorem pathOf_succ (t : Nat → Option Leaf) (p h : Nat) :
    pathOf t p (h + 1) = pathOf t p h ++ [(nodeAt t h (sibIdx p h), bitAt p h)] := by
  simp [pathOf, List.range_succ]

/-- The index one height up is half the index. -/
theorem idxAt_succ (p h : Nat) : idxAt p (h + 1) = idxAt p h / 2 := by
  simp [idxAt, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- Position `p`'s subtree of height `h` is its node folded with its path to
height `h`. -/
theorem nodeAt_path (t : Nat → Option Leaf) (p : Nat) :
    ∀ h, nodeAt t h (idxAt p h) = foldPath (Node.ofSlot (t p)) (pathOf t p h) := by
  intro h
  induction h with
  | zero => simp [nodeAt, idxAt, pathOf, foldPath]
  | succ h ih =>
    rw [pathOf_succ, foldPath_append, ← ih, idxAt_succ]
    simp only [nodeAt, up, sibIdx, bitAt]
    by_cases hb : idxAt p h % 2 = 1
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      have h1 : 2 * (idxAt p h / 2) = idxAt p h - 1 := by omega
      rw [h1, show idxAt p h - 1 + 1 = idxAt p h by omega]
    · have hb' : (idxAt p h % 2 == 1) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      have h1 : 2 * (idxAt p h / 2) = idxAt p h := by omega
      rw [h1]

/-- The root of a depth-`d` tree is position `p`'s node folded with its
path, for `p < 2 ^ d`. -/
theorem rootD_path (t : Nat → Option Leaf) {d p : Nat} (hp : p < 2 ^ d) :
    rootD d t = foldPath (Node.ofSlot (t p)) (pathOf t p d) := by
  rw [rootD, ← nodeAt_path, idxAt, Nat.div_eq_of_lt hp]

/-- A subtree not containing position `p` is the same after emptying it. -/
theorem nodeAt_remove (t : Nat → Option Leaf) (p : Nat) :
    ∀ h i, i ≠ idxAt p h → nodeAt (removeD t p) h i = nodeAt t h i := by
  intro h
  induction h with
  | zero =>
    intro i hi
    simp only [idxAt, pow_zero, Nat.div_one] at hi
    simp [nodeAt, removeD, hi]
  | succ h ih =>
    intro i hi
    rw [idxAt_succ] at hi
    simp only [nodeAt]
    rw [ih (2 * i) (by omega), ih (2 * i + 1) (by omega)]

/-- Emptying position `p` keeps its path. -/
theorem pathOf_remove (t : Nat → Option Leaf) (p d : Nat) :
    pathOf (removeD t p) p d = pathOf t p d := by
  simp only [pathOf]
  apply List.map_congr_left
  intro h _
  rw [nodeAt_remove t p h _ (by unfold sibIdx bitAt; split <;> (simp_all; try omega))]

/-- After emptying position `p < 2 ^ d` the root is the empty leaf folded
with `p`'s path. -/
theorem rootD_remove_path (t : Nat → Option Leaf) {d p : Nat} (hp : p < 2 ^ d) :
    rootD d (removeD t p) = foldPath Node.empty (pathOf t p d) := by
  rw [rootD_path _ hp, pathOf_remove]
  simp [removeD, Node.ofSlot]

/-- A fold's sum is the start's and the siblings'. -/
theorem foldPath_sum (n : Node) (path : List (Node × Bool)) :
    (foldPath n path).sum = n.sum + (path.map fun x => x.1.sum).sum := by
  induction path generalizing n with
  | nil => simp [foldPath]
  | cons x path ih => rw [foldPath_cons, ih]; simp; ring

/-! ## The empty subtree -/

/-- A subtree all of whose positions are empty is the empty subtree. -/
theorem nodeAt_of_empty (u : Nat → Option Leaf) :
    ∀ h i, (∀ q, i * 2 ^ h ≤ q → q < (i + 1) * 2 ^ h → u q = none) →
      nodeAt u h i = Node.emptyAt h := by
  intro h
  induction h with
  | zero =>
    intro i hu
    simp [nodeAt, hu i (by simp) (by simp), Node.ofSlot, Node.emptyAt]
  | succ h ih =>
    intro i hu
    simp only [nodeAt, Node.emptyAt]
    rw [ih (2 * i) (fun q h1 h2 => hu q (by rw [pow_succ]; nlinarith) (by
      rw [pow_succ]; nlinarith)), ih (2 * i + 1) (fun q h1 h2 => hu q (by
      rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith))]

/-- A subtree whose hash is the empty subtree's is empty, or a node hash
collides, or a leaf record hashes to the empty leaf. -/
theorem nodeAt_hash_eq_empty (u : Nat → Option Leaf) :
    ∀ h i, (nodeAt u h i).hash = (Node.emptyAt h).hash →
      NodeCollision ∨ EmptyLeafHash ∨
        ∀ q, i * 2 ^ h ≤ q → q < (i + 1) * 2 ^ h → u q = none := by
  intro h
  induction h with
  | zero =>
    intro i hh
    simp only [nodeAt, Node.emptyAt] at hh
    cases hu : u i with
    | none =>
      refine .inr (.inr fun q h1 h2 => ?_)
      have : q = i := by simp at h1 h2; omega
      rw [this, hu]
    | some l =>
      rw [hu] at hh
      exact .inr (.inl ⟨l.serialize, by simpa [Node.ofSlot, Node.ofLeaf, Node.empty] using hh⟩)
  | succ h ih =>
    intro i hh
    simp only [nodeAt, Node.emptyAt] at hh
    have hp : ∀ k j, (nodeAt u k j).hash.length = 32 := by
      intro k j; cases k
      · exact ofSlot_hash_length _
      · simp [nodeAt, Node.parent, Sha256.sha256_length]
    rcases parent_hash_inj (hp _ _) (Node.emptyAt_hash_length h) (Node.emptyAt_hash_length h)
      hh with
      hc | ⟨h1, -, h2, -⟩
    · exact .inl hc
    rcases ih _ h1 with hc | hc | h1
    · exact .inl hc
    · exact .inr (.inl hc)
    rcases ih _ h2 with hc | hc | h2
    · exact .inl hc
    · exact .inr (.inl hc)
    refine .inr (.inr fun q hq1 hq2 => ?_)
    rw [pow_succ] at hq1 hq2
    by_cases hq : q < (2 * i + 1) * 2 ^ h
    · exact h1 q (by nlinarith) hq
    · exact h2 q (by nlinarith) (by nlinarith)

/-! ## The machine -/

/-- The dense depth-`d` tree with `EXIT_1`, as a machine over well-formed
trees: the argument is a position below `2 ^ d` and whether the exit is an
eviction. -/
def exitMachineD (d : Nat) : Machine where
  State := {t : Nat → Option Leaf // WellFormedD d t}
  Label := Unit
  Arg _ := Fin (2 ^ d) × Bool
  Guard _ t a offer := ∃ l, t.1 a.1 = some l ∧
    (if a.2 then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat
     else offer.signed l.ownerKey)
  next _ t a := if IsEmptyD d (removeD t.1 a.1) then none
    else some ⟨removeD t.1 a.1, wellFormedD_remove t.2 a.1⟩
  outs _ t a := match t.1 a.1 with
    | some l => [(1, payout l.amount l.exitKey)]
    | none => []
  value t := UInt64.ofNat (totalD d t.1)
  commit t := (rootD d t.1).hash

/-- **Value conservation of `EXIT_1` at depth `d`.** Emptying a leaf's
position takes exactly its amount out of the tree's total. -/
theorem exit_conservationD {d : Nat} (t : Nat → Option Leaf) {p : Nat} (hp : p < 2 ^ d)
    {l : Leaf} (h : t p = some l) : totalD d (removeD t p) + l.amount.toNat = totalD d t := by
  rw [totalD, totalD, rootD_remove_path _ hp, rootD_path _ hp, foldPath_sum, foldPath_sum, h]
  simp [Node.empty, Node.ofSlot, Node.ofLeaf]; ring

/-- Emptying a position does not increase the total. -/
theorem totalD_remove_le {d : Nat} (t : Nat → Option Leaf) {p : Nat} (hp : p < 2 ^ d) :
    totalD d (removeD t p) ≤ totalD d t := by
  cases h : t p with
  | none =>
    have : removeD t p = t := by
      funext q; unfold removeD; split_ifs with hq <;> simp [hq, h]
    rw [this]
  | some l => have := exit_conservationD t hp h; omega

/-- Along the machine's own steps the total only decreases. -/
theorem reachable_totalD {d : Nat} {t₀ t : (exitMachineD d).State}
    (h : (exitMachineD d).Reachable t₀ t) : totalD d t.1 ≤ totalD d t₀.1 :=
  Machine.reachable_inv (M := exitMachineD d) (fun t => totalD d t.1 ≤ totalD d t₀.1) le_rfl
    (fun s s' hs ⟨_, a, _, _, hn⟩ => by
      rcases hn with hn | ⟨j, hj⟩
      · simp only [exitMachineD] at hn
        split_ifs at hn
        cases hn
        exact (totalD_remove_le s.1 a.1.2).trans hs
      · cases hj) h

end LeanScript.Layertree
