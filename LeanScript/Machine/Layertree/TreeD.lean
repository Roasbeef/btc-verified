import LeanScript.Machine.Layertree.Slot
import LeanScript.Machine.Layertree.Exit

/-!
  # The dense tree of depth `d`, and its `EXIT_1` machine

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  A dense tree of depth `d` is a function from positions to `Slot`s (empty,
  a leaf, or an opaque node known by hash and sum), empty from `2 ^ d` on.
  `nodeAt t h i` is the node of the subtree of height `h` at index `i`
  (positions `i * 2 ^ h` to `(i + 1) * 2 ^ h - 1`), so the root is
  `nodeAt t d 0` (`rootD`). Position `p`'s path is its sibling at each
  height with its side (`pathOf`); folding the path with `up` from the
  position's node gives the root (`rootD_path`), and from another node the
  root after replacing the position (`rootD_set_path`).

  `exitMachineD d` is `exitMachine` at depth `d`: states are well-formed
  trees (`WellFormedD`), the argument is a position below `2 ^ d` and the
  evict flag. An exit is guarded at a position holding a leaf; an opaque
  node cannot exit. The exit is terminal (no output 0) when the emptied
  tree's root hash is the empty tree's (`nextTree`), which is the script's
  own test; `nodeAt_hash_eq_empty` relates it to emptiness.

  An optional-leaf tree is the special case `Slot.ofOption`;
  `rootD_two_ofOption` recovers the depth-2 model's root.

  Checked claims:
  * `rootD_path`, `rootD_set_path`, `rootD_remove_path`, `foldPath_sum`:
    the root as a path.
  * `nodeAt_hash_eq_empty`: a subtree whose hash is the empty subtree's has
    only empty positions and opaque nodes with the empty leaf's hash, or a
    hash event occurred.
  * `nodeAt_of_empty`: an empty subtree is `emptyAt`.
  * `wellFormedD_set`, `wellFormedD_remove`, `exit_conservationD`,
    `totalD_remove_le`, `reachable_totalD`, `rootD_two_ofOption`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- The node of the subtree of height `h` at index `i`. -/
def nodeAt (t : Nat → Slot) : Nat → Nat → Node
  | 0, i => (t i).toNode
  | h + 1, i => Node.parent (nodeAt t h (2 * i)) (nodeAt t h (2 * i + 1))

/-- The root of a depth-`d` tree. -/
def rootD (d : Nat) (t : Nat → Slot) : Node := nodeAt t d 0

/-- The total of a depth-`d` tree. -/
def totalD (d : Nat) (t : Nat → Slot) : Nat := (rootD d t).sum

/-- The tree with position `p` replaced by `s`. -/
def setD (t : Nat → Slot) (p : Nat) (s : Slot) : Nat → Slot :=
  fun q => if q = p then s else t q

/-- The tree with position `p` emptied. -/
def removeD (t : Nat → Slot) (p : Nat) : Nat → Slot := setD t p .empty

/-- A depth-`d` tree with well-formed positions, empty from `2 ^ d` on. -/
def WellFormedD (d : Nat) (t : Nat → Slot) : Prop :=
  (∀ q, (t q).WellFormed) ∧ ∀ q, 2 ^ d ≤ q → t q = .empty

/-- Replacing a position below `2 ^ d` by a well-formed one keeps a tree
well formed. -/
theorem wellFormedD_set {d : Nat} {t : Nat → Slot} (h : WellFormedD d t) {p : Nat}
    (hp : p < 2 ^ d) {s : Slot} (hs : s.WellFormed) : WellFormedD d (setD t p s) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · unfold setD; split_ifs; · exact hs
    exact h.1 q
  · unfold setD; split_ifs with hqp; · omega
    exact h.2 q hq

/-- Emptying a position keeps a tree well formed. -/
theorem wellFormedD_remove {d : Nat} {t : Nat → Slot} (h : WellFormedD d t) (p : Nat) :
    WellFormedD d (removeD t p) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · unfold removeD setD; split_ifs; · trivial
    exact h.1 q
  · unfold removeD setD; split_ifs; · rfl
    exact h.2 q hq

/-- A subtree's hash has 32 bytes, in a tree of well-formed positions. -/
theorem nodeAt_hash_length {t : Nat → Slot} (hwf : ∀ q, (t q).WellFormed) (h i : Nat) :
    (nodeAt t h i).hash.length = 32 := by
  cases h
  · exact Slot.toNode_hash_length (hwf i)
  · simp [nodeAt, Node.parent, Sha256.sha256_length]

/-! ## Paths -/

/-- Position `p`'s index among the subtrees of height `h`. -/
def idxAt (p h : Nat) : Nat := p / 2 ^ h

/-- Whether position `p`'s subtree of height `h` is a right child. -/
def bitAt (p h : Nat) : Bool := idxAt p h % 2 == 1

/-- The index of the sibling of position `p`'s subtree of height `h`. -/
def sibIdx (p h : Nat) : Nat := if bitAt p h then idxAt p h - 1 else idxAt p h + 1

/-- Position `p`'s path, bottom first: its sibling at each height below `d`
and its side. -/
def pathOf (t : Nat → Slot) (p d : Nat) : List (Node × Bool) :=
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
theorem pathOf_succ (t : Nat → Slot) (p h : Nat) :
    pathOf t p (h + 1) = pathOf t p h ++ [(nodeAt t h (sibIdx p h), bitAt p h)] := by
  simp [pathOf, List.range_succ]

/-- The index one height up is half the index. -/
theorem idxAt_succ (p h : Nat) : idxAt p (h + 1) = idxAt p h / 2 := by
  simp [idxAt, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- Position `p`'s subtree of height `h` is its node folded with its path to
height `h`. -/
theorem nodeAt_path (t : Nat → Slot) (p : Nat) :
    ∀ h, nodeAt t h (idxAt p h) = foldPath (t p).toNode (pathOf t p h) := by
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
theorem rootD_path (t : Nat → Slot) {d p : Nat} (hp : p < 2 ^ d) :
    rootD d t = foldPath (t p).toNode (pathOf t p d) := by
  rw [rootD, ← nodeAt_path, idxAt, Nat.div_eq_of_lt hp]

/-- A subtree not containing position `p` is the same after replacing it. -/
theorem nodeAt_set (t : Nat → Slot) (p : Nat) (s : Slot) :
    ∀ h i, i ≠ idxAt p h → nodeAt (setD t p s) h i = nodeAt t h i := by
  intro h
  induction h with
  | zero =>
    intro i hi
    simp only [idxAt, pow_zero, Nat.div_one] at hi
    simp [nodeAt, setD, hi]
  | succ h ih =>
    intro i hi
    rw [idxAt_succ] at hi
    simp only [nodeAt]
    rw [ih (2 * i) (by omega), ih (2 * i + 1) (by omega)]

/-- Replacing position `p` keeps its path. -/
theorem pathOf_set (t : Nat → Slot) (p : Nat) (s : Slot) (d : Nat) :
    pathOf (setD t p s) p d = pathOf t p d := by
  simp only [pathOf]
  apply List.map_congr_left
  intro h _
  rw [nodeAt_set t p s h _ (by unfold sibIdx bitAt; split <;> (simp_all; try omega))]

/-- After replacing position `p < 2 ^ d` by `s` the root is `s`'s node
folded with `p`'s path. -/
theorem rootD_set_path (t : Nat → Slot) {d p : Nat} (hp : p < 2 ^ d) (s : Slot) :
    rootD d (setD t p s) = foldPath s.toNode (pathOf t p d) := by
  rw [rootD_path _ hp, pathOf_set]
  simp [setD]

/-- After emptying position `p < 2 ^ d` the root is the empty leaf folded
with `p`'s path. -/
theorem rootD_remove_path (t : Nat → Slot) {d p : Nat} (hp : p < 2 ^ d) :
    rootD d (removeD t p) = foldPath Node.empty (pathOf t p d) :=
  rootD_set_path t hp .empty

/-- A fold's sum is the start's and the siblings'. -/
theorem foldPath_sum (n : Node) (path : List (Node × Bool)) :
    (foldPath n path).sum = n.sum + (path.map fun x => x.1.sum).sum := by
  induction path generalizing n with
  | nil => simp [foldPath]
  | cons x path ih => rw [foldPath_cons, ih]; simp; ring

/-! ## The empty subtree -/

/-- A subtree all of whose positions are empty is the empty subtree. -/
theorem nodeAt_of_empty (u : Nat → Slot) :
    ∀ h i, (∀ q, i * 2 ^ h ≤ q → q < (i + 1) * 2 ^ h → u q = .empty) →
      nodeAt u h i = Node.emptyAt h := by
  intro h
  induction h with
  | zero =>
    intro i hu
    simp [nodeAt, hu i (by simp) (by simp), Slot.toNode, Node.emptyAt]
  | succ h ih =>
    intro i hu
    simp only [nodeAt, Node.emptyAt]
    rw [ih (2 * i) (fun q h1 h2 => hu q (by rw [pow_succ]; nlinarith) (by
      rw [pow_succ]; nlinarith)), ih (2 * i + 1) (fun q h1 h2 => hu q (by
      rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith))]

/-- A subtree whose hash is the empty subtree's has, at each of its
positions, nothing or an opaque node whose hash is the empty leaf's, or a
node hash collides, or a leaf record hashes to the empty leaf. -/
theorem nodeAt_hash_eq_empty {u : Nat → Slot} (hwf : ∀ q, (u q).WellFormed) :
    ∀ h i, (nodeAt u h i).hash = (Node.emptyAt h).hash →
      NodeCollision ∨ EmptyLeafHash ∨
        ∀ q, i * 2 ^ h ≤ q → q < (i + 1) * 2 ^ h →
          u q = .empty ∨ ∃ n, u q = .node n ∧ n.hash = List.replicate 32 0 := by
  intro h
  induction h with
  | zero =>
    intro i hh
    simp only [nodeAt, Node.emptyAt] at hh
    have hq : ∀ q, i * 2 ^ 0 ≤ q → q < (i + 1) * 2 ^ 0 → q = i := fun q h1 h2 => by
      simp at h1 h2; omega
    cases hu : u i with
    | empty => exact .inr (.inr fun q h1 h2 => by rw [hq q h1 h2, hu]; exact .inl rfl)
    | leaf l =>
      rw [hu] at hh
      exact .inr (.inl ⟨l.serialize, by simpa [Slot.toNode, Node.ofLeaf, Node.empty] using hh⟩)
    | node n =>
      rw [hu] at hh
      exact .inr (.inr fun q h1 h2 => by
        rw [hq q h1 h2, hu]; exact .inr ⟨n, rfl, by simpa [Slot.toNode, Node.empty] using hh⟩)
  | succ h ih =>
    intro i hh
    simp only [nodeAt, Node.emptyAt] at hh
    rcases parent_hash_inj (nodeAt_hash_length hwf _ _) (Node.emptyAt_hash_length h)
      (Node.emptyAt_hash_length h) hh with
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

/-- The depth-2 root of an optional-leaf tree is the depth-2 model's. -/
theorem rootD_two_ofOption (t : Tree2) :
    rootD 2 (fun q => if h : q < 4 then Slot.ofOption (t ⟨q, h⟩) else .empty) = root2 t := by
  simp [rootD, nodeAt, root2, Slot.toNode_ofOption]

/-! ## The machine -/

/-- The successor state of a step to tree `t`: none when its root hash is
the empty tree's (the script's terminal case), otherwise `t`. -/
def nextTree (d : Nat) (t : {t : Nat → Slot // WellFormedD d t}) :
    Option {t : Nat → Slot // WellFormedD d t} :=
  if (rootD d t.1).hash = (Node.emptyAt d).hash then none else some t

/-- The dense depth-`d` tree with `EXIT_1`, as a machine over well-formed
trees: the argument is a position below `2 ^ d` and whether the exit is an
eviction; the position must hold a leaf. -/
def exitMachineD (d : Nat) : Machine where
  State := {t : Nat → Slot // WellFormedD d t}
  Label := Unit
  Arg _ := Fin (2 ^ d) × Bool
  Guard _ t a offer := ∃ l, t.1 a.1 = .leaf l ∧
    (if a.2 then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat
     else offer.signed l.ownerKey)
  next _ t a := nextTree d ⟨removeD t.1 a.1, wellFormedD_remove t.2 a.1⟩
  outs _ t a := match t.1 a.1 with
    | .leaf l => [(1, payout l.amount l.exitKey)]
    | _ => []
  value t := UInt64.ofNat (totalD d t.1)
  commit t := (rootD d t.1).hash

/-- Replacing position `p < 2 ^ d` changes the total by the positions'
sums. -/
theorem totalD_set {d : Nat} (t : Nat → Slot) {p : Nat} (hp : p < 2 ^ d) (s : Slot) :
    totalD d (setD t p s) + (t p).toNode.sum = totalD d t + s.toNode.sum := by
  rw [totalD, totalD, rootD_set_path _ hp, rootD_path _ hp, foldPath_sum, foldPath_sum]
  ring

/-- **Value conservation of `EXIT_1` at depth `d`.** Emptying a leaf's
position takes exactly its amount out of the tree's total. -/
theorem exit_conservationD {d : Nat} (t : Nat → Slot) {p : Nat} (hp : p < 2 ^ d)
    {l : Leaf} (h : t p = .leaf l) : totalD d (removeD t p) + l.amount.toNat = totalD d t := by
  have := totalD_set t hp .empty
  simp only [h, Slot.toNode, Node.ofLeaf, Node.empty, add_zero] at this
  exact this

/-- Emptying a position does not increase the total. -/
theorem totalD_remove_le {d : Nat} (t : Nat → Slot) {p : Nat} (hp : p < 2 ^ d) :
    totalD d (removeD t p) ≤ totalD d t := by
  have := totalD_set t hp .empty
  simp only [Slot.toNode, Node.empty, add_zero] at this
  unfold removeD; omega

/-- Along the machine's own steps the total only decreases. -/
theorem reachable_totalD {d : Nat} {t₀ t : (exitMachineD d).State}
    (h : (exitMachineD d).Reachable t₀ t) : totalD d t.1 ≤ totalD d t₀.1 :=
  Machine.reachable_inv (M := exitMachineD d) (fun t => totalD d t.1 ≤ totalD d t₀.1) le_rfl
    (fun s s' hs ⟨_, a, _, _, hn⟩ => by
      rcases hn with hn | ⟨j, hj⟩
      · simp only [exitMachineD, nextTree] at hn
        split_ifs at hn
        cases hn
        exact (totalD_remove_le s.1 a.1.2).trans hs
      · cases hj) h

end LeanScript.Layertree
