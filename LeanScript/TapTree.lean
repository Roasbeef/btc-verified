import BtcLean.Script.Taproot.ScriptPath
import BtcLean.Crypto.Collision

/-!
  # Taproot script trees

  A Taproot output commits to a binary tree of leaves (BIP341, "Constructing
  and spending Taproot outputs"). `TapTree α` is that tree with leaves of any
  payload `α`; every function that hashes takes `key : α → UInt8 × List UInt8`,
  the leaf version and script bytes a leaf is committed as. The shape is the
  caller's: any tree is accepted, and every theorem holds for every shape
  (`LeanScript.TapTree.huffman` builds one from leaf weights).

  * `root key t` is the BIP341 merkle root: a leaf's `TapLeaf` hash, and at a
    branch the `TapBranch` hash of the children's roots in sorted order.
  * `paths key t` lists each leaf with its merkle path, the sibling hashes
    from the leaf up to the root, which is what a control block carries.
  * `hashInputs key t` lists every tagged-hash input (tag and message) the
    root computation hashes. Binding is stated against these inputs: a
    merkle path that reaches the root from some leaf input starts at a leaf
    of the tree, or a collision is extracted between an input the walk hashes
    and an input the tree hashes. This follows the repository's discipline for hash soundness
    (`BtcLean/Crypto/README.md`): collision resistance is never assumed of a
    concrete hash; the conclusion keeps the collision as a disjunct pinned to
    the tree's own inputs, and a consumer rules it out by hypothesis.

  Checked claims:
  * `leaves_map`, `depth_map`, `root_map`, `paths_map`, `hashInputs_map`:
    mapping the leaf payloads changes nothing hashed beyond the key.
  * `root_length`: a tree's root is 32 bytes.
  * `merkleRootOfPath_of_mem_paths`: walking a leaf's path from its `TapLeaf`
    hash reaches the root, for every leaf of every tree.
  * `path_element_length`, `path_length_le_depth`: path elements are 32 bytes
    and a path is no longer than the tree's depth.
  * `mem_leaves_of_mem_paths`, `exists_mem_paths_of_mem_leaves`: the leaves
    of `paths` are exactly the tree's leaves.
  * `exists_mem_paths_or_collision`: a merkle path of 32-byte elements that
    reaches the root from a leaf version and script is the path of a leaf of
    the tree committed as that version and script, or the walk and the
    tree's root computation exhibit a tagged-hash collision between an input
    the walk hashes (`pathInputs`) and one the tree hashes (`hashInputs`).
  * `exists_mem_paths_of_root_eq`: the same conclusion, without the
    collision disjunct, under the hypothesis that no hash input of the tree
    has a second preimage.
-/

namespace LeanScript

open BtcLean BtcLean.Script.Taproot BtcLean.Secp256k1

/-- A Taproot script tree with leaves carrying `α`. -/
inductive TapTree (α : Type) where
  /-- A single leaf. -/
  | leaf (a : α) : TapTree α
  /-- A branch with two subtrees (their order does not affect the root). -/
  | branch (l r : TapTree α) : TapTree α
  deriving Repr

namespace TapTree

variable {α : Type} (key : α → UInt8 × List UInt8)

/-- A tagged hash as a function of its tag and message, the single function
every hash of a script tree is an application of. -/
def taggedHashOf (x : String × List UInt8) : List UInt8 := taggedHash x.1 x.2

/-- The `TapLeaf` hash input of a leaf version and script:
`v ‖ compact_size(size of s) ‖ s` under the tag `TapLeaf`. -/
def leafInput (version : UInt8) (script : List UInt8) : String × List UInt8 :=
  ("TapLeaf", version :: (BtcLean.CompactSize.encode (UInt64.ofNat script.length) ++
    script))

/-- The `TapBranch` hash input of two child hashes: their concatenation in
lexicographic order under the tag `TapBranch`. -/
def branchInput (a b : List UInt8) : String × List UInt8 :=
  ("TapBranch", if bytesLe a b then a ++ b else b ++ a)

/-- The leaves of a tree, left to right. -/
def leaves : TapTree α → List α
  | leaf a => [a]
  | branch l r => leaves l ++ leaves r

/-- The depth of a tree: the length of its longest merkle path. -/
def depth : TapTree α → Nat
  | leaf _ => 0
  | branch l r => max (depth l) (depth r) + 1

/-- The BIP341 merkle root of a tree. -/
def root : TapTree α → List UInt8
  | leaf a => tapLeafHash (key a).1 (key a).2
  | branch l r => tapBranchHash (root l) (root r)

/-- Each leaf with its merkle path: the sibling hashes from the leaf up to
the root. -/
def paths : TapTree α → List (α × List (List UInt8))
  | leaf a => [(a, [])]
  | branch l r =>
    (paths l).map (fun p => (p.1, p.2 ++ [root key r])) ++
      (paths r).map (fun p => (p.1, p.2 ++ [root key l]))

/-- Every tagged-hash input the root computation hashes. -/
def hashInputs : TapTree α → List (String × List UInt8)
  | leaf a => [leafInput (key a).1 (key a).2]
  | branch l r => branchInput (root key l) (root key r) :: (hashInputs l ++ hashInputs r)

/-- The tree of the same shape with every leaf payload mapped. -/
def map {β : Type} (f : α → β) : TapTree α → TapTree β
  | leaf a => leaf (f a)
  | branch l r => branch (map f l) (map f r)

section map

variable {β : Type} (key : β → UInt8 × List UInt8) (f : α → β)

/-- The leaves of a mapped tree are the mapped leaves. -/
theorem leaves_map (t : TapTree α) : (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [map, leaves, ihl, ihr]

/-- Mapping keeps the depth. -/
theorem depth_map (t : TapTree α) : (t.map f).depth = t.depth := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [map, depth, ihl, ihr]

/-- The root of a mapped tree is the root under the composed key. -/
theorem root_map (t : TapTree α) : (t.map f).root key = t.root (key ∘ f) := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [map, root, ihl, ihr]

/-- The paths of a mapped tree are the mapped paths under the composed
key. -/
theorem paths_map (t : TapTree α) :
    (t.map f).paths key = (t.paths (key ∘ f)).map fun p => (f p.1, p.2) := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp only [map, paths, ihl, ihr, root_map, List.map_append, List.map_map]
    rfl

/-- The hash inputs of a mapped tree are those under the composed key. -/
theorem hashInputs_map (t : TapTree α) :
    (t.map f).hashInputs key = t.hashInputs (key ∘ f) := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [map, hashInputs, ihl, ihr, root_map]

end map

/-- A `TapLeaf` hash is the tagged hash of its leaf input. -/
theorem tapLeafHash_eq (version : UInt8) (script : List UInt8) :
    tapLeafHash version script = taggedHashOf (leafInput version script) := rfl

/-- A `TapBranch` hash is the tagged hash of its branch input. -/
theorem tapBranchHash_eq (a b : List UInt8) :
    tapBranchHash a b = taggedHashOf (branchInput a b) := by
  unfold tapBranchHash taggedHashOf branchInput
  split <;> rfl

/-- A tree's root is 32 bytes. -/
theorem root_length (t : TapTree α) : (root key t).length = 32 := by
  cases t with
  | leaf a => exact tapLeafHash_length _ _
  | branch l r => exact tapBranchHash_length _ _

/-- Walking a path one more element up is one more branch hash. -/
theorem merkleRootOfPath_append (h : List UInt8) (path : List (List UInt8)) (e : List UInt8) :
    merkleRootOfPath h (path ++ [e]) = tapBranchHash (merkleRootOfPath h path) e := by
  simp [merkleRootOfPath, List.foldl_append]

/-- Walking a leaf's path from its `TapLeaf` hash reaches the tree's root. -/
theorem merkleRootOfPath_of_mem_paths {t : TapTree α} {a : α} {path : List (List UInt8)}
    (h : (a, path) ∈ paths key t) :
    merkleRootOfPath (tapLeafHash (key a).1 (key a).2) path = root key t := by
  induction t generalizing a path with
  | leaf b =>
    simp only [paths, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | branch l r ihl ihr =>
    simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨b, p, hm, rfl, rfl⟩ | ⟨b, p, hm, rfl, rfl⟩
    · rw [merkleRootOfPath_append, ihl hm]; rfl
    · rw [merkleRootOfPath_append, ihr hm, tapBranchHash_comm]; rfl

/-- Every element of a leaf's merkle path is 32 bytes. -/
theorem path_element_length {t : TapTree α} {a : α} {path : List (List UInt8)}
    (h : (a, path) ∈ paths key t) : ∀ e ∈ path, e.length = 32 := by
  induction t generalizing a path with
  | leaf b =>
    simp only [paths, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | branch l r ihl ihr =>
    simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨b, p, hm, rfl, rfl⟩ | ⟨b, p, hm, rfl, rfl⟩
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ihl hm e he
      · exact root_length key r
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ihr hm e he
      · exact root_length key l

/-- A leaf's merkle path is no longer than the tree's depth. -/
theorem path_length_le_depth {t : TapTree α} {a : α} {path : List (List UInt8)}
    (h : (a, path) ∈ paths key t) : path.length ≤ depth t := by
  induction t generalizing a path with
  | leaf b =>
    simp only [paths, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [depth]
  | branch l r ihl ihr =>
    simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨b, p, hm, rfl, rfl⟩ | ⟨b, p, hm, rfl, rfl⟩
    · have := ihl hm; simp only [List.length_append, List.length_singleton, depth]; omega
    · have := ihr hm; simp only [List.length_append, List.length_singleton, depth]; omega

/-- A leaf listed with a path is a leaf of the tree. -/
theorem mem_leaves_of_mem_paths {t : TapTree α} {a : α} {path : List (List UInt8)}
    (h : (a, path) ∈ paths key t) : a ∈ leaves t := by
  induction t generalizing a path with
  | leaf b =>
    simp only [paths, List.mem_singleton, Prod.mk.injEq] at h
    simp [leaves, h.1]
  | branch l r ihl ihr =>
    simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    simp only [leaves, List.mem_append]
    rcases h with ⟨b, p, hm, rfl, -⟩ | ⟨b, p, hm, rfl, -⟩
    · exact .inl (ihl hm)
    · exact .inr (ihr hm)

/-- Every leaf of the tree is listed with some path. -/
theorem exists_mem_paths_of_mem_leaves {t : TapTree α} {a : α} (h : a ∈ leaves t) :
    ∃ path, (a, path) ∈ paths key t := by
  induction t with
  | leaf b =>
    simp only [leaves, List.mem_singleton] at h
    exact ⟨[], by simp [paths, h]⟩
  | branch l r ihl ihr =>
    simp only [leaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p, hp⟩ := ihl h
      exact ⟨p ++ [root key r], by
        simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
        exact .inl ⟨a, p, hp, rfl, rfl⟩⟩
    · obtain ⟨p, hp⟩ := ihr h
      exact ⟨p ++ [root key l], by
        simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
        exact .inr ⟨a, p, hp, rfl, rfl⟩⟩

/-- Two leaf inputs are equal exactly when their versions and scripts are:
the CompactSize length prefix makes the encoding injective. -/
theorem leafInput_inj {v v' : UInt8} {s s' : List UInt8}
    (h : leafInput v s = leafInput v' s') : v = v' ∧ s = s' := by
  simp only [leafInput, Prod.mk.injEq, List.cons.injEq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  have := congrArg BtcLean.CompactSize.decode h
  rw [BtcLean.CompactSize.decode_encode, BtcLean.CompactSize.decode_encode]
    at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨rfl, this.2⟩

/-- A branch input is never a leaf input: the tags differ. -/
theorem branchInput_ne_leafInput (a b : List UInt8) (v : UInt8) (s : List UInt8) :
    branchInput a b ≠ leafInput v s := by
  simp only [branchInput, leafInput, ne_eq, Prod.mk.injEq, not_and]
  intro h
  exact absurd h (by decide)

/-- Two branch inputs over 32-byte children are equal only when they have
the same children, in either order. -/
theorem branchInput_inj {a b c d : List UInt8} (ha : a.length = 32) (hb : b.length = 32)
    (hc : c.length = 32) (hd : d.length = 32) (h : branchInput a b = branchInput c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [branchInput, Prod.mk.injEq, true_and] at h
  have split {x y z w : List UInt8} (hx : x.length = 32) (hz : z.length = 32)
      (h : x ++ y = z ++ w) : x = z ∧ y = w :=
    List.append_inj h (hx.trans hz.symm)
  split_ifs at h
  · exact .inl (split ha hc h)
  · obtain ⟨h₁, h₂⟩ := split ha hd h; exact .inr ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := split hb hc h; exact .inr ⟨h₂, h₁⟩
  · obtain ⟨h₁, h₂⟩ := split hb hd h; exact .inl ⟨h₂, h₁⟩

/-- One step of a merkle path walk: record the branch input hashed and move
to the parent hash. -/
def pathStep (acc : List (String × List UInt8) × List UInt8) (e : List UInt8) :
    List (String × List UInt8) × List UInt8 :=
  (acc.1 ++ [branchInput acc.2 e], tapBranchHash acc.2 e)

/-- The tagged-hash inputs a merkle path walk from a leaf version and script
hashes, bottom-up: the leaf input, then each branch input. -/
def pathInputs (version : UInt8) (script : List UInt8) (path : List (List UInt8)) :
    List (String × List UInt8) :=
  (path.foldl pathStep ([leafInput version script], tapLeafHash version script)).1

private theorem pathWalk_snd (version : UInt8) (script : List UInt8) (path : List (List UInt8)) :
    (path.foldl pathStep ([leafInput version script], tapLeafHash version script)).2 =
      merkleRootOfPath (tapLeafHash version script) path := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    rw [List.foldl_append, merkleRootOfPath_append, ← ih]
    rfl

/-- Walking one more path element hashes one more branch input: the current
hash with the element. -/
theorem pathInputs_append (version : UInt8) (script : List UInt8) (p : List (List UInt8))
    (e : List UInt8) :
    pathInputs version script (p ++ [e]) = pathInputs version script p ++
      [branchInput (merkleRootOfPath (tapLeafHash version script) p) e] := by
  unfold pathInputs
  rw [List.foldl_append, ← pathWalk_snd]
  rfl

/-- The leaf input is the first input of every path walk. -/
theorem leafInput_mem_pathInputs (version : UInt8) (script : List UInt8)
    (path : List (List UInt8)) : leafInput version script ∈ pathInputs version script path := by
  induction path using List.reverseRecOn with
  | nil => simp [pathInputs]
  | append_singleton p e ih => rw [pathInputs_append]; exact List.mem_append_left _ ih

/-- **Binding of the merkle root, by collision extraction.** A merkle path of
32-byte elements that reaches the tree's root from the `TapLeaf` hash of a
version and script is the path of a leaf of the tree committed as that
version and script, or the walk exhibits a collision of the tagged hash: an
input it hashes and a distinct input the tree's root computation hashes,
with the same hash. -/
theorem exists_mem_paths_or_collision {t : TapTree α} {version : UInt8} {script : List UInt8}
    {path : List (List UInt8)} (hpath : ∀ e ∈ path, e.length = 32)
    (h : merkleRootOfPath (tapLeafHash version script) path = root key t) :
    (∃ a, (a, path) ∈ paths key t ∧ key a = (version, script)) ∨
      ∃ x ∈ hashInputs key t, ∃ y ∈ pathInputs version script path,
        Collision taggedHashOf y x := by
  induction t generalizing path with
  | leaf a =>
    induction path using List.reverseRecOn with
    | nil =>
      simp only [merkleRootOfPath, List.foldl_nil, root] at h
      rw [tapLeafHash_eq, tapLeafHash_eq] at h
      by_cases hxy : leafInput version script = leafInput (key a).1 (key a).2
      · obtain ⟨hv, hs⟩ := leafInput_inj hxy
        exact .inl ⟨a, by simp [paths], by rw [Prod.ext_iff]; exact ⟨hv.symm, hs.symm⟩⟩
      · exact .inr ⟨_, by simp [hashInputs], _, leafInput_mem_pathInputs _ _ _, hxy, h⟩
    | append_singleton p e _ =>
      rw [merkleRootOfPath_append, tapBranchHash_eq] at h
      simp only [root] at h
      exact .inr ⟨_, by simp [hashInputs], _, by rw [pathInputs_append]; simp,
        branchInput_ne_leafInput _ _ _ _, h.trans (tapLeafHash_eq _ _)⟩
  | branch l r ihl ihr =>
    induction path using List.reverseRecOn with
    | nil =>
      simp only [merkleRootOfPath, List.foldl_nil, root] at h
      rw [tapLeafHash_eq, tapBranchHash_eq] at h
      exact .inr ⟨_, by simp [hashInputs], _, leafInput_mem_pathInputs _ _ _,
        fun h' => branchInput_ne_leafInput _ _ _ _ h'.symm, h⟩
    | append_singleton p e _ =>
      rw [merkleRootOfPath_append, tapBranchHash_eq] at h
      simp only [root] at h
      rw [tapBranchHash_eq] at h
      have hy : branchInput (merkleRootOfPath (tapLeafHash version script) p) e ∈
          pathInputs version script (p ++ [e]) := by
        rw [pathInputs_append]; simp
      have hx : branchInput (root key l) (root key r) ∈ hashInputs key (branch l r) := by
        simp [hashInputs]
      by_cases heq : branchInput (merkleRootOfPath (tapLeafHash version script) p) e =
          branchInput (root key l) (root key r)
      · have hp : ∀ e ∈ p, e.length = 32 := fun e he => hpath e (by simp [he])
        have he : e.length = 32 := hpath e (by simp)
        have hm := merkleRootOfPath_length_of_length p (tapLeafHash_length version script)
        have lift {x y} (hx : x ∈ pathInputs version script p) :
            x ∈ pathInputs version script (p ++ [y]) := by
          rw [pathInputs_append]; exact List.mem_append_left _ hx
        rcases branchInput_inj hm he (root_length key l) (root_length key r) heq with
          ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
        · rcases ihl hp h₁ with ⟨a, ha, hk⟩ | ⟨x, hx, y, hy, hc⟩
          · refine .inl ⟨a, ?_, hk⟩
            simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
            exact .inl ⟨a, p, ha, rfl, rfl⟩
          · exact .inr ⟨x, by simp [hashInputs, hx], y, lift hy, hc⟩
        · rcases ihr hp h₁ with ⟨a, ha, hk⟩ | ⟨x, hx, y, hy, hc⟩
          · refine .inl ⟨a, ?_, hk⟩
            simp only [paths, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
            exact .inr ⟨a, p, ha, rfl, rfl⟩
          · exact .inr ⟨x, by simp [hashInputs, hx], y, lift hy, hc⟩
      · exact .inr ⟨_, hx, _, hy, heq, h⟩

/-- **Binding of the merkle root, under a hypothesis.** If no hash input of
the tree has a second preimage under the tagged hash, a merkle path of
32-byte elements that reaches the tree's root from the `TapLeaf` hash of a
version and script is the path of a leaf of the tree committed as that
version and script. -/
theorem exists_mem_paths_of_root_eq {t : TapTree α} {version : UInt8} {script : List UInt8}
    {path : List (List UInt8)}
    (hno : ∀ x ∈ hashInputs key t, ∀ y, taggedHashOf y = taggedHashOf x → y = x)
    (hpath : ∀ e ∈ path, e.length = 32)
    (h : merkleRootOfPath (tapLeafHash version script) path = root key t) :
    ∃ a, (a, path) ∈ paths key t ∧ key a = (version, script) := by
  rcases exists_mem_paths_or_collision key hpath h with h | ⟨x, hx, y, -, hne, hc⟩
  · exact h
  · exact absurd (hno x hx y hc) hne

end TapTree

end LeanScript
