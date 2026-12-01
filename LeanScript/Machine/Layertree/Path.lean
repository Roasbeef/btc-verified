import LeanScript.Machine.Layertree.Exit
import LeanScript.Machine.Layertree.Level

/-!
  # Merkle-sum paths of the depth-2 tree, and the script's encodings

  The script and the model meet here. On the script side a level hashes
  `levelHash nodePrefix dir (h ‖ enc9 a) (sh ‖ enc9 c)` with `enc9` the
  `ENC64` output on a script number; on the model side a parent is
  `Node.parent` over `Node.enc64` sums. For small sums the encodings agree
  (`enc9_encode`), so a level is `up`: a node as the left or right child of
  its parent (`levelHash_up`).

  A position `p` of the depth-2 tree has a low and a high bit; the root is
  the leaf's node folded with its two siblings (`root2_path`), and emptying
  the position folds the empty leaf with the same siblings
  (`root2_remove_path`).

  Equal parent hashes have equal preimages or exhibit a collision of the
  node hash (`NodeCollision`); equal 32-byte prefixes then give equal
  children (`up_hash_inj`). The named hash events of the layer:
  `NodeCollision` and `LeafCollision` (two distinct messages under the
  node or leaf tag with the same SHA-256), and `EmptyLeafHash` (a leaf
  record hashing to the empty leaf's 32 zero bytes).

  Checked claims:
  * `natOfLE_encode`, `pad4_encode_le64`, `pad4_encode_le32`, `enc9_encode`:
    a natural number below `2 ^ 31` encoded as a script number and padded
    is its little-endian bytes.
  * `levelHash_up`: a level's hash is the parent's.
  * `root2_path`, `root2_remove_path`, `total2_remove_path`: the root as a
    path, before and after emptying the position.
  * `up_hash_inj`: equal parent hashes over 32-byte child hashes give equal
    children's hashes and sum encodings, or a node collision.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-! ## Little-endian numbers -/

/-- `natOfLE` is the script numbers' `littleEndianValue`. -/
theorem natOfLE_eq_littleEndianValue (x : List UInt8) :
    natOfLE x = ScriptNum.littleEndianValue x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [natOfLE, ScriptNum.littleEndianValue, ih]

/-- The value of a concatenation. -/
theorem natOfLE_append (a b : List UInt8) :
    natOfLE (a ++ b) = natOfLE a + 256 ^ a.length * natOfLE b := by
  simp only [natOfLE_eq_littleEndianValue, ScriptNum.littleEndianValue_append]

/-- Zero bytes denote zero. -/
theorem natOfLE_replicate_zero (k : Nat) : natOfLE (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, natOfLE, ih]

/-- A natural number's script-number encoding denotes it as little-endian
bytes. -/
theorem natOfLE_encode (a : Nat) : natOfLE (ScriptNum.encode (a : Int)) = a := by
  rw [natOfLE_eq_littleEndianValue]
  by_cases ha : a = 0
  · subst ha; decide +kernel
  obtain ⟨low, top, heq, hne⟩ := ScriptNum.magnitudeBytes_eq_append ha
  have hv := ScriptNum.littleEndianValue_magnitudeBytes a
  rw [heq] at hv
  unfold ScriptNum.encode
  simp only [Int.natAbs_natCast, heq, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse, show ¬ ((a : Int) < 0) by omega,
    ↓reduceIte]
  split_ifs
  · exact hv
  · rw [show low ++ [top, (0 : UInt8)] = (low ++ [top]) ++ [0] by simp,
      ScriptNum.littleEndianValue_append, hv]
    simp [ScriptNum.littleEndianValue]

/-- Little-endian strings of equal length with the same value are equal. -/
theorem natOfLE_inj {a b : List UInt8} (hl : a.length = b.length) (h : natOfLE a = natOfLE b) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [natOfLE] at h
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have h1 : x.toNat = y.toNat := by omega
      have h2 : natOfLE a = natOfLE b := by omega
      rw [UInt8.toNat_inj.mp h1, ih (by simpa using hl) h2]

/-- A natural number below `2 ^ 31` encodes in at most four bytes. -/
theorem encode_length_le_four {a : Nat} (h : a < 2 ^ 31) :
    (ScriptNum.encode (a : Int)).length ≤ 4 :=
  ScriptNum.encode_length_le (k := 4) (by rw [abs_of_nonneg (by omega)]; norm_num; omega)

/-- Padding to four bytes gives four bytes. -/
theorem pad4_length {x : List UInt8} (h : x.length ≤ 4) : (pad4 x).length = 4 := by
  simp [pad4]; omega

/-- Padding does not change the value. -/
theorem natOfLE_pad4 (x : List UInt8) : natOfLE (pad4 x) = natOfLE x := by
  simp [pad4, natOfLE_append, natOfLE_replicate_zero]

/-- A natural number below `2 ^ 31`, encoded, padded to four bytes and
followed by four zero bytes, is its eight little-endian bytes. -/
theorem pad4_encode_le64 {a : Nat} (h : a < 2 ^ 31) :
    pad4 (ScriptNum.encode (a : Int)) ++ [0, 0, 0, 0] = Ext.le64 (UInt64.ofNat a) := by
  apply natOfLE_inj
  · simp [pad4_length (encode_length_le_four h), Ext.le64]
  · rw [natOfLE_le64, natOfLE_append, natOfLE_pad4, natOfLE_encode]
    simp [natOfLE]
    omega

/-- A 32-bit number below `2 ^ 31`, encoded and padded, is its four
little-endian bytes. -/
theorem pad4_encode_le32 {e : UInt32} (h : e.toNat < 2 ^ 31) :
    pad4 (ScriptNum.encode (e.toNat : Int)) = le32 e := by
  apply natOfLE_inj
  · simp [pad4_length (encode_length_le_four h), le32]
  · rw [natOfLE_pad4, natOfLE_encode, le32, natOfLE_digits]
    exact (Nat.mod_eq_of_lt (by have := e.toNat_lt; simpa using this)).symm

/-- `ENC64` of a natural number below `2 ^ 31` is the node encoding of
it. -/
theorem enc9_encode {a : Nat} (h : a < 2 ^ 31) : enc9 (ScriptNum.encode
    (a : Int)) = Node.enc64 a := by
  rw [enc9, Node.enc64, ← pad4_encode_le64 h]
  simp

/-- The node encoding has nine bytes. -/
theorem enc64_length (n : Nat) : (Node.enc64 n).length = 9 := by
  simp [Node.enc64, Ext.le64]

/-- Equal node encodings are equal sums modulo `2 ^ 64`. -/
theorem enc64_inj {a b : Nat} (h : Node.enc64 a = Node.enc64 b) :
    UInt64.ofNat a = UInt64.ofNat b := by
  simp only [Node.enc64, List.append_cancel_right_eq] at h
  exact le64_injective h

/-! ## Paths -/

/-- A node as the left (`false`) or right (`true`) child, with its sibling,
gives their parent. -/
def up (b : Bool) (n s : Node) : Node := if b then Node.parent s n else Node.parent n s

/-- The other position under the same parent. -/
def partner : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- The level-0 sibling of position `p`. -/
def sibLow (t : Tree2) (p : Fin 4) : Node := Node.ofSlot (t (partner p))

/-- The level-1 sibling of position `p`: the other pair's parent. -/
def sibHigh (t : Tree2) (p : Fin 4) : Node :=
  if p.val < 2 then Node.parent (Node.ofSlot (t 2)) (Node.ofSlot (t 3))
  else Node.parent (Node.ofSlot (t 0)) (Node.ofSlot (t 1))

/-- Whether position `p` is a right child at level 0. -/
def lowBit (p : Fin 4) : Bool := p.val % 2 == 1

/-- Whether position `p` is in the right half. -/
def highBit (p : Fin 4) : Bool := 2 ≤ p.val

/-- The root of a depth-2 tree is position `p`'s node folded with its two
siblings. -/
theorem root2_path (t : Tree2) (p : Fin 4) :
    root2 t = up (highBit p) (up (lowBit p) (Node.ofSlot (t p)) (sibLow t p)) (sibHigh t p) := by
  fin_cases p <;> rfl

/-- Emptying position `p` keeps its siblings. -/
theorem sibLow_remove (t : Tree2) (p : Fin 4) : sibLow (remove t p) p = sibLow t p := by
  fin_cases p <;> simp [sibLow, partner, remove]

/-- Emptying position `p` keeps its siblings. -/
theorem sibHigh_remove (t : Tree2) (p : Fin 4) : sibHigh (remove t p) p = sibHigh t p := by
  fin_cases p <;> simp [sibHigh, remove]

/-- After emptying position `p` the root is the empty leaf folded with `p`'s
siblings. -/
theorem root2_remove_path (t : Tree2) (p : Fin 4) :
    root2 (remove t p) = up (highBit p) (up (lowBit p) Node.empty (sibLow t p)) (sibHigh t p) := by
  rw [root2_path _ p, sibLow_remove, sibHigh_remove]
  simp [remove, Node.ofSlot]

/-- The total after emptying position `p` is its siblings' sums. -/
theorem total2_remove_path (t : Tree2) (p : Fin 4) :
    total2 (remove t p) = (sibLow t p).sum + (sibHigh t p).sum := by
  rw [total2, root2_remove_path]
  cases highBit p <;> cases lowBit p <;> simp [up, Node.empty] <;> omega

/-- The total is position `p`'s sum and its siblings'. -/
theorem total2_path (t : Tree2) (p : Fin 4) :
    total2 t = (Node.ofSlot (t p)).sum + (sibLow t p).sum + (sibHigh t p).sum := by
  rw [total2, root2_path _ p]
  cases highBit p <;> cases lowBit p <;> simp [up] <;> omega

/-! ## Levels as parents -/

/-- A level's hash over node encodings is the hash of the parent of the
accumulator and the sibling, the accumulator on the left exactly when
`dir` is empty. -/
theorem levelHash_up (dir : List UInt8) (n s : Node) :
    levelHash nodePrefix dir (n.hash ++ Node.enc64 n.sum) (s.hash ++ Node.enc64 s.sum) =
      (up (dir ≠ []) n s).hash := by
  by_cases h : dir = []
  · simp [levelHash, up, h, Node.parent]
  · simp [levelHash, up, h, Node.parent]

/-- Two distinct messages under the node tag with the same SHA-256. -/
def NodeCollision : Prop :=
  ∃ x y, x ≠ y ∧ Sha256.sha256 (nodePrefix ++ x) = Sha256.sha256 (nodePrefix ++ y)

/-- Two distinct messages under the leaf tag with the same SHA-256. -/
def LeafCollision : Prop :=
  ∃ x y, x ≠ y ∧ Sha256.sha256 (leafPrefix ++ x) = Sha256.sha256 (leafPrefix ++ y)

/-- A message under the leaf tag whose SHA-256 is the empty leaf's 32 zero
bytes. -/
def EmptyLeafHash : Prop := ∃ x, Sha256.sha256 (leafPrefix ++ x) = List.replicate 32 0

/-- A parent's hash is the node hash of its children's encodings. -/
theorem parent_hash (l r : Node) :
    (Node.parent l r).hash =
      Sha256.sha256 (nodePrefix ++ (l.hash ++ Node.enc64 l.sum ++ r.hash ++ Node.enc64 r.sum)) := by
  simp [Node.parent, List.append_assoc]

/-- Equal parent hashes over children whose 32-byte hashes are known on
each side: the children's hashes and sum encodings agree, or the node hash
collides. -/
theorem parent_hash_inj {l r l' r' : Node} (hl : l.hash.length = 32) (hl' : l'.hash.length = 32)
    (hr' : r'.hash.length = 32) (h : (Node.parent l r).hash = (Node.parent l' r').hash) :
    NodeCollision ∨ (l.hash = l'.hash ∧ Node.enc64 l.sum = Node.enc64 l'.sum ∧
      r.hash = r'.hash ∧ Node.enc64 r.sum = Node.enc64 r'.sum) := by
  rw [parent_hash, parent_hash] at h
  by_cases hx : l.hash ++ Node.enc64 l.sum ++ r.hash ++ Node.enc64 r.sum =
      l'.hash ++ Node.enc64 l'.sum ++ r'.hash ++ Node.enc64 r'.sum
  · right
    have hlen := congrArg List.length hx
    simp only [List.length_append, enc64_length, hl, hl', hr'] at hlen
    have hr : r.hash.length = 32 := by omega
    simp only [List.append_assoc] at hx
    obtain ⟨h1, hx⟩ := List.append_inj hx (by rw [hl, hl'])
    obtain ⟨h2, hx⟩ := List.append_inj hx (by rw [enc64_length, enc64_length])
    obtain ⟨h3, h4⟩ := List.append_inj hx (by rw [hr, hr'])
    exact ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨_, _, hx, h⟩

/-- Equal hashes of `up` on the same side, with 32-byte hashes for the
accumulators and the right-hand sibling: the accumulators' and siblings'
hashes and sum encodings agree, or the node hash collides. -/
theorem up_hash_inj {b : Bool} {n s n' s' : Node} (hn : n.hash.length = 32)
    (hn' : n'.hash.length = 32) (hs' : s'.hash.length = 32)
    (h : (up b n s).hash = (up b n' s').hash) :
    NodeCollision ∨ (n.hash = n'.hash ∧ Node.enc64 n.sum = Node.enc64 n'.sum ∧
      s.hash = s'.hash ∧ Node.enc64 s.sum = Node.enc64 s'.sum) := by
  cases b
  · exact parent_hash_inj hn hn' hs' h
  · simp only [up, ↓reduceIte] at h
    rw [parent_hash, parent_hash] at h
    by_cases hx : s.hash ++ Node.enc64 s.sum ++ n.hash ++ Node.enc64 n.sum =
        s'.hash ++ Node.enc64 s'.sum ++ n'.hash ++ Node.enc64 n'.sum
    · right
      have hlen := congrArg List.length hx
      simp only [List.length_append, enc64_length, hn, hn', hs'] at hlen
      have hs : s.hash.length = 32 := by omega
      simp only [List.append_assoc] at hx
      obtain ⟨h1, hx⟩ := List.append_inj hx (by rw [hs, hs'])
      obtain ⟨h2, hx⟩ := List.append_inj hx (by rw [enc64_length, enc64_length])
      obtain ⟨h3, h4⟩ := List.append_inj hx (by rw [hn, hn'])
      exact ⟨h3, h4, h1, h2⟩
    · exact .inl ⟨_, _, hx, h⟩

/-- `up`'s hash depends only on the children's hashes and sum encodings. -/
theorem up_hash_congr (b : Bool) {n s n' s' : Node} (h1 : n.hash = n'.hash)
    (h2 : Node.enc64 n.sum = Node.enc64 n'.sum) (h3 : s.hash = s'.hash)
    (h4 : Node.enc64 s.sum = Node.enc64 s'.sum) : (up b n s).hash = (up b n' s').hash := by
  cases b <;> simp [up, parent_hash, h1, h2, h3, h4]

/-- `up`'s sum is the children's. -/
@[simp] theorem up_sum (b : Bool) (n s : Node) : (up b n s).sum = n.sum + s.sum := by
  cases b <;> simp [up, Nat.add_comm]

/-- `up`'s hash has 32 bytes. -/
theorem up_hash_length (b : Bool) (n s : Node) : (up b n s).hash.length = 32 := by
  cases b <;> simp [up, Node.parent, Sha256.sha256_length]

/-- A position's node hash has 32 bytes. -/
theorem ofSlot_hash_length (o : Option Leaf) : (Node.ofSlot o).hash.length = 32 := by
  cases o <;> simp [Node.ofSlot, Node.ofLeaf, Node.empty, Sha256.sha256_length]

/-- The level-0 sibling's hash has 32 bytes. -/
theorem sibLow_hash_length (t : Tree2) (p : Fin 4) : (sibLow t p).hash.length = 32 :=
  ofSlot_hash_length _

/-- The level-1 sibling's hash has 32 bytes. -/
theorem sibHigh_hash_length (t : Tree2) (p : Fin 4) : (sibHigh t p).hash.length = 32 := by
  unfold sibHigh; split <;> simp [Node.parent, Sha256.sha256_length]

/-- Node encodings agree exactly when the sums agree modulo `2 ^ 64`. -/
theorem enc64_eq_iff {a b : Nat} : Node.enc64 a = Node.enc64 b ↔ UInt64.ofNat a = UInt64.ofNat b :=
  ⟨enc64_inj, fun h => by simp [Node.enc64, h]⟩

end LeanScript.Layertree
