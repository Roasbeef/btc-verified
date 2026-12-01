import LeanScript.Machine.Layertree.Path
import LeanScript.Machine.Layertree.ExitLeaf

/-!
  # From the `EXIT_1` leaf's meaning to the tree model

  `ExitAccepts` speaks of stack items; the machine of trees. This module
  relates the two for the depth-2 dense tree.

  * The witness's roots are the model's folds: `exitOldRoot_eq` (the leaf's
    node folded with the two siblings the witness names) and
    `exitNewRoot_eq` (the empty leaf folded with them).
  * `path_match`: equal folds on the same position, with 32-byte hashes on
    the tree's side, give equal accumulator and siblings (hashes and sum
    encodings), or a node collision.
  * `joinRecord_eq_serialize`: a record with the field sizes the script
    checks that equals a well-formed leaf's serialisation has that leaf's
    fields.
  * `lockTime_of_cltv`: a passing `OP_CHECKLOCKTIMEVERIFY` on a lock-time
    item that pads to the leaf's `evict_after` field satisfies
    `evict_after`, for a well-formed leaf.
  * `root2_hash_eq_empty`: a tree whose root hash is the empty tree's is
    empty, or a hash event (`NodeCollision`, `EmptyLeafHash`) occurred.

  Checked claims:
  * `exitOldRoot_eq`, `exitNewRoot_eq`, `path_match`,
    `joinRecord_eq_serialize`, `lockTime_of_cltv`, `root2_hash_eq_empty`,
    `emptyHash2_eq`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- The witness's position from its two direction items: `[]` is a left
child. -/
def posOf (d0 d1 : List UInt8) : Fin 4 :=
  ⟨(if d1 = [] then 0 else 2) + (if d0 = [] then 0 else 1), by split_ifs <;> decide⟩

/-- The low bit of the witness's position is its level-0 direction. -/
theorem lowBit_posOf (d0 d1 : List UInt8) : lowBit (posOf d0 d1) = decide (d0 ≠ []) := by
  unfold lowBit posOf; split_ifs <;> simp_all

/-- The high bit of the witness's position is its level-1 direction. -/
theorem highBit_posOf (d0 d1 : List UInt8) : highBit (posOf d0 d1) = decide (d1 ≠ []) := by
  unfold highBit posOf; split_ifs <;> simp_all

/-- The witness's leaf node. -/
def leafNodeOf (rec : List UInt8) (m : Nat) : Node := ⟨Sha256.sha256 (leafPrefix ++ rec), m⟩

/-- The old root the witness proves is the leaf's node folded with the
siblings the witness names, for sums below `2 ^ 31`. -/
theorem exitOldRoot_eq {rec : List UInt8} {m c0 c1 : Nat} {sh0 d0 sh1 d1 : List UInt8}
    (hm : m < 2 ^ 31) (hc0 : c0 < 2 ^ 31) (hmc : m + c0 < 2 ^ 31) (hc1 : c1 < 2 ^ 31) :
    exitOldRoot rec m c0 c1 sh0 d0 sh1 d1 =
      (up (decide (d1 ≠ [])) (up (decide (d0 ≠ [])) (leafNodeOf rec m) ⟨sh0, c0⟩)
        ⟨sh1, c1⟩).hash := by
  unfold exitOldRoot
  rw [enc9_encode hm, enc9_encode hc0, enc9_encode hmc, enc9_encode hc1]
  have h1 := levelHash_up d0 (leafNodeOf rec m) ⟨sh0, c0⟩
  simp only [leafNodeOf] at h1
  rw [h1]
  have h2 := levelHash_up d1 (up (decide (d0 ≠ [])) (leafNodeOf rec m) ⟨sh0, c0⟩) ⟨sh1, c1⟩
  simp only [up_sum, leafNodeOf] at h2
  rw [h2]
  rfl

/-- The new root is the empty leaf folded with the witness's siblings, for
sums below `2 ^ 31`. -/
theorem exitNewRoot_eq {c0 c1 : Nat} {sh0 d0 sh1 d1 : List UInt8} (hc0 : c0 < 2 ^ 31)
    (hc1 : c1 < 2 ^ 31) :
    exitNewRoot c0 c1 sh0 d0 sh1 d1 =
      (up (decide (d1 ≠ [])) (up (decide (d0 ≠ [])) Node.empty ⟨sh0, c0⟩) ⟨sh1, c1⟩).hash := by
  unfold exitNewRoot
  rw [enc9_encode (a := 0) (by norm_num), enc9_encode hc0, enc9_encode (a := 0 + c0) (by omega),
    enc9_encode hc1]
  have h1 := levelHash_up d0 Node.empty ⟨sh0, c0⟩
  simp only [Node.empty] at h1
  rw [h1]
  have h2 := levelHash_up d1 (up (decide (d0 ≠ [])) Node.empty ⟨sh0, c0⟩) ⟨sh1, c1⟩
  simp only [up_sum, Node.empty] at h2
  rw [h2]
  rfl

/-- Equal two-level folds on the same position, with a 32-byte accumulator
hash and 32-byte hashes on the tree's side: the accumulators and both
siblings agree in hash and sum encoding, or the node hash collides. -/
theorem path_match {b0 b1 : Bool} {n s0 s1 n' s0' s1' : Node} (hn : n.hash.length = 32)
    (hn' : n'.hash.length = 32) (hs0' : s0'.hash.length = 32) (hs1' : s1'.hash.length = 32)
    (h : (up b1 (up b0 n s0) s1).hash = (up b1 (up b0 n' s0') s1').hash) :
    NodeCollision ∨ (n.hash = n'.hash ∧ Node.enc64 n.sum = Node.enc64 n'.sum ∧
      s0.hash = s0'.hash ∧ Node.enc64 s0.sum = Node.enc64 s0'.sum ∧
      s1.hash = s1'.hash ∧ Node.enc64 s1.sum = Node.enc64 s1'.sum) := by
  rcases up_hash_inj (up_hash_length _ _ _) (up_hash_length _ _ _) hs1' h with hc | ⟨h1, -, h3, h4⟩
  · exact .inl hc
  rcases up_hash_inj hn hn' hs0' h1 with hc | ⟨g1, g2, g3, g4⟩
  · exact .inl hc
  exact .inr ⟨g1, g2, g3, g4, h3, h4⟩

/-- A record with the field sizes `midLeafJoin` checks that equals a
well-formed leaf's serialisation has that leaf's fields. -/
theorem joinRecord_eq_serialize {seq nonce ea evk ok ek a8 : List UInt8} {l : Leaf}
    (hwf : l.WellFormed) (ha8 : a8.length = 8) (hek : ek.length = 32) (hok : ok.length = 32)
    (hevk : evk.length = 32) (hea : ea.length = 4)
    (h : joinRecord seq nonce ea evk ok ek a8 = l.serialize) :
    a8 = Ext.le64 l.amount ∧ ek = l.exitKey ∧ ok = l.ownerKey ∧ evk = l.evictorKey ∧
      ea = le32 l.evictAfter := by
  obtain ⟨w1, w2, w3, -⟩ := hwf
  simp only [joinRecord, Leaf.serialize, List.append_assoc] at h
  obtain ⟨e1, h⟩ := List.append_inj h (by simp [ha8, Ext.le64])
  obtain ⟨e2, h⟩ := List.append_inj h (by rw [hek, w1])
  obtain ⟨e3, h⟩ := List.append_inj h (by rw [hok, w2])
  obtain ⟨e4, h⟩ := List.append_inj h (by rw [hevk, w3])
  obtain ⟨e5, -⟩ := List.append_inj h (by simp [hea, le32])
  exact ⟨e1, e2, e3, e4, e5⟩

/-- A script number that is non-negative reads as its little-endian value,
unless it is a negative zero: zero bytes followed by `0x80`. -/
theorem decode_nonneg {x : List UInt8} (h : 0 ≤ ScriptNum.decode x) :
    ScriptNum.decode x = natOfLE x ∨ ∃ low, (∀ b ∈ low, b = 0) ∧ x = low ++ [0x80] := by
  rcases List.eq_nil_or_concat x with rfl | ⟨low, last, rfl⟩
  · exact .inl rfl
  rw [List.concat_eq_append] at h ⊢
  rw [ScriptNum.decode_append_singleton] at h ⊢
  rw [natOfLE_append, natOfLE_eq_littleEndianValue]
  have hl := last.toNat_lt
  split_ifs at h ⊢ with hs
  · have hz : ScriptNum.littleEndianValue low + 256 ^ low.length * (last.toNat % 128) = 0 := by
      omega
    have h1 : ScriptNum.littleEndianValue low = 0 := by omega
    have h2 : last.toNat % 128 = 0 := by
      have : 0 < 256 ^ low.length := Nat.pow_pos (by norm_num)
      rcases Nat.eq_zero_or_pos (last.toNat % 128) with h0 | h0
      · exact h0
      · exfalso; have := Nat.mul_pos this h0; omega
    have h3 : last = 0x80 := by
      apply UInt8.toNat_inj.mp; simp only [UInt8.reduceToNat]; omega
    exact .inr ⟨low, (ScriptNum.littleEndianValue_eq_zero_iff low).mp h1, by rw [h3]⟩
  · left
    simp [natOfLE, Nat.mod_eq_of_lt (show last.toNat < 128 by omega)]

set_option linter.flexible false in
-- The negative-zero case is closed by `simp`-normalising the value equation.
/-- A passing `OP_CHECKLOCKTIMEVERIFY` (BIP65 active) on an item of at most
four bytes that pads to a well-formed leaf's `evict_after` field shows the
transaction satisfies `evict_after`. -/
theorem lockTime_of_cltv {c : Context} {ean : List UInt8} {l : Leaf} (hwf : l.WellFormed)
    (hflag : c.flags.checkLockTimeVerify = true) (hc : CltvPasses c ean) (hl : ean.length ≤ 4)
    (hpad : pad4 ean = le32 l.evictAfter) :
    c.checker.checkLockTime (l.evictAfter.toNat : Int) = true := by
  obtain ⟨n, hr, hn, hlock⟩ := hc hflag
  obtain ⟨-, -, hd⟩ := (ScriptNum.read_eq_some_iff _ _ _ _).mp hr
  have hval : natOfLE ean = l.evictAfter.toNat := by
    rw [← natOfLE_pad4, hpad, le32, natOfLE_digits]
    exact Nat.mod_eq_of_lt (by have := l.evictAfter.toNat_lt; simpa using this)
  obtain ⟨-, -, -, n7, n15, n23, n31⟩ := hwf
  rcases decode_nonneg (x := ean) (by rw [hd]; exact hn) with h | ⟨low, hz, rfl⟩
  · rw [hd, ← hval] at *
    rw [h] at hlock
    exact hlock
  · exfalso
    have hlow : natOfLE low = 0 := by
      rw [natOfLE_eq_littleEndianValue]
      exact (ScriptNum.littleEndianValue_eq_zero_iff low).mpr hz
    rw [natOfLE_append, hlow] at hval
    simp [natOfLE] at hval
    simp only [List.length_append, List.length_singleton] at hl
    have : low.length = 0 ∨ low.length = 1 ∨ low.length = 2 ∨ low.length = 3 := by omega
    rcases this with h0 | h0 | h0 | h0 <;> rw [h0] at hval <;> norm_num at hval <;> omega

/-- The empty depth-2 tree's hash is `E_2`. -/
theorem emptyHash2_eq : (Node.emptyAt 2).hash = emptyHash2 := by decide +kernel

/-- A tree whose root hash is the empty tree's is empty, or a node hash
collides, or a leaf record hashes to the empty leaf. -/
theorem root2_hash_eq_empty {u : Tree2} (h : (root2 u).hash = (Node.emptyAt 2).hash) :
    NodeCollision ∨ EmptyLeafHash ∨ isEmpty2 u := by
  have hE : Node.emptyAt 2 = Node.parent (Node.parent Node.empty Node.empty)
      (Node.parent Node.empty Node.empty) := rfl
  rw [hE, root2] at h
  have he : Node.empty.hash.length = 32 := by simp [Node.empty]
  have hp : ∀ a b : Node, (Node.parent a b).hash.length = 32 := fun _ _ => by
    simp [Node.parent, Sha256.sha256_length]
  rcases parent_hash_inj (hp _ _) (hp _ _) (hp _ _) h with hc | ⟨h1, -, h3, -⟩
  · exact .inl hc
  rcases parent_hash_inj (ofSlot_hash_length _) he he h1 with hc | ⟨g0, -, g1, -⟩
  · exact .inl hc
  rcases parent_hash_inj (ofSlot_hash_length _) he he h3 with hc | ⟨g2, -, g3, -⟩
  · exact .inl hc
  have key : ∀ o : Option Leaf, (Node.ofSlot o).hash = Node.empty.hash →
      EmptyLeafHash ∨ o = none := by
    intro o ho
    cases o with
    | none => exact .inr rfl
    | some l => exact .inl ⟨l.serialize, by simpa [Node.ofSlot, Node.ofLeaf, Node.empty] using ho⟩
  rcases key _ g0 with he0 | h0
  · exact .inr (.inl he0)
  rcases key _ g1 with he1 | h1'
  · exact .inr (.inl he1)
  rcases key _ g2 with he2 | h2
  · exact .inr (.inl he2)
  rcases key _ g3 with he3 | h3'
  · exact .inr (.inl he3)
  refine .inr (.inr fun q => ?_)
  fin_cases q
  · exact h0
  · exact h1'
  · exact h2
  · exact h3'

end LeanScript.Layertree
