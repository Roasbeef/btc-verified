import LeanScript.Machine.Layertree.Path

/-!
  # A tree position: empty, a leaf, or an opaque node

  A position of layertree's dense tree is empty (the empty leaf `E_0`),
  holds a leaf whose record is known, or holds an opaque node known only by
  its hash and sum. The last is what `JOIN_0` inserts: the script checks
  the new node's hash and sum, not a leaf record.

  Checked claims:
  * `toNode_hash_length`: a well-formed position's node hash has 32 bytes.
  * `toNode_ofOption`: a position given as an optional leaf has that
    leaf's node.
-/

namespace LeanScript.Layertree

open BtcLean

/-- A tree position. -/
inductive Slot where
  /-- No leaf: the empty leaf `E_0`. -/
  | empty : Slot
  /-- A leaf whose record is known. -/
  | leaf (l : Leaf) : Slot
  /-- An opaque node, known by its hash and sum. -/
  | node (n : Node) : Slot

namespace Slot

/-- A position's node. -/
def toNode : Slot → Node
  | empty => Node.empty
  | leaf l => Node.ofLeaf l
  | node n => n

/-- A position given as an optional leaf. -/
def ofOption : Option Leaf → Slot
  | some l => leaf l
  | none => empty

/-- A position is well formed: its leaf is well formed, or its opaque node's
hash has 32 bytes. -/
def WellFormed : Slot → Prop
  | empty => True
  | leaf l => l.WellFormed
  | node n => n.hash.length = 32

/-- A well-formed position's node hash has 32 bytes. -/
theorem toNode_hash_length {s : Slot} (h : s.WellFormed) : s.toNode.hash.length = 32 := by
  cases s with
  | empty => simp [toNode, Node.empty]
  | leaf l => simp [toNode, Node.ofLeaf, Sha256.sha256_length]
  | node n => exact h

/-- A position given as an optional leaf has that leaf's node. -/
theorem toNode_ofOption (o : Option Leaf) : (ofOption o).toNode = Node.ofSlot o := by
  cases o <;> rfl

end Slot

end LeanScript.Layertree
