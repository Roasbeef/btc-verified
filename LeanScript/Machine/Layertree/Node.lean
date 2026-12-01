import LeanScript.Machine.Layertree.Leaf
import LeanScript.Machine.Layertree.Script

/-!
  # Merkle-sum nodes

  A node of layertree's tree is a 32-byte hash and a sum (`tree/tree.go`,
  `Node`). The empty leaf `E_0` is 32 zero bytes with sum 0; a leaf's node
  is `H_leaf(record)` with the leaf's amount; a parent is
  `H_node(lh ‖ enc64 ls ‖ rh ‖ enc64 rs)` with sum `ls + rs`, where
  `enc64 n = le64 n ‖ 0x01` and each tagged hash is SHA-256 of the tag
  prefix (`Script.leafPrefix`, `nodePrefix`) and the message.

  Checked claims:
  * `parent_sum`: a parent's sum is its children's.
  * `emptyAt_hash_length`: the empty subtree's hash has 32 bytes.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script.Ext

/-- A Merkle-sum node. -/
structure Node where
  /-- The node hash. -/
  hash : List UInt8
  /-- The sum of the amounts below. -/
  sum : Nat
  deriving DecidableEq

namespace Node

/-- `enc64 n = le64 n ‖ 0x01`. -/
def enc64 (n : Nat) : List UInt8 := BtcLean.Script.Ext.le64 (UInt64.ofNat n) ++ [1]

/-- The empty leaf `E_0`. -/
def empty : Node := ⟨List.replicate 32 0, 0⟩

/-- A leaf's node. -/
def ofLeaf (l : Leaf) : Node := ⟨Sha256.sha256 (leafPrefix ++ l.serialize), l.amount.toNat⟩

/-- A position's node: the leaf's, or `E_0`. -/
def ofSlot : Option Leaf → Node
  | some l => ofLeaf l
  | none => empty

/-- The parent of two nodes. -/
def parent (l r : Node) : Node :=
  ⟨Sha256.sha256 (nodePrefix ++ l.hash ++ enc64 l.sum ++ r.hash ++ enc64 r.sum), l.sum + r.sum⟩

/-- The empty subtree `E_h`. -/
def emptyAt : Nat → Node
  | 0 => empty
  | h + 1 => parent (emptyAt h) (emptyAt h)

/-- A parent's sum is its children's. -/
@[simp] theorem parent_sum (l r : Node) : (parent l r).sum = l.sum + r.sum := rfl

/-- The empty subtree's hash has 32 bytes. -/
theorem emptyAt_hash_length (d : Nat) : (emptyAt d).hash.length = 32 := by
  cases d <;> simp [emptyAt, empty, parent, Sha256.sha256_length]

end Node

end LeanScript.Layertree
