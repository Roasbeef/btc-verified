import BtcLean.Script.Ext

/-!
  # A layertree leaf

  layertree's 116-byte leaf record (`tree/tree.go`, `Leaf.Serialize`):
  `le64 amount ‖ exit_key ‖ owner_key ‖ evictor_key ‖ le32 evict_after ‖
  le32 nonce ‖ le32 seq`.
-/

namespace LeanScript.Layertree

open BtcLean.Script.Ext

/-- A layertree leaf. -/
structure Leaf where
  /-- The amount, in satoshis. -/
  amount : UInt64
  /-- The x-only key the leaf exits to (`P2TR(exit_key)`, no tweak). -/
  exitKey : List UInt8
  /-- The owner's x-only key. -/
  ownerKey : List UInt8
  /-- The evictor's x-only key. -/
  evictorKey : List UInt8
  /-- The height after which the evictor may remove the leaf. -/
  evictAfter : UInt32
  /-- The leaf's nonce. -/
  nonce : UInt32
  /-- The leaf's sequence number. -/
  seq : UInt32
  deriving DecidableEq

/-- Four little-endian bytes. -/
def le32 (x : UInt32) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat (x.toNat / 256 ^ i)

namespace Leaf

/-- The leaf's keys are x-only keys of 32 bytes, so its record has 116
bytes and its fields can be read back; and its `evict_after` is none of
`2 ^ 7`, `2 ^ 15`, `2 ^ 23`, `2 ^ 31`, whose four little-endian bytes are
the padding of a script number `0x80`, `0x0080`, … that reads as zero. -/
def WellFormed (l : Leaf) : Prop :=
  l.exitKey.length = 32 ∧ l.ownerKey.length = 32 ∧ l.evictorKey.length = 32 ∧
    l.evictAfter.toNat ≠ 2 ^ 7 ∧ l.evictAfter.toNat ≠ 2 ^ 15 ∧ l.evictAfter.toNat ≠ 2 ^ 23 ∧
    l.evictAfter.toNat ≠ 2 ^ 31

/-- The 116-byte record. -/
def serialize (l : Leaf) : List UInt8 :=
  BtcLean.Script.Ext.le64 l.amount ++ l.exitKey ++ l.ownerKey ++ l.evictorKey ++
    le32 l.evictAfter ++ le32 l.nonce ++ le32 l.seq

end Leaf

end LeanScript.Layertree
