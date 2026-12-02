import LeanScript

/-!
  # The `machine` and `compiled` blocks

  Checks that the `machine` block elaborates to the hand-written machines:

  * the counter of `LeanScript/Machine/Examples/Counter.lean` is defined by
    the block, and its fields restate the hand-written ones there;
  * layertree's depth-`d` tree coin written as a block, `treeCoin`, has the
    guard, next state and outputs of `layertreeMachineD` transition by
    transition (`Iff.rfl` and `rfl`), and its `compiled` block has the same
    leaves and Merkle root as `layertreeCompiledD`;
  * `#explain` prints both blocks as text.

  Every machine example in the book is copied from this file or from
  `Counter.lean`.
-/

open BtcLean BtcLean.Script _root_.LeanScript _root_.LeanScript.Layertree

namespace Tests.LeanScriptMachineSurface

set_option linter.hashCommand false

/-! ## The counter -/

/--
info: state: (count : Nat) (amount : UInt64)
value: amount
commit: counterCommit (count, amount)
bump [external script]: key signs; count + 1 < 2 ^ 31; next (count + 1, amount)
-/
#guard_msgs in
#explain Machine.Examples.counterMachine

/--
info: key: unspendable, tweaked by the state's commitment (BIP 443)
leaf bump: counterLeaf key hk
-/
#guard_msgs in
#explain Machine.Examples.counterLeaves

/-! ## layertree's tree coin -/

/-- layertree's depth-`d` tree coin with `EXIT_1` and `JOIN_0`, as a block. -/
machine treeCoin (d : Nat) (key : List UInt8) where
  state (t : {t : Nat → Slot // WellFormedD d t})
  value := UInt64.ofNat (totalD d t.1)
  commit := (rootD d t.1).hash
  | exit (pos : Fin (2 ^ d)) (evict : Bool) =>
      requires ∃ l, t.1 pos = .leaf l ∧
        if evict then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat
        else offer.signed l.ownerKey
      outs (match t.1 pos with
        | .leaf l => [(1, payout l.amount l.exitKey)]
        | _ => [])
      next? nextTree d ⟨removeD t.1 pos, wellFormedD_remove t.2 pos⟩
      script external
  | join (pos : Fin (2 ^ d)) (node : Node) =>
      requires sig key, (t.1 pos).toNode.hash = Node.empty.hash, node.hash.length = 32,
        node.sum < 2 ^ 31
      next? joinNext d t (pos, node)
      script external

/-- The program leaves of the tree coin's transitions. -/
compiled treeCoinLeaves (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32)
    for treeCoin d key where
  | exit => exitLeafD d hd
  | join => joinLeafD d 0 hd key hk

section

variable (d : Nat) (key : List UInt8) (t : (layertreeMachineD d key).State) (offer : Offer)

-- The block's state, value and commitment are the hand-written ones.
example : (treeCoin d key).State = (layertreeMachineD d key).State := rfl
example : (treeCoin d key).value t = (layertreeMachineD d key).value t := rfl
example : (treeCoin d key).commit t = (layertreeMachineD d key).commit t := rfl

-- `exit` is `EXIT_1`: the same guard, next state and outputs.
example (a : Fin (2 ^ d) × Bool) :
    (treeCoin d key).Guard treeCoin.Label.exit t a offer ↔
      (layertreeMachineD d key).Guard LayerOp.exit t a offer :=
  Iff.rfl
example (a : Fin (2 ^ d) × Bool) :
    (treeCoin d key).next treeCoin.Label.exit t a =
      (layertreeMachineD d key).next LayerOp.exit t a := rfl
example (a : Fin (2 ^ d) × Bool) :
    (treeCoin d key).outs treeCoin.Label.exit t a =
      (layertreeMachineD d key).outs LayerOp.exit t a := rfl

-- `join` is `JOIN_0`.
example (a : Fin (2 ^ d) × Node) :
    (treeCoin d key).Guard treeCoin.Label.join t a offer ↔
      (layertreeMachineD d key).Guard LayerOp.join t a offer :=
  Iff.rfl
example (a : Fin (2 ^ d) × Node) :
    (treeCoin d key).next treeCoin.Label.join t a =
      (layertreeMachineD d key).next LayerOp.join t a := rfl
example (a : Fin (2 ^ d) × Node) :
    (treeCoin d key).outs treeCoin.Label.join t a =
      (layertreeMachineD d key).outs LayerOp.join t a := rfl

-- The `compiled` block has the hand-written leaves and Merkle root.
example (hd : d ≤ 100) (hk : key.length = 32) :
    treeCoinLeaves.leaf d hd key hk treeCoin.Label.exit = layertreeLeaf d hd key hk .exit := rfl
example (hd : d ≤ 100) (hk : key.length = 32) :
    treeCoinLeaves.leaf d hd key hk treeCoin.Label.join = layertreeLeaf d hd key hk .join := rfl
example (hd : d ≤ 100) (hk : key.length = 32) :
    treeCoinLeaves.tree.root (fun ℓ => (treeCoinLeaves.leaf d hd key hk ℓ).key) =
      layertreeRootD d hd key hk := rfl

end

/--
info: state: (t : {t : Nat → Slot // WellFormedD d t})
value: UInt64.ofNat (totalD d t.1)
commit: (rootD d t.1).hash
exit (pos : Fin (2 ^ d)) (evict : Bool) [external script]: ∃ l, t.1 pos = .leaf l ∧ if evict then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat else offer.signed l.ownerKey; requires the outputs (match t.1 pos with | .leaf l => [(1, payout l.amount l.exitKey)] | _ => []); next nextTree d ⟨removeD t.1 pos, wellFormedD_remove t.2 pos⟩, if any (else the coin ends)
join (pos : Fin (2 ^ d)) (node : Node) [external script]: key signs; (t.1 pos).toNode.hash = Node.empty.hash; node.hash.length = 32; node.sum < 2 ^ 31; next joinNext d t (pos, node), if any (else the coin ends)
-/
#guard_msgs in
#explain treeCoin

/--
info: key: unspendable, tweaked by the state's commitment (BIP 443)
leaf exit: exitLeafD d hd
leaf join: joinLeafD d 0 hd key hk
-/
#guard_msgs in
#explain treeCoinLeaves

end Tests.LeanScriptMachineSurface
