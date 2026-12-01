import LeanScript.Machine.Machine
import LeanScript.Machine.Layertree.Node

/-!
  # The dense depth-2 tree and its `EXIT_1` transition

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  The state of a dense depth-2 layertree output is its four positions, each
  a leaf or empty; its commitment (BIP 443's data) is the root hash and its
  value the root sum. `EXIT_1` with argument `(p, evict)` removes the leaf at
  position `p` and pays its exact amount to `P2TR(exit_key)` at output 1;
  it is guarded by the owner's signature, or (evict branch) the evictor's
  signature and a lock time of at least `evict_after`. When the tree becomes
  empty the transition is terminal (layertree's `FINAL`: output 0 is not
  checked); otherwise output 0 must encode the tree with the position
  emptied.

  The machine's states are well-formed trees (`WellFormed2`: every leaf's
  keys have 32 bytes), so that a leaf's record determines its fields.

  Checked claims:
  * `wellFormed2_remove`: emptying a position keeps a tree well formed.
  * `exit_conservation`: an exit removes exactly the leaf's amount from the
    tree's value: the next state's value plus the payout is the old value,
    and a terminal exit pays out the whole tree.
  * `total2_remove_le`, `reachable_total`: along the machine's own steps
    the tree's total never grows.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- A dense depth-2 tree: four positions. -/
abbrev Tree2 := Fin 4 → Option Leaf

/-- The root node of a depth-2 tree. -/
def root2 (t : Tree2) : Node :=
  Node.parent (Node.parent (Node.ofSlot (t 0)) (Node.ofSlot (t 1)))
    (Node.parent (Node.ofSlot (t 2)) (Node.ofSlot (t 3)))

/-- The tree's total. -/
def total2 (t : Tree2) : Nat := (root2 t).sum

/-- The tree with position `p` emptied. -/
def remove (t : Tree2) (p : Fin 4) : Tree2 := fun q => if q = p then none else t q

/-- Whether every position is empty. -/
def isEmpty2 (t : Tree2) : Prop := ∀ q, t q = none

instance instDecidableIsEmpty2 (t : Tree2) : Decidable (isEmpty2 t) :=
  inferInstanceAs (Decidable (∀ q, t q = none))

/-- A P2TR output paying an amount to an x-only key, if the script fits. -/
def payout (amount : UInt64) (key : List UInt8) : TxOut :=
  ⟨amount, ⟨⟨(p2trScript key).take (2 ^ 64 - 1), by simp⟩⟩⟩

/-- Every leaf of the tree is well formed (32-byte keys). -/
def WellFormed2 (t : Tree2) : Prop := ∀ q l, t q = some l → l.WellFormed

/-- Emptying a position keeps a tree well formed. -/
theorem wellFormed2_remove {t : Tree2} (h : WellFormed2 t) (p : Fin 4) :
    WellFormed2 (remove t p) := by
  intro q l hq
  unfold remove at hq
  split_ifs at hq
  exact h q l hq

/-- The dense depth-2 tree with only `EXIT_1` (layertree's taptree
`{EXIT_1}`), as a machine over well-formed trees. -/
def exitMachine : Machine where
  State := {t : Tree2 // WellFormed2 t}
  Label := Unit
  Arg _ := Fin 4 × Bool
  Guard _ t a offer := ∃ l, t.1 a.1 = some l ∧
    (if a.2 then offer.signed l.evictorKey ∧ offer.absolute l.evictAfter.toNat
     else offer.signed l.ownerKey)
  next _ t a := if isEmpty2 (remove t.1 a.1) then none
    else some ⟨remove t.1 a.1, wellFormed2_remove t.2 a.1⟩
  outs _ t a := match t.1 a.1 with
    | some l => [(1, payout l.amount l.exitKey)]
    | none => []
  value t := UInt64.ofNat (total2 t.1)
  commit t := (root2 t.1).hash

private theorem slot_remove (t : Tree2) (p q : Fin 4) :
    (Node.ofSlot (remove t p q)).sum + (if q = p then (Node.ofSlot (t q)).sum else 0) =
      (Node.ofSlot (t q)).sum := by
  unfold remove; split_ifs <;> simp [Node.ofSlot, Node.empty]

private theorem total2_eq (t : Tree2) :
    total2 t = (Node.ofSlot (t 0)).sum + (Node.ofSlot (t 1)).sum + (Node.ofSlot (t 2)).sum +
      (Node.ofSlot (t 3)).sum := by
  simp [total2, root2]; omega

/-- **Value conservation of `EXIT_1`.** Removing a leaf takes exactly its
amount out of the tree's total. -/
theorem exit_conservation (t : Tree2) (p : Fin 4) (l : Leaf) (h : t p = some l) :
    total2 (remove t p) + l.amount.toNat = total2 t := by
  have h0 := slot_remove t p 0; have h1 := slot_remove t p 1
  have h2 := slot_remove t p 2; have h3 := slot_remove t p 3
  rw [total2_eq, total2_eq]
  fin_cases p <;> simp_all [Node.ofSlot, Node.ofLeaf] <;> omega

/-- The emptied tree's total is at most the tree's. -/
theorem total2_remove_le (t : Tree2) (p : Fin 4) : total2 (remove t p) ≤ total2 t := by
  cases h : t p with
  | none =>
    have : remove t p = t := by
      funext q; unfold remove; split_ifs with hq <;> simp [hq, h]
    rw [this]
  | some l => have := exit_conservation t p l h; omega

/-- Along the machine's own steps the total only decreases. -/
theorem reachable_total {t₀ t : exitMachine.State} (h : exitMachine.Reachable t₀ t) :
    total2 t.1 ≤ total2 t₀.1 :=
  Machine.reachable_inv (M := exitMachine) (fun t => total2 t.1 ≤ total2 t₀.1) le_rfl
    (fun s s' hs ⟨_, a, _, _, hn⟩ => by
      rcases hn with hn | ⟨j, hj⟩
      · simp only [exitMachine] at hn
        split_ifs at hn
        cases hn
        exact (total2_remove_le s.1 a.1).trans hs
      · cases hj) h

end LeanScript.Layertree
