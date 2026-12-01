import LeanScript.Machine.Layertree.JoinCompiled
import LeanScript.Machine.Layertree.LayerOp

/-!
  # layertree's tree coin with `EXIT_1` and `JOIN_0`, compiled

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `layertreeMachineD d key` is the depth-`d` tree coin with two transitions
  (`LayerOp`): `EXIT_1` (as `exitMachineD d`) and `JOIN_0` (`JoinGuard`,
  `joinNext`, guarded by a signature of the operator key `key`). Its states
  are well-formed trees whose positions may hold opaque nodes; a coin of a
  tree carries its total and commits to its root hash.
  `layertreeCompiledD d hd key hk` compiles it to the taptree
  `{EXIT_1, JOIN_0}` (`d ≤ 100`, a 32-byte key), discharging each label's
  obligations with the per-leaf theorems, and `layertree_lineageD` is the
  chain-level corollary: across any mix of joins and exits, the last coin
  encodes a reachable tree and its value is that tree's total, or some step
  made a terminal transition or exhibits one of the named events.

  Checked claims:
  * `layertreeCompiledD`, `layertree_refinementD`, `layertree_lineageD`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Ext LeanScript

/-- The arguments of each transition: a position and the evict flag for an
exit; a position and the joined node for a join. -/
def LayerOp.Arg (d : Nat) : LayerOp → Type
  | .exit => Fin (2 ^ d) × Bool
  | .join => Fin (2 ^ d) × Node

/-- The depth-`d` tree coin with `EXIT_1` and `JOIN_0` (operator key
`key`). -/
def layertreeMachineD (d : Nat) (key : List UInt8) : Machine where
  State := {t : Nat → Slot // WellFormedD d t}
  Label := LayerOp
  Arg := LayerOp.Arg d
  Guard ℓ t a offer := match ℓ, a with
    | .exit, a => (exitMachineD d).Guard () t a offer
    | .join, a => JoinGuard key t a offer
  next ℓ t a := match ℓ, a with
    | .exit, a => (exitMachineD d).next () t a
    | .join, a => joinNext d t a
  outs ℓ t a := match ℓ, a with
    | .exit, a => (exitMachineD d).outs () t a
    | .join, _ => []
  value t := UInt64.ofNat (totalD d t.1)
  commit t := (rootD d t.1).hash

/-- The combined taptree. -/
def layertreeTree : TapTree LayerOp := .branch (.leaf .exit) (.leaf .join)

/-- The leaf of each label. -/
def layertreeLeaf (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32) :
    LayerOp → XLeafSpec ExtOpcodes.layertree
  | .exit => exitLeafD d hd
  | .join => joinLeafD d 0 hd key hk

/-- The combined taptree's Merkle root. -/
def layertreeRootD (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32) :
    List UInt8 :=
  layertreeTree.root fun ℓ => (layertreeLeaf d hd key hk ℓ).key

/-- The named events of each label under the combined root. -/
def LayertreeCollisionD (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32) :
    LayerOp → (Nat → Slot) → Prop
  | .exit, t => ExitCollisionD (layertreeRootD d hd key hk) d t
  | .join, t => JoinCollisionD (layertreeRootD d hd key hk) d t

/-- **layertree's tree coin with `EXIT_1` and `JOIN_0`, compiled** (`d ≤ 100`,
a 32-byte operator key). -/
def layertreeCompiledD (d : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32) :
    Compiled ExtOpcodes.layertree (layertreeMachineD d key) where
  leaf := layertreeLeaf d hd key hk
  tree := layertreeTree
  depth_le := by simp [layertreeTree, TapTree.depth]
  Collision ℓ s _ _ := LayertreeCollisionD d hd key hk ℓ s.1
  witness ℓ s a ctx signer := match ℓ, a with
    | .exit, a => exitWitnessD d s.1 a ctx signer
    | .join, a => joinWitnessD d key s.1 a ctx signer
  Authorised ℓ s a ctx signer := match ℓ, a with
    | .exit, a => ExitAuthorisedD d s.1 a ctx signer
    | .join, a => JoinAuthorisedD d key s.1 a ctx signer
  log ℓ s a ctx := match ℓ, a with
    | .exit, a => exitLogD d s.1 a.1 ctx
    | .join, a => joinLogD d s.1 a ctx
  refines := by
    intro ℓ _ s _ _ _ _ _ _ _ _ hpre hcoin henc _ hacc _
    cases ℓ with
    | exit => exact exit_refinesD s.2 hpre hcoin henc.1 hacc
    | join =>
      rcases join_refinesD hk s.2 hcoin henc.1 hacc with ⟨a, hg, hn⟩ | hc
      · exact .inl ⟨a, hg, hn, ⟨fun _ h => by simp [layertreeMachineD] at h,
          fun _ h => by cases h⟩⟩
      · exact .inr hc
  complete := by
    intro ℓ _ s a _ _ _ _ _ _ hcoin henc _ hreal hauth
    cases ℓ with
    | exit => exact exit_complete_machineD s.2 hcoin henc hreal hauth
    | join => exact join_complete_machineD hk s.2 hcoin henc hreal.1 hauth

/-- Each label's precondition holds when BIP65 is active. -/
theorem layertreeLeaf_pre {d : Nat} (hd : d ≤ 100) {key : List UInt8} (hk : key.length = 32)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true) (ℓ : LayerOp) :
    (layertreeLeaf d hd key hk ℓ).Pre flags := by
  cases ℓ
  · exact hcltv
  · trivial

/-- **Refinement for the combined tree coin.** `Compiled.refinement` for
`layertreeCompiledD d hd key hk`. -/
theorem layertree_refinementD {d : Nat} (hd : d ≤ 100) {key : List UInt8}
    (hk : key.length = 32) {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hcltv : flags.checkLockTimeVerify = true)
    {coins : List Coin} {tx : Tx} {i : Nat} {coin : Coin} {s : (layertreeMachineD d key).State}
    (hlen : coins.length = tx.body.inputs.val.length) (hcoin : coins[i]? = some coin)
    (henc : (layertreeMachineD d key).Encodes (layertreeCompiledD d hd key hk).merkleRoot
      coin.output s)
    (hok : xTxCheck flags ExtOpcodes.layertree coins tx = true)
    (hkey : NoKeyPathSpend ⟨coins.map Coin.output, i, tx⟩ (tx.inputWitness i)
      (coin.output.scriptPubKey.code.val.drop 2)) :
    (layertreeCompiledD d hd key hk).Transition s ⟨coins.map Coin.output, i, tx⟩
        (tx.inputWitness i) ∨
      (layertreeCompiledD d hd key hk).SpendCollision s ⟨coins.map Coin.output, i, tx⟩
        (tx.inputWitness i) :=
  (layertreeCompiledD d hd key hk).refinement hwitness htaproot
    (fun ℓ _ => layertreeLeaf_pre hd hk hcltv ℓ) hlen hcoin henc hok hkey

/-- **The chain-level corollary for the combined tree coin.** Along any
chain of accepted spends (joins and exits in any order) from a coin
encoding well-formed tree `t₀`, the last coin encodes a tree reachable
from `t₀` by the machine's joins and exits and its value is that tree's
total (as a 64-bit amount), or some step made a terminal transition from a
reachable tree or exhibits one of the named events. -/
theorem layertree_lineageD {d : Nat} (hd : d ≤ 100) {key : List UInt8} (hk : key.length = 32)
    {flags : Flags} (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hcltv : flags.checkLockTimeVerify = true) {t₀ : (layertreeMachineD d key).State}
    {steps : List SpendStep} {c c' : TxOut}
    (henc : (layertreeMachineD d key).Encodes (layertreeCompiledD d hd key hk).merkleRoot c t₀)
    (hch : Chain ExtOpcodes.layertree flags c steps c') :
    (∃ t : (layertreeMachineD d key).State, (layertreeMachineD d key).Reachable t₀ t ∧
        c'.value = UInt64.ofNat (totalD d t.1) ∧
        (layertreeMachineD d key).Encodes (layertreeCompiledD d hd key hk).merkleRoot c' t) ∨
      (layertreeCompiledD d hd key hk).Escape t₀ steps := by
  rcases (layertreeCompiledD d hd key hk).lineage hwitness htaproot
    (fun ℓ _ => layertreeLeaf_pre hd hk hcltv ℓ) Relation.ReflTransGen.refl henc hch with
    ⟨t, hr, he⟩ | h
  · exact .inl ⟨t, hr, he.2, he⟩
  · exact .inr h

end LeanScript.Layertree
