import LeanScript.Offer
import BtcLean.Script.Ext

/-!
  # Protocols as state machines

  Layer (c) describes a covenant protocol abstractly, before any script:
  a `Machine` is a type of states, a type of transition labels, and for
  each label an argument type, a guard, the next state, the outputs the
  transition requires, plus each state's value (the amount its coin
  carries) and its commitment (the data a coin of that state commits to,
  BIP 443's `OP_CHECKCONTRACTVERIFY` data, such as a Merkle root).

  * `Guard ℓ s a offer`: transition `ℓ` with argument `a` is allowed from
    `s` for a spend offering `offer` (`Offer`: which keys signed, which
    absolute and relative lock times the transaction satisfies).
  * `next ℓ s a`: the next state, or `none` for a terminal transition,
    after which output 0 is not constrained.
  * `outs ℓ s a`: outputs the transaction must have, by index (payouts).

  A coin `Encodes` a state under a script-tree Merkle root `m` when its
  scriptPubKey is `ccvSpk (commit s) m` (`P2TR` of the NUMS point tweaked
  by the commitment with BIP 443's data tweak and then by `m` with BIP341's
  tweak; for an empty commitment, the NUMS point tweaked by `m`) and its
  value is the state's. A transaction `Realises` a transition when output
  0 encodes the next state (unless terminal) and the required outputs are
  present. `Step` and `Reachable` are the machine's own transition
  relation and its reflexive-transitive closure.

  Checked claims:
  * `reachable_inv`: an invariant preserved by every step holds of every
    reachable state.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- An abstract protocol: states, labelled transitions with arguments,
guards over the spend's offer, next states, required outputs, values and
commitments. -/
structure Machine where
  /-- The protocol states. -/
  State : Type
  /-- The transition labels. -/
  Label : Type
  /-- The argument a transition takes (e.g. which leaf exits). -/
  Arg : Label → Type
  /-- Whether a transition is allowed from a state, with an argument, for a
  spend making an offer. -/
  Guard : (ℓ : Label) → State → Arg ℓ → Offer → Prop
  /-- The next state, or `none` for a terminal transition. -/
  next : (ℓ : Label) → State → Arg ℓ → Option State
  /-- The outputs a transition requires, by output index. -/
  outs : (ℓ : Label) → State → Arg ℓ → List (Nat × TxOut)
  /-- The amount a coin of the state carries. -/
  value : State → UInt64
  /-- The data a coin of the state commits to. -/
  commit : State → List UInt8

namespace Machine

variable (M : Machine)

/-- A coin encodes a state under a script-tree Merkle root: its
scriptPubKey is the state's `ccvSpk` and its value the state's. -/
def Encodes (m : List UInt8) (c : TxOut) (s : M.State) : Prop :=
  ccvSpk (M.commit s) m = some c.scriptPubKey.code.val ∧ c.value = M.value s

/-- A transaction's outputs realise a transition: output 0 encodes the next
state unless the transition is terminal, and every required output is
present at its index. -/
def Realises (m : List UInt8) (ℓ : M.Label) (s : M.State) (a : M.Arg ℓ)
    (outputs : List TxOut) : Prop :=
  (∀ s', M.next ℓ s a = some s' → ∃ o, outputs[0]? = some o ∧ M.Encodes m o s') ∧
    ∀ jo ∈ M.outs ℓ s a, outputs[jo.1]? = some jo.2

/-- One step of the machine: some guarded, non-terminal transition. -/
def Step (s s' : M.State) : Prop :=
  ∃ ℓ a offer, M.Guard ℓ s a offer ∧ M.next ℓ s a = some s'

/-- States reachable by steps. -/
def Reachable : M.State → M.State → Prop := Relation.ReflTransGen M.Step

/-- A guarded terminal transition exists from the state. -/
def CanTerminate (s : M.State) : Prop :=
  ∃ ℓ a offer, M.Guard ℓ s a offer ∧ M.next ℓ s a = none

variable {M}

/-- An invariant that holds of a state and is preserved by every step holds
of every state reachable from it. -/
theorem reachable_inv (Inv : M.State → Prop) {s₀ s : M.State} (h₀ : Inv s₀)
    (hstep : ∀ s s', Inv s → M.Step s s' → Inv s') (h : M.Reachable s₀ s) : Inv s := by
  induction h with
  | refl => exact h₀
  | tail _ hs ih => exact hstep _ _ ih hs

/-- A guarded non-terminal transition from a reachable state reaches its
next state. -/
theorem Reachable.step {s₀ s s' : M.State} (h : M.Reachable s₀ s) (hs : M.Step s s') :
    M.Reachable s₀ s' := Relation.ReflTransGen.tail h hs

end Machine

end LeanScript
