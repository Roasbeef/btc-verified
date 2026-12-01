import LeanScript.Machine.Refinement
import LeanScript.Machine.SpendStep

/-!
  # Lineages of protocol coins

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  `Chain ops flags c steps c'` says that `steps` is a chain of transactions
  from the protocol coin `c` to the coin `c'`: each step's input spends the
  current coin, the transaction passes the extended transaction check, the
  input's witness is not a key-path spend, the coins are the
  transaction's inputs', and the next coin is the transaction's output 0.

  **The lineage theorem** (`Compiled.lineage`). From a coin encoding
  `s₀`, along any such chain, the last coin encodes a state reachable from
  `s₀` in the abstract machine; or some step of the chain spent a reachable
  state through a terminal transition (after which output 0 is no longer a
  protocol coin); or some step exhibits a collision (`SpendCollision`) for
  a reachable state that its spent coin encodes. Every disjunct is pinned
  to the chain's own transactions.

  **Invariant transfer** (`Compiled.lineage_inv`): an invariant of the
  abstract machine (true of `s₀`, preserved by every step) holds of the
  state the last coin encodes, with the same two escape disjuncts.

  Checked claims:
  * `Compiled.lineage`, `Compiled.lineage_inv`.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Ext

/-- A chain of spends from a protocol coin to a coin: each step spends the
current coin at its input, passes the extended transaction check with
coins matching its inputs, is not a key-path spend, and leads to its
output 0. -/
def Chain (ops : ExtOpcodes) (flags : Flags) : TxOut → List SpendStep → TxOut → Prop
  | c, [], c' => c' = c
  | c, st :: rest, c' =>
    (∃ coin, st.coins[st.index]? = some coin ∧ coin.output = c) ∧
    st.coins.length = st.tx.body.inputs.val.length ∧
    xTxCheck flags ops st.coins st.tx = true ∧
    NoKeyPathSpend st.context st.witness (c.scriptPubKey.code.val.drop 2) ∧
    ∃ c₁, st.tx.body.outputs.val[0]? = some c₁ ∧ Chain ops flags c₁ rest c'

namespace Compiled

variable {ops : ExtOpcodes} {M : Machine} (C : Compiled ops M)

/-- Some step of a chain spent a reachable state's coin through a terminal
transition, or exhibits a collision for a reachable state its coin
encodes. -/
def Escape (s₀ : M.State) (steps : List SpendStep) : Prop :=
  ∃ st ∈ steps, ∃ s, M.Reachable s₀ s ∧
    (∃ coin, st.coins[st.index]? = some coin ∧ M.Encodes C.merkleRoot coin.output s) ∧
    ((∃ ℓ ∈ C.tree.leaves, ∃ a offer, M.Guard ℓ s a offer ∧ M.next ℓ s a = none) ∨
      C.SpendCollision s st.context st.witness)

/-- **The lineage theorem.** Along any chain of spends from a coin encoding
`s₀` (WITNESS and TAPROOT active, every leaf's flag precondition), the last
coin encodes a state reachable from `s₀`, or some step of the chain made a
terminal transition from a reachable state or exhibits a collision. -/
theorem lineage {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ ℓ ∈ C.tree.leaves, (C.leaf ℓ).Pre flags) :
    ∀ {steps : List SpendStep} {s₀ s : M.State} {c c' : TxOut}, M.Reachable s₀ s →
      M.Encodes C.merkleRoot c s → Chain ops flags c steps c' →
      (∃ s', M.Reachable s₀ s' ∧ M.Encodes C.merkleRoot c' s') ∨ C.Escape s₀ steps
  | [], _, s, _, _, hr, henc, hch => .inl ⟨s, hr, by rw [hch]; exact henc⟩
  | st :: rest, s₀, s, c, c', hr, henc, hch => by
    obtain ⟨⟨coin, hcoin, rfl⟩, hlen, hok, hkey, c₁, hout, hrest⟩ := hch
    rcases C.refinement hwitness htaproot hpre hlen hcoin henc hok hkey with
      ⟨ℓ, hℓ, stack, control, hs, a, hg, hnext, -⟩ | hcol
    · cases hn : M.next ℓ s a with
      | none =>
        exact .inr ⟨st, by simp, s, hr, ⟨coin, hcoin, henc⟩, .inl ⟨ℓ, hℓ, a, _, hg, hn⟩⟩
      | some s' =>
        obtain ⟨o, ho, henc'⟩ := hnext s' hn
        have ho' : o = c₁ := by
          change st.tx.body.outputs.val[0]? = some o at ho
          rw [hout] at ho; exact (Option.some.inj ho).symm
        subst ho'
        rcases lineage hwitness htaproot hpre (hr.step ⟨ℓ, a, _, hg, hn⟩) henc' hrest with
          h | ⟨st', hst', h⟩
        · exact .inl h
        · exact .inr ⟨st', by simp [hst'], h⟩
    · exact .inr ⟨st, by simp, s, hr, ⟨coin, hcoin, henc⟩, .inr hcol⟩

/-- **Invariant transfer.** If an invariant holds of `s₀` and every step of
the abstract machine preserves it, then along any chain of spends from a
coin encoding `s₀` the last coin encodes a state satisfying the invariant,
or some step made a terminal transition from a reachable state or exhibits
a collision. -/
theorem lineage_inv {flags : Flags} (hwitness : flags.witness = true)
    (htaproot : flags.taproot = true) (hpre : ∀ ℓ ∈ C.tree.leaves, (C.leaf ℓ).Pre flags)
    (Inv : M.State → Prop) {s₀ : M.State} (h₀ : Inv s₀)
    (hstep : ∀ s s', Inv s → M.Step s s' → Inv s') {steps : List SpendStep} {c c' : TxOut}
    (henc : M.Encodes C.merkleRoot c s₀) (hch : Chain ops flags c steps c') :
    (∃ s, Inv s ∧ M.Encodes C.merkleRoot c' s) ∨ C.Escape s₀ steps := by
  rcases C.lineage hwitness htaproot hpre Relation.ReflTransGen.refl henc hch with
    ⟨s, hr, he⟩ | h
  · exact .inl ⟨s, Machine.reachable_inv Inv h₀ hstep hr, he⟩
  · exact .inr h

end Compiled

end LeanScript
