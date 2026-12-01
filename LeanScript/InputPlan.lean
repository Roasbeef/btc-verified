import LeanScript.OutputSatisfy

/-!
  # How one input of a transaction is to be spent

  An `InputPlan` is what the transaction assembler needs per input: the
  outpoint it spends, its sequence number, the output it spends (amount
  and scriptPubKey, which every Taproot signature commits to), and a
  witness producer, a function from the spend (`SpendContext` of the
  unsigned transaction) to the input's complete witness. The producer is
  where signing happens: for an output of this library it is the
  output-level satisfier (`InputPlan.ofOutput`); for anything else (a fee
  input, an anchor, a foreign protocol) the caller supplies one.

  `InputPlan.Sound flags` is the producer's correctness: whatever witness it
  returns for a spend, `verifyScript` accepts it under the spent
  scriptPubKey with an empty scriptSig. Plans from `ofOutput` are sound
  (`InputPlan.sound_ofOutput`).

  Checked claims:
  * `TapOutput.txOut_scriptPubKey`: the output `txOut` builds carries the
    compiled scriptPubKey.
  * `InputPlan.sound_ofOutput`: the plan spending a compiled stock output
    through its satisfier is sound under WITNESS, TAPROOT and the leaves'
    flag preconditions.
-/

namespace LeanScript

open BtcLean BtcLean.Serialize BtcLean.Script

/-- One input of a transaction to be assembled. -/
structure InputPlan where
  /-- The outpoint spent. -/
  prevout : OutPoint
  /-- The input's sequence number. -/
  sequence : UInt32
  /-- The output spent (amount and scriptPubKey). -/
  spent : TxOut
  /-- The input's complete witness (bottom first) for a spend, if it can be
  produced. -/
  witness : SpendContext → Option (List (List UInt8))

namespace TapOutput

variable {exec : LeafExec}

/-- The transaction output paying an amount to a compiled output's
scriptPubKey. -/
def txOut (d : TapOutput exec) (amount : UInt64) : Option TxOut :=
  match d.compile with
  | some (_, q) => (CountedList.ofList? (scriptPubKey q)).map fun code => ⟨amount, ⟨code⟩⟩
  | none => none

/-- The output `txOut` builds pays the amount to the compiled
scriptPubKey. -/
theorem txOut_scriptPubKey {d : TapOutput exec} {amount : UInt64} {out : TxOut}
    (h : d.txOut amount = some out) :
    ∃ odd q, d.compile = some (odd, q) ∧ out.value = amount ∧
      out.scriptPubKey.code.val = scriptPubKey q := by
  unfold txOut at h
  split at h
  · rename_i odd q hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨code, hcode, rfl⟩ := h
    exact ⟨odd, q, hc, rfl, CountedList.val_of_ofList? hcode⟩
  · cases h

end TapOutput

namespace InputPlan

variable {exec : LeafExec}

/-- A witness producer is sound under the flags when every witness it
returns is accepted by `verifyScript` under the spent scriptPubKey with an
empty scriptSig. -/
def Sound (flags : Flags) (plan : InputPlan) : Prop :=
  ∀ ctx witness, plan.witness ctx = some witness →
    verifyScript flags ctx [] plan.spent.scriptPubKey.code.val witness = .ok ()

/-- The plan spending a compiled output of an amount at an outpoint, through
the output-level satisfier with a signing oracle and secrets. -/
def ofOutput (d : TapOutput exec) (prevout : OutPoint) (sequence : UInt32) (amount : UInt64)
    (signer : Signer) (secrets : List (List UInt8)) : Option InputPlan :=
  (d.txOut amount).map fun out => ⟨prevout, sequence, out, fun ctx => d.satisfy ctx signer secrets⟩

/-- A plan spending a compiled stock output through its satisfier is sound,
given WITNESS, TAPROOT and every leaf's flag precondition. -/
theorem sound_ofOutput {d : TapOutput stockExec} {prevout : OutPoint} {sequence : UInt32}
    {amount : UInt64} {signer : Signer} {secrets : List (List UInt8)} {plan : InputPlan}
    (h : ofOutput d prevout sequence amount signer secrets = some plan) {flags : Flags}
    (hwitness : flags.witness = true) (htaproot : flags.taproot = true)
    (hpre : ∀ leaf ∈ d.leaves, leaf.Pre flags) : plan.Sound flags := by
  simp only [ofOutput, Option.map_eq_some_iff] at h
  obtain ⟨out, hout, rfl⟩ := h
  obtain ⟨odd, q, hc, -, hspk⟩ := TapOutput.txOut_scriptPubKey hout
  intro ctx witness hw
  rw [hspk]
  exact TapOutput.verifyScript_of_satisfy hc hwitness htaproot hpre hw

end InputPlan

end LeanScript
