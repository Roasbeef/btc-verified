import LeanScript.InputPlan
import BtcLean.Script.Spend.ScriptCheck

/-!
  # Assembling a signed transaction

  `assemble version lockTime plans outputs` builds a real, fully signed
  transaction in the repository's `Tx` type, serialisable with its codec:

  1. the unsigned transaction: one input per plan (its outpoint, an empty
     scriptSig, its sequence) and the given outputs, in the given order
     (a protocol output goes at whatever index the caller puts its `TxOut`,
     e.g. from `TapOutput.txOut`, among fee, change or anchor outputs);
  2. for each input `i`, the plan's witness producer on the spend
     `⟨spent outputs, i, unsigned transaction⟩` — signing happens here, on
     the unsigned transaction's signature hashes;
  3. the SegWit transaction carrying those witnesses.

  This is sound because nothing a signature or the spend rule reads depends
  on witnesses (`Sighash.Taproot.taproot_eq_of_body_eq`,
  `verifyScript_eq_of_body_eq`): the assembled transaction has the unsigned
  transaction's body (`body_assemble`), so every input verifies against it
  exactly as it did against the unsigned one.

  Checked claims:
  * `body_assemble`: the assembled transaction's body is the unsigned one.
  * `inputWitness_assemble`: input `i` of the assembled transaction carries
    the witness its plan produced on the unsigned transaction.
  * `scriptCheck_assemble`: every input of an assembled transaction passes
    the consensus script judgment `scriptCheck flags` against coins whose
    outputs are the plans' spent outputs, when every plan is sound.
-/

namespace LeanScript

open BtcLean BtcLean.Serialize BtcLean.Script

namespace InputPlan

/-- The empty script. -/
def emptyScript : Script := ⟨⟨[], by decide⟩⟩

/-- The unsigned transaction input of a plan: its outpoint, an empty
scriptSig, its sequence. -/
def txIn (plan : InputPlan) : TxIn := ⟨plan.prevout, emptyScript, plan.sequence⟩

end InputPlan

/-- The body of the unsigned transaction: one input per plan, the given
outputs. -/
def unsignedBody (version lockTime : UInt32) (plans : List InputPlan) (outputs : List TxOut) :
    Option TxBody := do
  let inputs ← CountedList.ofList? (plans.map InputPlan.txIn)
  let outs ← CountedList.ofList? outputs
  pure ⟨version, inputs, outs, lockTime⟩

/-- A witness as a counted witness stack, when every count fits. -/
def toWitnessStack (w : List (List UInt8)) : Option WitnessStack :=
  if h : w.length < 2 ^ 64 ∧ ∀ e ∈ w, e.length < 2 ^ 64 then
    some ⟨w.attach.map fun e => ⟨e.1, h.2 _ e.2⟩, by simpa using h.1⟩
  else none

/-- Each plan's witness on the spend of its index (from `i`) of a
transaction. -/
def collectWitnesses (spent : List TxOut) (tx : Tx) :
    Nat → List InputPlan → Option (List WitnessStack)
  | _, [] => some []
  | i, plan :: plans => do
    let w ← plan.witness ⟨spent, i, tx⟩
    let stack ← toWitnessStack w
    let rest ← collectWitnesses spent tx (i + 1) plans
    pure (stack :: rest)

/-- **The transaction assembler.** The signed SegWit transaction spending
the plans' outpoints to the given outputs, each input carrying its plan's
witness for the unsigned transaction; `none` when a count does not fit, a
witness cannot be produced, or no input has witness data. -/
def assemble (version lockTime : UInt32) (plans : List InputPlan) (outputs : List TxOut) :
    Option Tx := do
  let body ← unsignedBody version lockTime plans outputs
  let unsigned ← Tx.legacy? body
  let wstacks ← collectWitnesses (plans.map InputPlan.spent) unsigned 0 plans
  let inputs := List.zipWith SegwitInput.mk body.inputs.val wstacks
  if h : inputs.length < 2 ^ 64 then
    if hw : ∃ input, input ∈ inputs ∧ input.witness.NonEmpty then
      some (.segwit version ⟨inputs, h⟩ body.outputs lockTime hw)
    else none
  else none

private theorem toWitnessStack_val {w : List (List UInt8)} {s : WitnessStack}
    (h : toWitnessStack w = some s) : s.val.map Subtype.val = w := by
  unfold toWitnessStack at h
  split at h
  · cases h; simp
  · cases h

private theorem collectWitnesses_spec {spent : List TxOut} {tx : Tx} :
    ∀ {i : Nat} {plans : List InputPlan} {wstacks : List WitnessStack},
      collectWitnesses spent tx i plans = some wstacks →
      wstacks.length = plans.length ∧ ∀ j (hj : j < plans.length), ∃ w,
        plans[j].witness ⟨spent, i + j, tx⟩ = some w ∧
        ∃ s, wstacks[j]? = some s ∧ s.val.map Subtype.val = w
  | _, [], wstacks, h => by
    simp only [collectWitnesses, Option.some.injEq] at h
    subst h; simp
  | i, plan :: plans, wstacks, h => by
    simp only [collectWitnesses, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, s, hs, rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hj⟩ := collectWitnesses_spec hrest
    refine ⟨by simp [hlen], fun j hj' => ?_⟩
    cases j with
    | zero => exact ⟨w, by simpa using hw, s, rfl, toWitnessStack_val hs⟩
    | succ j =>
      obtain ⟨w', hw', s', hs', hv⟩ := hj j (by simpa using hj')
      exact ⟨w', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hw', s', by simpa using hs', hv⟩

private theorem assemble_parts {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx) :
    ∃ body unsigned wstacks, unsignedBody version lockTime plans outputs = some body ∧
      Tx.legacy? body = some unsigned ∧
      collectWitnesses (plans.map InputPlan.spent) unsigned 0 plans = some wstacks ∧
      ∃ hl hw, tx = .segwit version ⟨List.zipWith SegwitInput.mk body.inputs.val wstacks, hl⟩
        body.outputs lockTime hw := by
  simp only [assemble, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨body, hb, unsigned, hu, wstacks, hs, h⟩ := h
  split_ifs at h with hl hw
  cases h
  exact ⟨body, unsigned, wstacks, hb, hu, hs, hl, hw, rfl⟩

private theorem unsignedBody_spec {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {body : TxBody}
    (h : unsignedBody version lockTime plans outputs = some body) :
    body.version = version ∧ body.lockTime = lockTime ∧
      body.inputs.val = plans.map InputPlan.txIn := by
  simp only [unsignedBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨inputs, hi, outs, -, rfl⟩ := h
  exact ⟨rfl, rfl, CountedList.val_of_ofList? hi⟩

private theorem legacy?_body {body : TxBody} {tx : Tx} (h : Tx.legacy? body = some tx) :
    tx.body = body := by
  unfold Tx.legacy? at h
  split at h
  · cases h; rfl
  · cases h

/-- The assembled transaction has the unsigned transaction's body: the
plans' inputs with empty scriptSigs and the given outputs. -/
theorem body_assemble {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx) :
    ∃ body unsigned, unsignedBody version lockTime plans outputs = some body ∧
      Tx.legacy? body = some unsigned ∧ unsigned.body = body ∧ tx.body = body := by
  obtain ⟨body, unsigned, wstacks, hb, hu, hs, hl, hw, rfl⟩ := assemble_parts h
  obtain ⟨hv, hlt, -⟩ := unsignedBody_spec hb
  have hlen := (collectWitnesses_spec hs).1
  have hin : (body.inputs.val.length) = plans.length := by
    rw [(unsignedBody_spec hb).2.2, List.length_map]
  refine ⟨body, unsigned, hb, hu, legacy?_body hu, ?_⟩
  cases body with
  | mk v ins outs lt =>
    simp only at hv hlt hin
    subst hv hlt
    simp only [Tx.body, TxBody.mk.injEq, true_and, and_true]
    apply Subtype.ext
    simp only
    exact List.map_zipWith_left (fun _ _ => rfl) ins.val wstacks (by omega)

/-- Input `i` of an assembled transaction carries the witness its plan
produced on the spend of input `i` of the unsigned transaction (with the
plans' spent outputs). -/
theorem inputWitness_assemble {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx)
    {i : Nat} (hi : i < plans.length) :
    ∃ body unsigned, unsignedBody version lockTime plans outputs = some body ∧
      Tx.legacy? body = some unsigned ∧
      plans[i].witness ⟨plans.map InputPlan.spent, i, unsigned⟩ = some (tx.inputWitness i) := by
  obtain ⟨body, unsigned, wstacks, hb, hu, hs, hl, hw, rfl⟩ := assemble_parts h
  obtain ⟨hlen, hj⟩ := collectWitnesses_spec hs
  obtain ⟨w, hw', s, hs', hv⟩ := hj i hi
  refine ⟨body, unsigned, hb, hu, ?_⟩
  rw [Nat.zero_add] at hw'
  rw [hw']
  have hin : body.inputs.val.length = plans.length := by
    rw [(unsignedBody_spec hb).2.2, List.length_map]
  have hi' : i < body.inputs.val.length := by omega
  have hstack : i < wstacks.length := by omega
  simp only [Tx.inputWitness, List.getElem?_zipWith, List.getElem?_eq_getElem hi', hs',
    Option.map_some, Option.getD_some]
  simp only [List.getElem?_eq_getElem hstack, Option.some.injEq] at hs'
  rw [← hv]

/-- **Every input of an assembled transaction verifies.** If every plan is
sound under the flags, every input of the assembled transaction passes the
consensus script judgment `scriptCheck flags` against coins whose outputs
are, in order, the plans' spent outputs. -/
theorem scriptCheck_assemble {version lockTime : UInt32} {plans : List InputPlan}
    {outputs : List TxOut} {tx : Tx} (h : assemble version lockTime plans outputs = some tx)
    {flags : Flags} (hsound : ∀ plan ∈ plans, plan.Sound flags) {coins : List Coin}
    (hcoins : coins.map Coin.output = plans.map InputPlan.spent) {i : Nat}
    (hi : i < plans.length) : scriptCheck flags coins i tx = true := by
  obtain ⟨body, unsigned, hb, hu, hub, htx⟩ := body_assemble h
  obtain ⟨body', unsigned', hb', hu', hwit⟩ := inputWitness_assemble h hi
  rw [hb] at hb'; cases hb'; rw [hu] at hu'; cases hu'
  have hinputs := (unsignedBody_spec hb).2.2
  have hclen : coins.length = plans.length := by
    simpa using congrArg List.length hcoins
  have hlen : coins.length = tx.body.inputs.val.length := by
    rw [htx, hinputs, List.length_map, hclen]
  have hci : i < coins.length := by omega
  have hinput : tx.body.inputs.val[i]? = some plans[i].txIn := by
    rw [htx, hinputs, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hspent : coins[i].output = plans[i].spent := by
    have := congrArg (·[i]?) hcoins
    simp only [List.getElem?_map, List.getElem?_eq_getElem hci, List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq] at this
    exact this
  rw [scriptCheck_eq flags hlen hinput (List.getElem?_eq_getElem hci), hcoins, hspent]
  have hbody : tx.body = unsigned.body := htx.trans hub.symm
  have := hsound plans[i] (List.getElem_mem hi) _ _ hwit
  simp only [spendVerdict]
  rw [verifyScript_eq_of_body_eq hbody]
  simp only [InputPlan.txIn, InputPlan.emptyScript] at this ⊢
  rw [this]

end LeanScript
