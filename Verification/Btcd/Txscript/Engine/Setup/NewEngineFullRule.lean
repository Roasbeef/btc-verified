import Txscript.Engine.Setup.WitnessRule
import Txscript.Engine.Setup.WitnessFetch
import Txscript.Engine.Setup.Fetch
import Txscript.Engine.Setup.Extras
import Txscript.Engine.Flags

/-!
  # `NewEngine` against the Lean rule: the pure side

  The definitions and rule-side lemmas the whole `NewEngine` triple
  (`NewEngineFull.lean`) is stated with.

  * `firstScript sig pk`: the script the engine runs first, the scriptSig, or
    the scriptPubKey when the scriptSig is empty; `newEngineContext` is the
    rule's context for it: the flag word's consensus flags, the base
    signature version and the checker `verifyScript` runs base scripts with.
  * `recordedProgram flags sig pk hasWitness`: the witness program the engine
    records, `buildOutcome` under the witness flag (with the P2SH bit
    `NewEngine` sets) and none otherwise.
  * `FetcherAgrees lookup tx spent`: wherever the fetcher resolves an input's
    previous outpoint, it gives that input's spent output.
  * `expectedEntries`: the previous-output entries `NewEngine` leaves, by
    case: none without a recorded program; with one, every input's lookup
    when the caller passed no cache, and only the signed input's otherwise.

  Checked claims:
  * `inputWitness_of_witnesses`: the rule's witness of an input is the
    stack `Tx.witnesses` gives it.
  * `prevOutsAgree_inputLookups`, `prevOutsAgree_onlyLookup`: under
    `FetcherAgrees`, both fetched entry lists agree with the spent outputs;
    `allPrevOuts_eq_of_agree`: resolved agreeing lookups are `allPrevOuts`
    of the spent outputs.
  * `verifyScript_error_of_scriptSize`, `verifyScript_error_of_unparsed`:
    a script of the two `NewEngine` runs that is longer than 10,000 bytes or
    does not tokenize fails the rule.
  * `isPayToScriptHash_of_witnessProgram?`: a witness program is not P2SH.
  * `verifyScript_native`: for a scriptPubKey that is a witness program and
    an empty scriptSig, once the scriptSig-then-scriptPubKey step succeeds the
    rule's verdict is `verifyWitnessProgram` of that program (not nested).
  * `recordedProgram_eq_rule`: a program `buildOutcome` records under the
    witness flag is the one the rule verifies: either the scriptPubKey's
    program with an empty scriptSig (`verifyScript_native` applies), or a
    P2SH spend whose push-only scriptSig leaves, on every successful
    evaluation, a stack top holding the program and of which the scriptSig is
    the canonical push (`top_witnessProgram?_eq_finalData`).
-/

namespace Perennial
namespace TxscriptEngine
namespace Setup

open _root_.BtcVerified.Script

/-- The script the engine runs first: the scriptSig, or the scriptPubKey when
the scriptSig is empty. -/
def firstScript (sig pk : List UInt8) : List UInt8 :=
  if sig = [] then pk else sig

/-- The rule's context for the first script: the flag word's consensus flags,
the base signature version, the checker `verifyScript` runs base scripts
with, and the first script. -/
def newEngineContext (flags : BitVec 32) (sc : SpendContext) (sig pk : List UInt8) : Context :=
  ⟨flagsOf flags, .base, sc.signatureChecker none none, firstScript sig pk⟩

/-- The witness program the engine records: what `buildOutcome` records
under the witness flag, with the P2SH bit the engine sets (the P2SH flag and a
P2SH scriptPubKey); none otherwise. -/
def recordedProgram (flags : BitVec 32) (sig pk : List UInt8) (hasWitness : Bool) :
    Option (Nat × List UInt8) :=
  if hasFlagBit flags flagWitness then
    match buildOutcome (hasFlagBit flags flagBip16 && isPayToScriptHash pk) sig pk hasWitness with
    | .ok o => o
    | .error _ => none
  else none

/-- Wherever the fetcher resolves an input's previous outpoint, it gives that
input's spent output. -/
def FetcherAgrees (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (tx : _root_.BtcVerified.Tx) (spent : List _root_.BtcVerified.TxOut) : Prop :=
  ∀ (i : Nat) (inp : _root_.BtcVerified.TxIn) (o : _root_.BtcVerified.TxOut),
    tx.body.inputs.val[i]? = some inp → lookup inp.prevout = some o → spent[i]? = some o

/-- The previous-output entries `NewEngine` leaves: none without a recorded
program; with one, every input's lookup when no cache was passed, only the
signed input's otherwise. -/
def expectedEntries (program : Option (Nat × List UInt8)) (cachePassed : Bool)
    (lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut)
    (tx : _root_.BtcVerified.Tx) (index : Nat) (inp : _root_.BtcVerified.TxIn) :
    List (Option _root_.BtcVerified.TxOut) :=
  match program with
  | none => []
  | some _ =>
    if cachePassed then onlyLookup tx.body.inputs.val.length index (lookup inp.prevout)
    else inputLookups lookup tx

/-- The rule's witness of an input is the stack `Tx.witnesses` gives it. -/
theorem inputWitness_of_witnesses {tx : _root_.BtcVerified.Tx} {i : Nat}
    {w : _root_.BtcVerified.WitnessStack} (h : tx.witnesses[i]? = some w) :
    tx.inputWitness i = w.val.map Subtype.val := by
  cases tx with
  | legacy body hne =>
    simp only [_root_.BtcVerified.Tx.witnesses, List.getElem?_replicate] at h
    split at h
    · cases h; rfl
    · cases h
  | empty v l => simp [_root_.BtcVerified.Tx.witnesses] at h
  | segwit v ins outs l hw =>
    simp only [_root_.BtcVerified.Tx.witnesses, _root_.BtcVerified.segwitWitnesses,
      List.getElem?_map] at h
    simp only [_root_.BtcVerified.Tx.inputWitness]
    cases hi : ins.val[i]? with
    | none => rw [hi] at h; cases h
    | some x => rw [hi] at h; cases h; rfl

/-- Under `FetcherAgrees`, every input's lookup agrees with the spent
outputs. -/
theorem prevOutsAgree_inputLookups
    {lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut}
    {tx : _root_.BtcVerified.Tx} {spent : List _root_.BtcVerified.TxOut}
    (h : FetcherAgrees lookup tx spent) : PrevOutsAgree (inputLookups lookup tx) spent := by
  intro i o hi
  simp only [inputLookups, List.getElem?_map] at hi
  cases hx : tx.body.inputs.val[i]? with
  | none => rw [hx] at hi; cases hi
  | some inp =>
    rw [hx] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    exact h i inp o hx hi

/-- Under `FetcherAgrees`, the signed input's lookup alone agrees with the
spent outputs. -/
theorem prevOutsAgree_onlyLookup
    {lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut}
    {tx : _root_.BtcVerified.Tx} {spent : List _root_.BtcVerified.TxOut} {k : Nat}
    {inp : _root_.BtcVerified.TxIn} (hinp : tx.body.inputs.val[k]? = some inp)
    (h : FetcherAgrees lookup tx spent) :
    PrevOutsAgree (onlyLookup tx.body.inputs.val.length k (lookup inp.prevout)) spent := by
  intro i o hi
  simp only [onlyLookup, List.getElem?_set] at hi
  split at hi
  · split at hi
    · rename_i hik _
      subst hik
      simp only [Option.some.injEq] at hi
      exact h _ inp o hinp hi
    · simp at hi
  · simp only [List.getElem?_replicate] at hi
    split at hi <;> simp at hi

/-- Agreeing lookups, all resolved, with one spent output per input, are
`allPrevOuts` of the spent outputs. -/
theorem allPrevOuts_eq_of_agree
    {lookup : _root_.BtcVerified.OutPoint → Option _root_.BtcVerified.TxOut}
    {tx : _root_.BtcVerified.Tx} {spent spent' : List _root_.BtcVerified.TxOut}
    (h : FetcherAgrees lookup tx spent) (hlen : spent.length = tx.body.inputs.val.length)
    (h' : inputLookups lookup tx = TxscriptSighash.allPrevOuts spent') :
    inputLookups lookup tx = TxscriptSighash.allPrevOuts spent := by
  have hag := prevOutsAgree_inputLookups h
  apply prevOutEntries_eq_allPrevOuts hag
  · simp [inputLookups, hlen]
  · intro e he
    rw [h'] at he
    simp only [TxscriptSighash.allPrevOuts, List.mem_map] at he
    obtain ⟨o, -, rfl⟩ := he
    rfl

/-- A scriptSig or scriptPubKey longer than 10,000 bytes fails the rule. -/
theorem verifyScript_error_of_scriptSize (flags : Flags) (ctx : SpendContext)
    {sig pk : List UInt8} (witness : List (List UInt8))
    (h : 10000 < sig.length ∨ 10000 < pk.length) :
    ∃ e, verifyScript flags ctx sig pk witness = .error e := by
  rcases h with h | h
  · exact ⟨_, verifyScript_scriptSig_tooBig flags ctx pk witness h⟩
  · exact verifyScript_scriptPubKey_tooBig flags ctx sig witness h

/-- A scriptSig or scriptPubKey that does not tokenize fails the rule. -/
theorem verifyScript_error_of_unparsed (flags : Flags) (ctx : SpendContext)
    {sig pk : List UInt8} (witness : List (List UInt8))
    (h : Token.tokenize sig = none ∨ Token.tokenize pk = none) :
    ∃ e, verifyScript flags ctx sig pk witness = .error e := by
  rcases h with h | h
  · exact verifyScript_scriptSig_unparsed flags ctx pk witness h
  · exact verifyScript_scriptPubKey_unparsed flags ctx sig witness h

/-- A script the rule reads as a witness program is not P2SH. -/
theorem isPayToScriptHash_of_witnessProgram? {pk : List UInt8} {info : Nat × List UInt8}
    (h : witnessProgram? pk = some info) : isPayToScriptHash pk = false := by
  unfold witnessProgram? at h
  rcases pk with _ | ⟨op, _ | ⟨size, program⟩⟩
  · cases h
  · cases h
  · simp only at h
    split at h
    · rename_i hc
      simp only [isPayToScriptHash, List.getElem?_cons_zero, Option.some.injEq,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      left; left; right
      rintro rfl
      rcases hc.2.2.1 with h0 | ⟨_, h1⟩
      · cases h0
      · simp at h1
    · cases h

/-- For a scriptPubKey that is the witness program `(v, p)` and an empty
scriptSig, once the scriptSig-then-scriptPubKey step succeeds, `verifyScript`
is `verifyWitnessProgram` of `(v, p)`, not nested. -/
theorem verifyScript_native {flags : Flags} (hwit : flags.witness = true) (ctx : SpendContext)
    {pk : List UInt8} (witness : List (List UInt8)) {v : Nat} {p : List UInt8}
    {stack : List (List UInt8)}
    (hpk : witnessProgram? pk = some (v, p))
    (hl : verifyLegacyStacks flags (ctx.signatureChecker none none) [] pk = .ok stack) :
    verifyScript flags ctx [] pk witness =
      (verifyWitnessProgram flags ctx witness v p false).map fun _ => () := by
  have hsh := isPayToScriptHash_of_witnessProgram? hpk
  unfold verifyScript
  simp only [hl, bind, Except.bind, hwit, hpk, ne_eq, not_true_eq_false, ite_false, hsh,
    Bool.and_false, Bool.false_eq_true]
  cases verifyWitnessProgram flags ctx witness v p false <;> simp [Except.map]

/-- A program `buildOutcome` records under the witness flag (with the P2SH bit
the engine sets) is the one the rule verifies: the scriptPubKey's own, with
an empty scriptSig; or, for a P2SH spend with a non-empty push-only scriptSig,
the program of the stack top every successful evaluation of the scriptSig
leaves, the scriptSig being that top's canonical push. -/
theorem recordedProgram_eq_rule {flags : Flags} (hwit : flags.witness = true)
    {sig pk : List UInt8} {hasWitness : Bool} {v : Nat} {p : List UInt8}
    (h : buildOutcome (flags.p2sh && isPayToScriptHash pk) sig pk hasWitness =
      .ok (some (v, p))) :
    (witnessProgram? pk = some (v, p) ∧ sig = []) ∨
    (witnessProgram? pk = none ∧ flags.p2sh = true ∧ isPayToScriptHash pk = true ∧
      isPushOnly sig = true ∧ sig ≠ [] ∧
      ∀ (checker : SignatureChecker) (stack : List (List UInt8)),
        eval flags .base checker 0 sig [] = .ok stack →
        ∃ redeem rest, stack = redeem :: rest ∧ witnessProgram? redeem = some (v, p) ∧
          sig = pushEncoding redeem) := by
  have _ := hwit
  unfold buildOutcome at h
  cases hpk : witnessProgram? pk with
  | some info =>
    rw [hpk] at h
    simp only at h
    split at h
    · rename_i hs
      cases h
      exact Or.inl ⟨rfl, hs⟩
    · cases h
  | none =>
    rw [hpk] at h
    simp only at h
    by_cases hc : (flags.p2sh && isPayToScriptHash pk) = true ∧ sig ≠ [] ∧ isPushOnly sig = true
    · rw [ite_eq_left hc] at h
      cases hfd : Token.finalData sig with
      | none =>
        rw [hfd] at h
        simp only [Option.bind_none] at h
        split at h <;> cases h
      | some redeem =>
        rw [hfd] at h
        cases hr : witnessProgram? redeem with
        | none =>
          simp only [Option.bind_some, hr, Option.map_none] at h
          split at h <;> cases h
        | some info =>
          simp only [Option.bind_some, hr, Option.map_some] at h
          split at h
          · rename_i hcan
            cases h
            obtain ⟨hb, hne, hpo⟩ := hc
            simp only [Bool.and_eq_true] at hb
            refine Or.inr ⟨rfl, hb.1, hb.2, hpo, hne, ?_⟩
            intro checker stack hev
            have htop := top_witnessProgram?_eq_finalData hpo hev
            rw [hfd] at htop
            simp only [Option.bind_some, programOf, hr, Option.map_some] at htop
            rcases stack with _ | ⟨top, rest⟩
            · simp at htop
            · simp only [List.head?_cons, Option.bind_some] at htop
              cases hwt : witnessProgram? top with
              | none => simp [programOf, hwt] at htop
              | some info' =>
                simp only [programOf, hwt, Option.map_some] at htop
                simp only [Option.some.injEq, Prod.mk.injEq] at htop
                obtain ⟨rfl, rfl⟩ := htop
                exact ⟨top, rest, rfl, hwt, hcan⟩
          · cases h
    · rw [ite_eq_right hc] at h
      simp only at h
      split at h <;> cases h

end Setup
end TxscriptEngine
end Perennial
