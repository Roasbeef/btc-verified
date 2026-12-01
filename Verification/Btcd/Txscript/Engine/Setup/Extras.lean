import Txscript.Engine.Setup.ExtrasState
import Txscript.Engine.Sig.Go.HashCacheRep
import Txscript.Engine.Sig.Go.TapscriptRep

/-!
  # The concrete engine extras

  `ownEngine` (`Engine/State.lean`) leaves the engine fields that only the
  signature and lock-time opcodes read to an opaque `X : ExtrasRep GF`. This
  module gives the concrete one, `extrasRep sc`, for the engine verifying
  input `sc.index` of `sc.tx` spending `sc.spentOutputs`. It covers every way
  `NewEngine` leaves `prevOuts` and `hashCache`: a spend that is not a witness
  program (`prevOuts` nil), a witness program spend with a cache the caller
  passed (only the signed input's entry fetched), and one without (every
  entry fetched, and a cache built when all of them resolve).

  ## Ownership: `ownExtras sc vm m st`

  * `ownSigView vm m st.sig`: `txIdx`, `inputAmount`, `prevOuts`, `sigCache`,
    `hashCache`, the elements of `scripts` and the running script's bytes
    and, with a taproot context, its `annex` and `tapLeafHash`, all
    read-only (`Sig/SigRep.lean`);
  * the `scripts` field itself, owned in full (the engine assigns it when it
    moves to the next script);
  * `ownLockTimeView vm st.lock`: the embedded transaction's `LockTime`,
    `Version` and `TxIn` slice, the current input's `Sequence`, read-only
    (`Push/LockTime.lean`);
  * `ownMsgTx` of the embedded `vm.tx` for `sc.tx`, read-only
    (`Sighash/Repr.lean`);
  * `ownPrevOuts st.sig.prevOuts st.prevOutEntries`: the `prevOuts` slice,
    one entry per element, a represented output wherever resolved;
  * `ownHashCache st.sig.hashCache sc.tx sc.spentOutputs`: the cache is
    `nil` or the one `newTxSigHashes` builds for the spend, with a taproot
    context as well (`ownTapHashCache`; the previous outputs need not
    resolve, and the signature paths then return `ErrMissingPrevOut`);
  * `ownExtrasRest vm m st`: the remaining fields no opcode handler reads,
    owned in full: `opcodeIdx` and `stepCallback` with any value,
    `savedFirstStack` and, with a taproot context, its `mustSucceed` with
    the values `st` records;
  * the pure facts `ExtrasFacts sc m st`: every resolved previous-output
    entry is the spent output of its input (`PrevOutsAgree`), and with a
    taproot context the state carries a tapleaf hash and some input of the
    spend counts as spending a version 1 output (`hasV1Inputs`).

  ## The represented checker: `extrasChecker sc st c`

  `c` is the Lean transaction checker `sc.signatureChecker st.annex st.leaf`
  (`Spend/Checker.lean`): with `st.leaf = none` the checker the Lean rule
  runs base and witness v0 scripts with, with `some leaf` the tapscript
  checker. The Go values agree with the spend (`ExtrasConsistent`): the
  index names an input and is `txIdx`, there is one spent output per input,
  `inputAmount` is the spent amount, the lock time, version and current
  sequence are the transaction's, and when a tapleaf hash is present it and
  the annex are the view's.

  Checked claims:
  * `ownSigView_persistent`: the signature view's ownership is persistent.
  * `ownExtras_persistentPart`: the extras yield, without being consumed,
    every read-only piece above and the pure facts.
  * `prevOutEntries_eq_allPrevOuts`: agreeing entries, one per spent output
    and all resolved, are `allPrevOuts` of the spent outputs.
  * `prevOutEntry_of_resolved`: an agreeing entry that is resolved holds its
    input's spent output.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (SignatureChecker SpendContext)

namespace TxscriptEngine
namespace Setup

/-- The Go values of an extras state agree with the spend (module header):
the index names an input and is `txIdx` in both views, there is one spent
output per input, `inputAmount` is the spent amount, the lock-time view holds
the transaction's lock time and version and the current input's sequence,
and when the state carries a tapleaf hash, it and the Lean annex are the
signature view's. -/
def ExtrasConsistent (sc : SpendContext) (st : ExtrasState) : Prop :=
  sc.index < sc.tx.body.inputs.val.length ∧
  sc.spentOutputs.length = sc.tx.body.inputs.val.length ∧
  st.sig.txIdx = BitVec.ofNat 64 sc.index ∧ st.lock.txIdx = st.sig.txIdx ∧
  st.sig.inputAmount = sc.amount.toBitVec ∧
  st.lock.lockTime = sc.tx.body.lockTime.toBitVec ∧
  st.lock.version = sc.tx.body.version.toBitVec ∧
  (∃ inp, sc.input = some inp ∧ inp.sequence.toBitVec = st.lock.sequence) ∧
  (∀ leaf, st.leaf = some leaf →
    st.annex = (if st.sig.annex = slice.nil then none else some (toU8 st.sig.annexBytes)) ∧
    toU8 st.sig.tapLeafHash.arr = leaf.bytes)

/-- The represented checker (module header): the Lean transaction checker of
the spend with the state's annex and tapleaf hash, and the state's Go values
agree with the spend. -/
def extrasChecker (sc : SpendContext) (st : ExtrasState) (c : SignatureChecker) : Prop :=
  c = sc.signatureChecker st.annex st.leaf ∧ ExtrasConsistent sc st

/-- Every resolved previous-output entry is the spent output of its input. -/
def PrevOutsAgree (entries : List (Option _root_.BtcLean.TxOut))
    (spent : List _root_.BtcLean.TxOut) : Prop :=
  ∀ (i : Nat) (o : _root_.BtcLean.TxOut), entries[i]? = some (some o) → spent[i]? = some o

open Classical in
/-- The pure facts the concrete extras record (module header): the
previous-output entries agree with the spent outputs, and with a taproot
context the state carries a tapleaf hash and some input of the spend counts
as spending a version 1 output. -/
def ExtrasFacts [GooseExts] (sc : SpendContext) (m : EngineMode) (st : ExtrasState) : Prop :=
  PrevOutsAgree st.prevOutEntries sc.spentOutputs ∧
  (m.taprootCtx ≠ null →
    st.leaf.isSome ∧ TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true)

/-- Agreeing entries, one per spent output and all resolved, are
`allPrevOuts` of the spent outputs. -/
theorem prevOutEntries_eq_allPrevOuts {entries : List (Option _root_.BtcLean.TxOut)}
    {spent : List _root_.BtcLean.TxOut} (hag : PrevOutsAgree entries spent)
    (hlen : entries.length = spent.length) (hres : ∀ e ∈ entries, e.isSome) :
    entries = TxscriptSighash.allPrevOuts spent := by
  unfold TxscriptSighash.allPrevOuts
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases hi : i < entries.length
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hres _ (List.getElem_mem hi))
    have he : entries[i]? = some (some o) := by rw [List.getElem?_eq_getElem hi, ho]
    rw [he, hag i o he]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl

/-- An agreeing entry that is resolved holds its input's spent output. -/
theorem prevOutEntry_of_resolved {entries : List (Option _root_.BtcLean.TxOut)}
    {spent : List _root_.BtcLean.TxOut} (hag : PrevOutsAgree entries spent) {i : Nat}
    {o : _root_.BtcLean.TxOut} (h : entries[i]? = some (some o)) :
    ∀ o', spent[i]? = some o' → entries[i]? = some (some o') := by
  intro o' ho'
  rw [hag i o h] at ho'
  cases ho'
  exact h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

open Classical in
/-- The engine fields no opcode handler reads (module header): `opcodeIdx`
and `stepCallback` with any value, `savedFirstStack` and, with a taproot
context, `mustSucceed` with the values the state records. -/
noncomputable def ownExtrasRest (vm : Loc) (m : EngineMode) (st : ExtrasState) : IProp GF :=
  iprop((∃ w : w64, engineField go!"opcodeIdx" vm ↦ w) ∗
    engineField go!"savedFirstStack" vm ↦ st.saved ∗
    (∃ f : GoFunc, engineField go!"stepCallback" vm ↦ f) ∗
    (if m.taprootCtx = null then True else tapField go!"mustSucceed" m.taprootCtx ↦ st.mustSucceed))

open Classical in
/-- With a taproot context, the hash cache is `nil` or the one
`newTxSigHashes` builds for the spend (`Sig.ownHashCache`); without one,
nothing. -/
noncomputable def ownTapHashCache (m : EngineMode) (hc : Loc) (sc : SpendContext) : IProp GF :=
  iprop(if m.taprootCtx = null then True
    else Sig.ownHashCache hc sc.tx sc.spentOutputs)

instance ownTapHashCache_persistent (m : EngineMode) (hc : Loc) (sc : SpendContext) :
    Persistent (ownTapHashCache GF m hc sc) := by
  unfold ownTapHashCache
  by_cases h : m.taprootCtx = null <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- **The concrete extras** (module header): the read-only views, the
`scripts` field, the embedded transaction, the previous outputs, the hash
cache, the remaining fields, and the pure facts. -/
noncomputable def ownExtras (sc : SpendContext) (vm : Loc) (m : EngineMode)
    (st : ExtrasState) : IProp GF :=
  iprop(ownSigView vm m st.sig ∗ engineField go!"scripts" vm ↦ st.sig.scripts ∗
    ownLockTimeView vm st.lock ∗
    TxscriptSighash.ownMsgTx (engineField go!"tx" vm) sc.tx ∗
    TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries ∗
    Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs ∗
    ownTapHashCache GF m st.sig.hashCache sc ∗
    ownExtrasRest GF vm m st ∗
    ⌜ExtrasFacts sc m st⌝)

/-- **The concrete `ExtrasRep`** of the engine verifying the spend `sc`
(module header). -/
noncomputable def extrasRep (sc : SpendContext) : ExtrasRep GF where
  State := ExtrasState
  own := ownExtras GF sc
  checker := extrasChecker sc

variable {GF}

open Classical in
/-- The signature view's ownership is persistent. -/
instance ownSigView_persistent (vm : Loc) (m : EngineMode) (v : SigView) :
    Persistent (ownSigView (GF := GF) vm m v) := by
  unfold ownSigView
  by_cases h : m.taprootCtx = null <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- The concrete extras yield, without being consumed, their read-only
pieces: the two views, the embedded transaction, the previous outputs, the
hash cache in both forms, and the pure facts. -/
theorem ownExtras_persistentPart (sc : SpendContext) (vm : Loc) (m : EngineMode)
    (st : ExtrasState) :
    ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      (ownSigView vm m st.sig ∗ ownLockTimeView vm st.lock ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) sc.tx ∗
        TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries ∗
        Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs ∗
        ownTapHashCache GF m st.sig.hashCache sc ∗
        ⌜ExtrasFacts sc m st⌝) := by
  unfold ownExtras
  iintro ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htap, Hrest, %Hf⟩
  isplitl [Hscr Hrest]
  · iframe Hs Hscr Hl Htx Hpo Hhc Htap Hrest; ipureintro; exact Hf
  · iframe Hs Hl Htx Hpo Hhc Htap; ipureintro; exact Hf

end

end Setup
end TxscriptEngine
end Perennial
