import Txscript.Engine.State
import Txscript.Sighash.Repr
import Txscript.Engine.Sig.Link

/-!
  # The signature view of the engine extras

  The five signature opcodes read engine fields that `ownEngine` keeps inside
  the opaque `X.own` (`ExtrasRep`): the input index `vm.txIdx`, the spent
  amount `vm.inputAmount`, the previous outputs `vm.prevOuts`, the two caches
  `vm.sigCache` and `vm.hashCache`, the running script
  `vm.scripts[vm.scriptIdx]` (for `vm.subScript()`), and, in tapscript, the
  taproot context's `annex` and `tapLeafHash`. They also read the
  transaction `vm.tx` through the sighash functions. This module fixes the
  smallest interface over `ExtrasRep` that exposes them, `SigRep X`, in the
  style of `LockTimeRep` (`Engine/Push/LockTime.lean`). It states no triple.

  The other inputs of the Go-order models already have a home in
  `ownEngine`: the flag word and the three mode tests are `ownMode`
  (`EngineMode.flags`, `witnessProgram`, `witnessVersion`, `taprootCtx`),
  `lastCodeSep` and `codeSepPos` are `ownCodeSep`, the tapscript budget is
  `ownTapBudget`, `numOps` is `ownNumOps`, the data stack is `ownDStack`.

  ## The interface

  `SigRep X` has nine fields.

  * `view : X.State → SigView`: the Go values listed above.
  * `view_own`: `X.own vm m st` yields, without being consumed,
    `ownSigView vm m (view st)`: read-only (`↦□`) points-to facts for the
    fields other than `scripts`, the script slice's elements, the running
    script's bytes and, with a taproot context, the annex slice and the
    tapleaf hash. All are persistent: nothing writes them while a script
    runs.
  * `scripts_open`: `X.own vm m st` lends out the field `vm.scripts` itself,
    owned in full, with a wand that closes the extras again around it. The
    engine writes that field (`Step` and `verifyWitnessProgram` assign
    `vm.scripts = append(...)`), so it cannot be read-only; a handler reads
    it and hands it back unchanged.
  * `tx`, `spentOutputs`: the represented transaction and spent outputs, and
    `prevOutEntries`: the entries of `vm.prevOuts` (`some` where the engine
    resolved the previous output). `view_tx`: `X.own` yields `ownMsgTx` of
    `vm.tx` and `ownPrevOuts` of `vm.prevOuts` holding `prevOutEntries`
    (`Sighash/Repr.lean`), the predicates the sighash triples take. Which
    entries must be resolved is a precondition of each handler theorem, for
    the entries its path reads: legacy scripts read none; witness v0 reads
    all of them when `vm.hashCache` is `nil` (to build a cache) and none
    otherwise; tapscript reads the signed input's.
  * `view_link`: whenever `X.checker st c`, `X.own vm m st` yields, without
    being consumed, `SigViewLink (view st) m (tx st) (spentOutputs st) c`:
    there is a spend `sc`, an annex and a tapleaf hash such that
    `SigLink (SigOps.ofSpend sc annex leaf) c m.sigVersion` (`Link.lean`;
    the Lean transaction checker satisfies it, `sigLink_ofSpend`, and
    outside tapscript so does `sc.signatureChecker none none`), the
    transaction, spent outputs (one per input), index (naming an input) and
    amount are the spend's, and in tapscript the annex and tapleaf hash are
    the taproot context's. It is read off the ownership because which
    checker the extras represent depends on the mode. The handler triples
    restrict the link to the opcode's queries (`SigLink.on`), which is what
    the verdict theorems take.
  * `view_agree`: `X.own` yields, without being consumed, that every
    resolved entry of `prevOutEntries` is its input's spent output. With
    previous outputs that need not resolve, the handler theorems without the
    resolution precondition take this agreement instead.

  ## What an instantiation must provide

  The `NewEngine` and sighash workers instantiate `SigRep` by:

  1. holding the listed fields other than `scripts` read-only (a full
     points-to can be made persistent once at `NewEngine`, since nothing
     writes them afterwards), and `scripts` in full;
  2. relating them to one `SpendContext`: `txIdx` is `sc.index` and names an
     existing input (findings 18 and 20), `inputAmount` is `sc.amount`, `vm.tx`
     is `sc.tx`, and `vm.prevOuts` holds the entries the engine resolved
     (finding 21);
  3. tying `vm.scripts[vm.scriptIdx]` to the tokenizer's script, which
     `FrameRel` ties to `ctx.script`;
  4. making the represented checker `sc.signatureChecker annex (some leaf)`
     in tapscript, with the annex and leaf of the taproot context, and the
     rule's `sc.signatureChecker none none` (or one with the same answers)
     otherwise.

  The Perennial triples of the handlers then show each Go handler returns
  the Go-order model with `ops := SigOps.ofSpend sc annex leaf` and
  `env` read from `ownMode`, `dstack.verifyMinimalData` and the script;
  the verdict theorems of this directory finish the refinement.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (SignatureChecker SpendContext)

namespace TxscriptEngine

/-- The Go values the signature opcodes read from the engine extras (module
header). -/
structure SigView where
  /-- `vm.txIdx` (`int`). -/
  txIdx : w64
  /-- `vm.inputAmount` (`int64`). -/
  inputAmount : w64
  /-- `vm.prevOuts` (`[]*wire.TxOut`). -/
  prevOuts : GoSlice
  /-- `vm.sigCache` (`*SigCache`, possibly nil). -/
  sigCache : Loc
  /-- `vm.hashCache` (`*TxSigHashes`, possibly nil). -/
  hashCache : Loc
  /-- `vm.scripts` (`[][]byte`). -/
  scripts : GoSlice
  /-- The elements of `vm.scripts`. -/
  scriptList : List GoSlice
  /-- `vm.scripts[vm.scriptIdx]`. -/
  script : GoSlice
  /-- Its bytes. -/
  scriptBytes : List w8
  /-- `vm.taprootCtx.annex` (meaningful with a taproot context). -/
  annex : GoSlice
  /-- Its bytes. -/
  annexBytes : List w8
  /-- `vm.taprootCtx.tapLeafHash`. -/
  tapLeafHash : GoArray w8 32

/-- The Lean side of a signature view (module header): one spend, annex and
tapleaf hash whose Lean instantiation of the signature calls answers the
checker under the mode's signature version, with the given transaction, one
spent output per input, the view's index (naming an input) and amount, and in
tapscript the view's annex and tapleaf hash. -/
def SigViewLink (v : SigView) (m : EngineMode) (tx : _root_.BtcLean.Tx)
    (spentOutputs : List _root_.BtcLean.TxOut) (c : SignatureChecker) : Prop :=
  ∃ (sc : SpendContext) (annex : Option (List UInt8)) (leaf : _root_.BtcLean.Hash256),
    Sig.SigLink (Sig.SigOps.ofSpend sc annex leaf) c m.sigVersion ∧ sc.tx = tx ∧
    sc.spentOutputs = spentOutputs ∧ spentOutputs.length = tx.body.inputs.val.length ∧
    v.txIdx = BitVec.ofNat 64 sc.index ∧ sc.index < sc.tx.body.inputs.val.length ∧
    v.inputAmount = sc.amount.toBitVec ∧
    (m.taprootCtx ≠ null →
      annex = (if v.annex = slice.nil then none else some (toU8 v.annexBytes)) ∧
      toU8 v.tapLeafHash.arr = leaf.bytes)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

open Classical in
/-- Read-only ownership of the fields a signature view names other than the
`scripts` field itself (module header). -/
noncomputable def ownSigView (vm : Loc) (m : EngineMode) (v : SigView) : IProp GF :=
  iprop(engineField go!"txIdx" vm ↦□ v.txIdx ∗ engineField go!"inputAmount" vm ↦□ v.inputAmount ∗
    engineField go!"prevOuts" vm ↦□ v.prevOuts ∗ engineField go!"sigCache" vm ↦□ v.sigCache ∗
    engineField go!"hashCache" vm ↦□ v.hashCache ∗
    v.scripts ↦*□ v.scriptList ∗ v.script ↦*□ v.scriptBytes ∗
    ⌜v.scriptList[(sint.Z m.scriptIdx).toNat]? = some v.script⌝ ∗
    (if m.taprootCtx = null then True
     else tapField go!"annex" m.taprootCtx ↦□ v.annex ∗ v.annex ↦*□ v.annexBytes ∗
       tapField go!"tapLeafHash" m.taprootCtx ↦□ v.tapLeafHash))

/-- **The signature interface over `ExtrasRep`** (module header). -/
structure SigRep (X : ExtrasRep GF) where
  /-- The Go values the signature opcodes read. -/
  view : X.State → SigView
  /-- The extras hold the view's fields other than `scripts` read-only. -/
  view_own : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗ ownSigView vm m (view st)
  /-- The extras lend out the `scripts` field in full, and close again around
  it. -/
  scripts_open : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ engineField go!"scripts" vm ↦ (view st).scripts ∗
      (engineField go!"scripts" vm ↦ (view st).scripts -∗ X.own vm m st)
  /-- The transaction and spent outputs the extras represent. -/
  tx : X.State → _root_.BtcLean.Tx
  /-- The spent outputs, one per input. -/
  spentOutputs : X.State → List _root_.BtcLean.TxOut
  /-- The entries of `vm.prevOuts`, `some` where resolved. -/
  prevOutEntries : X.State → List (Option _root_.BtcLean.TxOut)
  /-- The extras hold `vm.tx` and `vm.prevOuts` as the sighash predicates
  state them. -/
  view_tx : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗
      TxscriptSighash.ownMsgTx (structFieldRef txscript.v2.Engine go!"tx" vm) (tx st) ∗
      TxscriptSighash.ownPrevOuts (view st).prevOuts (prevOutEntries st)
  /-- The checker the extras implement is answered, under the mode's
  signature version, by the Lean instantiation of the signature calls for
  the represented spend. -/
  view_link : ∀ (vm : Loc) (m : EngineMode) (st : X.State) (c : SignatureChecker),
    X.checker st c →
    X.own vm m st ⊢ X.own vm m st ∗ ⌜SigViewLink (view st) m (tx st) (spentOutputs st) c⌝
  /-- Every resolved previous-output entry is the spent output of its
  input. -/
  view_agree : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗
      ⌜∀ (i : Nat) (o : _root_.BtcLean.TxOut),
        (prevOutEntries st)[i]? = some (some o) → (spentOutputs st)[i]? = some o⌝

end

end TxscriptEngine
end Perennial
