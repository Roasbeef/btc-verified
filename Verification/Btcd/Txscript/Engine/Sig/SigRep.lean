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

  `SigRep X` has six fields.

  * `view : X.State → SigView`: the Go values listed above.
  * `view_own`: `X.own vm m st` yields, without being consumed,
    `ownSigView vm m (view st)`: read-only (`↦□`) points-to facts for the
    fields, the script slice's elements, the running script's bytes and, with
    a taproot context, the annex slice and the tapleaf hash. All are
    persistent: no opcode handler writes them.
  * `tx`, `spentOutputs`: the represented transaction and spent outputs,
    with `view_tx`: `X.own` yields
    `ownMsgTx` of `vm.tx` and `ownPrevOuts` of `vm.prevOuts`
    (`Sighash/Repr.lean`), the predicates the sighash triples take.
  * `view_link`: whenever `X.checker st c`, `SigViewLink (view st) m (tx st)
    (spentOutputs st) c`: there is a spend `sc`, an annex and a tapleaf hash
    such that `SigLink (SigOps.ofSpend sc annex leaf) c` (`Link.lean`; the
    context's checker is the Lean transaction checker, `sigLink_ofSpend`),
    the transaction, spent outputs (one per input), index (naming an input)
    and amount are the spend's, and in tapscript the annex and tapleaf hash
    are the taproot context's.

  ## What an instantiation must provide

  The `NewEngine` and sighash workers instantiate `SigRep` by:

  1. holding the listed fields read-only (a full points-to can be made
     persistent once at `NewEngine`, since nothing writes them afterwards);
  2. relating them to one `SpendContext`: `txIdx` is `sc.index` and names an
     existing input (findings 18 and 20), `inputAmount` is `sc.amount`, `vm.tx`
     is `sc.tx` and `vm.prevOuts` holds `sc.spentOutputs`, one per input
     (finding 21);
  3. tying `vm.scripts[vm.scriptIdx]` to the tokenizer's script, which
     `FrameRel` ties to `ctx.script`;
  4. making the represented checker `sc.signatureChecker annex (some leaf)`
     (or one with the same answers), with the annex and leaf of the taproot
     context.

  The Perennial triples of the handlers then show each Go handler returns
  the Go-order model with `ops := SigOps.ofSpend sc annex leaf` and
  `env` read from `ownMode`, `dstack.verifyMinimalData` and the script;
  the verdict theorems of this directory finish the refinement.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (SignatureChecker SpendContext)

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
checker, with the given transaction, one spent output per input, the view's
index (naming an input) and amount, and in tapscript the view's annex and
tapleaf hash. -/
def SigViewLink (v : SigView) (m : EngineMode) (tx : _root_.BtcVerified.Tx)
    (spentOutputs : List _root_.BtcVerified.TxOut) (c : SignatureChecker) : Prop :=
  ∃ (sc : SpendContext) (annex : Option (List UInt8)) (leaf : _root_.BtcVerified.Hash256),
    Sig.SigLink (Sig.SigOps.ofSpend sc annex leaf) c ∧ sc.tx = tx ∧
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
/-- Read-only ownership of the fields a signature view names (module
header). -/
noncomputable def ownSigView (vm : Loc) (m : EngineMode) (v : SigView) : IProp GF :=
  iprop(engineField go!"txIdx" vm ↦□ v.txIdx ∗ engineField go!"inputAmount" vm ↦□ v.inputAmount ∗
    engineField go!"prevOuts" vm ↦□ v.prevOuts ∗ engineField go!"sigCache" vm ↦□ v.sigCache ∗
    engineField go!"hashCache" vm ↦□ v.hashCache ∗ engineField go!"scripts" vm ↦□ v.scripts ∗
    v.scripts ↦*□ v.scriptList ∗ v.script ↦*□ v.scriptBytes ∗
    ⌜v.scriptList[(sint.Z m.scriptIdx).toNat]? = some v.script⌝ ∗
    (if m.taprootCtx = null then True
     else tapField go!"annex" m.taprootCtx ↦□ v.annex ∗ v.annex ↦*□ v.annexBytes ∗
       tapField go!"tapLeafHash" m.taprootCtx ↦□ v.tapLeafHash))

/-- **The signature interface over `ExtrasRep`** (module header). -/
structure SigRep (X : ExtrasRep GF) where
  /-- The Go values the signature opcodes read. -/
  view : X.State → SigView
  /-- The extras hold the view's fields read-only. -/
  view_own : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗ ownSigView vm m (view st)
  /-- The transaction and spent outputs the extras represent. -/
  tx : X.State → _root_.BtcVerified.Tx
  /-- The spent outputs, one per input. -/
  spentOutputs : X.State → List _root_.BtcVerified.TxOut
  /-- The extras hold `vm.tx` and `vm.prevOuts` as the sighash predicates
  state them. -/
  view_tx : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗
      TxscriptSighash.ownMsgTx (structFieldRef txscript.v2.Engine go!"tx" vm) (tx st) ∗
      TxscriptSighash.ownPrevOuts (view st).prevOuts ((spentOutputs st).map some)
  /-- The checker the extras implement is answered by the Lean
  instantiation of the signature calls for the represented spend. -/
  view_link : ∀ (m : EngineMode) (st : X.State) (c : SignatureChecker), X.checker st c →
    SigViewLink (view st) m (tx st) (spentOutputs st) c

end

end TxscriptEngine
end Perennial
