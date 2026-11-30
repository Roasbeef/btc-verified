import Txscript.Engine.Setup.ExtrasState
import Txscript.Engine.Sig.Go.HashCacheRep
import Txscript.Engine.Sig.Go.TapscriptRep

/-!
  # The concrete engine extras

  `ownEngine` (`Engine/State.lean`) leaves the engine fields that only the
  signature and lock-time opcodes read to an opaque `X : ExtrasRep GF`. This
  module gives the concrete one, `extrasRep sc full`, for the engine
  verifying input `sc.index` of `sc.tx` spending `sc.spentOutputs`.

  ## Ownership: `ownExtras sc full vm m st`

  * `ownSigView vm m st.sig`: `txIdx`, `inputAmount`, `prevOuts`, `sigCache`,
    `hashCache`, `scripts` (with its elements and the running script's
    bytes) and, with a taproot context, its `annex` and `tapLeafHash`, all
    read-only (`Sig/SigRep.lean`);
  * `ownLockTimeView vm st.lock`: the embedded transaction's `LockTime`,
    `Version` and `TxIn` slice, the current input's `Sequence`, read-only
    (`Push/LockTime.lean`);
  * `ownMsgTx` of the embedded `vm.tx` for `sc.tx`, read-only
    (`Sighash/Repr.lean`);
  * `ownPrevOuts st.sig.prevOuts st.prevOutEntries`: the `prevOuts` slice,
    one entry per element, a represented output wherever resolved;
  * `ownHashCache st.sig.hashCache sc.tx sc.spentOutputs`: the cache is
    `nil` or the one `newTxSigHashes` builds for the spend; with a taproot
    context it is that cache (`ownTxSigHashes`);
  * `ownExtrasRest vm m`: the remaining fields no opcode handler reads,
    owned in full with any value: `opcodeIdx`, `savedFirstStack`,
    `stepCallback` and, with a taproot context, its `mustSucceed`;
  * when `full` holds, every previous output is resolved
    (`st.prevOutEntries = allPrevOuts sc.spentOutputs`).

  ## The represented checker: `extrasChecker sc st c`

  `c` is the Lean transaction checker `sc.signatureChecker st.annex (some
  st.leaf)` (`Spend/Checker.lean`), and the Go values agree with the spend
  (`ExtrasConsistent`): the index names an input and is `txIdx`, there is
  one spent output per input, `inputAmount` is the spent amount, the lock
  time, version and current sequence are the transaction's, and the annex and
  tapleaf hash are the view's.

  Checked claims:
  * `ownSigView_persistent`: the signature view's ownership is persistent.
  * `ownExtras_persistentPart`: the extras yield, without being consumed,
    every read-only piece above.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (SignatureChecker SpendContext)

namespace TxscriptEngine
namespace Setup

/-- The Go values of an extras state agree with the spend (module header):
the index names an input and is `txIdx` in both views, there is one spent
output per input, `inputAmount` is the spent amount, the lock-time view holds
the transaction's lock time and version and the current input's sequence,
and the Lean annex and tapleaf hash are the signature view's. -/
def ExtrasConsistent (sc : SpendContext) (st : ExtrasState) : Prop :=
  sc.index < sc.tx.body.inputs.val.length ∧
  sc.spentOutputs.length = sc.tx.body.inputs.val.length ∧
  st.sig.txIdx = BitVec.ofNat 64 sc.index ∧ st.lock.txIdx = st.sig.txIdx ∧
  st.sig.inputAmount = sc.amount.toBitVec ∧
  st.lock.lockTime = sc.tx.body.lockTime.toBitVec ∧
  st.lock.version = sc.tx.body.version.toBitVec ∧
  (∃ inp, sc.input = some inp ∧ inp.sequence.toBitVec = st.lock.sequence) ∧
  st.annex = (if st.sig.annex = slice.nil then none else some (toU8 st.sig.annexBytes)) ∧
  toU8 st.sig.tapLeafHash.arr = st.leaf.bytes

/-- The represented checker (module header): the Lean transaction checker of
the spend with the state's annex and tapleaf hash, and the state's Go values
agree with the spend. -/
def extrasChecker (sc : SpendContext) (st : ExtrasState) (c : SignatureChecker) : Prop :=
  c = sc.signatureChecker st.annex (some st.leaf) ∧ ExtrasConsistent sc st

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
/-- The engine fields no opcode handler reads, owned in full with any value
(module header). -/
noncomputable def ownExtrasRest (vm : Loc) (m : EngineMode) : IProp GF :=
  iprop((∃ w : w64, engineField go!"opcodeIdx" vm ↦ w) ∗
    (∃ s : GoSlice, engineField go!"savedFirstStack" vm ↦ s) ∗
    (∃ f : GoFunc, engineField go!"stepCallback" vm ↦ f) ∗
    (if m.taprootCtx = null then True else ∃ b : Bool, tapField go!"mustSucceed" m.taprootCtx ↦ b))

open Classical in
/-- With a taproot context, the hash cache is the one `newTxSigHashes` builds
for the spend; without one, nothing. -/
noncomputable def ownTapHashCache (m : EngineMode) (hc : Loc) (sc : SpendContext) : IProp GF :=
  iprop(if m.taprootCtx = null then True
    else TxscriptSighash.ownTxSigHashes hc sc.tx sc.spentOutputs)

instance ownTapHashCache_persistent (m : EngineMode) (hc : Loc) (sc : SpendContext) :
    Persistent (ownTapHashCache GF m hc sc) := by
  unfold ownTapHashCache
  by_cases h : m.taprootCtx = null <;> simp only [h, ↓reduceIte] <;> infer_instance

/-- **The concrete extras** (module header): the read-only views, the
embedded transaction, the previous outputs, the hash cache, the remaining
fields, and, when `full` holds, every previous output resolved. -/
noncomputable def ownExtras (sc : SpendContext) (full : Bool) (vm : Loc) (m : EngineMode)
    (st : ExtrasState) : IProp GF :=
  iprop(ownSigView vm m st.sig ∗ ownLockTimeView vm st.lock ∗
    TxscriptSighash.ownMsgTx (engineField go!"tx" vm) sc.tx ∗
    TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries ∗
    Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs ∗
    ownTapHashCache GF m st.sig.hashCache sc ∗
    ownExtrasRest GF vm m ∗
    ⌜full = true → st.prevOutEntries = TxscriptSighash.allPrevOuts sc.spentOutputs⌝)

/-- **The concrete `ExtrasRep`** of the engine verifying the spend `sc`
(module header). -/
noncomputable def extrasRep (sc : SpendContext) (full : Bool) : ExtrasRep GF where
  State := ExtrasState
  own := ownExtras GF sc full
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
hash cache in both forms, and the resolution fact. -/
theorem ownExtras_persistentPart (sc : SpendContext) (full : Bool) (vm : Loc) (m : EngineMode)
    (st : ExtrasState) :
    ownExtras GF sc full vm m st ⊢ ownExtras GF sc full vm m st ∗
      (ownSigView vm m st.sig ∗ ownLockTimeView vm st.lock ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) sc.tx ∗
        TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries ∗
        Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs ∗
        ownTapHashCache GF m st.sig.hashCache sc ∗
        ⌜full = true → st.prevOutEntries = TxscriptSighash.allPrevOuts sc.spentOutputs⌝) := by
  unfold ownExtras
  iintro ⟨#Hs, #Hl, #Htx, #Hpo, #Hhc, #Htap, Hrest, %Hf⟩
  isplitl [Hrest]
  · iframe Hs Hl Htx Hpo Hhc Htap Hrest; ipureintro; exact Hf
  · iframe Hs Hl Htx Hpo Hhc Htap; ipureintro; exact Hf

end

end Setup
end TxscriptEngine
end Perennial
