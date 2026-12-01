import Txscript.Engine.Setup.Extras

/-!
  # The four views of the concrete extras

  The opcode-handler theorems are stated over interfaces of an abstract
  `ExtrasRep`: `LockTimeRep` (`Push/LockTime.lean`), `SigRep`
  (`Sig/SigRep.lean`), `HashCacheRep` (`Sig/Go/HashCacheRep.lean`) and
  `TapSigRep` (`Sig/Go/TapscriptRep.lean`). This module instantiates each of
  them for the concrete extras `extrasRep sc` (`Setup/Extras.lean`), for
  every spend and every way `NewEngine` leaves the previous outputs and the
  hash cache.

  * `lockTimeRep sc`.
  * `sigRep sc`: the previous-output entries are the state's
    (`ExtrasState.prevOutEntries`), whatever their resolution; the link to
    the represented checker reads the mode facts the extras record.
  * `hashCacheRep sc`: over `sigRep sc`.
  * `tapSigRep sc`: over `sigRep sc`; with a taproot context the extras
    record that some input counts as spending a version 1 output.

  The previous-output entries a handler path reads are preconditions of the
  handler theorems; `prevOutEntries_eq_allPrevOuts` and
  `prevOutEntry_of_resolved` (`Setup/Extras.lean`) derive them from the
  agreement fact the extras record.

  Checked claims:
  * `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep`: the four
    interfaces hold of the concrete extras (each is a definition whose
    fields are proofs).
  * `lockLink_of_checker`, `sigViewLink_of_checker`: the link fields.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (SignatureChecker SpendContext)

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- The lock-time view of an extras state is its lock-time component, and the
represented checker runs Core's lock-time rules on it. -/
theorem lockLink_of_checker (sc : SpendContext) (st : ExtrasState) (c : SignatureChecker)
    (h : extrasChecker sc st c) : LockTimeLink st.lock c := by
  obtain ⟨rfl, -, -, -, -, -, hlt, hver, ⟨inp, hinp, hseq⟩, -⟩ := h
  exact ⟨sc, inp, hinp, hseq, hlt.symm, hver.symm, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **`LockTimeRep` of the concrete extras**, for every spend. -/
noncomputable def lockTimeRep (sc : SpendContext) : LockTimeRep (extrasRep GF sc) where
  view st := st.lock
  view_own vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, #Hs, #Hl, -⟩
    iframe H Hl
  view_checker st c h := lockLink_of_checker sc st c h

/-- The signature view of an extras state links its represented checker to
the spend, given that with a taproot context the state carries a tapleaf
hash. -/
theorem sigViewLink_of_checker (sc : SpendContext) (m : EngineMode) (st : ExtrasState)
    (c : SignatureChecker) (h : extrasChecker sc st c)
    (hm : m.taprootCtx ≠ null → st.leaf.isSome) :
    SigViewLink st.sig m sc.tx sc.spentOutputs c := by
  obtain ⟨rfl, hidx, hlen, htxIdx, -, hamt, -, -, -, hleaf⟩ := h
  by_cases ht : m.taprootCtx = null
  · refine ⟨sc, st.annex, 0, Sig.sigLink_ofSpend_of_ne_tapscript sc st.annex st.annex 0 st.leaf
      m.sigVersion (fun h => (EngineMode.sigVersion_eq_tapscript_iff m).mp h ht), rfl, rfl, hlen,
      htxIdx, hidx, hamt, fun h => absurd ht h⟩
  · obtain ⟨leaf, hl⟩ := Option.isSome_iff_exists.mp (hm ht)
    rw [hl]
    exact ⟨sc, st.annex, leaf, Sig.sigLink_ofSpend sc st.annex leaf m.sigVersion, rfl, rfl, hlen,
      htxIdx, hidx, hamt, fun _ => hleaf leaf hl⟩

/-- **`SigRep` of the concrete extras**: the represented transaction and
spent outputs are the spend's, the previous-output entries the state's. -/
noncomputable def sigRep (sc : SpendContext) : SigRep (extrasRep GF sc) where
  view st := st.sig
  view_own vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, #Hs, -⟩
    iframe H Hs
  scripts_open vm m st := by
    change ownExtras GF sc vm m st ⊢ engineField go!"scripts" vm ↦ st.sig.scripts ∗
      (engineField go!"scripts" vm ↦ st.sig.scripts -∗ ownExtras GF sc vm m st)
    unfold ownExtras
    iintro ⟨Hs, Hscr, Hl, Htx, Hpo, Hhc, Htap, Hrest, %Hf⟩
    iframe Hscr
    iintro Hscr
    iframe
    ipureintro; exact Hf
  tx _ := sc.tx
  spentOutputs _ := sc.spentOutputs
  prevOutEntries st := st.prevOutEntries
  view_tx vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      TxscriptSighash.ownMsgTx _ sc.tx ∗
      TxscriptSighash.ownPrevOuts st.sig.prevOuts st.prevOutEntries
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, #Htx, #Hpo, -⟩
    iframe H Htx Hpo
  view_link vm m st c h := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      ⌜SigViewLink st.sig m sc.tx sc.spentOutputs c⌝
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
    iframe H
    ipureintro
    exact sigViewLink_of_checker sc m st c h fun ht => (Hf.2 ht).1
  view_agree vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗ ⌜PrevOutsAgree st.prevOutEntries
      sc.spentOutputs⌝
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
    iframe H
    ipureintro
    exact Hf.1

/-- **`HashCacheRep` of the concrete extras**: the hash cache is `nil` or the
one `newTxSigHashes` builds for the spend. -/
theorem hashCacheRep (sc : SpendContext) : Sig.HashCacheRep (sigRep (GF := GF) sc) where
  view_hashCache vm m st := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, #Hhc, -⟩
    iframe H Hhc

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]

/-- **`TapSigRep` of the concrete extras**: with a taproot context, a cache
that is not `nil` is the one `newTxSigHashes` builds for the spend, and some
input of the spend counts as spending a version 1 output. -/
theorem tapSigRep (sc : SpendContext) : TapSigRep (sigRep (GF := GF) sc) where
  hashCache_own vm m st htap hnn := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      TxscriptSighash.ownTxSigHashes st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, #Hhc, -⟩
    change st.sig.hashCache ≠ null at hnn
    unfold Sig.ownHashCache
    simp only [hnn, ↓reduceIte]
    iframe H Hhc
  hasV1 vm m st htap := by
    change ownExtras GF sc vm m st ⊢ ownExtras GF sc vm m st ∗
      ⌜TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true⌝
    iintro H
    icases ownExtras_persistentPart sc vm m st $$ H with ⟨H, -, -, -, -, -, -, %Hf⟩
    iframe H
    ipureintro
    exact (Hf.2 htap).2

end

end Setup
end TxscriptEngine
end Perennial
