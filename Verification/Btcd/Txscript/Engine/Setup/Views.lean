import Txscript.Engine.Setup.Extras

/-!
  # The four views of the concrete extras

  The opcode-handler theorems are stated over interfaces of an abstract
  `ExtrasRep`: `LockTimeRep` (`Push/LockTime.lean`), `SigRep`
  (`Sig/SigRep.lean`), `HashCacheRep` (`Sig/Go/HashCacheRep.lean`) and
  `TapSigRep` (`Sig/Go/TapscriptRep.lean`). This module instantiates each of
  them for the concrete extras `extrasRep sc full` (`Setup/Extras.lean`).

  * `lockTimeRep sc full`: for every spend and either resolution mode.
  * `sigRep sc`: for the fully resolved mode (`full = true`), because
    `SigRep.view_tx` asks for every previous output to be represented.
  * `hashCacheRep sc`: over `sigRep sc`.
  * `tapSigRep sc hv1`: over `sigRep sc`, assuming some input of the spend
    counts as spending a version 1 output (`hasV1Inputs`), because
    `TapSigRep.hasV1` is stated for every extras state.

  Checked claims:
  * `lockTimeRep`, `sigRep`, `hashCacheRep`, `tapSigRep`: the four
    interfaces hold of the concrete extras (each is a definition whose
    fields are proofs).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (SignatureChecker SpendContext)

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

/-- The lock-time view of an extras state is its lock-time component, and the
represented checker runs Core's lock-time rules on it. -/
theorem lockLink_of_checker (sc : SpendContext) (st : ExtrasState) (c : SignatureChecker)
    (h : extrasChecker sc st c) : LockTimeLink st.lock c := by
  obtain ⟨rfl, -, -, -, -, -, hlt, hver, ⟨inp, hinp, hseq⟩, -, -⟩ := h
  exact ⟨sc, inp, hinp, hseq, hlt.symm, hver.symm, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **`LockTimeRep` of the concrete extras**, for every spend and resolution
mode. -/
noncomputable def lockTimeRep (sc : SpendContext) (full : Bool) :
    LockTimeRep (extrasRep GF sc full) where
  view st := st.lock
  view_own vm m st := by
    change ownExtras GF sc full vm m st ⊢ ownExtras GF sc full vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc full vm m st $$ H with ⟨H, #Hs, #Hl, -⟩
    iframe H Hl
  view_checker st c h := lockLink_of_checker sc st c h

/-- The signature view of an extras state links its represented checker to
the spend. -/
theorem sigViewLink_of_checker (sc : SpendContext) (m : EngineMode) (st : ExtrasState)
    (c : SignatureChecker) (h : extrasChecker sc st c) :
    SigViewLink st.sig m sc.tx sc.spentOutputs c := by
  obtain ⟨rfl, hidx, hlen, htxIdx, -, hamt, -, -, -, hannex, hleaf⟩ := h
  exact ⟨sc, st.annex, st.leaf, Sig.sigLink_ofSpend sc st.annex st.leaf, rfl, rfl, hlen,
    htxIdx, hidx, hamt, fun _ => ⟨hannex, hleaf⟩⟩

/-- **`SigRep` of the concrete extras** in the fully resolved mode: the
represented transaction and spent outputs are the spend's. -/
noncomputable def sigRep (sc : SpendContext) : SigRep (extrasRep GF sc true) where
  view st := st.sig
  view_own vm m st := by
    change ownExtras GF sc true vm m st ⊢ ownExtras GF sc true vm m st ∗ _
    iintro H
    icases ownExtras_persistentPart sc true vm m st $$ H with ⟨H, #Hs, -⟩
    iframe H Hs
  tx _ := sc.tx
  spentOutputs _ := sc.spentOutputs
  view_tx vm m st := by
    change ownExtras GF sc true vm m st ⊢ ownExtras GF sc true vm m st ∗
      TxscriptSighash.ownMsgTx _ sc.tx ∗
      TxscriptSighash.ownPrevOuts st.sig.prevOuts (sc.spentOutputs.map some)
    iintro H
    icases ownExtras_persistentPart sc true vm m st $$ H with
      ⟨H, -, -, #Htx, #Hpo, -, -, %Hf⟩
    have he := Hf rfl
    simp only [TxscriptSighash.allPrevOuts] at he
    rw [← he]
    iframe H Htx Hpo
  view_link m st c h := sigViewLink_of_checker sc m st c h

/-- **`HashCacheRep` of the concrete extras**: the hash cache is `nil` or the
one `newTxSigHashes` builds for the spend. -/
theorem hashCacheRep (sc : SpendContext) : Sig.HashCacheRep (sigRep (GF := GF) sc) where
  view_hashCache vm m st := by
    change ownExtras GF sc true vm m st ⊢ ownExtras GF sc true vm m st ∗
      Sig.ownHashCache st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc true vm m st $$ H with ⟨H, -, -, -, -, #Hhc, -⟩
    iframe H Hhc

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]

/-- **`TapSigRep` of the concrete extras**, assuming some input of the spend
counts as spending a version 1 output: with a taproot context, the cache is
the one `newTxSigHashes` builds for the spend. -/
theorem tapSigRep (sc : SpendContext)
    (hv1 : TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true) :
    TapSigRep (sigRep (GF := GF) sc) where
  hashCache_own vm m st htap := by
    change ownExtras GF sc true vm m st ⊢ ownExtras GF sc true vm m st ∗
      TxscriptSighash.ownTxSigHashes st.sig.hashCache sc.tx sc.spentOutputs
    iintro H
    icases ownExtras_persistentPart sc true vm m st $$ H with ⟨H, -, -, -, -, -, #Htap, -⟩
    unfold ownTapHashCache
    simp only [htap, ↓reduceIte]
    iframe H Htap
  hasV1 _ _ _ := hv1

end

end Setup
end TxscriptEngine
end Perennial
