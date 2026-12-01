import Txscript.Engine.Sig.Go.TapscriptCheckSig
import Txscript.Engine.Sig.Go.VerifySegwitV0
import Txscript.Engine.Sig.TapReadyMono

/-!
  # The tapscript handlers' posts with previous outputs that may be unresolved

  `wpOpcodeCheckSigTapscript_any` and `wpOpcodeCheckSigAdd_minimal_any`
  return `TapModelPost` of the Go-order model for a `SigOps` whose tapscript
  sighash is undefined where `TapReady` fails. `tapOpsAny` is that
  instantiation: `SigOps.ofSpend` with the sighash restricted to `TapReady`.
  Its successes are those of `SigOps.ofSpend` (`TapReadyMono.lean`), so the
  post with `tapOpsAny` is the post with `SigOps.ofSpend` or a non-`nil`
  error.

  Checked claims:
  * `tapRestricts_tapOpsAny`: the restricted sighash is undefined or the
    full one.
  * `tapModelPost_of_restrict`: `TapModelPost` of a result whose successes
    are successes of a second result is `TapModelPost` of the second, or a
    non-`nil` error with some data stack and budget.
  * `ownHashCache_sigHashesV1`: a hash cache that is `nil` or built for a
    spend with some version 1 input is `nil` or holds the BIP341 sub-hashes.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open _root_.BtcLean.Script (ExecState SpendContext)

namespace TxscriptEngine
namespace Sig

open Classical in
/-- `SigOps.ofSpend sc annex leaf` with the tapscript sighash undefined where
`TapReady` fails for the hash cache `hc`, the entries `outs`, `n` inputs and
the index `idx` (module header). -/
noncomputable def tapOpsAny (sc : SpendContext) (annex : Option (List UInt8))
    (leaf : _root_.BtcLean.Hash256) (hc : Loc) (outs : List (Option _root_.BtcLean.TxOut))
    (n idx : Nat) : SigOps :=
  (SigOps.ofSpend sc annex leaf).restrictTap fun h pos =>
    if TxscriptSighash.TapReady hc outs n idx h then
      (SigOps.ofSpend sc annex leaf).tapscriptSighash h pos
    else none

open Classical in
/-- The tapscript sighash of `tapOpsAny` is undefined or that of
`SigOps.ofSpend`. -/
theorem tapRestricts_tapOpsAny (sc : SpendContext) (annex : Option (List UInt8))
    (leaf : _root_.BtcLean.Hash256) (hc : Loc) (outs : List (Option _root_.BtcLean.TxOut))
    (n idx : Nat) :
    TapRestricts (fun h pos =>
      if TxscriptSighash.TapReady hc outs n idx h then
        (SigOps.ofSpend sc annex leaf).tapscriptSighash h pos
      else none) (SigOps.ofSpend sc annex leaf) := by
  intro h pos
  by_cases hr : TxscriptSighash.TapReady hc outs n idx h
  · right; simp [hr]
  · left; simp [hr]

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
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]

/-- `TapModelPost` of a result `r'` whose successes are successes of `r` is
`TapModelPost` of `r`, or a non-`nil` error with some data stack and
budget. -/
theorem tapModelPost_of_restrict (vm : Loc) (m : EngineMode)
    {r r' : Except SigError ExecState} (h : ∀ s', r' = .ok s' → r = .ok s')
    (err : GoInterface) :
    TapModelPost (GF := GF) vm m r' err ⊢ TapModelPost vm m r err ∨
      (⌜err ≠ interface.nil⌝ ∗ ∃ st w, ownDStack vm m st ∗ ownTapBudget m w) := by
  rcases r' with e | s'
  · unfold TapModelPost
    iintro H
    iright
    iexact H
  · rw [h s' rfl]
    iintro H
    ileft
    iexact H

/-- A hash cache that is `nil` or built for a spend with some version 1 input
is `nil` or holds the BIP341 sub-hashes. -/
theorem ownHashCache_sigHashesV1 (hc : Loc) (tx : _root_.BtcLean.Tx)
    (spent : List _root_.BtcLean.TxOut)
    (hv1 : TxscriptSighash.hasV1Inputs tx.body spent = true) :
    ownHashCache (GF := GF) hc tx spent ⊢
      ⌜hc = null⌝ ∨ TxscriptSighash.sigHashesV1 hc tx.body spent := by
  unfold ownHashCache
  by_cases hn : hc = null
  · simp only [hn, ↓reduceIte]
    iintro -
    ileft
    ipureintro; trivial
  · simp only [hn, ↓reduceIte]
    iintro H
    iright
    iapply TxscriptSighash.ownTxSigHashes_sigHashesV1 _ _ _ hv1
    iexact H

end

end Sig
end TxscriptEngine
end Perennial
