import Proof
import BtcVerified.Impl.Btcd.Refinement

/-!
  # btcd's Go finality helper decides the Bitcoin absolute lock-time rule

  `Proof.lean` proves a Go triple whose return value is the word-level contract
  `BtcVerified.Impl.Btcd.finality`. `BtcVerified/Impl/Btcd/Refinement.lean`
  proves that contract equal to the consensus predicate
  `TxBody.isLockTimeSatisfied`. This module imports both, so one Lean kernel
  checks the mathlib-based consensus rule, Perennial's Go semantics and Iris
  program logic, and their composition. The two-kernel replay in `check.sh`
  remains as the record of the earlier source-level link.

  The Go heap holds machine words; the consensus rule speaks about a `TxBody`
  and a `TxContext`. The theorem's representation hypotheses connect them: the
  message's lock-time field holds the body's lock time, the input pointers'
  sequence fields read, in order, the body's input sequences, and the signed
  Go height and Unix seconds equal the context's height and chosen clock.

  Checked claims:
  * On a represented transaction and context, the translated
    `blockchain.IsFinalizedTransaction` returns exactly
    `TxBody.isLockTimeSatisfied clock ctx`, and returns every input resource.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [MethodUnfold (go.GoType.PointerType btcutil.v2.Tx.ty) go!"MsgTx" btcutil.v2.Tx.MsgTx.impl]
variable [go.UnderlyingDirectedEq btcutil.v2.Tx.ty btcutil.v2.Tx.underlying]
variable [go.TypeReprUnderlying btcutil.v2.Tx.underlying btcutil.v2.Tx]
variable [time.Assumptions]
variable [go.UnderlyingDirectedEq wire.v2.MsgTx.ty wire.v2.MsgTx.underlying]
variable [go.TypeReprUnderlying wire.v2.MsgTx.underlying wire.v2.MsgTx]
variable [go.UnderlyingDirectedEq wire.v2.TxIn.ty wire.v2.TxIn.underlying]
variable [go.TypeReprUnderlying wire.v2.TxIn.underlying wire.v2.TxIn]

local notation "wrapperField" => structFieldRef btcutil.v2.Tx
local notation "messageField" => structFieldRef wire.v2.MsgTx

/-- When the Go message stores the body's lock time, its input pointers read
the body's sequences in order, and the signed Go height and Unix seconds equal
the context's height and selected clock, the translated btcd
`IsFinalizedTransaction` returns the Bitcoin absolute lock-time verdict
`body.isLockTimeSatisfied clock ctx` and gives back every resource it was
handed. -/
theorem wpIsFinalizedTransaction_isLockTimeSatisfied (tx msg : Loc)
    (body : _root_.BtcVerified.TxBody) (ctx : _root_.BtcVerified.TxContext)
    (clock : _root_.BtcVerified.LockTimeClock) (height : w32) (t : time.Time)
    (sl : GoSlice) (ps : List Loc) (dq : DFrac) (sequence : Loc → w32)
    (sequenceRep : ps.map sequence = body.inputs.val.map (·.sequence.toBitVec))
    (heightRep : height.toInt = (ctx.height : Int))
    (timeRep : t.unixSeconds.toInt = (ctx.timeFor clock : Int)) :
    {{ (wrapperField go!"msgTx" tx ↦ msg ∗
        messageField go!"LockTime" msg ↦ body.lockTime.toBitVec ∗
        messageField go!"TxIn" msg ↦ sl ∗ sl ↦* ps ∗
        inputSequences dq ps sequence : IProp GF) }}
      (App (App (App (Val blockchain.IsFinalizedTransaction.impl) (Val #tx)) (Val #height))
        (Val #t))
    {{ RET #(body.isLockTimeSatisfied clock ctx);
       wrapperField go!"msgTx" tx ↦ msg ∗
       messageField go!"LockTime" msg ↦ body.lockTime.toBitVec ∗
       messageField go!"TxIn" msg ↦ sl ∗ sl ↦* ps ∗ inputSequences dq ps sequence }} := by
  rw [← _root_.BtcVerified.Impl.Btcd.finality_eq_isLockTimeSatisfied body ctx clock height
    t.unixSeconds heightRep timeRep, ← sequenceRep]
  exact wpIsFinalizedTransaction tx msg body.lockTime.toBitVec height t sl ps dq sequence

end
end Perennial
