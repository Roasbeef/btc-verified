import Txscript.Engine.Trivial
import Txscript.Engine.StackOps
import BtcVerified.Script.Spend.Checker

/-!
  # The lock-time view of the engine extras

  `OP_CHECKLOCKTIMEVERIFY` and `OP_CHECKSEQUENCEVERIFY` read four fields that
  `ownEngine` keeps inside the opaque `X.own` (`ExtrasRep`): the transaction's
  `LockTime` and `Version` (`vm.tx`, a `wire.MsgTx` embedded by value), the
  input index `vm.txIdx`, and the `Sequence` of the input
  `vm.tx.TxIn[vm.txIdx]` (a `*wire.TxIn` in the `TxIn` slice). This module
  fixes the smallest interface over `ExtrasRep` that exposes them,
  `LockTimeRep X`, and the pure facts the two handler proofs need.

  ## The interface

  `LockTimeRep X` has three fields.

  * `view : X.State → LockTimeView`: the Go values (lock time, version,
    input index, the `TxIn` slice and its pointers, the current input's
    pointer and sequence).
  * `view_own`: `X.own vm m st` yields, without being consumed,
    `ownLockTimeView vm (view st)`: read-only (`↦□`) points-to facts for
    `vm.tx.LockTime`, `vm.tx.Version`, `vm.txIdx`, `vm.tx.TxIn`, the slice's
    elements, and the current input's `Sequence`, with `txIdx` a valid index
    naming that input. All are persistent: no opcode handler writes them,
    and the engine never does after `NewEngine`.
  * `view_checker`: whenever `X.checker st c`, `LockTimeLink (view st) c`:
    there is a `SpendContext` `sc` and an input `inp` with `sc.input = some
    inp`, whose lock time, version and input sequence are the view's (as
    bit vectors), such that on every operand `0 ≤ n < 2 ^ 39` the checker's
    callbacks are Core's rule, `c.checkLockTime n = sc.checkLockTime n` and
    `c.checkSequence n = sc.checkSequence n` (`Spend/Checker.lean`). That
    range is all the interpreter asks about: both opcodes read the operand
    with `ScriptNum.read false 5`, so `|n| < 2 ^ 39`, and reject `n < 0`
    first.

  ## What an instantiation must provide

  A transaction predicate (`ownMsgTx`, the sighash worker's) instantiates
  `LockTimeRep` by:

  1. holding the four fields and the current input's `Sequence` read-only
     (`↦□`; a full points-to can be made persistent once at `NewEngine`,
     since nothing writes them afterwards) and exposing them as
     `ownLockTimeView` from `X.own` (`view_own`, usually by `iframe` after
     unfolding, since persistent facts duplicate);
  2. tying the Go values to the Lean transaction it represents: the Lean
     `SpendContext` whose `tx.body.lockTime`, `tx.body.version` and
     `input.sequence` are those `w32` values (`UInt32.toBitVec`), with
     `index = txIdx` naming an existing input;
  3. making the represented checker's two callbacks
     `SpendContext.checkLockTime`/`checkSequence` of that context, as
     `SpendContext.signatureChecker` does (`view_checker`).

  ## The comparison helper

  `verifyLockTime(txLockTime, threshold, lockTime)` fails unless both
  values lie on the same side of `threshold` and `lockTime ≤ txLockTime`
  (signed `int64` comparisons). `wpVerifyLockTime` proves it returns nil
  exactly when `lockTimeSatisfied` of the three signed values holds.

  Snapshot bodies unfolded: `verifyLockTime` (`Opcode.lean`), `scriptError`.

  Checked claims:
  * `wpVerifyLockTime`: `verifyLockTime` returns nil exactly when
    `lockTimeSatisfied` holds of its arguments' signed values.
  * `sint_W64_uint_toBitVec`: a `uint32` zero-extended to `int64` keeps its
    value.
  * `ownEngine_lockTimeView`: a represented engine yields, without being
    consumed, the lock-time view and its link to `ctx.checker`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError SignatureChecker SpendContext)

namespace TxscriptEngine

/-- `verifyLockTime`'s success condition on signed values: `txLockTime` and
`lockTime` lie on the same side of `threshold`, and `lockTime` does not
exceed `txLockTime`. -/
def lockTimeSatisfied (txLockTime threshold lockTime : Int) : Bool :=
  ((decide (txLockTime < threshold) && decide (lockTime < threshold)) ||
    (decide (threshold ≤ txLockTime) && decide (threshold ≤ lockTime))) &&
  decide (lockTime ≤ txLockTime)

/-- The Go values the lock-time opcodes read from the engine: the
transaction's lock time and version, the input index, the `TxIn` slice and
its pointers, and the current input's pointer and sequence. -/
structure LockTimeView where
  /-- `vm.tx.LockTime` (`uint32`). -/
  lockTime : w32
  /-- `vm.tx.Version` (`int32`, as its bits). -/
  version : w32
  /-- `vm.txIdx` (`int`). -/
  txIdx : w64
  /-- `vm.tx.TxIn` (a `[]*wire.TxIn`). -/
  txIns : GoSlice
  /-- The slice's elements. -/
  txInPtrs : List Loc
  /-- `vm.tx.TxIn[vm.txIdx]`. -/
  input : Loc
  /-- `vm.tx.TxIn[vm.txIdx].Sequence` (`uint32`). -/
  sequence : w32

/-- The Lean side of a lock-time view: a spend context whose lock time,
version and current input's sequence are the view's, and whose
`checkLockTime`/`checkSequence` the checker's callbacks agree with on every
operand in `[0, 2 ^ 39)`. -/
def LockTimeLink (v : LockTimeView) (c : SignatureChecker) : Prop :=
  ∃ (sc : SpendContext) (inp : _root_.BtcVerified.TxIn),
    sc.input = some inp ∧ inp.sequence.toBitVec = v.sequence ∧
    sc.tx.body.lockTime.toBitVec = v.lockTime ∧ sc.tx.body.version.toBitVec = v.version ∧
    (∀ n : Int, 0 ≤ n → n < 2 ^ 39 → c.checkLockTime n = sc.checkLockTime n) ∧
    (∀ n : Int, 0 ≤ n → n < 2 ^ 39 → c.checkSequence n = sc.checkSequence n)

/-- A `uint32` zero-extended to `int64` has its natural value as a signed
value. -/
theorem sint_W64_uint_toBitVec (x : UInt32) :
    sint.Z (W64 (uint.Z x.toBitVec)) = (x.toNat : Int) := by
  have h : uint.Z x.toBitVec = (x.toNat : Int) := rfl
  have hlt := x.toNat_lt
  rw [h]
  word

section
variable [GooseExts] [GoSemanticsFunctions]

/-- The address of field `name` of the engine's embedded transaction
`vm.tx`. -/
noncomputable abbrev txFieldRef (name : GoString) (vm : Loc) : Loc :=
  structFieldRef wire.v2.MsgTx name (structFieldRef txscript.v2.Engine go!"tx" vm)

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- Read-only ownership of the fields a lock-time view names: the
transaction's lock time, version and `TxIn` slice, the input index, the
slice's elements, and the current input's sequence, with the index valid
and naming that input. -/
noncomputable def ownLockTimeView (vm : Loc) (v : LockTimeView) : IProp GF :=
  iprop(txFieldRef go!"LockTime" vm ↦□ v.lockTime ∗ txFieldRef go!"Version" vm ↦□ v.version ∗
    structFieldRef txscript.v2.Engine go!"txIdx" vm ↦□ v.txIdx ∗
    txFieldRef go!"TxIn" vm ↦□ v.txIns ∗ v.txIns ↦*□ v.txInPtrs ∗
    structFieldRef wire.v2.TxIn go!"Sequence" v.input ↦□ v.sequence ∗
    ⌜0 ≤ sint.Z v.txIdx ∧ v.txInPtrs[(sint.Z v.txIdx).toNat]? = some v.input⌝)

/-- The lock-time view's ownership is persistent. -/
instance ownLockTimeView_persistent (vm : Loc) (v : LockTimeView) :
    Persistent (ownLockTimeView (GF := GF) vm v) := by
  unfold ownLockTimeView; infer_instance

/-- **The lock-time interface over `ExtrasRep`** (module header): a view of
the extras' state, its read-only fields available from `X.own`, and the link
of the view to the represented checker. -/
structure LockTimeRep (X : ExtrasRep GF) where
  /-- The Go values the lock-time opcodes read. -/
  view : X.State → LockTimeView
  /-- The extras hold the view's fields read-only. -/
  view_own : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗ ownLockTimeView vm (view st)
  /-- The checker the extras implement runs Core's lock-time rules on the
  view's values. -/
  view_checker : ∀ (st : X.State) (c : SignatureChecker), X.checker st c →
    LockTimeLink (view st) c

/-- A represented engine yields, without being consumed, the lock-time view
of its extras and the view's link to the context's checker. -/
theorem ownEngine_lockTimeView (I : TokenizerRep GF) (X : ExtrasRep GF) (L : LockTimeRep X)
    (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState) :
    ownEngine I X vm F ctx s ⊢
      ownEngine I X vm F ctx s ∗ ownLockTimeView vm (L.view F.extra) ∗
        ⌜LockTimeLink (L.view F.extra) ctx.checker⌝ := by
  unfold ownEngine
  iintro ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  icases L.view_own vm F.mode F.extra $$ Hx with ⟨Hx, #Hv⟩
  isplitl [Hm Hd Ha Hc Hn Hcs Hb Ht Hx]
  · iframe; ipureintro; exact Hrel
  isplitr
  · iexact Hv
  · ipureintro; exact L.view_checker _ _ Hrel.checker

variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- `verifyLockTime(a, t, b)` returns the nil error exactly when
`lockTimeSatisfied` holds of the signed values of `a`, `t` and `b`. -/
theorem wpVerifyLockTime [FuncUnfold txscript.v2.verifyLockTime [] txscript.v2.verifyLockTime.impl]
    (a t b : w64) :
    {{ (True : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.verifyLockTime [])) (Val #a)) (Val #t))
        (Val #b))
    {{ (err : GoInterface), RET #err;
        ⌜err = interface.nil ↔ lockTimeSatisfied (sint.Z a) (sint.Z t) (sint.Z b) = true⌝ }} := by
  wp_start as -
  wp_auto
  repeat' (wp_if_destruct <;> try wp_auto)
  all_goals try (wp_apply wpScriptError; try wp_auto)
  all_goals iapply HΦ
  all_goals ipureintro
  all_goals simp only [lockTimeSatisfied, interface.mkOk, reduceCtorEq, _root_.false_iff,
    _root_.true_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  all_goals omega

end

end TxscriptEngine
end Perennial
