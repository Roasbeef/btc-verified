import Txscript.Engine.Loop.StepOfInv
import Txscript.Engine.Loop.ExecuteMinimal

/-!
  # `Step` on a token that is not the last of its script, MINIMALDATA free

  `refines_step` (`Step.lean`) assumes `ExecCover`: MINIMALDATA and
  CONST_SCRIPTCODE off. With MINIMALDATA free, `executeOpcode` is accept-only
  (`refines_executeOpcode_minimal`), and so is `Step`: `StepPostStrict` is
  `StepPost` with, on a Lean success, the further outcome of a non-nil error
  and the engine representing some state. The proofs are those of
  `refines_step`, `refines_step_inv` and `refines_step_concrete`, with the
  accept-only `executeOpcode` triple and one more branch for its error on a
  Lean success, where `Step` returns that error.

  Checked claims:
  * `stepPostStrict_of_error`: a non-nil error with some represented state
    meets `StepPostStrict`, whatever the Lean result.
  * `refines_step_strict`, `refines_step_inv_strict`,
    `refines_step_concrete_strict`: given an accept-only dispatch refinement
    and CONST_SCRIPTCODE off, with the other assumptions of `refines_step`,
    `refines_step_inv` and `refines_step_concrete`, `vm.Step()` returns
    `(false, nil)` only when the Lean `step` on the token succeeds, the engine
    then representing the new state, and returns a non-nil error whenever the
    Lean `step` fails.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState LittleEndianUint16Spec LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataPush [] txscript.v2.checkMinimalDataPush.impl]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- What `Step` leaves, accept-only: on a Lean success, either `done = false`,
the nil error and the engine representing the new state, or a non-nil error
and the engine representing some state; on a Lean failure, a non-nil error
and the engine representing some state. -/
noncomputable def StepPostStrict (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (done : Bool) (err : GoInterface) : IProp GF :=
  match r with
  | .ok s' => iprop((⌜done = false ∧ err = interface.nil⌝ ∗ ownEngine I X vm F ctx s') ∨
      (⌜err ≠ interface.nil⌝ ∗ ∃ s'', ownEngine I X vm F ctx s''))
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s')

/-- A non-nil error with the engine representing some state meets
`StepPostStrict`, whatever the Lean result. -/
theorem stepPostStrict_of_error (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (done : Bool) (err : GoInterface) :
    iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s') ⊢
      StepPostStrict I X vm F ctx r done err := by
  cases r with
  | ok s' =>
    iintro H
    unfold StepPostStrict
    iright
    iexact H
  | error e =>
    iintro H
    unfold StepPostStrict
    iexact H

variable {I X}

/-- **`Step` on a non-final token, MINIMALDATA free.** With `StepRep`, the
program counter valid, `Next()` reading a token after which `Done()` is false,
an accept-only dispatch refinement for that token, CONST_SCRIPTCODE off, the
other assumptions of `refines_executeOpcode_minimal` and a stack bound on the
dispatch result: `vm.Step()` returns `(false, nil)` only when the Lean `step`
on the token succeeds, the engine then representing the new state with the
tokenizer advanced, and returns a non-nil error whenever it fails. -/
theorem refines_step_strict (R : StepRep I X) {pre : StepPre I X}
    (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState)
    (hvalid : R.ValidPC F.mode F.extra) (hnext : (R.next F.tok).1 = true)
    (D : DispatchRefinesStrict I X pre (R.lastByte (R.next F.tok).2))
    (hcs : hasFlagBit F.mode.flags flagConstScriptCode = false)
    (hep : ExecPre I X { F with tok := (R.next F.tok).2 } s (R.lastByte (R.next F.tok).2)
      (R.lastData (R.next F.tok).2))
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (R.lastByte (R.next F.tok).2)) s = .ok s1 →
      pre { F with tok := (R.next F.tok).2 } ctx s1 (R.lastData (R.next F.tok).2))
    (hsize : ∀ s1, dispatch ctx ⟨UInt8.ofBitVec (R.lastByte (R.next F.tok).2),
        toU8 (R.lastData (R.next F.tok).2)⟩ (I.offset (R.next F.tok).2) s = .ok s1 →
      s1.stack.length + s1.altStack.length < 2 ^ 30)
    (hdone : R.done (R.next F.tok).2 = false) :
    {{ (ownEngine I X vm F ctx s : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        StepPostStrict I X vm { F with tok := (R.next F.tok).2 } ctx
          (step ctx ⟨UInt8.ofBitVec (R.lastByte (R.next F.tok).2),
            toU8 (R.lastData (R.next F.tok).2)⟩ (I.offset (R.next F.tok).2) s) done err }} := by
  wp_start as He
  icases (ownEngine_unfold I X vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  wp_auto
  wp_apply R.checkValidPC vm F.mode F.extra hvalid $$ [$Hm $Hx] as ⟨Hm, Hx⟩
  wp_apply R.wpNext (tokenizerRef vm) F.tok $$ [$Ht] as Ht
  rw [hnext]
  wp_auto
  icases R.openOp (tokenizerRef vm) F.tok hnext $$ Ht with ⟨%opp, %name, Hopf, #Hop, Ht⟩
  wp_auto
  ispecialize Ht $$ Hopf
  wp_apply R.wpData (tokenizerRef vm) (R.next F.tok).2 $$ [$Ht] as %dsl ⟨Ht, #Hd⟩
  have hrel' : FrameRel I X { F with tok := (R.next F.tok).2 } ctx :=
    ⟨Hrel.flags, Hrel.sigVersion, by rw [Hrel.script]; simp [R.next_script], Hrel.dstackMinimal,
      Hrel.checker⟩
  ihave Heng : ownEngine I X vm { F with tok := (R.next F.tok).2 } ctx s $$
    [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold I X vm _ ctx s).2
    iframe
    ipureintro; exact hrel'
  wp_apply (refines_executeOpcode_minimal _ D vm opp dsl { F with tok := (R.next F.tok).2 }
      ctx s name _ hcs hep hpre) $$ [Heng]
    as %err Hpost
  · isplitl [Heng]
    · iexact Heng
    isplitr <;> iassumption
  have hstep : ∀ tok nb, step ctx tok nb s = (dispatch ctx tok nb s >>= checkStackSize) :=
    fun _ _ => rfl
  rw [hstep]
  cases hd : dispatch ctx ⟨UInt8.ofBitVec (R.lastByte (R.next F.tok).2),
      toU8 (R.lastData (R.next F.tok).2)⟩ (I.offset (R.next F.tok).2) s with
  | error e =>
    rw [handlerPostStrict_error]
    icases Hpost with ⟨%Herr, Hpost⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    simp only [bind, Except.bind, StepPostStrict]
    isplitr
    · ipureintro; exact Herr
    iexact Hpost
  | ok s1 =>
    rw [handlerPostStrict_ok]
    icases Hpost with (⟨%Herr, Heng⟩ | ⟨%Herr, Hpost⟩)
    swap
    · -- the minimal-push check failed where the rule's `dispatch` succeeds
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      iapply stepPostStrict_of_error
      isplitr
      · ipureintro; exact Herr
      iexact Hpost
    subst Herr
    wp_auto
    have hs1 := hsize s1 hd
    icases ownEngine_stacks I X vm _ ctx s1 $$ Heng with ⟨Hds, Has, %Hrel2, Hclose⟩
    wp_apply wpDepth (dstackRef vm) F.mode.dstackMinimal (s1.stack.map ofU8) $$ [$Hds] as Hds
    wp_apply wpDepth (astackRef vm) F.mode.astackMinimal (s1.altStack.map ofU8) $$ [$Has]
      as Has
    have hsum : sint.Z (W32 ((List.map ofU8 s1.stack).length : Int) +
        W32 ((List.map ofU8 s1.altStack).length : Int)) =
        ((s1.stack.length + s1.altStack.length : Nat) : Int) := by
      simp only [List.length_map]
      have h1 : s1.stack.length < 2 ^ 30 := by omega
      have h2 : s1.altStack.length < 2 ^ 30 := by omega
      word
    have h1000 : sint.Z (W32 1000) = 1000 := by word
    wp_if_destruct
    · -- more than 1,000 stack items
      have hbig : 1000 < s1.stack.length + s1.altStack.length := by omega
      simp only [bind, Except.bind, checkStackSize, hbig, ↓reduceIte, StepPostStrict,
        txscript.v2.ErrStackOverflow]
      wp_apply wpScriptError
      iapply HΦ
      isplitr
      · ipureintro; exact scriptErrorValue_ne_nil _ _
      iexists s1
      iapply Hclose $$ [Hds] [Has]
      · iexact Hds
      · iexact Has
    · have hbig : ¬ 1000 < s1.stack.length + s1.altStack.length := by omega
      simp only [bind, Except.bind, checkStackSize, hbig, ↓reduceIte, StepPostStrict]
      ispecialize Hclose $$ Hds Has
      icases (ownEngine_unfold I X vm _ ctx _).1 $$ Hclose with
        ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel3⟩
      icases R.openOpcodeIdx vm F.mode F.extra $$ Hx with ⟨%w, Hidx, Hx⟩
      wp_auto
      ispecialize Hx $$ %_ Hidx
      wp_apply R.wpDone (tokenizerRef vm) (R.next F.tok).2 $$ [$Ht] as Ht
      rw [hdone]
      wp_auto
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iapply (ownEngine_unfold I X vm _ ctx _).2
      iframe
      ipureintro; exact Hrel3

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

/-- **`Step` on a non-final token, under `StepInv`, MINIMALDATA free.** As
`refines_step_strict`,
with the stack-size and operation-count hypotheses replaced by the rule-state
invariant: with `StepRep`, the program counter valid, `Next()` reading a
token after which `Done()` is false, the tokenizer's position, offset and
`CountedNoData` facts, the dispatch refinement and its precondition after
counting: `vm.Step()` returns `(false, nil)` only when the Lean `step` on the
token succeeds, the engine then representing the new state, and a non-nil
error whenever it fails. -/
theorem refines_step_inv_strict (R : StepRep I X) {pre : StepPre I X}
    (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState)
    (hvalid : R.ValidPC F.mode F.extra) (hnext : (R.next F.tok).1 = true)
    (D : DispatchRefinesStrict I X pre (R.lastByte (R.next F.tok).2))
    (hcs : hasFlagBit F.mode.flags flagConstScriptCode = false) (hinv : StepInv ctx s)
    (hpos : I.opcodePos (R.next F.tok).2 = (s.opcodePosition : Int))
    (hoff : I.offset (R.next F.tok).2 < 2 ^ 31) (hposSmall : s.opcodePosition < 2 ^ 31)
    (hnd : CountedNoData (R.lastByte (R.next F.tok).2) (toU8 (R.lastData (R.next F.tok).2)))
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (R.lastByte (R.next F.tok).2)) s = .ok s1 →
      pre { F with tok := (R.next F.tok).2 } ctx s1 (R.lastData (R.next F.tok).2))
    (hdone : R.done (R.next F.tok).2 = false) :
    {{ (ownEngine I X vm F ctx s : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        StepPostStrict I X vm { F with tok := (R.next F.tok).2 } ctx
          (step ctx ⟨UInt8.ofBitVec (R.lastByte (R.next F.tok).2),
            toU8 (R.lastData (R.next F.tok).2)⟩ (I.offset (R.next F.tok).2) s) done err }} :=
  refines_step_strict R vm F ctx s hvalid hnext D hcs
    ⟨hpos, hinv.small, hoff, hposSmall, hinv.opCount_lt, hnd⟩ hpre
    (fun _ hd => hinv.dispatch_small hd) hdone

variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- **`Step` on a non-final token, concrete tokenizer and extras, MINIMALDATA
free.** For the
`StepRep` of the tokenizer worker's `ownTokenizer` and the extras of the
spend `sc`, a tokenizer state whose script is shorter than `2 ^ 31` bytes
and on which `next` reads a token after which `Done()` is false, `StepInv`,
the opcode positions agreeing, the dispatch refinement and its
precondition after counting, CONST_SCRIPTCODE off: `vm.Step()` returns
`(false, nil)` only when the Lean `step` on the token succeeds, the engine then
representing the new state, and a non-nil error whenever it fails. -/
theorem refines_step_concrete_strict (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (sc : SpendContext)
    {pre : StepPre (Setup.tokenizerRep GF) (Setup.extrasRep GF sc)} (vm : Loc)
    (F : EngineFrame TokenizerState Setup.ExtrasState) (ctx : Context) (s : ExecState)
    (hnext : F.tok.next.1 = true) (hscript : F.tok.script.length < 2 ^ 31)
    (D : DispatchRefinesStrict (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) pre
      (Setup.lastByteOf F.tok.next.2))
    (hcs : hasFlagBit F.mode.flags flagConstScriptCode = false) (hinv : StepInv ctx s)
    (hpos : F.tok.next.2.position = (s.opcodePosition : Int))
    (hposSmall : s.opcodePosition < 2 ^ 31)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1 →
      pre { F with tok := F.tok.next.2 } ctx s1 F.tok.next.2.lastData)
    (hdone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false) :
    {{ (ownEngine (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) vm F ctx s : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        StepPostStrict (Setup.tokenizerRep GF) (Setup.extrasRep GF sc) vm
          { F with tok := F.tok.next.2 }
          ctx (step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2),
            toU8 F.tok.next.2.lastData⟩ F.tok.next.2.offset s) done err }} :=
  refines_step_inv_strict (Setup.stepRep le16 le32 sc) vm F ctx s trivial hnext D hcs hinv
    hpos
    (lt_of_le_of_lt (offset_next_le F.tok hnext) hscript) hposSmall
    (countedNoData_next F.tok hnext) hpre hdone

end

end TxscriptEngine
end Perennial
