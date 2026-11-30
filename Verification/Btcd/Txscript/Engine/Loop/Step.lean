import Txscript.Engine.Loop.Execute
import Txscript.Engine.Loop.StepRep
import Txscript.Stack.Depth

/-!
  # `Step` on a token that is not the last of its script

  btcd's `vm.Step()` (`engine.go:1027-1141`) checks the program counter,
  reads the next token (`tokenizer.Next()`), runs `executeOpcode` on it,
  fails when the data and alt stacks together hold more than 1,000 items,
  increments `opcodeIdx`, and, when the tokenizer is done, closes the script
  (balanced conditionals, alt stack and counters reset, the move to the next
  script). The Lean rule's `step ctx token nextByte s` is `dispatch` followed
  by `checkStackSize` (the same 1,000-item check, and the opcode position
  increment), and `Interpreter.run` applies it once per token read by
  `Token.read` (`run_cons_of_read`).

  `refines_step` covers a `Step` whose token is not the last one of the
  running script (`Done()` false after the opcode): it returns
  `(false, nil)` exactly when the Lean `step` on the token succeeds, with the
  engine representing the new state and the tokenizer advanced; otherwise a
  non-nil error. The end-of-script branch (conditional balance, the alt
  stack reset, P2SH and witness-program transitions) is not covered here.

  Assumptions, all stated in the theorem: the `StepRep` interface (tokenizer
  `Next`/`Done`/`Data` and `op`, the extras' `opcodeIdx`, `checkValidPC`
  under `ValidPC`); `Next()` reads a token and `Done()` is false after it;
  the assumptions of `refines_executeOpcode` for that token; and that a
  successful `dispatch` leaves fewer than `2 ^ 30` stack items (so the
  `int32` sum of the depths is exact).

  Snapshot bodies unfolded: `Engine.Step` (`Engine.lean`), and through the
  triples used `stack.Depth`, `scriptError` and `executeOpcode`.

  Checked claims:
  * `refines_step`: the statement above.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError Token)
open _root_.BtcVerified.Script.Interpreter (countOpcode dispatch step checkStackSize)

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

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- What `Step` leaves: on a Lean success, `done = false`, the nil error and
the engine representing the new state; on a Lean failure, a non-nil error and
the engine representing some state. -/
noncomputable def StepPost (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context)
    (r : Except ScriptError ExecState) (done : Bool) (err : GoInterface) : IProp GF :=
  match r with
  | .ok s' => iprop(⌜done = false ∧ err = interface.nil⌝ ∗ ownEngine I X vm F ctx s')
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ s', ownEngine I X vm F ctx s')

variable {I X}

/-- **`Step` on a non-final token.** With `StepRep`, the program counter
valid, `Next()` reading a token after which `Done()` is false, the
assumptions of `refines_executeOpcode` for that token and a stack bound on the
dispatch result: `vm.Step()` returns `(false, nil)` exactly when the Lean
`step` on the token succeeds, and the engine then represents the new state
with the tokenizer advanced; otherwise it returns a non-nil error. -/
theorem refines_step (R : StepRep I X) {pre : StepPre I X}
    (vm : Loc) (F : EngineFrame I.State X.State) (ctx : Context) (s : ExecState)
    (hvalid : R.ValidPC F.mode F.extra) (hnext : (R.next F.tok).1 = true)
    (D : DispatchRefines I X pre (R.lastByte (R.next F.tok).2))
    (hcov : ExecCover I X F)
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
        StepPost I X vm { F with tok := (R.next F.tok).2 } ctx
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
  icases R.openOp (tokenizerRef vm) (R.next F.tok).2 $$ Ht with ⟨%opp, %name, Hopf, #Hop, Ht⟩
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
  have hcov' : ExecCover I X { F with tok := (R.next F.tok).2 } :=
    ⟨hcov.minimal, hcov.constScriptCode⟩
  wp_apply (refines_executeOpcode _ D vm opp dsl _ ctx s name _ hcov' hep hpre) $$ [Heng]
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
    rw [handlerPost_error]
    icases Hpost with ⟨%Herr, Hpost⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    simp only [bind, Except.bind, StepPost]
    isplitr
    · ipureintro; exact Herr
    iexact Hpost
  | ok s1 =>
    rw [handlerPost_ok]
    icases Hpost with ⟨%Herr, Heng⟩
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
      simp only [bind, Except.bind, checkStackSize, hbig, ↓reduceIte, StepPost,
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
      simp only [bind, Except.bind, checkStackSize, hbig, ↓reduceIte, StepPost]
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
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iapply (ownEngine_unfold I X vm _ ctx _).2
      iframe
      ipureintro; exact Hrel3

end

end TxscriptEngine
end Perennial
