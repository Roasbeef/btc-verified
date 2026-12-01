import Txscript.Engine.Loop.ExecLoopState
import Txscript.Engine.FlagsMinimal

/-!
  # The state of the engine's loop, MINIMALDATA free

  The loop state of `ExecLoopState.lean` (`StageRel`, `LoopFacts`,
  `LoopState`, `EndPost`) asks for both stacks' minimal-data flags clear and
  for `PolicyOff` of the flag word. The definitions here, in the namespace
  `Exec.Minimal`, are the same with four fields of `StageRel` changed:
  `dmin` and `amin` say each stack's minimal-data flag is the flag word's
  MINIMALDATA bit (`NewEngine` sets both from it), `policy` is
  `PolicyOffMinimal`, `cleanOff` is gone (CLEANSTACK is free), and `ready`
  no longer asks for a hash cache or a
  resolved previous output, only for one previous-output entry per spent
  output with a recorded program (`NewEngine` fetches one per input, or
  records only the signed input's in a list of that length). `LoopFacts`,
  `LoopState` and `EndPost` are restated over this `StageRel` (`LoopFacts`
  with the element-size field `fits` of `Exec.LoopFacts`); `StageFacts`,
  `SavedRel` and `ownLoopRes` are those of `Exec`. `ownDone` is restated with
  the verdict being the final `CheckErrorCondition`'s decision for
  `cleanMode` of the mode (the CLEANSTACK bit cleared): with the bit set,
  btcd's final check may fail where the rule accepts, never the reverse
  (`checkErrorB_cleanMode`).

  With MINIMALDATA set, `Step` may return an error where the rule's step
  succeeds (a non-minimal push or number), so the end-of-script result is
  `EndPostStrict`: `EndPost` with, in place of an error with a false
  verdict, any non-nil error.

  Checked claims:
  * `endPost_strict`: `EndPost` entails `EndPostStrict`.
  * `hasFlagBit_cleanMode`, `checkErrorB_cleanMode`: `cleanMode` clears
    CLEANSTACK, and clearing it only turns failures of
    `CheckErrorCondition`'s decision into successes.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable)
open _root_.BtcLean.Script (Context ExecState SpendContext)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements)


/-- The mode with the CLEANSTACK bit of its flag word cleared: the mode whose
final `CheckErrorCondition` decides the rule's verdict (module header). -/
abbrev cleanMode (m : EngineMode) : EngineMode :=
  { m with flags := m.flags &&& ~~~flagCleanStack }

/-- The CLEANSTACK bit of `cleanMode m` is clear. -/
theorem hasFlagBit_cleanMode (m : EngineMode) :
    hasFlagBit (cleanMode m).flags flagCleanStack = false := by
  change decide ((m.flags &&& ~~~flagCleanStack) &&& flagCleanStack = flagCleanStack) = false
  simp only [decide_eq_false_iff_not]
  bv_decide

/-- `CheckErrorCondition`'s decision with the CLEANSTACK bit cleared is true
whenever it is true with the bit as set: the bit only adds a failure. -/
theorem checkErrorB_cleanMode [GooseExts] (m : EngineMode) (n : w64) (must final : Bool)
    (st : List (List UInt8)) (h : checkErrorB m n must final st = true) :
    checkErrorB (cleanMode m) n must final st = true := by
  have hc := hasFlagBit_cleanMode m
  have hw : ∀ v, (cleanMode m).witnessActive v = m.witnessActive v := fun _ => rfl
  unfold checkErrorB at h ⊢
  simp only [hc, hw, Bool.false_eq_true, false_or] at ⊢
  revert h
  split_ifs <;> simp_all

/-- The facts every stage keeps (module header). -/
structure StageRel [GooseExts] (P : SpendParams) (stage : Stage)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (BL : List (List UInt8))
    (stInit : List (List UInt8)) (wInit : Int) : Prop where
  /-- The flag word. -/
  word : F.mode.flags = P.word
  /-- The P2SH bit. -/
  bip16 : F.mode.bip16 = P.bip16
  /-- Script version 0. -/
  version : F.mode.version = W16 0
  /-- The data stack checks minimal numbers exactly when the MINIMALDATA bit
  is set. -/
  dmin : F.mode.dstackMinimal = hasFlagBit P.word flagMinimalData
  /-- The alt stack checks minimal numbers exactly when the MINIMALDATA bit
  is set. -/
  amin : F.mode.astackMinimal = hasFlagBit P.word flagMinimalData
  /-- The recorded witness program. -/
  witness : Setup.WitnessModeRel P.wp F.mode
  /-- The checks `NewEngine` made. -/
  checks : NewEngineChecks P.flags P.sig P.pk P.witness P.bip16 P.wp
  /-- The witness is the spend's. -/
  witnessEq : P.witness = P.sc.tx.inputWitness P.sc.index
  /-- No policy bit other than MINIMALDATA is set. -/
  policy : PolicyOffMinimal P.word
  /-- Without a recorded program there is no taproot context. -/
  wpNone : P.wp = none → F.mode.taprootCtx = null
  /-- The stage's own facts. -/
  facts : StageFacts P F ctx BL stInit wInit stage
  /-- With a recorded program, there is one previous-output entry per spent
  output, resolved or not. -/
  ready : P.wp ≠ none → F.extra.prevOutEntries.length = P.sc.spentOutputs.length
  /-- A witness script runs at the witness script's index. -/
  widx : stage = .witness → F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2)
  /-- With a recorded program, a script before the witness script is
  `Tame`. -/
  tame : P.wp ≠ none → stage ≠ .witness → Tame ctx.script
  /-- A taproot context runs a version 1 program. -/
  tapVersion : F.mode.taprootCtx ≠ null → F.mode.witnessVersion = W64 1


/-- The pure facts of the loop state (module header). -/
structure LoopFacts [GooseExts] (P : SpendParams) (stage : Stage)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (BL : List (List UInt8)) (stInit : List (List UInt8)) (wInit : Int) : Prop where
  /-- The stage's facts. -/
  rel : StageRel P stage F ctx BL stInit wInit
  /-- The run from the start of the script is the run from here. -/
  runEq : run ctx ctx.script (ExecState.initial stInit wInit) = run ctx (toU8 F.tok.remaining) s
  /-- The verdict is the stage's continuation of the run. -/
  verdict : P.verdict = stage.cont P (run ctx ctx.script (ExecState.initial stInit wInit))
  /-- The rule-state invariant. -/
  inv : StepInv ctx s
  /-- The tokenizer's position is one before the rule's. -/
  pos : F.tok.position + 1 = s.opcodePosition
  /-- Each token read so far took at least one byte. -/
  posLe : s.opcodePosition ≤ F.tok.offset
  /-- The tokenizer has no error. -/
  notFailed : F.tok.failed = false
  /-- The script is shorter than `2 ^ 31` bytes. -/
  short : F.tok.script.length < 2 ^ 31
  /-- The running script tokenizes. -/
  tokenizes : (_root_.BtcLean.Script.Token.tokenize ctx.script).isSome = true
  /-- The extras' signature view names the running script. -/
  viewScript : toU8 F.extra.sig.scriptBytes = ctx.script
  /-- Some bytes are left. -/
  pending : F.tok.remaining ≠ []
  /-- The bytes left tokenize. -/
  remTok : (_root_.BtcLean.Script.Token.tokenize (toU8 F.tok.remaining)).isSome = true
  /-- The bytes left and the script code are whole-token suffixes of the
  script. -/
  codeInv : CodeInv ctx (toU8 F.tok.remaining) s
  /-- In a script of signature version `base`, the stack and alt stack hold
  at most 1,000 elements of at most 520 bytes (`StateFits`). -/
  fits : ctx.sigVersion = .base → _root_.BtcLean.Script.Interpreter.StateFits s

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
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]


/-- What `CheckErrorCondition(true)` reads, with the verdict being its
decision for the mode with CLEANSTACK cleared (module header). -/
noncomputable def ownDone (P : SpendParams) (vm : Loc) : IProp GF :=
  iprop(∃ (m : EngineMode) (scr : GoSlice) (must : Bool) (st : List (List UInt8)),
    ownMode vm m ∗ structFieldRef txscript.v2.Engine go!"scripts" vm ↦ scr ∗ ownMust m must ∗
    ownDStack vm m st ∗
    ⌜P.verdict = checkErrorB (cleanMode m) scr.len must true st ∧ st.length < 2 ^ 31⌝)

/-- **The loop state** (module header). -/
noncomputable def LoopState (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) : IProp GF :=
  iprop(∃ (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
      (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int),
    ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s ∗ ownLoopRes P vm tbl stage F BL ∗
    ⌜LoopFacts P stage F ctx s BL stInit wInit⌝)


/-- **What `Step` leaves at the end of a script** (module header). -/
noncomputable def EndPost (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) (done : Bool)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ interface.nil ∧ P.verdict = false⌝ ∨
    (⌜done = true ∧ err = interface.nil⌝ ∗ ownDone P vm) ∨
    (⌜done = false ∧ err = interface.nil⌝ ∗ LoopState P sc vm tbl))

/-- **What `Step` leaves at the end of a script, accept-only** (module
header): a non-nil error, the end of the last script with the verdict being
`CheckErrorCondition(true)`'s, or the loop state of the next stage. -/
noncomputable def EndPostStrict (P : SpendParams) (sc : SpendContext) (vm tbl : Loc)
    (done : Bool) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ interface.nil⌝ ∨
    (⌜done = true ∧ err = interface.nil⌝ ∗ ownDone P vm) ∨
    (⌜done = false ∧ err = interface.nil⌝ ∗ LoopState P sc vm tbl))

/-- `EndPost` entails `EndPostStrict`. -/
theorem endPost_strict (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) (done : Bool)
    (err : GoInterface) :
    EndPost (GF := GF) P sc vm tbl done err ⊢ EndPostStrict P sc vm tbl done err := by
  unfold EndPost EndPostStrict
  iintro (%H | H | H)
  · ileft
    ipureintro
    exact H.1
  · iright
    ileft
    iexact H
  · iright
    iright
    iexact H

end

end Minimal
end Exec
end TxscriptEngine
end Perennial
