import Txscript.Engine.Loop.ExecEngine
import Txscript.Engine.Loop.ExecRun
import Txscript.Engine.Loop.ExecWitnessTame

/-!
  # The state of the engine's loop

  `LoopState P sc vm tbl` is the invariant of `execute`'s loop for the spend
  `P` (with spend context `sc`): the engine represents some rule state `s` of
  some stage's script (`ownEngine` with the concrete tokenizer and extras),
  the `scripts` elements hold the script bytes, the `scripts` slice owns its
  capacity, `savedFirstStack` holds the scriptSig's stack in the
  scriptPubKey stage under BIP16, and the pure facts `LoopFacts`:

  * `StageRel`: the mode fields the stages keep (flag word, P2SH bit, script
    version, minimal-data flags clear, the recorded witness program), the
    checks `NewEngine` made (`NewEngineChecks`), the
    witness of the spend, the facts of the stage (its script
    index, its script and context, the stack it started on), and for a
    recorded program a hash cache that is not `nil` with the signed input's
    entry holding its spent output, the witness script's index, version 1
    under a taproot context, and `Tame` scripts before the witness script;
  * the run of the stage's whole script from its initial state equals the run
    of the tokenizer's remaining bytes from `s`;
  * the spend's engine-order verdict is the stage's continuation of that run;
  * `StepInv`, `CodeInv`, and the tokenizer's position, error flag and
    length bounds;
  * in a script of signature version `base`, the rule's element-size
    invariant `StateFits` (at most 1,000 elements of at most 520 bytes),
    which the legacy signature handlers read (`LegacyCodeFits`).

  `EndPost` is what `Step` leaves at the end of a script
  (`ExecStepEnd.lean`): an error with a false verdict, the end of the last
  script with the verdict being `CheckErrorCondition(true)`'s, or the loop
  state of the next stage.

  Checked claims:
  * `stateFits_of_facts`: the initial state of a stage whose context has
    signature version `base` satisfies `StateFits`.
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

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements)

/-- The facts of a stage (module header): its script index, no taproot
context in the legacy stages, its script and context, and the stack and
weight it started on. -/
def StageFacts [GooseExts] (P : SpendParams) (F : EngineFrame TokenizerState ExtrasState)
    (ctx : Context) (BL : List (List UInt8)) (stInit : List (List UInt8)) (wInit : Int) :
    Stage → Prop
  | .sig => F.mode.scriptIdx = W64 0 ∧ F.mode.taprootCtx = null ∧ P.sig ≠ [] ∧
      BL = [P.sig, P.pk] ∧ ctx = P.legacyCtx P.sig ∧ stInit = [] ∧ wInit = 0
  | .pk st0 => F.mode.scriptIdx = W64 1 ∧ F.mode.taprootCtx = null ∧ BL = [P.sig, P.pk] ∧
      ctx = P.legacyCtx P.pk ∧ stInit = st0 ∧ wInit = 0 ∧
      runScript P.flags P.chk P.sig [] = .ok st0
  | .redeem st0 => F.mode.scriptIdx = W64 2 ∧ F.mode.taprootCtx = null ∧ P.bip16 = true ∧
      (∃ redeem rest, st0 = redeem :: rest ∧ BL = [P.sig, P.pk, redeem] ∧
        ctx = P.legacyCtx redeem ∧ stInit = rest) ∧ wInit = 0 ∧
      runScript P.flags P.chk P.sig [] = .ok st0
  | .witness => (sint.Z F.mode.scriptIdx).toNat + 1 = BL.length ∧ 0 ≤ sint.Z F.mode.scriptIdx ∧
      sint.Z F.mode.scriptIdx < 4 ∧ ctx.sigVersion ≠ .base ∧
      (F.mode.taprootCtx ≠ null → F.extra.mustSucceed = false)

/-- The initial state of a stage whose context has signature version
`base` holds at most 1,000 elements of at most 520 bytes: the scriptSig
starts on the empty stack, and the scriptPubKey and the redeem script start
on (part of) the scriptSig's final stack, which fits (`run_fits`). -/
theorem stateFits_of_facts [GooseExts] {P : SpendParams}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context}
    {BL stInit : List (List UInt8)} {wInit : Int} {stage : Stage}
    (h : StageFacts P F ctx BL stInit wInit stage) (hb : ctx.sigVersion = .base) :
    _root_.BtcLean.Script.Interpreter.StateFits (ExecState.initial stInit wInit) := by
  have hrun : ∀ st0, runScript P.flags P.chk P.sig [] = .ok st0 →
      _root_.BtcLean.Script.Interpreter.ElementsFit st0 ∧ st0.length ≤ 1000 := by
    intro st0 hr
    unfold runScript at hr
    cases he : run ⟨P.flags, .base, P.chk, P.sig⟩ P.sig (ExecState.initial [] 0) with
    | error e => rw [he] at hr; cases hr
    | ok s' =>
      rw [he] at hr
      simp only [Except.map, Except.ok.injEq] at hr
      subst hr
      obtain ⟨h1, -, h3⟩ := _root_.BtcLean.Script.Interpreter.run_fits
        (s := ExecState.initial [] 0)
        ⟨by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
          by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
          by simp [ExecState.initial]⟩ he
      exact ⟨h1, by omega⟩
  cases stage with
  | sig =>
    obtain ⟨-, -, -, -, -, rfl, -⟩ := h
    exact ⟨by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
      by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
      by simp [ExecState.initial]⟩
  | pk st0 =>
    obtain ⟨-, -, -, -, rfl, -, hr⟩ := h
    obtain ⟨h1, h2⟩ := hrun _ hr
    exact ⟨h1, by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
      by simpa [ExecState.initial] using h2⟩
  | redeem st0 =>
    obtain ⟨-, -, -, ⟨redeem, rest, rfl, -, -, rfl⟩, -, hr⟩ := h
    obtain ⟨h1, h2⟩ := hrun _ hr
    exact ⟨h1.of_subset (fun x hx => List.mem_cons_of_mem _ hx),
      by simp [ExecState.initial, _root_.BtcLean.Script.Interpreter.ElementsFit],
      by simp only [List.length_cons] at h2; simp [ExecState.initial]; omega⟩
  | witness => exact absurd hb h.2.2.2.1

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
  /-- The data stack does not check minimal numbers. -/
  dmin : F.mode.dstackMinimal = false
  /-- The alt stack does not check minimal numbers. -/
  amin : F.mode.astackMinimal = false
  /-- The recorded witness program. -/
  witness : Setup.WitnessModeRel P.wp F.mode
  /-- The checks `NewEngine` made. -/
  checks : NewEngineChecks P.flags P.sig P.pk P.witness P.bip16 P.wp
  /-- The witness is the spend's. -/
  witnessEq : P.witness = P.sc.tx.inputWitness P.sc.index
  /-- The clean-stack policy bit is clear. -/
  cleanOff : hasFlagBit P.word flagCleanStack = false
  /-- No policy bit is set. -/
  policy : PolicyOff P.word
  /-- Without a recorded program there is no taproot context. -/
  wpNone : P.wp = none → F.mode.taprootCtx = null
  /-- The stage's own facts. -/
  facts : StageFacts P F ctx BL stInit wInit stage
  /-- With a recorded program, the hash cache is not `nil` and the signed
  input's previous-output entry holds its spent output. -/
  ready : P.wp ≠ none → F.extra.sig.hashCache ≠ null ∧
    ∀ o, P.sc.spentOutputs[P.sc.index]? = some o →
      F.extra.prevOutEntries[P.sc.index]? = some (some o)
  /-- A witness script runs at the witness script's index. -/
  widx : stage = .witness → F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2)
  /-- With a recorded program, a script before the witness script is
  `Tame`. -/
  tame : P.wp ≠ none → stage ≠ .witness → Tame ctx.script
  /-- A taproot context runs a version 1 program. -/
  tapVersion : F.mode.taprootCtx ≠ null → F.mode.witnessVersion = W64 1

/-- The saved stack (module header): in the scriptPubKey stage under BIP16,
`savedFirstStack` lists the scriptSig's stack bottom first. -/
def SavedRel (P : SpendParams) (stage : Stage) (items : List (List w8)) : Prop :=
  ∀ st0, stage = .pk st0 → P.bip16 = true → items = (st0.map ofU8).reverse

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

/-- The resources of the loop state other than the engine (module header). -/
noncomputable def ownLoopRes (P : SpendParams) (vm tbl : Loc) (stage : Stage)
    (F : EngineFrame TokenizerState ExtrasState) (BL : List (List UInt8)) : IProp GF :=
  iprop(ownScripts F.extra.sig.scriptList BL ∗
    ownSliceCap GoSlice F.extra.sig.scripts (DFrac.own 1) ∗ isOpcodeTable tbl ∗
    (∃ items, ownElements F.extra.saved items ∗ ⌜SavedRel P stage items⌝) ∗
    ⌜tokenizerRef vm ≠ null⌝)

/-- **The loop state** (module header). -/
noncomputable def LoopState (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) : IProp GF :=
  iprop(∃ (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
      (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int),
    ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s ∗ ownLoopRes P vm tbl stage F BL ∗
    ⌜LoopFacts P stage F ctx s BL stInit wInit⌝)

/-- What `CheckErrorCondition(true)` reads, with the verdict its decision
gives (module header). -/
noncomputable def ownDone (P : SpendParams) (vm : Loc) : IProp GF :=
  iprop(∃ (m : EngineMode) (scr : GoSlice) (must : Bool) (st : List (List UInt8)),
    ownMode vm m ∗ structFieldRef txscript.v2.Engine go!"scripts" vm ↦ scr ∗ ownMust m must ∗
    ownDStack vm m st ∗
    ⌜P.verdict = checkErrorB m scr.len must true st ∧ st.length < 2 ^ 31⌝)

/-- **What `Step` leaves at the end of a script** (module header). -/
noncomputable def EndPost (P : SpendParams) (sc : SpendContext) (vm tbl : Loc) (done : Bool)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ interface.nil ∧ P.verdict = false⌝ ∨
    (⌜done = true ∧ err = interface.nil⌝ ∗ ownDone P vm) ∨
    (⌜done = false ∧ err = interface.nil⌝ ∗ LoopState P sc vm tbl))

end

end Exec
end TxscriptEngine
end Perennial
