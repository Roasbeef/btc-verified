import Txscript.Engine.Loop.ExecMid
import Txscript.Engine.Loop.ExecStepEndMinimal
import Txscript.Engine.Loop.TableMinimal

/-!
  # `Step` inside a script, in the loop state, MINIMALDATA free

  The loop-state lemmas of `ExecMid.lean` over the loop state of
  `ExecLoopStateMinimal.lean`, in the namespace `Exec.Minimal`, with the
  same proofs: `StageRel.retok`, `scriptIdx_nonneg`, `pos_next_loop`,
  `posSmall_loop`, `loopFacts_step`. `execCover_loop` is replaced by
  `constScriptCode_loop` (CONST_SCRIPTCODE is off), and `dispatchCover_legacy`
  now gives `DispatchCoverMinimal`, from `PolicyOffMinimal` alone.

  Checked claims:
  * `Exec.Minimal.StageRel.retok`, `Exec.Minimal.scriptIdx_nonneg`,
    `Exec.Minimal.pos_next_loop`, `Exec.Minimal.posSmall_loop`,
    `Exec.Minimal.loopFacts_step`: the statements of `ExecMid.lean`.
  * `Exec.Minimal.constScriptCode_loop`: in the loop state the
    CONST_SCRIPTCODE bit is clear.
  * `Exec.Minimal.dispatchCover_legacy`: for a spend without a witness
    program, after counting the next token's opcode, `DispatchCoverMinimal`
    holds of the advanced frame.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable LittleEndianUint16Spec
  LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize run)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState ownExtras extrasRep tokenizerRep)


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
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]

/-- The stage relation does not read the tokenizer. -/
theorem StageRel.retok {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (h : StageRel P stage F ctx BL stInit wInit) (t : TokenizerState) :
    StageRel P stage { F with tok := t } ctx BL stInit wInit :=
  ⟨h.word, h.bip16, h.version, h.dmin, h.amin, h.witness, h.checks, h.witnessEq,
    h.policy, h.wpNone, by cases stage <;> exact h.facts, h.ready, h.widx, h.tame,
    h.tapVersion⟩

/-- In the loop state the script index is non-negative. -/
theorem scriptIdx_nonneg {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) : 0 ≤ sint.Z F.mode.scriptIdx := by
  have h := hf.rel.facts
  cases stage with
  | sig =>
    rw [h.1, show (W64 0) = W64 ((0 : Nat) : Int) from rfl, sint_W64_small 0 (by omega)]
    omega
  | pk _ =>
    rw [h.1, show (W64 1) = W64 ((1 : Nat) : Int) from rfl, sint_W64_small 1 (by omega)]
    omega
  | redeem _ =>
    rw [h.1, show (W64 2) = W64 ((2 : Nat) : Int) from rfl, sint_W64_small 2 (by omega)]
    omega
  | witness => exact h.2.1


/-- In the loop state, the CONST_SCRIPTCODE bit of the mode's flag word is
clear. -/
theorem constScriptCode_loop {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) :
    hasFlagBit F.mode.flags flagConstScriptCode = false := by
  rw [hf.rel.word]; exact hf.rel.policy.constScriptCode

/-- In the loop state, after a `next` that reads a token the tokenizer's
position is the rule's opcode position. -/
theorem pos_next_loop {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnext : F.tok.next.1 = true) :
    F.tok.next.2.position = (s.opcodePosition : Int) := by
  have h := (offset_position_next F.tok hf.notFailed hnext).2.1
  have := hf.pos
  omega

/-- In the loop state, when `next` reads a token the rule's opcode position
is below `2 ^ 31`. -/
theorem posSmall_loop {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnext : F.tok.next.1 = true) :
    s.opcodePosition < 2 ^ 31 := by
  have h1 := (offset_position_next F.tok hf.notFailed hnext).1
  have h2 := offset_next_le F.tok hnext
  have := hf.posLe
  have := hf.short
  omega

/-- **The loop facts after a step inside a script.** In the loop state, when
`next` reads a token after which the tokenizer is not done and the rule's
`step` on that token succeeds with `s'`, the loop facts hold of the advanced
frame and `s'`. -/
theorem loopFacts_step {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s s' : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hscript : ctx.script = toU8 F.tok.script)
    (hnext : F.tok.next.1 = true)
    (hndone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = false)
    (hs : step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2), toU8 F.tok.next.2.lastData⟩
      F.tok.next.2.offset s = .ok s') :
    LoopFacts P stage { F with tok := F.tok.next.2 } ctx s' BL stInit wInit := by
  have hfn := failed_next F.tok hf.notFailed hnext
  obtain ⟨hoff, hposn, hscr⟩ := offset_position_next F.tok hf.notFailed hnext
  have hlt : F.tok.next.2.offset < F.tok.next.2.script.length := by
    rw [hfn, Bool.false_or, decide_eq_false_iff_not] at hndone
    omega
  have hsp := step_opcodePosition hs
  have hpos := hf.pos
  have hle := hf.posLe
  refine
    { rel := hf.rel.retok _
      runEq := ?_
      verdict := hf.verdict
      inv := hf.inv.step ?_ hs
      pos := ?_
      posLe := ?_
      notFailed := hfn
      short := by simp only; rw [hscr]; exact hf.short
      tokenizes := hf.tokenizes
      viewScript := hf.viewScript
      pending := ?_
      remTok := remTok_next F.tok hf.notFailed hnext hf.remTok
      codeInv := by
        obtain ⟨tail, hrem, hrd, hoff⟩ := read_of_next ctx F.tok hscript hnext
        have h := hf.codeInv
        rw [hrem] at h
        rw [hoff] at hs
        exact CodeInv.step h hrd hs
      fits := fun hb => _root_.BtcLean.Script.Interpreter.step_fits (hf.fits hb) hs }
  · rw [hf.runEq, run_of_next ctx F.tok s hscript hnext, hs]
  · rw [hscript, TxscriptCrypto.length_toU8, ← hscr]
    omega
  · simp only
    rw [hposn, hsp]
    push_cast
    omega
  · simp only
    omega
  · simp only [TokenizerState.remaining]
    intro h
    rw [List.drop_eq_nil_iff] at h
    omega

set_option maxHeartbeats 4000000 in
-- one goal per `if` of `DispatchCoverMinimal`
/-- **The dispatch precondition in the loop state, MINIMALDATA free.** For a
spend without a witness program, after counting the next token's opcode,
`DispatchCoverMinimal` holds of the advanced frame. -/
theorem dispatchCover_legacy (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hnw : P.wp = none)
    (hrelF : FrameRel (tokenizerRep GF) (extrasRep GF sc) F ctx)
    (hnext : F.tok.next.1 = true) (hidx : 0 ≤ sint.Z F.mode.scriptIdx)
    (s1 : ExecState)
    (hc : countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1) :
    DispatchCoverMinimal (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)
      (Setup.lastByteOf F.tok.next.2).toNat { F with tok := F.tok.next.2 } ctx s1
      F.tok.next.2.lastData := by
  have htap : F.mode.taprootCtx = null := hf.rel.wpNone hnw
  have hwpn : F.mode.witnessProgram = slice.nil := by
    have := hf.rel.witness; rw [hnw] at this; exact this.1
  have hpol : PolicyOffMinimal F.mode.flags := by rw [hf.rel.word]; exact hf.rel.policy
  have hleg : Sig.LegacySigCoverMinimal (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx :=
    ⟨htap, hwpn, hpol, hf.viewScript, hidx⟩
  have hcs : Sig.CodeSepInScript (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    codeSepInScript_of_count hf.inv hc hf.viewScript
  have hms : Sig.MultiSigPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    multiSigPre_of_count hf.inv hc hf.viewScript
  have hsv : ctx.sigVersion = .base := by
    rw [hrelF.sigVersion]; exact Sig.sigVersion_legacy htap hwpn
  have hlf : Sig.LegacyCodeFits (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 :=
    legacyCodeFits_of_count hf.inv hf.codeInv hc hf.viewScript hf.tokenizes (hf.fits hsv).1
      (by rw [hrelF.script, TxscriptCrypto.length_toU8]; exact hf.short)
  have hcs' : Sig.LegacySigPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 := And.intro hcs hlf
  have hms' : Sig.MultiSigLegacyPre (tokenizerRep GF) (Setup.sigRep sc)
      { F with tok := F.tok.next.2 } ctx s1 := And.intro hms hlf
  have hif : IfModeWeak F.mode := fun h => absurd htap h
  unfold DispatchCoverMinimal
  simp only [ite_apply]
  repeat' refine ite_intro (fun hc => ?_) (fun hc => ?_)
  all_goals first
    | trivial
    | exact ⟨trivial, lastData_of_zero F.tok hnext (by
        apply BitVec.eq_of_toNat_eq; simpa using hc)⟩
    | exact hif
    | exact Or.inl (Or.inl ⟨hleg, hcs'⟩)
    | exact Or.inl (Or.inl ⟨hleg, hms'⟩)
    | exact Or.inr htap


end

end Minimal
end Exec
end TxscriptEngine
end Perennial
