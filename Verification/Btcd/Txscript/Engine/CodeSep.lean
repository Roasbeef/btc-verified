import Txscript.Engine.Handler

/-!
  # `OP_CODESEPARATOR`

  `opcodeCodeSeparator` stores `int(vm.tokenizer.ByteIndex())` in
  `lastCodeSep` and, with a taproot context, `uint32(OpcodePosition())` in
  its `codeSepPos`. The Lean rule records
  `CodeSeparator.executed nextByte opcodePosition (sigVersion = tapscript)`:
  the byte after the separator, and in tapscript its opcode position.
  `ownCodeSep` relates the two, and the handler template supplies
  `nextByte = I.offset F.tok` and `I.opcodePos F.tok = s.opcodePosition`;
  the tokenizer's two getters come from the `TokenizerRep` interface, so
  this is the one handler that exercises the tokenizer plug-in.

  CONST_SCRIPTCODE (policy) rejects `OP_CODESEPARATOR` in legacy scripts in
  `executeOpcode`, before dispatch; the handler itself reads no flag, so the
  theorem holds for every flag word.

  Snapshot bodies unfolded: `opcodeCodeSeparator` (`Opcode.lean`); the
  tokenizer getters only through the `TokenizerRep` triples.

  Checked claims:
  * `W32_natCast_eq_toBitVec`: a small count as an `int32` word has the
    bits of the `UInt32` the Lean rule records.
  * `refines_opcodeCodeSeparator`: `OP_CODESEPARATOR` (`0xab`), every flag
    word and sig version.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError CodeSeparator)
open _root_.BtcVerified.Script.Interpreter (execute)

namespace TxscriptEngine

/-- A count as an `int32` word has the bits of the count as a `UInt32`. -/
theorem W32_natCast_eq_toBitVec (n : Nat) : W32 (n : Int) = (UInt32.ofNat n).toBitVec := by
  exact BitVec.ofInt_natCast 32 n

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `opcodeCodeSeparator` refines `OP_CODESEPARATOR` (`0xab`) for every flag
word and sig version. -/
theorem refines_opcodeCodeSeparator
    [FuncUnfold txscript.v2.opcodeCodeSeparator [] txscript.v2.opcodeCodeSeparator.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeCodeSeparator (· = W8 0xab) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hexec := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0xab)) = .codeSeparator by decide,
    runOpcode_of_executing hexec]
  simp only [execute]
  have hoff := hpre.offsetSmall
  have hpos := hpre.positionSmall
  have hop := hpre.opcodePos
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_codeSep I X vm F ctx s $$ Heng with ⟨Hm, Hcs, Ht, %Hrel, Hclose⟩
  have htap : (ctx.sigVersion = .tapscript) ↔ F.mode.taprootCtx ≠ null := by
    rw [Hrel.sigVersion]; exact EngineMode.sigVersion_eq_tapscript_iff _
  unfold ownCodeSep
  icases Hcs with ⟨⟨%w, Hlcs, %Hw⟩, Htap⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hver, Hb16, Hidx, Hwv, Hwp, Hwpb, Hctx⟩
  wp_auto
  wp_apply I.byteIndex (tokenizerRef vm) F.tok $$ [$Ht] as Ht
  have hsep : sint.Z (W64 (sint.Z (W32 (I.offset F.tok : Int)))) = (I.offset F.tok : Int) := by
    have : sint.Z (W32 (I.offset F.tok : Int)) = I.offset F.tok := sint_W32_of_lt _ hoff
    rw [this]; word
  by_cases hnull : F.mode.taprootCtx = null
  · have hlean : decide (ctx.sigVersion = .tapscript) = false := by
      simp only [decide_eq_false_iff_not, htap]; exact fun h => h hnull
    rw [hlean]
    simp only [hnull, decide_true, Bool.not_true]
    wp_auto
    iapply HΦ
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · iapply Hclose $$ [Hf Hver Hb16 Hidx Hwv Hwp Hwpb Hctx] [Hlcs Htap] [$Ht]
      · iframe
      · simp only [ite_true]
        isplitl
        · iexists _; iframe
          ipureintro; exact hsep
        · itrivial
  · have hlean : decide (ctx.sigVersion = .tapscript) = true := by
      simp only [decide_eq_true_iff, htap]; exact hnull
    rw [hlean]
    simp only [hnull, decide_false, Bool.not_false, ite_false]
    wp_auto
    wp_apply I.opcodePosition (tokenizerRef vm) F.tok $$ [$Ht] as Ht
    iapply HΦ
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · iapply Hclose $$ [Hf Hver Hb16 Hidx Hwv Hwp Hwpb Hctx] [Hlcs Htap] [$Ht]
      · iframe
      · isplitl [Hlcs]
        · iexists _; iframe
          ipureintro; exact hsep
        · iExactEq Htap
          rw [hop, W32_natCast_eq_toBitVec]
          rfl

end

end TxscriptEngine
end Perennial
