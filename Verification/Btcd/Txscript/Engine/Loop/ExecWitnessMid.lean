import Txscript.Engine.Loop.ExecMid
import Txscript.Engine.Loop.SigCodePre
import Txscript.Engine.Loop.ExecWitnessCall

/-!
  # The dispatch precondition in the loop state of any spend

  `dispatchCover_loop` generalises `dispatchCover_legacy` (`ExecMid.lean`) to
  spends with a recorded witness program. Before the witness script, the
  running script is `Tame` (`ExecWitnessTame.lean`): the token read is a
  push, a small number, `OP_HASH160` or `OP_EQUAL`, whose covers are
  trivial. In a witness v0 script the signature opcodes get
  `WitnessV0SigCover` with `WitnessV0SigPre` or `MultiSigWitnessV0Pre`
  (`witnessV0SigPre_of_count`, from `StepInv` and `CodeInv`); in a tapscript
  they get `TapSigCover` or `CheckSigAddCover` with `TapBudgetFits`
  (`tapBudgetFits_of_count`), and `OP_IF`/`OP_NOTIF` get `IfModeAgrees` (the
  program is version 1, MINIMALIF is off). It assumes some input counts as
  version 0 for the hash cache when the recorded program has version 0, and
  an input index below `2 ^ 63`.

  Checked claims:
  * `tame_head`: before the witness script of a spend with a recorded
    program, the token read is a push, a small number, `OP_HASH160` or
    `OP_EQUAL`.
  * `dispatchCover_loop`: `DispatchCover` holds after counting, in the loop
    state of any spend.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcLean.Script (Context ExecState Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasRep tokenizerRep)

/-- **The token read before the witness script** (module header). -/
theorem tame_head [GooseExts] {P : SpendParams} {stage : Stage}
    {F : EngineFrame TokenizerState ExtrasState} {ctx : Context} {s : ExecState}
    {BL stInit : List (List UInt8)} {wInit : Int}
    (hf : LoopFacts P stage F ctx s BL stInit wInit) (hscript : ctx.script = toU8 F.tok.script)
    (hnext : F.tok.next.1 = true) (ht : Tame ctx.script) :
    (Setup.lastByteOf F.tok.next.2).toNat ≤ 0x60 ∨ (Setup.lastByteOf F.tok.next.2).toNat = 0xa9 ∨
      (Setup.lastByteOf F.tok.next.2).toNat = 0x87 := by
  obtain ⟨tail, hrem, -, -⟩ := read_of_next ctx F.tok hscript hnext
  have h := hf.codeInv.1
  rw [hrem] at h
  rcases ht _ _ h with h1 | h1 | h1
  · left; simpa using h1
  · right; left
    have := congrArg UInt8.toNat h1
    simpa using this
  · right; right
    have := congrArg UInt8.toNat h1
    simpa using this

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

set_option maxHeartbeats 8000000 in
-- one goal per `if` of `DispatchCover`, in each of four cases
/-- **The dispatch precondition in the loop state** (module header). In the
loop state of a spend `P` over the extras of `sc = P.sc` (index below
`2 ^ 63`, some input counting as version 0 when the recorded program has
version 0), with the frame relation of the engine, after counting the next
token's opcode, `DispatchCover` holds of the advanced frame. -/
theorem dispatchCover_loop (P : SpendParams) (sc : SpendContext) (hsc : P.sc = sc)
    (hidx63 : sc.index < 2 ^ 63)
    (hv0 : ∀ v p, P.wp = some (v, p) → W64 (v : Int) = W64 0 →
      TxscriptSighash.hasV0Inputs sc.tx.body sc.spentOutputs = true)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit)
    (hrelF : FrameRel (tokenizerRep GF) (extrasRep GF sc) F ctx)
    (hnext : F.tok.next.1 = true) (hidx : 0 ≤ sint.Z F.mode.scriptIdx)
    (s1 : ExecState)
    (hc : countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1) :
    DispatchCover (tokenizerRep GF) (extrasRep GF sc) (Setup.sigRep sc)
      (Setup.lastByteOf F.tok.next.2).toNat { F with tok := F.tok.next.2 } ctx s1
      F.tok.next.2.lastData := by
  by_cases hnw : P.wp = none
  · exact dispatchCover_legacy P sc F ctx s stage BL stInit wInit hf hnw hrelF hnext hidx s1 hc
  obtain ⟨⟨v, p⟩, hw⟩ := Option.ne_none_iff_exists'.mp hnw
  have hpol : PolicyOff F.mode.flags := by rw [hf.rel.word]; exact hf.rel.policy
  have hdmin : F.mode.dstackMinimal = false := hf.rel.dmin
  have hscript : ctx.script = toU8 F.tok.script := hrelF.script
  have hwm := hf.rel.witness
  rw [hw] at hwm
  obtain ⟨hwv, -, hwpne⟩ := hwm
  by_cases hst : stage = .witness
  · subst hst
    obtain ⟨hhc, hprev⟩ := hf.rel.ready hnw
    obtain ⟨tail, hrem, -, -⟩ := read_of_next ctx F.tok hscript hnext
    have hci : CodeInv ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2) :: tail) s := by
      have h := hf.codeInv; rw [hrem] at h; exact h
    have hsvb : F.mode.sigVersion ≠ .base := by
      rw [← hrelF.sigVersion]; exact hf.rel.facts.2.2.2.1
    by_cases htap : F.mode.taprootCtx = null
    · -- witness v0
      have hwa : F.mode.witnessActive (W64 0) ∧
          F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2) := by
        unfold EngineMode.sigVersion at hsvb
        simp only [htap, ne_eq, not_true_eq_false, ↓reduceIte] at hsvb
        by_contra hcn
        exact hsvb (ite_eq_right hcn)
      have hver0 : F.mode.witnessVersion = W64 0 := hwa.1.2
      have hcov : Sig.WitnessV0SigCover (tokenizerRep GF) (Setup.sigRep sc)
          { F with tok := F.tok.next.2 } ctx :=
        { taproot := htap
          program := hwpne
          version := hver0
          scriptIdxWitness := hwa.2
          policy := hpol
          script := hf.viewScript
          v0Inputs := hv0 v p hw (hwv.symm.trans hver0)
          prevOuts := fun h => absurd h hhc }
      have hif : IfModeAgrees F.mode := by
        unfold IfModeAgrees MinimalIfStrict
        simp only [htap, ne_eq, not_true_eq_false, iff_false, not_or, not_and]
        refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩
        · rw [hver0] at h; exact absurd h (by decide)
        · rw [hpol.minimalIf] at h; exact absurd h (by decide)
      unfold DispatchCover
      simp only [ite_apply]
      repeat' refine ite_intro (fun hc' => ?_) (fun hc' => ?_)
      all_goals first
        | trivial
        | exact ⟨trivial, lastData_of_zero F.tok hnext (by
            apply BitVec.eq_of_toNat_eq; simpa using hc')⟩
        | exact hpol.discourageUpgradableNops
        | exact hdmin
        | exact hif
        | exact ⟨fun _ => hpol.discourageUpgradableNops, fun _ => hdmin⟩
        | exact Or.inl (Or.inr ⟨hcov, witnessV0SigPre_of_count hf.inv hci hc
            (by simp only [UInt8.toNat_ofBitVec]; omega) hf.viewScript⟩)
        | exact Or.inl (Or.inr ⟨hcov, multiSigWitnessV0Pre_of_count hf.inv hci hc
            (by simp only [UInt8.toNat_ofBitVec]; omega) hf.viewScript⟩)
        | exact Or.inr htap
    · -- tapscript
      have hv1 : F.mode.witnessVersion = W64 1 := hf.rel.tapVersion htap
      have hidxZ : sint.Z F.extra.sig.txIdx = sc.index := by
        rw [hrelF.checker.2.2.2.1]; exact sint_ofNat_small _ hidx63
      have hpo : ∀ o, sc.spentOutputs[(sint.Z F.extra.sig.txIdx).toNat]? = some o →
          F.extra.prevOutEntries[(sint.Z F.extra.sig.txIdx).toNat]? = some (some o) := by
        rw [hidxZ, ← hsc]
        simpa using hprev
      have hcov : Sig.TapSigCover (tokenizerRep GF) (Setup.sigRep sc)
          { F with tok := F.tok.next.2 } ctx :=
        { taproot := htap
          prog := hwpne
          version := by rw [hv1]; decide
          policy := hpol
          script := hf.viewScript
          prevOut := hpo
          hashCache := hhc }
      have hadd : Sig.CheckSigAddCover (tokenizerRep GF) (Setup.sigRep sc)
          { F with tok := F.tok.next.2 } ctx :=
        { taproot := htap
          policy := hpol
          minimal := hdmin
          prevOut := hpo
          hashCache := hhc }
      have hbud : Sig.TapBudgetFits (tokenizerRep GF) (X := extrasRep GF sc)
          { F with tok := F.tok.next.2 } ctx s1 :=
        tapBudgetFits_of_count hf.inv hc
      have hif : IfModeAgrees F.mode := by
        unfold IfModeAgrees MinimalIfStrict
        exact ⟨fun _ => htap, fun _ => Or.inl ⟨hwpne, hv1⟩⟩
      unfold DispatchCover
      simp only [ite_apply]
      repeat' refine ite_intro (fun hc' => ?_) (fun hc' => ?_)
      all_goals first
        | trivial
        | exact ⟨trivial, lastData_of_zero F.tok hnext (by
            apply BitVec.eq_of_toNat_eq; simpa using hc')⟩
        | exact hpol.discourageUpgradableNops
        | exact hdmin
        | exact hif
        | exact ⟨fun _ => hpol.discourageUpgradableNops, fun _ => hdmin⟩
        | exact Or.inr ⟨hcov, hbud⟩
        | exact Or.inr htap
        | exact Or.inl ⟨hadd, hbud⟩
  · -- before the witness script: a push, a small number, `OP_HASH160` or `OP_EQUAL`
    have ht := tame_head hf hscript hnext (hf.rel.tame hnw hst)
    unfold DispatchCover
    simp only [ite_apply]
    repeat' refine ite_intro (fun hc' => ?_) (fun hc' => ?_)
    all_goals first
      | trivial
      | exact ⟨trivial, lastData_of_zero F.tok hnext (by
          apply BitVec.eq_of_toNat_eq; simpa using hc')⟩
      | exact hdmin
      | (exfalso; omega)

end

end Exec
end TxscriptEngine
end Perennial
