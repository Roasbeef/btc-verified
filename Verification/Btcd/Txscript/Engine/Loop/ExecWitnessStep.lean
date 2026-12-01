import Txscript.Engine.Loop.ExecStepEnd
import Txscript.Engine.Loop.ExecWitnessJoin

/-!
  # `Step` on the last token of a script, for a spend with a witness program

  `refines_step_end_witness` is `refines_step_end` (`ExecStepEnd.lean`) for a
  spend whose engine recorded a witness program `(pv, pp)`. It runs the token
  and the end-of-script resets as there, then the `switch` on the finished
  script: after the scriptSig (necessarily under BIP16) `GetStack`; after
  the scriptPubKey under BIP16 `CheckErrorCondition(false)`, the redeem
  script's parse check, its `append` and `SetStack`; after the scriptPubKey
  of a native program, or after the redeem script of a nested one, the index
  advanced, `CheckErrorCondition(false)` (a false or empty top fails, as the
  rule's true-top check does; otherwise the program is popped and the version
  push is left), and `verifyWitnessProgram` on the input's witness (read from
  `vm.tx.TxIn[vm.txIdx].Witness`), through `wpWitnessCall` and
  `witness_join` (`ExecWitnessJoin.lean`); after a witness script the index
  advanced. The branches join into the engine between two scripts
  (`ownBetweenW`, then the rest of `Step` as in `refines_step_end`), the
  index past the last script after an outcome that runs no script
  (`ownDoneAt`), or an error.

  The result is `EndPost`. Besides the assumptions of `refines_step_end`, it
  assumes the callee contracts of `wpVerifyWitnessProgram`, the globals it
  reads (`Setup.ownWitnessGlobals`), `PolicyOff`, a witness Go size below
  `2 ^ 30 - 50`, the extras' spend being
  the spend's (with an index below `2 ^ 63`), the signed input's
  previous-output entry resolved, under the key path's inputs a hash cache
  that is not `nil` and some input counting as spending a version 1 output,
  and, in the witness stage, the index of the witness script (2, or 3 under
  BIP16).

  Snapshot bodies unfolded: `Engine.Step`; through their triples
  `executeOpcode`, `stack.Depth`, `stack.DropN`, `Engine.GetStack`,
  `Engine.CheckErrorCondition`, `checkScriptParses`, `Engine.SetStack`,
  `Engine.verifyWitnessProgram`, `MakeScriptTokenizer`, `scriptError`.

  Checked claims:
  * `refines_step_end_witness`: the statement above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptTokenizer (TokenizerState ownTokenizer isOpcodeTable LittleEndianUint16Spec
  LittleEndianUint32Spec)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError Token SpendContext)
open _root_.BtcLean.Script.Interpreter (countOpcode dispatch step checkStackSize run)

-- As in `TxscriptStack.lean`: keep the one-element slice literal folded so
-- that `wp_slice_literal` applies.
attribute [-instance] go.SliceSemantics.composite_literal_slice

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasRep tokenizerRep ownElements extrasChecker)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold scriptcrypto.Sha256 [] scriptcrypto.Sha256.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]

variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
/-- **`Step` on the last token of a script, with a witness program** (module
header). For a spend whose engine recorded the program `(pv, pp)`, in the
loop state of a stage whose tokenizer reads its last token: with the
`GetStack` contract, the tokenizer's width specs, the callee contracts of
`verifyWitnessProgram` and the globals it reads, the dispatch refinement of
that token and its precondition after counting, `ExecCover`, `PolicyOff`, a
witness Go size below `2 ^ 30 - 50`, the extras'
spend being the spend's with an index below `2 ^ 63`, the signed input's
previous-output entry resolved, under the key path's inputs a hash cache that
is not `nil` and some input counting as spending a version 1 output, and in
the witness stage the witness script's index: `vm.Step()` returns a non-nil
error only when the engine-order verdict is false, `(true, nil)` with the
verdict being `CheckErrorCondition(true)`'s decision on the engine it leaves,
or `(false, nil)` with the loop state of the next stage. -/
theorem refines_step_end_witness (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (hgs : Setup.GetStackContract (GF := GF))
    (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (SD : Sig.SigDeps GF)
    (TSD : Sig.TapSigDeps GF SD) (W : Setup.WitnessProgramDeps T)
    (P : SpendParams) (sc : SpendContext) {pv : Nat} {pp : List UInt8}
    (hw : P.wp = some (pv, pp)) (hsc : P.sc = sc) (hpol : PolicyOff P.word)
    (hsize : Setup.goWitnessSize P.witness + 50 < 2 ^ 30)
    (hidx63 : sc.index < 2 ^ 63)
    {pre : StepPre (tokenizerRep GF) (extrasRep GF sc)} (vm tbl : Loc) (stagL stagB : GoSlice)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (stage : Stage) (BL stInit : List (List UInt8)) (wInit : Int)
    (hf : LoopFacts P stage F ctx s BL stInit wInit)
    (hres : ∃ o, F.extra.prevOutEntries[sc.index]? = some (some o))
    (hkey : Setup.keyPathInputs F.mode.witnessProgramBytes F.mode.witnessVersion F.mode.flags
      F.mode.bip16 → F.extra.sig.hashCache ≠ null ∧
        TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true)
    (hwidx : stage = .witness → F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2))
    (hnext : F.tok.next.1 = true)
    (DR : DispatchRefines (tokenizerRep GF) (extrasRep GF sc) pre
      (Setup.lastByteOf F.tok.next.2))
    (hcov : ExecCover (tokenizerRep GF) (extrasRep GF sc) F)
    (hpre : ∀ s1, countOpcode ctx (UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2)) s = .ok s1 →
      pre { F with tok := F.tok.next.2 } ctx s1 F.tok.next.2.lastData)
    (hdone : (F.tok.next.2.failed ||
      decide (F.tok.next.2.script.length ≤ F.tok.next.2.offset)) = true) :
    {{ (ownEngine (tokenizerRep GF) (extrasRep GF sc) vm F ctx s ∗
        ownLoopRes P vm tbl stage F BL ∗ Setup.ownWitnessGlobals tbl stagL stagB T SD TSD :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"Step")) (Val #()))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
        EndPost P sc vm tbl done err }} := by
  have hinv := hf.inv
  have hscript := hf.short
  have hpos : F.tok.next.2.position = (s.opcodePosition : Int) := by
    have := hf.pos
    unfold TokenizerState.next at hnext ⊢
    rw [hf.notFailed] at hnext ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    split at hnext
    · simp at hnext
    · split at hnext
      · simp only; omega
      · simp at hnext
  have hposSmall : s.opcodePosition < 2 ^ 31 := by
    have := hf.posLe
    have : F.tok.offset ≤ F.tok.script.length := by
      unfold TokenizerState.next at hnext
      rw [hf.notFailed] at hnext
      simp only [Bool.false_eq_true, ↓reduceIte] at hnext
      unfold TokenizerState.remaining at hnext
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hnext
      simp at hnext
    omega
  wp_start as ⟨He, Hres, #Hglob⟩
  icases (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm F ctx s).1 $$ He with
    ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  have hrest := run_of_next ctx F.tok s Hrel.script hnext
  have hrem := remaining_of_done F.tok hnext hdone
  rw [hrem] at hrest
  have hrun := hf.runEq.trans hrest
  have hver := hf.verdict
  rw [hrun] at hver
  wp_auto
  wp_apply (Setup.stepRep le16 le32 sc).checkValidPC vm F.mode F.extra trivial $$ [$Hm $Hx]
    as ⟨Hm, Hx⟩
  wp_apply (Setup.stepRep le16 le32 sc).wpNext (tokenizerRef vm) F.tok $$ [$Ht] as Ht
  rw [hnext]
  wp_auto
  icases Setup.ownTokenizer_openOp (tokenizerRef vm) F.tok hnext $$ Ht with
    ⟨%opp, %name, Hopf, #Hop, Ht⟩
  wp_auto
  ispecialize Ht $$ Hopf
  wp_apply TxscriptTokenizer.wpData (tokenizerRef vm) F.tok.next.2 $$ [$Ht] as %dsl ⟨Ht, #Hd⟩
  have hrel' : FrameRel (tokenizerRep GF) (extrasRep GF sc) { F with tok := F.tok.next.2 } ctx :=
    ⟨Hrel.flags, Hrel.sigVersion, by rw [Hrel.script]; simp [tokenizerRep,
      TokenizerState.next_script], Hrel.dstackMinimal, Hrel.checker⟩
  ihave Heng : ownEngine (tokenizerRep GF) (extrasRep GF sc) vm { F with tok := F.tok.next.2 }
      ctx s $$ [Hm Hds Has Hc Hn Hcs Hb Ht Hx]
  · iapply (ownEngine_unfold (tokenizerRep GF) (extrasRep GF sc) vm _ ctx s).2
    simp only [tokenizerRep, extrasRep]
    iframe
    ipureintro; exact hrel'
  have hcov' : ExecCover (tokenizerRep GF) (extrasRep GF sc) { F with tok := F.tok.next.2 } :=
    ⟨hcov.minimal, hcov.constScriptCode⟩
  have hep : ExecPre (tokenizerRep GF) (extrasRep GF sc) { F with tok := F.tok.next.2 } s
      (Setup.lastByteOf F.tok.next.2) F.tok.next.2.lastData :=
    ⟨hpos, hinv.small, lt_of_le_of_lt (offset_next_le F.tok hnext) hscript, hposSmall,
      hinv.opCount_lt, countedNoData_next F.tok hnext⟩
  wp_apply (refines_executeOpcode _ DR vm opp dsl _ ctx s name _ hcov' hep hpre) $$ [Heng]
    as %err Hpost
  · isplitl [Heng]
    · iexact Heng
    isplitr <;> iassumption
  have hstep : ∀ tok nb, step ctx tok nb s = (dispatch ctx tok nb s >>= checkStackSize) :=
    fun _ _ => rfl
  rw [hstep] at hver
  cases hd : dispatch ctx ⟨UInt8.ofBitVec (Setup.lastByteOf F.tok.next.2),
      toU8 F.tok.next.2.lastData⟩ F.tok.next.2.offset s with
  | error e =>
    simp only [HandlerPost]
    icases Hpost with ⟨%Herr, -⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    unfold EndPost
    ileft
    ipureintro
    refine ⟨Herr, ?_⟩
    rw [hver, hd]
    exact cont_error P stage e
  | ok s1 =>
    simp only [HandlerPost]
    icases Hpost with ⟨%Herr, Heng⟩
    subst Herr
    wp_auto
    have hs1 := hinv.dispatch_small hd
    unfold ownEngine
    icases Heng with ⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel3⟩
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
      simp only [txscript.v2.ErrStackOverflow]
      wp_apply wpScriptError
      iapply HΦ
      unfold EndPost
      ileft
      ipureintro
      refine ⟨scriptErrorValue_ne_nil _ _, ?_⟩
      rw [hver]
      simp [hd, bind, Except.bind, checkStackSize, hbig, cont_error]
    have hbig : ¬ 1000 < s1.stack.length + s1.altStack.length := by omega
    have hver1 : P.verdict = stage.cont P (run ctx [] { s1 with
        opcodePosition := s1.opcodePosition + 1 }) := by
      rw [hver]
      simp [hd, bind, Except.bind, checkStackSize, hbig, TxscriptCrypto.toU8]
    clear hver
    icases (Setup.stepRep le16 le32 sc).openOpcodeIdx vm F.mode F.extra $$ Hx with
      ⟨%w, Hidx, Hx⟩
    wp_auto
    wp_apply (Setup.stepRep le16 le32 sc).wpDone (tokenizerRef vm) F.tok.next.2 $$ [$Ht] as Ht
    rw [hdone]
    wp_auto
    unfold ownCondStack
    icases Hc with ⟨%csl, %gs, Hcsf, Hcsl, Hccap, %Hcr⟩
    ihave %Hcl := ownSlice_len $$ Hcsl
    wp_auto
    by_cases hcz : csl.len = W64 0
    swap
    · -- a conditional is still open
      rw [decide_eq_false hcz]
      simp only [Bool.not_false]
      wp_auto
      simp only [txscript.v2.ErrUnbalancedConditional]
      wp_apply wpScriptError
      iapply HΦ
      unfold EndPost
      ileft
      ipureintro
      refine ⟨scriptErrorValue_ne_nil _ _, ?_⟩
      have hne : s1.conditions ≠ [] := by
        intro h
        have := (Hcr.nil_iff).2 h
        simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at this
        subst this
        simp only [List.length_nil] at Hcl
        exact hcz (by word)
      rw [hver1, _root_.BtcLean.Script.Interpreter.run_nil]
      simp [hne, cont_error]
    rw [decide_eq_true hcz]
    simp only [Bool.not_true]
    wp_auto
    have hce : s1.conditions = [] := by
      have h0 : gs = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [hcz] at Hcl
        exact Hcl.1
      exact (Hcr.nil_iff).1 (by simp [h0])
    have hver2 : P.verdict = stage.cont P (.ok { s1 with
        opcodePosition := s1.opcodePosition + 1 }) := by
      rw [hver1, _root_.BtcLean.Script.Interpreter.run_nil]
      simp [hce]
    clear hver1
    have hal : s1.altStack.length < 2 ^ 31 := by omega
    wp_apply wpDepth (astackRef vm) F.mode.astackMinimal (s1.altStack.map ofU8) $$ [$Has]
      as Has
    wp_apply wpDropN (astackRef vm) F.mode.astackMinimal (s1.altStack.map ofU8)
      (W32 (s1.altStack.map ofU8).length) (by simp only [List.length_map]; omega) $$ [$Has]
      as %aerr Has
    ihave Has : ownStack (GF := GF) (astackRef vm) F.mode.astackMinimal [] $$ [Has]
    · have hz : sint.Z (W32 ((s1.altStack.map ofU8).length : Int)) =
          (s1.altStack.map ofU8).length := sint_W32_of_lt _ (by simp only [List.length_map]; omega)
      rw [hz]
      by_cases h0 : ((s1.altStack.map ofU8).length : Int) < 1
      · rw [ite_eq_left h0]
        icases Has with ⟨-, Has⟩
        have : s1.altStack.map ofU8 = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this]
        iexact Has
      · rw [ite_eq_right h0, ite_eq_left (by simp)]
        icases Has with ⟨-, Has⟩
        simp only [Int.toNat_natCast, List.drop_length]
        iexact Has
    unfold ownNumOps
    icases Hn with ⟨%nw, Hnf, -⟩
    wp_auto
    ispecialize Hx $$ %_ Hidx
    ihave Hc : ownCondStack (GF := GF) vm [] $$ [Hcsf Hcsl Hccap]
    · unfold ownCondStack
      iexists csl, gs
      iframe
      ipureintro
      have h0 : gs = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [hcz] at Hcl
        exact Hcl.1
      subst h0
      exact CondRel.nil
    ihave Hn : ownNumOps (GF := GF) vm 0 $$ [Hnf]
    · unfold ownNumOps
      iexists _
      iframe
      ipureintro; rfl
    unfold ownMode
    icases Hm with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb, Htp⟩
    unfold ownLoopRes
    icases Hres with ⟨#Hscr, Hcap, #Htbl, ⟨%items, #Hsaved, %Hsr⟩, %Htnn⟩
    have hfacts := hf.rel.facts
    have hwm0 := hf.rel.witness
    rw [hw] at hwm0
    obtain ⟨hwv0, hbytes0, hwpne⟩ := hwm0
    wp_join (Q := fun v => (iprop(
        (⌜v = executeVal⌝ ∗ done_ptr ↦ zero_val Bool ∗ err_ptr ↦ interface.nil ∗ vm_ptr ↦ vm ∗
          ∃ (m : EngineMode) (j : w64) (ex : ExtrasState) (st : ExecState)
            (BL' : List (List UInt8)) (its : List (List w8)),
            ownBetweenW P sc vm tbl m j ex st BL' its) ∨
        (⌜v = executeVal⌝ ∗ done_ptr ↦ zero_val Bool ∗ err_ptr ↦ interface.nil ∗ vm_ptr ↦ vm ∗
          ownDoneAt P vm) ∨
        (⌜v = returnVal #()⌝ ∗ ∃ e : GoInterface, done_ptr ↦ false ∗ err_ptr ↦ e ∗
          ⌜e ≠ interface.nil ∧ P.verdict = false⌝)) : IProp GF)) at next with [-HΦ]
    · have hfin : run ctx ctx.script (ExecState.initial stInit wInit) =
          .ok { s1 with opcodePosition := s1.opcodePosition + 1 } := by
        rw [hrun]
        simp [hstep, hd, bind, Except.bind, checkStackSize, hbig, TxscriptCrypto.toU8,
          _root_.BtcLean.Script.Interpreter.run_nil, hce]
      rcases stage with _ | st0 | st0 | _
      · -- the scriptSig
        obtain ⟨hidx0, htap, hsig, hBL, hctx, hst0, hw0⟩ := hfacts
        rw [hidx0]
        subst hst0 hw0
        have hBtw := fun x items' hs => between_sig_w P sc F ctx
          { s1 with opcodePosition := s1.opcodePosition + 1 } BL x items' hf.rel hw hfin hver2
          hce (by simp only; omega) Hrel.checker hs Hrel.dstackMinimal
        have hc' := hf.rel.checks
        rw [hw] at hc'
        have hb16 := bip16_of_checks hc' hsig
        cases hbb : F.mode.bip16
        · exfalso
          have := hf.rel.bip16
          rw [hbb, hb16] at this
          cases this
        · wp_auto
          wp_apply Setup.wpEngineGetStack hgs vm F.mode.dstackMinimal (s1.stack.map ofU8)
            (by simp only [List.length_map]; omega)
            $$ [$Hds] as %out ⟨Hds, #Hout⟩
          ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
          · iExactEq Hx; rfl
          icases ownExtras_saved sc vm F.mode F.extra $$ Hx with ⟨Hsv, Hx⟩
          wp_auto
          ispecialize Hx $$ %out Hsv
          ileft
          isplitr
          · ipureintro; rfl
          iframe done err vm
          iexists { F.mode with scriptIdx := W64 1 }, W64 0, { F.extra with saved := out },
            { s1 with opcodePosition := s1.opcodePosition + 1, altStack := [], opCount := 0 },
            BL, (s1.stack.map ofU8).reverse
          unfold ownBetweenW ownEngineAtW
          isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp Hds Has Hc Hn Hcs Hb Ht Hx]
          · isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
            · unfold ownMode
              iframe Hfl Hv Hwv Hwp Htp
              isplitl [Hbp]
              · iExactEq Hbp; simp [hbb]
              isplitl [Hsi]
              · iExactEq Hsi; rfl
              iexact Hwpb
            isplitl [Hds]
            · iExactEq Hds; rfl
            isplitl [Has]
            · iExactEq Has; rfl
            isplitl [Hc]
            · iExactEq Hc; simp [hce]
            isplitl [Hn]
            · iExactEq Hn; rfl
            isplitl [Hcs]
            · iapply ownCodeSep_W; iExactEq Hcs; rfl
            isplitl [Hb]
            · iExactEq Hb; rfl
            isplitl [Ht]
            · iexists _; iexact Ht
            iExactEq Hx
            rw [← hidx0]
          iframe Hcap
          isplitl []
          · iexact Hscr
          isplitl []
          · iexact Hout
          isplitl []
          · iexact Htbl
          ipureintro
          exact ⟨Htnn, hBtw out _ (fun _ => rfl)⟩
      · -- the scriptPubKey
        obtain ⟨hidx1, htap, hBL, hctx, hst0, hw0, h0⟩ := hfacts
        subst hst0 hw0
        rw [hidx1]
        cases hbb : F.mode.bip16
        · -- a native witness program: `verifyWitnessProgram`
          have hb16 : P.bip16 = false := by rw [← hf.rel.bip16]; exact hbb
          obtain ⟨-, hBL2, hv16, x, hsx, hxl, hxb⟩ :=
            native_stack P F ctx BL _ _ hf.rel hb16 hw hfin
          have hverW : P.verdict =
              (topTrue { s1 with opcodePosition := s1.opcodePosition + 1 }.stack &&
              okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags
              P.sc P.witness pv pp P.bip16)) := by
            rw [hver2]; simp [Stage.cont, SpendParams.afterPk, hb16, hw]
          have hchk : extrasChecker sc F.extra (P.sc.signatureChecker none none) := by
            have := Hrel.checker; rw [hctx] at this; exact this
          obtain ⟨hin, -, htxi, -⟩ := Hrel.checker.2
          have hidxZ : sint.Z F.extra.sig.txIdx = sc.index := by
            rw [htxi]; exact sint_ofNat_small _ hidx63
          obtain ⟨inp, hinp⟩ : ∃ inp, sc.tx.body.inputs.val[sc.index]? = some inp :=
            ⟨_, List.getElem?_eq_getElem hin⟩
          obtain ⟨w, hwt⟩ : ∃ w, sc.tx.witnesses[sc.index]? = some w :=
            ⟨_, List.getElem?_eq_getElem
              (by rw [_root_.BtcLean.Tx.length_witnesses]; exact hin)⟩
          have hwitP : P.witness = w.val.map (·.val) := by
            rw [hf.rel.witnessEq, hsc]; exact Setup.inputWitness_of_witnesses hwt
          ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
          · iExactEq Hx; rfl
          icases Setup.ownExtras_persistentPart sc vm F.mode F.extra $$ Hx with
            ⟨Hx, #Hsv, -, #Htx, -, -, -, -⟩
          unfold ownSigView
          icases Hsv with ⟨#Hv1, -, -, -, -, #Hsl, -, -, -⟩
          ihave %Hsllen := ownSlice_len $$ Hsl
          ihave %HSL := ownScripts_len _ _ $$ Hscr
          have hlen2 : F.extra.sig.scripts.len = W64 2 := by
            apply w64_eq_of_sint _ 2 _ (by norm_num)
            have e : sint.nat F.extra.sig.scripts.len =
              (sint.Z F.extra.sig.scripts.len).toNat := rfl
            rw [hBL2] at HSL; simp at HSL; omega
          ihave ⟨%ts, %ins, %pw, %ws, #HtxIn, #Hins, %Hinsp, #HwitF, #Hitems⟩ :=
            Setup.ownMsgTx_witness _ sc.tx sc.index inp w hinp hwt $$ Htx
          wp_auto
          rw [decide_eq_false hwpne]
          wp_auto
          ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
          · iExactEq Hx; rfl
          icases ownExtras_scripts sc vm F.mode F.extra $$ Hx with ⟨Hscripts, -, Hxw⟩
          let m2 : EngineMode := { F.mode with scriptIdx := W64 2 }
          ihave Hm2 : ownMode (GF := GF) vm m2 $$ [Hfl Hv Hbp Hsi Hwv Hwp Htp]
          · unfold ownMode
            iframe Hfl Hv Hwv Htp
            isplitl [Hbp]
            · iExactEq Hbp; simp [m2, hbb]
            isplitl [Hsi]
            · iExactEq Hsi; rfl
            isplitl [Hwp]
            · iExactEq Hwp; rfl
            iExactEq Hwpb; rfl
          ihave Hmust : ownMust (GF := GF) m2 F.extra.mustSucceed $$ []
          · unfold ownMust; simp only [m2, htap, ↓reduceIte]; itrivial
          ihave Hds2 : ownDStack (GF := GF) vm m2 s1.stack $$ [Hds]
          · iExactEq Hds; rfl
          wp_apply wpCheckErrorCondition vm m2 F.extra.sig.scripts F.extra.mustSucceed false
            s1.stack (by omega) $$ [$Hm2 $Hscripts $Hmust $Hds2] as %cerr
            ⟨Hm2, Hscripts, Hmust, ⟨%st', Hds2, %Hst'⟩, %Hcerr⟩
          have hcb : checkErrorB m2 F.extra.sig.scripts.len F.extra.mustSucceed false s1.stack =
              topTrue s1.stack := by
            rw [hlen2]
            simp only [checkErrorB, m2, htap, ne_eq, not_true_eq_false, _root_.false_and,
              ↓reduceIte,
              lt_irrefl, Bool.false_eq_true, _root_.false_and]
            cases s1.stack <;> rfl
          rw [hcb] at Hcerr
          by_cases htt : topTrue s1.stack = true
          swap
          · -- the script left a false or empty top: `CheckErrorCondition` fails
            have hne : cerr ≠ interface.nil := fun h => htt (Hcerr.1 h)
            cases cerr
            all_goals first | exact absurd rfl hne | skip
            wp_auto
            iright
            iright
            isplitr
            · ipureintro; rfl
            iexists _
            iframe
            ipureintro
            refine ⟨hne, ?_⟩
            rw [hverW]
            simp [htt]
          have hcn : cerr = interface.nil := Hcerr.2 htt
          subst hcn
          have hsx' : s1.stack = [pp, x] := hsx
          have hst1 : st' = [x] := by rw [Hst'.2 htap rfl, hsx']; rfl
          subst hst1
          have hverW' : P.verdict = okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags
              P.sc P.witness pv pp P.bip16) := by
            rw [hverW]; simp [htt]
          ihave Hx := Hxw $$ Hscripts
          wp_auto
          ihave %Htslen := ownSlice_len $$ Hins
          have hts : sint.Z F.extra.sig.txIdx < sint.Z ts.len := by
            have e : sint.nat ts.len = (sint.Z ts.len).toNat := rfl
            rw [hidxZ]; omega
          have hts0 : (0 : Int) ≤ sint.Z F.extra.sig.txIdx := by rw [hidxZ]; omega
          simp only [hts0, hts, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index ts (sint.Z F.extra.sig.txIdx) ins DFrac.discard pw hts0
            $$ [] as -
          · iframe Hins; ipureintro; rw [hidxZ]; simpa using Hinsp.1
          wp_apply (wpWitnessCall C K T SD TSD W sc vm ws P.witness
              { F.mode with scriptIdx := W64 ((2 : Nat) : Int) } F.mode.scriptIdx F.extra [x]
              tbl stagL stagB htap hf.rel.version hwpne (by simpa [hf.rel.word] using hpol)
              (by simp)
              (by have := length_le_goWitnessSize P.witness; omega) (by omega) Hrel.checker.2 hidx63
              (by rw [hf.rel.witnessEq, hsc]) hres hkey)
            $$ [Hm2 Hds2 Hx Hcap Hitems] as %err Hcp
          · isplitl [Hm2]
            · iExactEq Hm2; rfl
            isplitl [Hds2]
            · iExactEq Hds2; rfl
            isplitl [Hx]
            · iExactEq Hx; rfl
            isplitl [Hcap]
            · iexact Hcap
            isplitl []
            · iexact Hglob
            iExactEq Hitems; rw [hwitP]
          ihave Hj := witness_join W.ops W.schnorrPubKey W.schnorrSig P sc hsc F _ ctx BL _ _ hf.rel
            Hrel.dstackMinimal hw vm tbl { s1 with opcodePosition := s1.opcodePosition + 1 } BL
            items 2 (by rw [hBL2]; rfl) (by rw [hb16]; rfl) htap hlen2 hce x hxl hxb hv16
            hsize hverW' hchk err $$ [Hcp Has Hc Hn Hcs Ht]
          · isplitl [Hcp]
            · iexact Hcp
            isplitl [Has]
            · iExactEq Has; rfl
            isplitl [Hc]
            · iexact Hc
            isplitl [Hn]
            · iexact Hn
            isplitl [Hcs]
            · iexact Hcs
            isplitl [Ht]
            · iexists _; iexact Ht
            iframe Hscr Hsaved Htbl
            ipureintro; exact Htnn
          icases Hj with (%Herr | ⟨%Herr, Hj⟩)
          · -- an error
            obtain ⟨hne, hvf⟩ := Herr
            cases err
            all_goals first | exact absurd rfl hne | skip
            wp_auto
            iright
            iright
            isplitr
            · ipureintro; rfl
            iexists _
            iframe
            ipureintro
            exact ⟨hne, hvf⟩
          · subst Herr
            wp_auto
            icases Hj with (Hb | Hd)
            · ileft
              isplitr
              · ipureintro; rfl
              iframe done err vm
              iexact Hb
            · iright
              ileft
              isplitr
              · ipureintro; rfl
              iframe done err vm
              iexact Hd
        · wp_auto
          have hb16 : P.bip16 = true := by rw [← hf.rel.bip16]; exact hbb
          have hsh : _root_.BtcLean.Script.isPayToScriptHash P.pk = true := by
            have := hf.rel.checks.bip16Eq; rw [hb16] at this
            simp only [Bool.true_eq, Bool.and_eq_true] at this; exact this.2
          have hpkrun : runScript P.flags P.chk P.pk stInit =
              .ok { s1 with opcodePosition := s1.opcodePosition + 1 }.stack := by
            apply runScript_of_run; have h := hfin; rw [hctx] at h; exact h
          obtain ⟨redeem, rest, rfl⟩ : ∃ redeem rest, stInit = redeem :: rest := by
            rcases stInit with _ | ⟨r, rs⟩
            · obtain ⟨e, he⟩ := runScript_p2sh_nil P.flags P.chk hsh
              rw [hpkrun] at he; cases he
            · exact ⟨r, rs, rfl⟩
          have hitems : items = ((redeem :: rest).map ofU8).reverse := Hsr _ rfl hb16
          let m2 : EngineMode := { F.mode with scriptIdx := W64 2 }
          ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
          · iExactEq Hx; rfl
          icases Setup.ownExtras_persistentPart sc vm F.mode F.extra $$ Hx with
            ⟨Hx, #Hsv, -, -, -, -, -, -⟩
          unfold ownSigView
          icases Hsv with ⟨#Hv1, #Hv2, #Hv3, #Hv4, #Hv5, #Hsl, #Hv7, %Hv8, #Hv9⟩
          ihave %Hsllen := ownSlice_len $$ Hsl
          unfold ownScripts
          icases Hscr with ⟨%HSL, #Hall⟩
          have hlen2 : F.extra.sig.scripts.len = W64 2 := by
            apply w64_eq_of_sint _ 2 _ (by norm_num)
            have e : sint.nat F.extra.sig.scripts.len =
              (sint.Z F.extra.sig.scripts.len).toNat := rfl
            rw [hBL] at HSL; simp at HSL; omega
          icases ownExtras_setScripts sc vm F.mode F.extra $$ Hx with ⟨Hscripts, Hsvd, Hxw⟩
          ihave Hm2 : ownMode (GF := GF) vm m2 $$ [Hfl Hv Hbp Hsi Hwv Hwp Htp]
          · unfold ownMode
            iframe Hfl Hv Hwv Htp
            isplitl [Hbp]
            · iExactEq Hbp; simp [m2, hbb]
            isplitl [Hsi]
            · iExactEq Hsi; rfl
            isplitl [Hwp]
            · iExactEq Hwp; rfl
            iExactEq Hwpb; rfl
          ihave Hmust : ownMust (GF := GF) m2 F.extra.mustSucceed $$ []
          · unfold ownMust; simp only [m2, htap, ↓reduceIte]; itrivial
          ihave Hds2 : ownDStack (GF := GF) vm m2 s1.stack $$ [Hds]
          · iExactEq Hds; rfl
          wp_apply wpCheckErrorCondition vm m2 F.extra.sig.scripts F.extra.mustSucceed false
            s1.stack (by omega) $$ [$Hm2 $Hscripts $Hmust $Hds2] as %cerr
            ⟨Hm2, Hscripts, Hmust, ⟨%st', Hds2, %Hst'⟩, %Hcerr⟩
          have hcb : checkErrorB m2 F.extra.sig.scripts.len F.extra.mustSucceed false s1.stack =
              topTrue s1.stack := by
            rw [hlen2]
            simp only [checkErrorB, m2, htap, ne_eq, not_true_eq_false, _root_.false_and,
              ↓reduceIte,
              lt_irrefl, Bool.false_eq_true, _root_.false_and]
            cases s1.stack <;> rfl
          rw [hcb] at Hcerr
          by_cases htt : topTrue s1.stack = true
          swap
          · have hne : cerr ≠ interface.nil := fun h => htt (Hcerr.1 h)
            cases cerr
            all_goals first | exact absurd rfl hne | skip
            wp_auto
            iright
            iright
            isplitr
            · ipureintro; rfl
            iexists _
            iframe
            ipureintro
            refine ⟨hne, ?_⟩
            rw [hver2]
            simp [Stage.cont, SpendParams.afterPk, hb16, htt]
          have hcn : cerr = interface.nil := Hcerr.2 htt
          subst hcn
          unfold Setup.ownElements
          icases Hsaved with ⟨%ws, #Hws, %Hwl, #Hwi⟩
          ihave %Hwslen := ownSlice_len $$ Hws
          have hil : items.length = rest.length + 1 := by rw [hitems]; simp
          have hsavedZ : sint.Z F.extra.saved.len = rest.length + 1 := by
            have e : sint.nat F.extra.saved.len = (sint.Z F.extra.saved.len).toNat := rfl
            omega
          have hitem : items[rest.length]? = some (ofU8 redeem) := by
            rw [hitems]; simp
          obtain ⟨x, hx⟩ : ∃ x, ws[rest.length]? = some x :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          ihave #Hxr := BigSepL.bigSepL_lookup (Φ := fun _ y => (y.1 ↦*□ y.2 : IProp GF))
            (i := rest.length) (x := (x, ofU8 redeem))
            (by simp [List.getElem?_zip_eq_some, hx, hitem]) $$ Hwi
          wp_auto
          have hcnt := runScript_sig_count hf.rel.checks.sigSize h0
          simp only [List.length_cons] at hcnt
          have hsub : sint.Z (F.extra.saved.len - W64 1) = rest.length := by
            have : rest.length + 1 < 2 ^ 63 := by omega
            word
          rw [hsub]
          simp only [Nat.cast_nonneg,
            show ((rest.length : Int) < sint.Z F.extra.saved.len) by omega,
            _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index F.extra.saved (rest.length : Int) ws DFrac.discard x
            (by omega) $$ [] as -
          · iframe Hws; ipureintro; simpa using hx
          unfold ownMode
          icases Hm2 with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb2, Htp⟩
          wp_auto
          have hrl : (ofU8 redeem).length < 2 ^ 31 := by
            have := runScript_sig_fits hf.rel.checks.sigSize h0 redeem (by simp)
            simp [TxscriptCrypto.ofU8]; omega
          have hv0 : m2.version = W16 0 := hf.rel.version
          rw [hv0, FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
          wp_apply TxscriptTokenizer.wpCheckScriptParses le16 le32 tbl (W16 0) x (ofU8 redeem) hrl
            $$ [$Htbl $Hxr] as %perr %Hperr
          have hred : List.map UInt8.ofBitVec (ofU8 redeem) = redeem := TxscriptCrypto.toU8_ofU8 _
          rw [hred] at Hperr
          by_cases htk : (Token.tokenize redeem).isSome = true
          swap
          · have hne : perr ≠ interface.nil := fun h => htk (Hperr.1 h).2
            cases perr
            all_goals first | exact absurd rfl hne | skip
            wp_auto
            iright
            iright
            isplitr
            · ipureintro; rfl
            iexists _
            iframe
            ipureintro
            refine ⟨hne, ?_⟩
            rw [hver2]
            simp [Stage.cont, SpendParams.afterPk, hb16, htt, goRedeem, htk]
          have hpn : perr = interface.nil := Hperr.2 ⟨rfl, htk⟩
          subst hpn
          wp_auto
          wp_apply wp_slice_literal [x]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append_dfrac (V := GoSlice) (t := go.byte.SliceType)
            F.extra.sig.scripts F.extra.sig.scriptList DFrac.discard _ [x] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %ss' ⟨#Hss', Hcap', -⟩
          · ipureintro; exact DFrac.valid_discard
          ihave %Hwf := ownSlice_wf $$ Hws
          have hcapb : sint.Z (F.extra.saved.len - W64 1) ≤ sint.Z F.extra.saved.cap := by omega
          simp only [show sint.Z (W64 0) = 0 from rfl, le_refl, hsub, Nat.cast_nonneg,
            show (rest.length : Int) ≤ sint.Z F.extra.saved.cap by omega, _root_.and_self,
            ↓reduceIte]
          icases (ownSlice_slice (V := GoSlice) (F.extra.saved.len - W64 1)
            (F.extra.saved.len - W64 1) F.extra.saved DFrac.discard ws
            ⟨by omega, le_refl _, by omega⟩).1 $$ Hws with ⟨#Hpre, -, -⟩
          have hn : sint.nat (F.extra.saved.len - W64 1) = rest.length := by
            have e : sint.nat (F.extra.saved.len - W64 1) =
              (sint.Z (F.extra.saved.len - W64 1)).toNat := rfl
            omega
          rw [hn]
          ihave #Hel : Setup.ownElements (GF := GF)
              (slice.slice F.extra.saved GoSlice (W64 0) (F.extra.saved.len - W64 1))
              (items.take rest.length) $$ []
          · unfold Setup.ownElements
            iexists ws.take rest.length
            isplitl []
            · iexact Hpre
            isplitl []
            · ipureintro; simp [Hwl]
            ihave Hsp := (BigSepL.bigSepL_take_drop (n := rest.length)).1 $$ Hwi
            icases Hsp with ⟨Htk, -⟩
            have hz : (ws.zip items).take rest.length =
                (ws.take rest.length).zip (items.take rest.length) := by
              simp only [List.zip]; exact List.take_zipWith
            rw [hz]
            iexact Htk
          wp_auto
          wp_apply Setup.wpEngineSetStack vm m2.dstackMinimal (st'.map ofU8) _ _
            (by simp only [List.length_map]; omega) $$ [$Hds2 $Hel] as Hds2
          have htake : (items.take rest.length).reverse = rest.map ofU8 := by
            rw [hitems]; simp
          rw [htake]
          have hL1 : (F.extra.sig.scriptList ++ [x])[(sint.Z F.mode.scriptIdx).toNat]? =
              some F.extra.sig.script := by
            rw [List.getElem?_append_left (by rw [hidx1, HSL, hBL]; simp)]; exact Hv8
          ispecialize Hxw $$ %ss' %(F.extra.sig.scriptList ++ [x]) Hscripts Hsvd Hss' %hL1
          ileft
          isplitr
          · ipureintro; rfl
          iframe done err vm
          iexists m2, F.mode.scriptIdx,
            { F.extra with
              sig := { F.extra.sig with
                scripts := ss'
                scriptList := F.extra.sig.scriptList ++ [x] } },
            { s1 with
              opcodePosition := s1.opcodePosition + 1
              stack := rest
              altStack := []
              opCount := 0 }, BL ++ [redeem], items
          unfold ownBetweenW ownEngineAtW
          isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp Hds2 Has Hc Hn Hcs Hb Ht Hxw]
          · isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
            · unfold ownMode
              iframe
              isplitl [Hv]
              · iExactEq Hv; rw [hv0]
              iexact Hwpb2
            isplitl [Hds2]
            · iExactEq Hds2; rfl
            isplitl [Has]
            · iExactEq Has; rfl
            isplitl [Hc]
            · iExactEq Hc; simp [hce]
            isplitl [Hn]
            · iExactEq Hn; rfl
            isplitl [Hcs]
            · iapply ownCodeSep_W; iExactEq Hcs; rfl
            isplitl [Hb]
            · iExactEq Hb; rfl
            isplitl [Ht]
            · iexists _; iexact Ht
            iExactEq Hxw
            rfl
          iframe Hcap'
          isplitl []
          · unfold ownScripts
            isplitl []
            · ipureintro; simp [HSL]
            rw [List.zip_append (by exact HSL)]
            iapply BigSepL.bigSepL_append.2
            isplitl []
            · iexact Hall
            simp only [List.zip_cons_cons, List.zip_nil_right]
            iapply BigSepL.bigSepL_singleton.2
            iexact Hxr
          isplitl []
          · unfold Setup.ownElements
            iexists ws
            isplitl []
            · iexact Hws
            isplitl []
            · ipureintro; exact Hwl
            iexact Hwi
          isplitl []
          · iexact Htbl
          ipureintro
          refine ⟨Htnn, between_pk_bip16_w P sc F ctx _ BL redeem rest ss' x items hf.rel hw hb16
            htt htk hver2 Hrel.checker Hrel.dstackMinimal _ ⟨rfl, rfl, by simp [hce], rfl⟩⟩
      · -- the redeem script of a nested witness program: `verifyWitnessProgram`
        obtain ⟨hidx2, htap, hb16, ⟨redeem, rest, hst0e, hBL, hctx, hst⟩, hw0, h0⟩ := hfacts
        subst hw0
        have hbb : F.mode.bip16 = true := by rw [hf.rel.bip16]; exact hb16
        obtain ⟨-, hv16, ⟨redeem', hBL2⟩, x, hsx, hxl, hxb⟩ :=
          nested_stack P F ctx BL st0 stInit _ hf.rel hw hfin
        have hverW : P.verdict =
            (topTrue { s1 with opcodePosition := s1.opcodePosition + 1 }.stack &&
            okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags
            P.sc P.witness pv pp P.bip16)) := by
          rw [hver2, cont_redeem_ok, hw, hb16]
        have hchk : extrasChecker sc F.extra (P.sc.signatureChecker none none) := by
          have := Hrel.checker; rw [hctx] at this; exact this
        obtain ⟨hin, -, htxi, -⟩ := Hrel.checker.2
        have hidxZ : sint.Z F.extra.sig.txIdx = sc.index := by
          rw [htxi]; exact sint_ofNat_small _ hidx63
        obtain ⟨inp, hinp⟩ : ∃ inp, sc.tx.body.inputs.val[sc.index]? = some inp :=
          ⟨_, List.getElem?_eq_getElem hin⟩
        obtain ⟨w, hwt⟩ : ∃ w, sc.tx.witnesses[sc.index]? = some w :=
          ⟨_, List.getElem?_eq_getElem
            (by rw [_root_.BtcLean.Tx.length_witnesses]; exact hin)⟩
        have hwitP : P.witness = w.val.map (·.val) := by
          rw [hf.rel.witnessEq, hsc]; exact Setup.inputWitness_of_witnesses hwt
        ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
        · iExactEq Hx; rfl
        icases Setup.ownExtras_persistentPart sc vm F.mode F.extra $$ Hx with
          ⟨Hx, #Hsv, -, #Htx, -, -, -, -⟩
        unfold ownSigView
        icases Hsv with ⟨#Hv1, -, -, -, -, #Hsl, -, -, -⟩
        ihave %Hsllen := ownSlice_len $$ Hsl
        ihave %HSL := ownScripts_len _ _ $$ Hscr
        have hlen2 : F.extra.sig.scripts.len = W64 3 := by
          apply w64_eq_of_sint _ 3 _ (by norm_num)
          have e : sint.nat F.extra.sig.scripts.len =
            (sint.Z F.extra.sig.scripts.len).toNat := rfl
          rw [hBL2] at HSL; simp at HSL; omega
        ihave ⟨%ts, %ins, %pw, %ws, #HtxIn, #Hins, %Hinsp, #HwitF, #Hitems⟩ :=
          Setup.ownMsgTx_witness _ sc.tx sc.index inp w hinp hwt $$ Htx
        rw [hidx2, hbb]
        wp_auto
        rw [decide_eq_false hwpne]
        wp_auto
        ihave Hx : ownExtras GF sc vm F.mode F.extra $$ [Hx]
        · iExactEq Hx; rfl
        icases ownExtras_scripts sc vm F.mode F.extra $$ Hx with ⟨Hscripts, -, Hxw⟩
        let m2 : EngineMode := { F.mode with scriptIdx := W64 3 }
        ihave Hm2 : ownMode (GF := GF) vm m2 $$ [Hfl Hv Hbp Hsi Hwv Hwp Htp]
        · unfold ownMode
          iframe Hfl Hv Hwv Htp
          isplitl [Hbp]
          · iExactEq Hbp; simp [m2, hbb]
          isplitl [Hsi]
          · iExactEq Hsi; rfl
          isplitl [Hwp]
          · iExactEq Hwp; rfl
          iExactEq Hwpb; rfl
        ihave Hmust : ownMust (GF := GF) m2 F.extra.mustSucceed $$ []
        · unfold ownMust; simp only [m2, htap, ↓reduceIte]; itrivial
        ihave Hds2 : ownDStack (GF := GF) vm m2 s1.stack $$ [Hds]
        · iExactEq Hds; rfl
        wp_apply wpCheckErrorCondition vm m2 F.extra.sig.scripts F.extra.mustSucceed false
          s1.stack (by omega) $$ [$Hm2 $Hscripts $Hmust $Hds2] as %cerr
          ⟨Hm2, Hscripts, Hmust, ⟨%st', Hds2, %Hst'⟩, %Hcerr⟩
        have hcb : checkErrorB m2 F.extra.sig.scripts.len F.extra.mustSucceed false s1.stack =
            topTrue s1.stack := by
          rw [hlen2]
          simp only [checkErrorB, m2, htap, ne_eq, not_true_eq_false, _root_.false_and,
            ↓reduceIte,
            lt_irrefl, Bool.false_eq_true, _root_.false_and]
          cases s1.stack <;> rfl
        rw [hcb] at Hcerr
        by_cases htt : topTrue s1.stack = true
        swap
        · -- the script left a false or empty top: `CheckErrorCondition` fails
          have hne : cerr ≠ interface.nil := fun h => htt (Hcerr.1 h)
          cases cerr
          all_goals first | exact absurd rfl hne | skip
          wp_auto
          iright
          iright
          isplitr
          · ipureintro; rfl
          iexists _
          iframe
          ipureintro
          refine ⟨hne, ?_⟩
          rw [hverW]
          simp [htt]
        have hcn : cerr = interface.nil := Hcerr.2 htt
        subst hcn
        have hsx' : s1.stack = [pp, x] := hsx
        have hst1 : st' = [x] := by rw [Hst'.2 htap rfl, hsx']; rfl
        subst hst1
        have hverW' : P.verdict = okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags
            P.sc P.witness pv pp P.bip16) := by
          rw [hverW]; simp [htt]
        ihave Hx := Hxw $$ Hscripts
        wp_auto
        ihave %Htslen := ownSlice_len $$ Hins
        have hts : sint.Z F.extra.sig.txIdx < sint.Z ts.len := by
          have e : sint.nat ts.len = (sint.Z ts.len).toNat := rfl
          rw [hidxZ]; omega
        have hts0 : (0 : Int) ≤ sint.Z F.extra.sig.txIdx := by rw [hidxZ]; omega
        simp only [hts0, hts, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index ts (sint.Z F.extra.sig.txIdx) ins DFrac.discard pw hts0
          $$ [] as -
        · iframe Hins; ipureintro; rw [hidxZ]; simpa using Hinsp.1
        wp_apply (wpWitnessCall C K T SD TSD W sc vm ws P.witness
            { F.mode with scriptIdx := W64 ((3 : Nat) : Int) } F.mode.scriptIdx F.extra [x]
            tbl stagL stagB htap hf.rel.version hwpne (by simpa [hf.rel.word] using hpol)
            (by simp)
            (by have := length_le_goWitnessSize P.witness; omega) (by omega) Hrel.checker.2 hidx63
            (by rw [hf.rel.witnessEq, hsc]) hres hkey)
          $$ [Hm2 Hds2 Hx Hcap Hitems] as %err Hcp
        · isplitl [Hm2]
          · iExactEq Hm2; rfl
          isplitl [Hds2]
          · iExactEq Hds2; rfl
          isplitl [Hx]
          · iExactEq Hx; rfl
          isplitl [Hcap]
          · iexact Hcap
          isplitl []
          · iexact Hglob
          iExactEq Hitems; rw [hwitP]
        ihave Hj := witness_join W.ops W.schnorrPubKey W.schnorrSig P sc hsc F _ ctx BL _ _ hf.rel
          Hrel.dstackMinimal hw vm tbl { s1 with opcodePosition := s1.opcodePosition + 1 } BL
          items 3 (by rw [hBL2]; rfl) (by rw [hb16]; rfl) htap hlen2 hce x hxl hxb hv16
          hsize hverW' hchk err $$ [Hcp Has Hc Hn Hcs Ht]
        · isplitl [Hcp]
          · iexact Hcp
          isplitl [Has]
          · iExactEq Has; rfl
          isplitl [Hc]
          · iexact Hc
          isplitl [Hn]
          · iexact Hn
          isplitl [Hcs]
          · iexact Hcs
          isplitl [Ht]
          · iexists _; iexact Ht
          iframe Hscr Hsaved Htbl
          ipureintro; exact Htnn
        icases Hj with (%Herr | ⟨%Herr, Hj⟩)
        · -- an error
          obtain ⟨hne, hvf⟩ := Herr
          cases err
          all_goals first | exact absurd rfl hne | skip
          wp_auto
          iright
          iright
          isplitr
          · ipureintro; rfl
          iexists _
          iframe
          ipureintro
          exact ⟨hne, hvf⟩
        · subst Herr
          wp_auto
          icases Hj with (Hb | Hd)
          · ileft
            isplitr
            · ipureintro; rfl
            iframe done err vm
            iexact Hb
          · iright
            ileft
            isplitr
            · ipureintro; rfl
            iframe done err vm
            iexact Hd
      · -- the end of a witness script
        have hwi := hwidx rfl
        have hsvF : F.mode.sigVersion ≠ .base := by
          rw [← Hrel.sigVersion]; exact hfacts.2.2.2.1
        have hBw := between_witness_end P sc F ctx
          { s1 with opcodePosition := s1.opcodePosition + 1 }
          { s1 with opcodePosition := s1.opcodePosition + 1, altStack := [], opCount := 0 }
          BL stInit wInit items hf.rel hsvF hver2 rfl (by simp only; omega)
        cases hbb : F.mode.bip16
        · rw [hbb] at hwi
          simp only [Bool.false_eq_true, ↓reduceIte] at hwi
          have e : W64 ((((sint.Z F.mode.scriptIdx).toNat + 1 : Nat)) : Int) = W64 3 := by
            rw [hwi]; rfl
          rw [e] at hBw
          rw [hwi]
          wp_auto
          rw [decide_eq_false hwpne]
          wp_auto
          ileft
          isplitr
          · ipureintro; rfl
          iframe done err vm
          iexists { F.mode with scriptIdx := W64 3 }, F.mode.scriptIdx, F.extra,
            { s1 with opcodePosition := s1.opcodePosition + 1, altStack := [], opCount := 0 },
            BL, items
          unfold ownBetweenW ownEngineAtW
          isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp Hds Has Hc Hn Hcs Hb Ht Hx]
          · isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
            · unfold ownMode
              iframe Hfl Hv Hwv Htp
              isplitl [Hbp]
              · iExactEq Hbp; simp [hbb]
              isplitl [Hsi]
              · iExactEq Hsi; rfl
              isplitl [Hwp]
              · iExactEq Hwp; rfl
              iExactEq Hwpb; rfl
            isplitl [Hds]
            · iExactEq Hds; rfl
            isplitl [Has]
            · iExactEq Has; rfl
            isplitl [Hc]
            · iExactEq Hc; simp [hce]
            isplitl [Hn]
            · iExactEq Hn; rfl
            isplitl [Hcs]
            · iapply ownCodeSep_W; iExactEq Hcs; rfl
            isplitl [Hb]
            · iExactEq Hb; rfl
            isplitl [Ht]
            · iexists _; iexact Ht
            iExactEq Hx
            rfl
          iframe Hcap
          isplitl []
          · iexact Hscr
          isplitl []
          · iexact Hsaved
          isplitl []
          · iexact Htbl
          ipureintro
          exact ⟨Htnn, hBw⟩
        · rw [hbb] at hwi
          simp only [↓reduceIte] at hwi
          have e : W64 ((((sint.Z F.mode.scriptIdx).toNat + 1 : Nat)) : Int) = W64 4 := by
            rw [hwi]; rfl
          rw [e] at hBw
          rw [hwi]
          wp_auto
          ileft
          isplitr
          · ipureintro; rfl
          iframe done err vm
          iexists { F.mode with scriptIdx := W64 4 }, F.mode.scriptIdx, F.extra,
            { s1 with opcodePosition := s1.opcodePosition + 1, altStack := [], opCount := 0 },
            BL, items
          unfold ownBetweenW ownEngineAtW
          isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp Hds Has Hc Hn Hcs Hb Ht Hx]
          · isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
            · unfold ownMode
              iframe Hfl Hv Hwv Htp
              isplitl [Hbp]
              · iExactEq Hbp; simp [hbb]
              isplitl [Hsi]
              · iExactEq Hsi; rfl
              isplitl [Hwp]
              · iExactEq Hwp; rfl
              iExactEq Hwpb; rfl
            isplitl [Hds]
            · iExactEq Hds; rfl
            isplitl [Has]
            · iExactEq Has; rfl
            isplitl [Hc]
            · iExactEq Hc; simp [hce]
            isplitl [Hn]
            · iExactEq Hn; rfl
            isplitl [Hcs]
            · iapply ownCodeSep_W; iExactEq Hcs; rfl
            isplitl [Hb]
            · iExactEq Hb; rfl
            isplitl [Ht]
            · iexists _; iexact Ht
            iExactEq Hx
            rfl
          iframe Hcap
          isplitl []
          · iexact Hscr
          isplitl []
          · iexact Hsaved
          isplitl []
          · iexact Htbl
          ipureintro
          exact ⟨Htnn, hBw⟩
    rename_i v
    iintro (⟨%hv, Hdone, Herr, Hvm, %m, %j, %ex, %st, %BL', %its, Hbtw⟩ |
      ⟨%hv, Hdone, Herr, Hvm, Hfin⟩ | ⟨%hv, %e, Hdone, Herr, %He⟩)
    · -- between two scripts
      subst hv
      unfold ownBetweenW ownEngineAtW
      icases Hbtw with ⟨⟨Hm, Hds, Has, Hc, Hn, Hcs, Hb, ⟨%tst, Ht⟩, Hx⟩, Hcap, #Hscr, #Hsaved,
        #Htbl,
        %Hbt⟩
      obtain ⟨Htnn', hb0, hbl, hb4, hdoneF, hnextF⟩ := Hbt
      unfold ownMode
      icases Hm with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb, Htp⟩
      icases ownExtras_scripts sc vm _ ex $$ Hx with ⟨Hscripts, #Hsv, Hx⟩
      unfold ownSigView
      icases Hsv with ⟨#Hv1, #Hv2, #Hv3, #Hv4, #Hv5, #Hsl, #Hv7, %Hv8, #Hv9⟩
      unfold ownScripts
      icases Hscr with ⟨%HSL, #Hall⟩
      ihave %Hsllen := ownSlice_len $$ Hsl
      have hlenZ : sint.Z ex.sig.scripts.len = BL'.length := by
        have e : sint.nat ex.sig.scripts.len = (sint.Z ex.sig.scripts.len).toNat := rfl
        omega
      have hi : (sint.Z m.scriptIdx).toNat = (sint.Z m.scriptIdx) := by omega
      wp_auto
      wp_join (iprop(∃ k : Nat,
          structFieldRef txscript.v2.Engine go!"scriptIdx" vm ↦ W64 (k : Int) ∗
          structFieldRef txscript.v2.Engine go!"scripts" vm ↦ ex.sig.scripts ∗ vm_ptr ↦ vm ∗
          ⌜k = skipIdx BL' (sint.Z m.scriptIdx).toNat⌝ : IProp GF)) with [Hsi Hscripts Hvm]
      · have hlt : (sint.Z m.scriptIdx).toNat < BL'.length := by omega
        obtain ⟨e, he⟩ : ∃ e, ex.sig.scriptList[(sint.Z m.scriptIdx).toNat]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨b, hbb⟩ : ∃ b, BL'[(sint.Z m.scriptIdx).toNat]? = some b :=
          ⟨_, List.getElem?_eq_getElem hlt⟩
        ihave #He := BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF))
          (i := (sint.Z m.scriptIdx).toNat) (x := (e, b))
          (by simp [List.getElem?_zip_eq_some, he, hbb]) $$ Hall
        ihave %Helen := ownSlice_len $$ He
        simp only [hb0, Hif, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index ex.sig.scripts (sint.Z m.scriptIdx) _ DFrac.discard e hb0 $$ []
          as -
        · iframe Hsl; ipureintro; exact he
        have heZ : sint.Z e.len = b.length := by
          have e1 : sint.nat e.len = (sint.Z e.len).toNat := rfl
          simp only [TxscriptCrypto.ofU8, List.length_map] at Helen
          omega
        by_cases hbe : b = []
        · subst hbe
          have : e.len = W64 0 := by
            apply BitVec.eq_of_toInt_eq; simpa using heZ
          rw [this]
          wp_auto
          wp_join_done
          iexists (sint.Z m.scriptIdx).toNat + 1
          isplitl [Hsi]
          · iExactEq Hsi; congr 1; word
          iframe
          ipureintro; simp [skipIdx, hbb]
        · have : e.len ≠ W64 0 := by
            intro h; rw [h] at heZ; simp at heZ
            exact hbe (List.eq_nil_of_length_eq_zero (by omega))
          rw [decide_eq_false this]
          wp_auto
          wp_join_done
          iexists (sint.Z m.scriptIdx).toNat
          isplitl [Hsi]
          · iExactEq Hsi; congr 1; word
          iframe
          ipureintro; simp [skipIdx, hbb, hbe]
      · iexists (sint.Z m.scriptIdx).toNat
        isplitl [Hsi]
        · iExactEq Hsi; congr 1; word
        iframe
        ipureintro
        · have hnone : BL'[(sint.Z m.scriptIdx).toNat]? = none :=
            List.getElem?_eq_none (by omega)
          simp [skipIdx, hnone]
      iintro ⟨%k, Hsi, Hscripts, Hvm, %hk⟩
      unfold ownCodeSepW
      icases Hcs with ⟨⟨%lw, Hlcs⟩, Hcsp⟩
      wp_auto
      have hk4 : k ≤ 4 := by
        rw [hk]; unfold skipIdx
        by_cases h : BL'[(sint.Z m.scriptIdx).toNat]? = some []
        · rw [ite_eq_left h]; have := (List.getElem?_eq_some_iff.mp h).1; omega
        · rw [ite_eq_right h]; omega
      have hkZ : sint.Z (W64 (k : Int)) = k := sint_W64_small k (by omega)
      have hlenW : ex.sig.scripts.len = W64 (BL'.length : Int) :=
        w64_eq_of_sint _ _ hlenZ (by omega)
      rw [hkZ, hlenZ]
      by_cases hkn : BL'.length ≤ k
      · rw [decide_eq_true (by exact_mod_cast hkn)]
        wp_auto
        obtain ⟨hv, hsz⟩ := hdoneF (by rw [← hk]; exact hkn)
        ispecialize Hx $$ Hscripts
        icases ownExtras_must sc vm _ ex $$ Hx with ⟨Hscripts, Hmust⟩
        iapply HΦ
        unfold EndPost
        iright
        ileft
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        unfold ownDone
        iexists { m with scriptIdx := W64 (k : Int) }, ex.sig.scripts, ex.mustSucceed, st.stack
        isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
        · unfold ownMode
          iframe
          iexact Hwpb
        isplitl [Hscripts]
        · iexact Hscripts
        isplitl [Hmust]
        · unfold ownMust
          iexact Hmust
        isplitl [Hds]
        · iexact Hds
        ipureintro
        refine ⟨?_, hsz⟩
        rw [hv, hlenW, hk]
      · rw [decide_eq_false (by exact_mod_cast hkn)]
        wp_auto
        have hkL : k < BL'.length := by omega
        obtain ⟨stage', ctx', script, stI, wI, hN⟩ := hnextF (by rw [← hk]; exact hkL)
        rw [← hk] at hN
        have hver0 : m.version = W16 0 := hN.rel.version
        obtain ⟨e, he⟩ : ∃ e, ex.sig.scriptList[k]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        ihave #He := BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF))
          (i := k) (x := (e, script))
          (by simp [List.getElem?_zip_eq_some, he, hN.scriptAt]) $$ Hall
        have hk0 : (0 : Int) ≤ k := by omega
        have hkl2 : (k : Int) < sint.Z ex.sig.scripts.len := by omega
        simp only [hkZ, hk0, hkl2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index ex.sig.scripts (k : Int) _ DFrac.discard e hk0 $$ [] as -
        · iframe Hsl; ipureintro; simpa using he
        wp_apply TxscriptTokenizer.wpMakeScriptTokenizer as %terr %Hterr
        icases ownTokenizer_whole _ _ Htnn' $$ Ht with ⟨%tv, Htw⟩
        wp_auto
        have hsl31 : (ofU8 script).length < 2 ^ 31 := by
          simpa [TxscriptCrypto.ofU8] using hN.scriptShort
        rw [hver0] at Hterr
        ihave Htok := TxscriptTokenizer.ownTokenizer_init (tokenizerRef vm) tbl e (ofU8 script)
          (W16 0) terr Hterr hsl31 $$ [$Htbl $He Htw]
        · rw [hver0]; iexact Htw
        ispecialize Hx $$ Hscripts
        ihave #Hscr2 : ownScripts (GF := GF) ex.sig.scriptList BL' $$ []
        · unfold ownScripts
          isplitr
          · ipureintro; exact HSL
          · iexact Hall
        ihave Hx := ownExtras_reindex sc vm m j ex BL' k script hN.scriptAt (by omega)
          $$ [$Hx $Hscr2]
        iapply HΦ
        unfold EndPost
        iright
        iright
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        unfold LoopState
        iexists nextFrame m ex k script, ctx', ExecState.initial stI wI, stage', BL', stI, wI
        have hcs := hN.ctxScript
        simp only [nextFrame, reindex, tokenizerRep, extrasRep, ExecState.initial]
        isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp Hds Has Hc Hn Hlcs Hcsp Hb Htok Hx]
        · unfold ownEngine
          isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
          · unfold ownMode
            iframe
            iexact Hwpb
          isplitl [Hds]
          · iExactEq Hds; rw [hN.stack]
          isplitl [Has]
          · iExactEq Has; rw [hN.alt]
          isplitl [Hc]
          · iExactEq Hc; rw [hN.cond]
          isplitl [Hn]
          · iExactEq Hn; rw [hN.ops]
          isplitl [Hlcs Hcsp]
          · unfold ownCodeSep
            isplitl [Hlcs]
            · iexists _
              iframe
              ipureintro; rfl
            by_cases htp : m.taprootCtx = null
            · simp only [htp, ↓reduceIte]; itrivial
            · iExactEq Hcsp
              simp only [htp, ↓reduceIte, hN.codeSep htp]
          isplitl [Hb]
          · by_cases htp : m.taprootCtx = null
            · unfold ownTapBudget; simp only [htp, ↓reduceIte]; itrivial
            · iExactEq Hb
              rw [hN.weight htp]
              rfl
          isplitl [Htok]
          · iexact Htok
          isplitl [Hx]
          · iexact Hx
          ipureintro
          exact { flags := hN.flags, sigVersion := hN.sigVersion,
                  script := by
                    simp only [hcs, TokenizerState.init]
                    exact (TxscriptCrypto.toU8_ofU8 script).symm
                  dstackMinimal := hN.dmin,
                  checker := hN.checker }
        isplitl [Hcap]
        · unfold ownLoopRes
          isplitl []
          · iexact Hscr2
          isplitl [Hcap]
          · iexact Hcap
          isplitl []
          · iexact Htbl
          isplitl []
          · iexists its
            isplitl []
            · iexact Hsaved
            ipureintro; exact hN.saved
          ipureintro; exact Htnn'
        ipureintro
        exact {
          rel := hN.rel
          runEq := by
            simp [TokenizerState.init, TokenizerState.remaining, hcs, ExecState.initial,
              Function.comp_def, TxscriptCrypto.toU8, TxscriptCrypto.ofU8]
          verdict := by rw [hcs]; exact hN.verdict
          inv := StepInv.initial hN.stackSize hN.budget
          pos := by simp [TokenizerState.init]
          posLe := by simp [TokenizerState.init]
          notFailed := by simp [TokenizerState.init]
          short := by simpa [nextFrame, TokenizerState.init] using hsl31
          tokenizes := by rw [hcs]; exact hN.tokenizes
          viewScript := by rw [hcs]; exact TxscriptCrypto.toU8_ofU8 script
          pending := by
            simp only [TokenizerState.init, TokenizerState.remaining, List.drop_zero]
            intro h; apply hN.nonempty; simpa [TxscriptCrypto.ofU8] using h
          remTok := by
            simp only [TokenizerState.init, TokenizerState.remaining, List.drop_zero,
              TxscriptCrypto.toU8_ofU8]
            exact hN.tokenizes
          codeInv := by
            convert CodeInv.initial ctx' (s := ExecState.initial stI wI) rfl using 1
            all_goals first
              | rfl
              | (rw [hcs]; exact TxscriptCrypto.toU8_ofU8 script)
          fits := fun hb => stateFits_of_facts hN.rel.facts hb }
    · -- past the last script
      unfold ownDoneAt
      icases Hfin with ⟨%m, %scr, %must, %st, %lw, Hm, Hscripts, Hmust, Hds, Hlcs, %Hdf⟩
      obtain ⟨hidxl, hl0, hl8, hverd, hsz⟩ := Hdf
      unfold ownMode
      icases Hm with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb, Htp⟩
      subst hv
      rw [hidxl]
      wp_auto
      rw [decide_eq_false (lt_irrefl _)]
      wp_auto
      rw [decide_eq_true (le_refl _)]
      wp_auto
      iapply HΦ
      unfold EndPost
      iright
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      unfold ownDone
      iexists m, scr, must, st
      isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
      · unfold ownMode
        rw [hidxl]
        iframe
        iexact Hwpb
      iframe
      ipureintro
      exact ⟨hverd, hsz⟩
    · subst hv
      wp_auto
      iapply HΦ
      unfold EndPost
      ileft
      ipureintro
      exact He

end

end Exec
end TxscriptEngine
end Perennial
