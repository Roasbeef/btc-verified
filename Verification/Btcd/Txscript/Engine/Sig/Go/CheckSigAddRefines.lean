import Txscript.Engine.Sig.Go.CheckSigAddTapscript
import Txscript.Engine.Sig.Go.TapscriptRefines

/-!
  # `OP_CHECKSIGADD` refines the Lean rule in tapscripts

  `refines_opcodeCheckSigAdd`: the fork's `opcodeCheckSigAdd` refines the
  Lean `runOpcode` on `OP_CHECKSIGADD` (`0xba`) in the handler template's
  sense, for engines with a taproot context, under `PolicyOff`, with
  MINIMALDATA off on the data stack, the signed input's previous-output
  entry resolved and a hash cache that is not `nil` (`CheckSigAddCover`). It composes
  `wpOpcodeCheckSigAdd` (the Go handler returns the Go-order model) with
  `checkSigAdd_agrees` (the model gives the rule's verdict and state).

  The statement is `SigHandlerRefines` with the state precondition
  `TapBudgetFits` (the budget is at least `-2 ^ 31 + 50`); the extras are read
  through a `SigRep` and a `TapSigRep`, the dependencies through `SigDeps` and
  `TapSigDeps`.

  Checked claims:
  * `checkSigAdd_frame`: with a taproot context the model changes only the
    data stack and the budget.
  * `refines_opcodeCheckSigAdd`.
  * `wpOpcodeCheckSigAdd_noTaproot`, `refines_opcodeCheckSigAdd_noTaproot`:
    without a taproot context both the Go handler and the rule fail on `0xba`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open _root_.BtcLean.Script (Context ExecState Opcode)
open _root_.BtcLean.Script.Interpreter (execute)

namespace TxscriptEngine
namespace Sig

/-- With a taproot context, a successful `OP_CHECKSIGADD` model run changes
only the data stack and the budget. -/
theorem checkSigAdd_frame (ops : SigOps) (env : SigEnv) (s s' : ExecState)
    (ht : env.taprootActive = true) (h : checkSigAdd ops env s = .ok s') :
    s' = { s with stack := s'.stack, validationWeight := s'.validationWeight } := by
  obtain ⟨st, a, c, o, p, cs, w⟩ := s
  rcases st with _ | ⟨pk, _ | ⟨num, _ | ⟨sig, rest⟩⟩⟩ <;>
    simp only [checkSigAdd, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, popByteArray,
      popInt, bind, Except.bind, reduceCtorEq] at h
  all_goals
    cases hr : _root_.BtcLean.Script.ScriptNum.read env.dstackMinimal 4 num <;>
      simp only [hr, reduceCtorEq] at h
  cases hK : checkTapscriptPubKeyEncoding env pk
  · by_cases hs : sig = []
    · subst hs; simp [hK] at h
    · have hs' : (sig.length != 0) = true := by simpa using hs
      by_cases hw : w - 50 < 0
      · simp [hs', tallySigOp, hw] at h
      · simp [hs', tallySigOp, hw, hK] at h
  by_cases hs : sig = []
  · subst hs
    simp [hK] at h
    subst h; simp [pushInt, pushByteArray]
  have hs' : (sig.length != 0) = true := by simpa using hs
  by_cases hw : w - 50 < 0
  · simp [hs', tallySigOp, hw] at h
  simp only [hs', tallySigOp, hw, ↓reduceIte, hK] at h
  have hsl : sig.length ≠ 0 := by simpa using hs
  simp only [hsl, ↓reduceIte] at h
  cases hN : newBaseTapscriptSigVerifier ops pk sig <;> simp only [hN, reduceCtorEq] at h
  split at h
  · cases h
  · split_ifs at h
    cases h; simp [pushInt, pushByteArray]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- The cover of `OP_CHECKSIGADD` (module header). -/
structure CheckSigAddCover (S : SigRep X) (F : EngineFrame I.State X.State) (_ctx : Context) :
    Prop where
  /-- A taproot context. -/
  taproot : F.mode.taprootCtx ≠ null
  /-- No policy bit is set. -/
  policy : PolicyOff F.mode.flags
  /-- MINIMALDATA is off on the data stack. -/
  minimal : F.mode.dstackMinimal = false
  /-- The signed input's previous-output entry is resolved to its spent
  output. -/
  prevOut : ∀ o, (S.spentOutputs F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some o →
    (S.prevOutEntries F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some (some o)
  /-- The hash cache is not `nil`. -/
  hashCache : (S.view F.extra).hashCache ≠ null

variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [txscript.v2.sigVerifier.TypeAssumptions] [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold txscript.v2.WithBaseTapscriptVersion []
  txscript.v2.WithBaseTapscriptVersion.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseTapscriptSigVerifier []
  txscript.v2.newBaseTapscriptSigVerifier.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]

/-- **`OP_CHECKSIGADD` in tapscripts.** `opcodeCheckSigAdd` refines the Lean
rule on `0xba` for every represented engine with a taproot context, no policy
bit set, MINIMALDATA off and a budget of at least `-2 ^ 31 + 50`, given a
signature view and the hash cache of the extras, the dependencies and the
contracts (module header). -/
theorem refines_opcodeCheckSigAdd
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.scriptNum.TypeAssumptions]
    [FuncUnfold txscript.v2.checkMinimalDataEncoding []
      txscript.v2.checkMinimalDataEncoding.impl]
    [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (R : TapSigRep S) :
    SigHandlerRefines I X (CheckSigAddCover I S) (TapBudgetFits I) txscript.v2.opcodeCheckSigAdd
      (· = W8 0xba) := by
  intro vm opp dataSl F ctx s value name data hcov hbud hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xba)) = .checkSigAdd by decide]
  simp only [execute]
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  unfold ownEngine
  icases Heng with ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  icases S.view_own vm F.mode F.extra $$ Hx with ⟨Hx, #Hview⟩
  icases S.view_tx vm F.mode F.extra $$ Hx with ⟨Hx, #Htx, #Hpo⟩
  icases R.hashCache_own vm F.mode F.extra hcov.taproot hcov.hashCache $$ Hx with ⟨Hx, #Hhc⟩
  icases R.hasV1 vm F.mode F.extra hcov.taproot $$ Hx with ⟨Hx, %hv1⟩
  ihave Hsh := TxscriptSighash.ownTxSigHashes_sigHashesV1 _ _ _ hv1 $$ Hhc
  icases S.view_link vm F.mode F.extra ctx.checker Hrel.checker $$ Hx with ⟨Hx, %hlink⟩
  obtain ⟨sc, annex, leaf, hsl, hscTx, hspS, hlenS, hidxv, hidxlt, -, htapl⟩ := hlink
  obtain ⟨hann, hleaf⟩ := htapl hcov.taproot
  ihave %Hlt := ownMsgTx_inputs_lt _ (S.tx F.extra) $$ Htx
  have hidxZ : sint.Z (S.view F.extra).txIdx = (sc.index : Int) := by
    rw [hidxv]; rw [hscTx] at hidxlt
    have : sc.index < 2 ^ 63 := by omega
    change (BitVec.ofNat 64 sc.index).toInt = _
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp; omega
    · simp [BitVec.msb_eq_decide]; omega
  have hidxN : (sint.Z (S.view F.extra).txIdx).toNat = sc.index := by rw [hidxZ]; simp
  icases ownCodeSep_tap_open vm F.mode s.codeSeparator hcov.taproot $$ Hcs with ⟨Hlcs, Htcs⟩
  ihave #Hg := D.globals
  ihave #Htg := T.globals
  wp_apply wpOpcodeCheckSigAdd D T C K (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) (S.prevOutEntries F.extra)
    leaf hcov.taproot hcov.minimal hbud (by have := hpre.small; omega)
    (by rw [hidxZ]; omega) (by rw [hlenS])
    hcov.prevOut hleaf (fun _ => rfl) rfl
    (by
      intro h pos
      simp only [SigOps.ofSpend]
      rw [hidxN, ← hscTx, ← hspS, ← hann])
    (fun _ _ _ => rfl) $$ [$Hm $Hd $Hb $Htcs $Hsh] as %err ⟨Hm, Htcs, Hpost⟩
  on_goal 1 => (
    isplitr; iexact Hview; isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hg
    iexact Htg)
  have hagree := checkSigAdd_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    ctx s hcov.policy hcov.minimal
    (by rw [Hrel.sigVersion, sigVersion_tapscript hcov.taproot]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [Hrel.sigVersion]; exact hsl.on _)
  iapply HΦ
  unfold TapModelPost
  revert hagree
  generalize hres : checkSigAdd (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    rw [he', handlerPost_error]
    dsimp only
    icases Hpost with ⟨%Hne, %st, %w, Hd, Hb⟩
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st, validationWeight := w }
    ihave Hcs := ownCodeSep_tap_close vm F.mode s.codeSeparator hcov.taproot $$ [$Hlcs $Htcs]
    unfold ownEngine
    iframe
    ipureintro; exact Hrel
  · have hrule : _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s = .ok s' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s with
      | error e' => intro h; exact h.elim
      | ok a => intro h; exact congrArg _ h.symm
    have hfr := checkSigAdd_frame (SigOps.ofSpend sc annex leaf)
      ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl hres
    rw [hrule, handlerPost_ok]
    dsimp only
    icases Hpost with ⟨%Heq, Hd, Hb⟩
    isplitr
    · ipureintro; exact Heq
    rw [hfr]
    ihave Hcs := ownCodeSep_tap_close vm F.mode s.codeSeparator hcov.taproot $$ [$Hlcs $Htcs]
    unfold ownEngine
    iframe
    ipureintro; exact Hrel


/-- Without a taproot context, `opcodeCheckSigAdd` returns a non-nil error
(`ErrReservedOpcode`) and changes nothing. -/
theorem wpOpcodeCheckSigAdd_noTaproot
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (vm opp : Loc) (dataSl : GoSlice) (value : w8) (name : GoString) (tc : Loc) (htc : tc = null) :
    {{ (ownOpcode opp value name ∗ structFieldRef txscript.v2.Engine go!"taprootCtx" vm ↦ tc :
        IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSigAdd [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗
        structFieldRef txscript.v2.Engine go!"taprootCtx" vm ↦ tc }} := by
  wp_start as ⟨#Hop, Htap⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  rw [decide_eq_true htc]
  wp_auto
  simp only [txscript.v2.ErrReservedOpcode]
  wp_apply wpScriptError
  iapply HΦ
  iframe
  ipureintro; exact scriptErrorValue_ne_nil _ _

/-- **`OP_CHECKSIGADD` outside tapscripts.** Without a taproot context,
`opcodeCheckSigAdd` fails with `ErrReservedOpcode`, as the Lean rule fails on
`0xba` outside tapscript: it refines the rule for every represented engine
with no taproot context. -/
theorem refines_opcodeCheckSigAdd_noTaproot
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.opcode.TypeAssumptions] :
    HandlerRefines I X (fun F _ => F.mode.taprootCtx = null) txscript.v2.opcodeCheckSigAdd
      (· = W8 0xba) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xba)) = .checkSigAdd by decide]
  simp only [execute]
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  have hnt : ctx.sigVersion ≠ .tapscript := by
    rw [Hrel.sigVersion, Ne, EngineMode.sigVersion_eq_tapscript_iff]
    exact fun h => h hcov
  have hrule : _root_.BtcLean.Script.Interpreter.checkSigAdd ctx s = .error .badOpcode := by
    unfold _root_.BtcLean.Script.Interpreter.checkSigAdd
    simp only [ne_eq, hnt, not_false_eq_true, ↓reduceIte]
  rw [hrule]
  icases ownMode_tapFields vm F.mode $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  wp_apply wpOpcodeCheckSigAdd_noTaproot vm opp dataSl (W8 0xba) name _ hcov $$ [$Htap]
    as %err ⟨%Hne, Htap⟩
  on_goal 1 => iexact Hop
  iapply HΦ
  rw [handlerPost_error]
  isplitr
  · ipureintro; exact Hne
  iexists s
  iapply Hclose
  iapply Hmc $$ Hf Hwp Hwv Htap Hsi

end

end Sig
end TxscriptEngine
end Perennial
