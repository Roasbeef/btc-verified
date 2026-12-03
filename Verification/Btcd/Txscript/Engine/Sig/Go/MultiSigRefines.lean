import Txscript.Engine.Sig.Go.MultiSigLegacy
import Txscript.Engine.Sig.Go.MultiSigShape
import Txscript.Engine.Sig.Go.RefinesCheckSig

/-!
  # `OP_CHECKMULTISIG` refines the Lean rule in legacy scripts

  `refines_opcodeCheckMultiSig_legacy`: the fork's `opcodeCheckMultiSig`
  refines the Lean `runOpcode` on `OP_CHECKMULTISIG` (`0xae`) in the sense of
  `SigHandlerRefines` (`RefinesCheckSig.lean`), for engines running a legacy
  script under `LegacySigCover` (no taproot context, no witness program,
  `PolicyOff`, the running script is the context's, `scriptIdx ≥ 0`). It
  composes `wpOpcodeCheckMultiSigLegacy` (the Go handler returns the Go-order
  model) with `checkMultiSig_agrees` (the model gives the rule's verdict and
  state). `refines_opcodeCheckMultiSigVerify_legacy` is the same for
  `OP_CHECKMULTISIGVERIFY` (`0xaf`), followed by `abstractVerify`.

  The state precondition (`MultiSigLegacyPre`) is `MultiSigPre`
  (`CodeSepInScript` and an operation count below `2 ^ 62`; the Lean
  `dispatch` keeps it at most 201) and `LegacyCodeFits` (stack elements of at
  most `0xffff` bytes, a script code shorter than `2 ^ 31` bytes that
  tokenizes), for the proved signature removal and legacy sighash.
  MINIMALDATA, which `checkMultiSig_agrees` needs off on the data stack, is a
  policy bit: `FrameRel.dstackMinimal` and `PolicyOff` clear it.

  Checked claims:
  * `refines_opcodeCheckMultiSig_legacy`.
  * `refines_opcodeCheckMultiSigVerify_legacy`.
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

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- The state precondition of `OP_CHECKMULTISIG(VERIFY)`: the last code
separator lies inside the running script and the operation count is below
`2 ^ 62`. -/
def MultiSigPre (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) : Prop :=
  CodeSepInScript I S F ctx s ∧ s.opCount < 2 ^ 62

/-- The state precondition of the legacy `OP_CHECKMULTISIG(VERIFY)`
handlers: `MultiSigPre`, and `LegacyCodeFits` for the proved signature
removal and legacy sighash. -/
def MultiSigLegacyPre (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) : Prop :=
  MultiSigPre I S F ctx s ∧ LegacyCodeFits I S F ctx s

/-- In a legacy frame the legacy `SigEnv` agrees with the rule's signature
version, and the data stack's minimal flag is clear. -/
theorem legacyEnv_facts {S : SigRep X} {F : EngineFrame I.State X.State} {ctx : Context}
    (hcov : LegacySigCover I S F ctx) (hrel : FrameRel I X F ctx) :
    (legacyEnv F.mode (S.view F.extra)).ModeAgrees ctx.sigVersion ∧
      (legacyEnv F.mode (S.view F.extra)).dstackMinimal = false := by
  refine ⟨?_, ?_⟩
  · rw [hrel.sigVersion, sigVersion_legacy hcov.taproot hcov.noWitness]
    exact ⟨rfl, rfl, rfl⟩
  · change F.mode.dstackMinimal = false
    rw [hrel.dstackMinimal]
    exact hcov.policy.minimalData

variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]
variable [scriptcrypto.laxSignature.TypeAssumptions]
variable [FuncUnfold scriptcrypto.parseDERLax [] scriptcrypto.parseDERLax.impl]
variable [FuncUnfold scriptcrypto.ScalarBelowOrder [] scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold scriptcrypto.ScalarInRange [] scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold scriptcrypto.normalizeS [] scriptcrypto.normalizeS.impl]
variable [FuncUnfold scriptcrypto.ECDSAVerify [] scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold scriptcrypto.ECDSASignatureParses [] scriptcrypto.ECDSASignatureParses.impl]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions] [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]

/-- **`OP_CHECKMULTISIG` in legacy scripts.** `opcodeCheckMultiSig` refines
the Lean rule on `0xae` for every represented engine running a legacy script
with no policy bit set, given a signature view of the extras, the dependencies
and the crypto contracts (module header). -/
theorem refines_opcodeCheckMultiSig_legacy
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefines I X (LegacySigCover I S) (MultiSigLegacyPre I S)
      txscript.v2.opcodeCheckMultiSig (· = W8 0xae) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hms, hfits⟩ hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xae)) = .checkMultiSig false by decide]
  simp only [execute]
  iintro %Φ ⟨Heng, #Hop, #Hdata⟩ HΦ
  unfold ownEngine
  icases Heng with ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  icases S.view_own vm F.mode F.extra $$ Hx with ⟨Hx, #Hview⟩
  icases S.view_tx vm F.mode F.extra $$ Hx with ⟨Hx, #Htx, #Hpo⟩
  icases S.view_link vm F.mode F.extra ctx.checker Hrel.checker $$ Hx with ⟨Hx, %hlink⟩
  icases S.scripts_open vm F.mode F.extra $$ Hx with ⟨Hscr, Hx⟩
  obtain ⟨sc, annex, leaf, hsl, hscTx, -, -, hidxv, hidxlt, -, -⟩ := hlink
  ihave %Hlt := ownMsgTx_inputs_lt _ (S.tx F.extra) $$ Htx
  have hidxZ : sint.Z (S.view F.extra).txIdx = (sc.index : Int) := by
    rw [hidxv]; rw [hscTx] at hidxlt
    have : sc.index < 2 ^ 63 := by omega
    change (BitVec.ofNat 64 sc.index).toInt = _
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp; omega
    · simp [BitVec.msb_eq_decide]; omega
  unfold ownCodeSep
  icases Hcs with ⟨⟨%lcs, Hlcs, %Hlcsv⟩, Htcs⟩
  unfold ownNumOps
  icases Hn with ⟨%nops, Hn, %Hnv⟩
  ihave #Hg := D.globals
  wp_apply wpOpcodeCheckMultiSigLegacy D C (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs nops hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx Hlcsv hms.1 Hnv hms.2 (by rw [hidxZ]; omega)
    (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.1 hfits.2.1 hfits.2.2 (fun _ => rfl) rfl
    (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hn $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  obtain ⟨hmode, hmin⟩ := legacyEnv_facts I hcov Hrel
  ispecialize Hx $$ Hscr
  have hagree := checkMultiSig_agrees (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) ctx s false hcov.policy Hrel.flags hmin hmode
    hcov.script (by rw [Hrel.sigVersion]; exact hsl.on _)
  simp only [Bool.false_eq_true, ↓reduceIte] at hagree
  iapply HΦ
  unfold MultiSigPost
  revert hagree
  generalize hres : checkMultiSig (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) s = res
  intro hagree
  rcases res with e | s'
  · -- The model fails: so does the rule.
    obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkMultiSig ctx false s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkMultiSig ctx false s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    rw [he', handlerPost_error]
    dsimp only
    icases Hpost with ⟨%Hne, ⟨%st, Hd⟩, %n, Hn⟩
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st, opCount := n }
    unfold ownEngine ownCodeSep
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel
  · -- The model succeeds: the rule gives the same state.
    have hrule : _root_.BtcLean.Script.Interpreter.checkMultiSig ctx false s = .ok s' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkMultiSig ctx false s with
      | error e' => intro h; exact h.elim
      | ok a => intro h; exact congrArg _ h.symm
    obtain ⟨b, rest, n, rfl, -⟩ := checkMultiSig_ok_shape _ _ s s' rfl hres
    rw [hrule, handlerPost_ok]
    dsimp only
    icases Hpost with ⟨%Heq, Hd, Hn⟩
    isplitr
    · ipureintro; exact Heq
    unfold ownEngine ownCodeSep
    simp only [pushBool, pushByteArray]
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel

/-- **`OP_CHECKMULTISIGVERIFY` in legacy scripts.** `opcodeCheckMultiSigVerify`
refines the Lean rule on `0xaf` under the same cover and precondition as
`refines_opcodeCheckMultiSig_legacy`. -/
theorem refines_opcodeCheckMultiSigVerify_legacy
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckMultiSigVerify []
      txscript.v2.opcodeCheckMultiSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefines I X (LegacySigCover I S) (MultiSigLegacyPre I S)
      txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hms, hfits⟩ hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xaf)) = .checkMultiSig true by decide]
  simp only [execute]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  unfold ownEngine
  icases Heng with ⟨Hm, Hd, Ha, Hc, Hn, Hcs, Hb, Ht, Hx, %Hrel⟩
  icases S.view_own vm F.mode F.extra $$ Hx with ⟨Hx, #Hview⟩
  icases S.view_tx vm F.mode F.extra $$ Hx with ⟨Hx, #Htx, #Hpo⟩
  icases S.view_link vm F.mode F.extra ctx.checker Hrel.checker $$ Hx with ⟨Hx, %hlink⟩
  icases S.scripts_open vm F.mode F.extra $$ Hx with ⟨Hscr, Hx⟩
  obtain ⟨sc, annex, leaf, hsl, hscTx, -, -, hidxv, hidxlt, -, -⟩ := hlink
  ihave %Hlt := ownMsgTx_inputs_lt _ (S.tx F.extra) $$ Htx
  have hidxZ : sint.Z (S.view F.extra).txIdx = (sc.index : Int) := by
    rw [hidxv]; rw [hscTx] at hidxlt
    have : sc.index < 2 ^ 63 := by omega
    change (BitVec.ofNat 64 sc.index).toInt = _
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp; omega
    · simp [BitVec.msb_eq_decide]; omega
  unfold ownCodeSep
  icases Hcs with ⟨⟨%lcs, Hlcs, %Hlcsv⟩, Htcs⟩
  unfold ownNumOps
  icases Hn with ⟨%nops, Hn, %Hnv⟩
  ihave #Hg := D.globals
  wp_auto
  wp_apply wpOpcodeCheckMultiSigLegacy D C (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs nops hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx Hlcsv hms.1 Hnv hms.2 (by rw [hidxZ]; omega)
    (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.1 hfits.2.1 hfits.2.2 (fun _ => rfl) rfl
    (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hn $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  obtain ⟨hmode, hmin⟩ := legacyEnv_facts I hcov Hrel
  ispecialize Hx $$ Hscr
  have hagree := checkMultiSig_agrees (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) ctx s true hcov.policy Hrel.flags hmin hmode
    hcov.script (by rw [Hrel.sigVersion]; exact hsl.on _)
  simp only [↓reduceIte, checkMultiSigVerify, bind, Except.bind] at hagree
  unfold MultiSigPost
  revert hagree
  generalize hres : checkMultiSig (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) s = res
  intro hagree
  rcases res with e | s'
  · -- `OP_CHECKMULTISIG` fails: so does the rule.
    obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    dsimp only
    icases Hpost with ⟨%Hne, ⟨%st, Hd⟩, %n, Hn⟩
    cases err
    all_goals first | exact absurd rfl Hne | skip
    wp_auto
    iapply HΦ
    rw [he', handlerPost_error]
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st, opCount := n }
    unfold ownEngine ownCodeSep
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel
  · -- `OP_CHECKMULTISIG` succeeds: `abstractVerify` pops its Boolean.
    obtain ⟨b, rest, n, rfl, hlen⟩ := checkMultiSig_ok_shape _ _ s s' rfl hres
    dsimp only
    icases Hpost with ⟨%Heq, Hd, Hn⟩
    subst Heq
    wp_auto
    simp only [txscript.v2.ErrCheckMultiSigVerify]
    simp only [pushBool, pushByteArray]
    wp_apply wpAbstractVerify vm opp (W8 0xaf) name F.mode.dstackMinimal
      ((_root_.BtcLean.Script.Interpreter.encodeBool b :: rest).map ofU8) _ (by
        have := hpre.small
        simp only [List.length_cons, List.length_map]; omega) $$ [$Hd] as %err2 Hpost2
    on_goal 1 => iexact Hop
    iapply HΦ
    dsimp only at hagree
    simp only [TxscriptCrypto.toU8_ofU8]
    simp only [abstractVerify_pushBool] at hagree
    icases Hpost2 with ⟨Herr2, Hd⟩
    cases b
    · -- A false verdict: `ErrCheckMultiSigVerify`.
      simp only [castToBool_encodeBool, Bool.false_eq_true, ↓reduceIte]
      icases Herr2 with %Hne
      obtain ⟨e', he'⟩ :
          ∃ e', _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s =
          .error e' := by
        revert hagree
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s with
        | error e' => intro _; exact ⟨e', rfl⟩
        | ok a => intro h; exact h.elim
      rw [he', handlerPost_error]
      isplitr
      · ipureintro; exact Hne
      iexists { s with stack := rest, opCount := s.opCount + n }
      unfold ownEngine ownCodeSep
      iframe
      isplitr
      · ipureintro; exact Hlcsv
      · ipureintro; exact Hrel
    · simp only [castToBool_encodeBool, ↓reduceIte]
      icases Herr2 with %Heq2
      have hrule : _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s =
          .ok { s with stack := rest, opCount := s.opCount + n } := by
        revert hagree
        simp only [↓reduceIte]
        cases _root_.BtcLean.Script.Interpreter.checkMultiSig ctx true s with
        | error e' => intro h; exact h.elim
        | ok a => intro h; exact congrArg _ h.symm
      rw [hrule, handlerPost_ok]
      isplitr
      · ipureintro; exact Heq2
      unfold ownEngine ownCodeSep
      iframe
      isplitr
      · ipureintro; exact Hlcsv
      · ipureintro; exact Hrel

end

end Sig
end TxscriptEngine
end Perennial
