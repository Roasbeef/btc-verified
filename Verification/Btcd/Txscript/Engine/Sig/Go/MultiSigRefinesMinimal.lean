import Txscript.Engine.Sig.PolicyClear
import Txscript.Engine.Sig.Go.MultiSigRefines
import Txscript.Engine.Sig.Go.MultiSigLegacyMinimal
import Txscript.Engine.Sig.Go.LegacySigCoverMinimal
import Txscript.Engine.Sig.Go.SigHandlerMinimal
import Txscript.Engine.Sig.MultiSigMinimal

/-!
  # `OP_CHECKMULTISIG(VERIFY)` in legacy scripts with MINIMALDATA free

  `refines_opcodeCheckMultiSig_legacy` (`MultiSigRefines.lean`) composes the
  Go triple with `checkMultiSig_agrees` under `LegacySigCover`, whose
  `PolicyOff` clears the MINIMALDATA bit and so, through `FrameRel`, the data
  stack's minimal flag. Here the composition is of
  `wpOpcodeCheckMultiSigLegacy_minimal` (the handler returns the model under
  `PolicyOffMinimal`, for either value of the minimal flag) with
  `checkMultiSig_agrees_minimal` (the model agrees accept-only with the rule),
  under `LegacySigCoverMinimal`. The result is the accept-only
  `SigHandlerRefinesStrict`: a nil error comes with the rule's state, and a
  rule failure with a non-nil error.

  Checked claims:
  * `refines_opcodeCheckMultiSig_legacy_minimal` (`0xae`),
    `refines_opcodeCheckMultiSigVerify_legacy_minimal` (`0xaf`): accept-only
    under `LegacySigCoverMinimal` and `MultiSigLegacyPre`.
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
theorem refines_opcodeCheckMultiSig_legacy_minimal
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefinesStrict I X (LegacySigCoverMinimal I S) (MultiSigLegacyPre I S)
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
  wp_apply wpOpcodeCheckMultiSigLegacy_minimal D C
      (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs nops hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx Hlcsv hms.1 Hnv hms.2 (by rw [hidxZ]; omega)
    (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.1 hfits.2.1 hfits.2.2 (fun _ => rfl) rfl
    (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hn $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  have hmode : (legacyEnv F.mode (S.view F.extra)).ModeAgrees ctx.sigVersion := by
    rw [Hrel.sigVersion, sigVersion_legacy hcov.taproot hcov.noWitness]; exact ⟨rfl, rfl, rfl⟩
  ispecialize Hx $$ Hscr
  have hagree := checkMultiSig_agrees_any (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) ctx s false Hrel.flags hmode
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hagree
  iapply HΦ
  unfold MultiSigPost
  revert hagree
  generalize hres : checkMultiSig (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) s = res
  intro hagree
  rcases res with e | s'
  · -- The model fails: so does the rule.
    iapply handlerPostStrict_of_error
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
    rw [hrule, handlerPostStrict_ok]
    ileft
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
theorem refines_opcodeCheckMultiSigVerify_legacy_minimal
    [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckMultiSigVerify []
      txscript.v2.opcodeCheckMultiSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefinesStrict I X (LegacySigCoverMinimal I S) (MultiSigLegacyPre I S)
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
  wp_apply wpOpcodeCheckMultiSigLegacy_minimal D C
      (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs nops hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx Hlcsv hms.1 Hnv hms.2 (by rw [hidxZ]; omega)
    (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.1 hfits.2.1 hfits.2.2 (fun _ => rfl) rfl
    (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hn $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  have hmode : (legacyEnv F.mode (S.view F.extra)).ModeAgrees ctx.sigVersion := by
    rw [Hrel.sigVersion, sigVersion_legacy hcov.taproot hcov.noWitness]; exact ⟨rfl, rfl, rfl⟩
  ispecialize Hx $$ Hscr
  have hagree := checkMultiSig_agrees_any (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) ctx s true Hrel.flags hmode
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [↓reduceIte, checkMultiSigVerify, bind, Except.bind] at hagree
  unfold MultiSigPost
  revert hagree
  generalize hres : checkMultiSig (SigOps.ofSpend sc annex leaf)
    (legacyEnv F.mode (S.view F.extra)) s = res
  intro hagree
  rcases res with e | s'
  · -- `OP_CHECKMULTISIG` fails: so does the rule.
    dsimp only
    icases Hpost with ⟨%Hne, ⟨%st, Hd⟩, %n, Hn⟩
    cases err
    all_goals first | exact absurd rfl Hne | skip
    wp_auto
    iapply HΦ
    iapply handlerPostStrict_of_error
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
      iapply handlerPostStrict_of_error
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
      rw [hrule, handlerPostStrict_ok]
      ileft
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
