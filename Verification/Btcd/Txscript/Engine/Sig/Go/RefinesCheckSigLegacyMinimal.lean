import Txscript.Engine.Sig.PolicyClear
import Txscript.Engine.Sig.Go.SigHandlerMinimal
import Txscript.Engine.Sig.Go.LegacySigCoverMinimal

/-!
  # `OP_CHECKSIG(VERIFY)` in legacy scripts with MINIMALDATA free

  `refines_opcodeCheckSig_legacy` and `refines_opcodeCheckSigVerify_legacy`
  (`RefinesCheckSig.lean`) assume `LegacySigCover`, whose `PolicyOff` also
  clears the MINIMALDATA bit. The two handlers never read that bit: they pop
  byte arrays, not numbers. The theorems here are the same refinements under
  `LegacySigCoverMinimal`, in the accept-only template
  `SigHandlerRefinesStrict`: the Go triple `wpOpcodeCheckSigLegacy` assumes
  only `PolicyOffMinimal`, which leaves CONST_SCRIPTCODE free, and returns the
  Go-order model's outcome; `checkSig_agrees_any` (`../PolicyClear.lean`)
  compares that model accept-only with the rule for any flag word. A model
  failure is a non-nil error, which the accept-only post allows.

  Checked claims:
  * `refines_opcodeCheckSig_legacy_minimal`,
    `refines_opcodeCheckSigVerify_legacy_minimal`: `SigHandlerRefinesStrict` on
    `0xac` and `0xad` under `LegacySigCoverMinimal` and `LegacySigPre`,
    given `SigDeps`, `ScriptCryptoContracts` and a `SigRep`.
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
variable (I : TokenizerRep GF) (X : ExtrasRep GF)
variable {X}
variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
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
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions] [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions] [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]

/-- **`OP_CHECKSIG` in legacy scripts, MINIMALDATA free.** `opcodeCheckSig` is
accept-only for the Lean rule on `0xac` for every represented engine running a
legacy script under `PolicyOffMinimal`, given a signature view
of the extras, the dependencies and the crypto contracts (module header). -/
theorem refines_opcodeCheckSig_legacy_minimal
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefinesStrict I X (LegacySigCoverMinimal I S) (LegacySigPre I S)
      txscript.v2.opcodeCheckSig (· = W8 0xac) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hcs, hfits⟩ hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xac)) = .checkSig false by decide]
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
  ihave #Hg := D.globals
  wp_apply wpOpcodeCheckSigLegacy D C (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx
    Hlcsv hcs (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.removal (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees_any (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    ctx s false Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_legacy hcov.taproot hcov.noWitness]
        exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hagree
  iapply HΦ
  unfold ModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · -- The model fails: so does the rule.
    iapply handlerPostStrict_of_error
    dsimp only
    icases Hpost with ⟨%Hne, %st, Hd⟩
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st }
    unfold ownEngine ownCodeSep
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel
  · -- The model succeeds: the rule gives the same state.
    have hrule : _root_.BtcLean.Script.Interpreter.checkSig ctx false s = .ok s' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx false s with
      | error e' => intro h; exact h.elim
      | ok a => intro h; exact congrArg _ h.symm
    have hfr := checkSig_legacy_frame (SigOps.ofSpend sc annex leaf)
      ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl hres
    rw [hrule, handlerPostStrict_ok]
    ileft
    dsimp only
    icases Hpost with ⟨%Heq, Hd⟩
    isplitr
    · ipureintro; exact Heq
    rw [hfr]
    unfold ownEngine ownCodeSep
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel

/-- **`OP_CHECKSIGVERIFY` in legacy scripts, MINIMALDATA free.**
`opcodeCheckSigVerify` is accept-only for the Lean rule on `0xad` under the same cover and
precondition as `refines_opcodeCheckSig_legacy_minimal`. -/
theorem refines_opcodeCheckSigVerify_legacy_minimal
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefinesStrict I X (LegacySigCoverMinimal I S) (LegacySigPre I S)
      txscript.v2.opcodeCheckSigVerify (· = W8 0xad) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hcs, hfits⟩ hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xad)) = .checkSig true by decide]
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
  ihave #Hg := D.globals
  wp_auto
  wp_apply wpOpcodeCheckSigLegacy D C (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) lcs hcov.taproot hcov.noWitness hcov.policy
    hcov.scriptIdx
    Hlcsv hcs (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.removal (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees_any (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    ctx s true Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_legacy hcov.taproot hcov.noWitness]
        exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [↓reduceIte, checkSigVerify, bind, Except.bind] at hagree
  unfold ModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · -- `OP_CHECKSIG` fails: so does the rule.
    dsimp only
    icases Hpost with ⟨%Hne, %st, Hd⟩
    cases err
    all_goals first | exact absurd rfl Hne | skip
    wp_auto
    iapply HΦ
    iapply handlerPostStrict_of_error
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st }
    unfold ownEngine ownCodeSep
    iframe
    isplitr
    · ipureintro; exact Hlcsv
    · ipureintro; exact Hrel
  · -- `OP_CHECKSIG` succeeds: `abstractVerify` pops its Boolean.
    have hfr := checkSig_legacy_frame (SigOps.ofSpend sc annex leaf)
      ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl hres
    dsimp only
    icases Hpost with ⟨%Heq, Hd⟩
    subst Heq
    wp_auto
    simp only [txscript.v2.ErrCheckSigVerify]
    wp_apply wpAbstractVerify vm opp (W8 0xad) name F.mode.dstackMinimal (s'.stack.map ofU8)
      _ (by
        have := hpre.small
        have := checkSig_legacy_len (SigOps.ofSpend sc annex leaf)
          ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false,
            toU8 (S.view F.extra).scriptBytes⟩
          s s' rfl hres
        simp only [List.length_map]; omega) $$ [$Hd] as %err2 Hpost2
    on_goal 1 => iexact Hop
    iapply HΦ
    dsimp only at hagree
    obtain ⟨st', a', c', o', p', cs', w'⟩ := s'
    simp only [_root_.BtcLean.Script.ExecState.mk.injEq] at hfr
    obtain ⟨-, ha, hc, ho, hp, hcs', hw⟩ := hfr
    subst ha hc ho hp hcs' hw
    rcases st' with _ | ⟨x, rest⟩
    · -- An empty stack after `OP_CHECKSIG` (unreachable): both fail.
      iapply handlerPostStrict_of_error
      simp only [List.map_nil]
      icases Hpost2 with ⟨%Hne, Hd⟩
      isplitr
      · ipureintro; exact Hne
      iexists { s with stack := [] }
      unfold ownEngine ownCodeSep
      dsimp only
      iframe
      isplitl [Hd]
      · iExactEq Hd; rfl
      isplitr
      · ipureintro; exact Hlcsv
      · ipureintro; exact Hrel
    · simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
      icases Hpost2 with ⟨Herr2, Hd⟩
      cases hb : _root_.BtcLean.Script.castToBool x
      · -- A false verdict: `ErrCheckSigVerify`.
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Herr2 with %Hne
        iapply handlerPostStrict_of_error
        isplitr
        · ipureintro; exact Hne
        iexists { s with stack := rest }
        unfold ownEngine ownCodeSep
        iframe
        isplitr
        · ipureintro; exact Hlcsv
        · ipureintro; exact Hrel
      · simp only [↓reduceIte]
        icases Herr2 with %Heq2
        have hrule : _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
            .ok { s with stack := rest } := by
          revert hagree
          simp only [abstractVerify, popBool, popByteArray, bind, Except.bind, hb, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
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
