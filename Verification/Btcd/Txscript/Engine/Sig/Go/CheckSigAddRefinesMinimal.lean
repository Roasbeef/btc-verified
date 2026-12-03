import Txscript.Engine.Sig.PolicyClear
import Txscript.Engine.Sig.Go.CheckSigAddTapscriptMinimal
import Txscript.Engine.Sig.Go.CheckSigAddCoverMinimal
import Txscript.Engine.Sig.Go.SigHandlerMinimal
import Txscript.Engine.Sig.CheckSigAddMinimal
import Txscript.Engine.Sig.Go.TapscriptAny
import Txscript.Engine.Sig.Go.HashCacheRep

/-!
  # `OP_CHECKSIGADD` in tapscripts with MINIMALDATA free

  `refines_opcodeCheckSigAdd` (`CheckSigAddRefines.lean`) composes the Go
  triple with `checkSigAdd_agrees` under `CheckSigAddCover`, which keeps
  every policy bit and the data stack's minimal flag clear, the signed
  input's previous output resolved and the hash cache not `nil`. Here the
  composition is of `wpOpcodeCheckSigAdd_minimal_any` (the handler returns
  the model for either value of the minimal flag, with a cache that may be
  `nil` and previous outputs that need not resolve, for the restricted
  sighash `tapOpsAny`) with `checkSigAdd_restrictTap` and
  `checkSigAdd_agrees_minimal` (the model agrees accept-only with the rule
  under `PolicyOffMinimal`), under `CheckSigAddCoverMinimal`. The result is
  the accept-only `SigHandlerRefinesStrict`: a nil error comes with the
  rule's state, and a rule failure with a non-nil error.

  Checked claims:
  * `refines_opcodeCheckSigAdd_minimal`: accept-only for `0xba` under
    `CheckSigAddCoverMinimal` and `TapBudgetFits`.
  * `refines_opcodeCheckSigAdd_strict`: the same under `CheckSigAddCover`.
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

/-- **`OP_CHECKSIGADD` in tapscripts, MINIMALDATA free.** `opcodeCheckSigAdd`
is accept-only for `0xba` on every represented engine with a taproot
context, every policy bit but MINIMALDATA clear, either value of the data
stack's minimal flag and a budget of at least `-2 ^ 31 + 50`, with a hash
cache that may be `nil` and previous outputs that need not resolve, given a
signature view and the hash cache of the extras, the dependencies and the
contracts. -/
theorem refines_opcodeCheckSigAdd_minimal
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.scriptNum.TypeAssumptions]
    [FuncUnfold txscript.v2.checkMinimalDataEncoding []
      txscript.v2.checkMinimalDataEncoding.impl]
    [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (H : HashCacheRep S)
    (R : TapSigRep S) :
    SigHandlerRefinesStrict I X (CheckSigAddCoverMinimal I S) (TapBudgetFits I)
      txscript.v2.opcodeCheckSigAdd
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
  icases H.view_hashCache vm F.mode F.extra $$ Hx with ⟨Hx, #Hhc⟩
  icases R.hasV1 vm F.mode F.extra hcov.taproot $$ Hx with ⟨Hx, %hv1⟩
  icases S.view_agree vm F.mode F.extra $$ Hx with ⟨Hx, %hag⟩
  ihave Hsh := ownHashCache_sigHashesV1 _ _ _ hv1 $$ Hhc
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
  wp_apply wpOpcodeCheckSigAdd_minimal_any D T C K
    (tapOpsAny sc annex leaf (S.view F.extra).hashCache (S.prevOutEntries F.extra)
      (S.tx F.extra).body.inputs.val.length (sint.Z (S.view F.extra).txIdx).toNat)
    vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) (S.prevOutEntries F.extra)
    leaf hcov.taproot hbud (by have := hpre.small; omega)
    (by rw [hidxZ]; omega) (by rw [hlenS])
    (fun _ o h => hag _ o h) hleaf (fun _ => rfl) rfl
    (by
      intro h pos
      simp only [tapOpsAny, SigOps.restrictTap]
      split
      · simp only [SigOps.ofSpend]
        rw [hidxN, ← hscTx, ← hspS, ← hann]
      · rfl)
    (fun _ _ _ => rfl) $$ [$Hm $Hd $Hb $Htcs $Hsh] as %err ⟨Hm, Htcs, Hpost⟩
  on_goal 1 => (
    isplitr; iexact Hview; isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hg
    iexact Htg)
  unfold tapOpsAny
  icases tapModelPost_of_restrict vm F.mode (fun s' h => checkSigAdd_restrictTap
    (tapRestricts_tapOpsAny _ _ _ _ _ _ _)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    h) err $$ Hpost with (Hpost | ⟨%Hne, %st, %w, Hd, Hb⟩)
  rotate_left
  · iapply HΦ
    iapply handlerPostStrict_of_error
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st, validationWeight := w }
    ihave Hcs := ownCodeSep_tap_close vm F.mode s.codeSeparator hcov.taproot $$ [$Hlcs $Htcs]
    unfold ownEngine
    iframe
    ipureintro; exact Hrel
  have hagree := checkSigAdd_agrees_any (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    ctx s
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
  · iapply handlerPostStrict_of_error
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
    rw [hrule, handlerPostStrict_ok]
    ileft
    dsimp only
    icases Hpost with ⟨%Heq, Hd, Hb⟩
    isplitr
    · ipureintro; exact Heq
    rw [hfr]
    ihave Hcs := ownCodeSep_tap_close vm F.mode s.codeSeparator hcov.taproot $$ [$Hlcs $Htcs]
    unfold ownEngine
    iframe
    ipureintro; exact Hrel


/-- `opcodeCheckSigAdd` is accept-only for `0xba` under the original cover
`CheckSigAddCover` too. -/
theorem refines_opcodeCheckSigAdd_strict
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.scriptNum.TypeAssumptions]
    [FuncUnfold txscript.v2.checkMinimalDataEncoding []
      txscript.v2.checkMinimalDataEncoding.impl]
    [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (H : HashCacheRep S)
    (R : TapSigRep S) :
    SigHandlerRefinesStrict I X (CheckSigAddCover I S) (TapBudgetFits I)
      txscript.v2.opcodeCheckSigAdd (· = W8 0xba) :=
  fun vm opp dataSl F ctx s value name data hcov hbud hv hpre =>
    refines_opcodeCheckSigAdd_minimal I D T C K S H R vm opp dataSl F ctx s value name data
      hcov.toMinimal hbud hv hpre

end

end Sig
end TxscriptEngine
end Perennial
