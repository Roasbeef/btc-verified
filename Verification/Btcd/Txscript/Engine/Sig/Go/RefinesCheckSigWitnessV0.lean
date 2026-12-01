import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.Sig.Go.CheckSigWitnessV0
import Txscript.Engine.Sig.Go.HashCacheRep

/-!
  # `OP_CHECKSIG` refines the Lean rule in witness v0 scripts

  `refines_opcodeCheckSig_witnessV0`: the fork's `opcodeCheckSig` refines the
  Lean `runOpcode` on `OP_CHECKSIG` (`0xac`) in the handler template's sense,
  for engines running the witness script of a version 0 spend (a version 0
  witness program, no taproot context, `scriptIdx` the witness script's),
  under `PolicyOff`. It composes `wpOpcodeCheckSigWitnessV0` (the Go handler
  returns the Go-order model) with `checkSig_agrees` (the model gives the
  rule's verdict and state); `refines_opcodeCheckSigVerify_witnessV0` adds
  `abstractVerify`. The proofs follow `RefinesCheckSig.lean`.

  The statement is `SigHandlerRefines` with
  * the cover `WitnessV0SigCover`: no taproot context, a version 0 witness
    program, `scriptIdx` the witness script's (so the mode's signature
    version is `witnessV0`), no policy bit, the running script the context's,
    some input of the represented transaction counting as version 0
    (`hasV0Inputs`, which the hash cache needs for its BIP143 midstate), and,
    when `vm.hashCache` is `nil`, every previous-output entry resolved (the
    verifier then builds a cache from all of them);
  * the state precondition `WitnessV0SigPre`: `CodeSepInScript`, and the
    script code from `lastCodeSep` on is not a P2WPKH program
    (`isP2WPKHProgram`), so the BIP143 sighash commits to it unchanged.

  Besides `SigDeps`, `ScriptCryptoContracts` and a `SigRep`, the theorems take
  the `SighashContracts` and a `HashCacheRep` of the signature view.

  Checked claims:
  * `sigVersion_witnessV0`: the mode of a witness script has signature version
    `witnessV0`.
  * `refines_opcodeCheckSig_witnessV0`, `refines_opcodeCheckSigVerify_witnessV0`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptSighash (hasV0Inputs isP2WPKHProgram SighashContracts)
open _root_.BtcLean.Script (Context ExecState Opcode)
open _root_.BtcLean.Script.Interpreter (execute)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- The witness v0 cover of the signature handlers (module header). -/
structure WitnessV0SigCover (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context) :
    Prop where
  /-- No taproot context. -/
  taproot : F.mode.taprootCtx = null
  /-- A witness program is recorded. -/
  program : F.mode.witnessProgram ≠ slice.nil
  /-- Its version is 0. -/
  version : F.mode.witnessVersion = W64 0
  /-- The running script is the witness script. -/
  scriptIdxWitness : F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2)
  /-- No policy bit is set. -/
  policy : PolicyOff F.mode.flags
  /-- The running script is the context's. -/
  script : toU8 (S.view F.extra).scriptBytes = ctx.script
  /-- Some input counts as version 0 for the hash cache. -/
  v0Inputs : hasV0Inputs (S.tx F.extra).body (S.spentOutputs F.extra) = true
  /-- Without a hash cache, every previous output is resolved (the verifier
  builds a cache from all of them). -/
  prevOuts : (S.view F.extra).hashCache = null →
    S.prevOutEntries F.extra = TxscriptSighash.allPrevOuts (S.spentOutputs F.extra)

/-- The state precondition of the witness v0 signature handlers: the last code
separator lies inside the running script, and the script code from it on is
not a P2WPKH program. -/
def WitnessV0SigPre (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) : Prop :=
  CodeSepInScript I S F ctx s ∧
    isP2WPKHProgram ((S.view F.extra).scriptBytes.drop (SigEnv.lastCodeSep s)) = false

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
  [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions] in
/-- The mode of a witness script (no taproot context, a version 0 program,
`scriptIdx` the witness script's) has Lean signature version `witnessV0`. -/
theorem sigVersion_witnessV0 {m : EngineMode} (ht : m.taprootCtx = null)
    (hp : m.witnessProgram ≠ slice.nil) (hv : m.witnessVersion = W64 0)
    (hi : m.scriptIdx = (if m.bip16 then W64 3 else W64 2)) : m.sigVersion = .witnessV0 := by
  unfold EngineMode.sigVersion EngineMode.witnessActive
  simp [ht, hp, hv, hi]

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics]
  [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
  [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
  [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions] in
/-- The witness script's index is non-negative. -/
theorem scriptIdx_nonneg {b : Bool} {i : w64} (h : i = (if b then W64 3 else W64 2)) :
    0 ≤ sint.Z i := by
  subst h; cases b <;> decide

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

variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [FuncUnfold txscript.v2.newBaseSegwitSigVerifier []
  txscript.v2.newBaseSegwitSigVerifier.impl]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]

/-- **`OP_CHECKSIG` in witness v0 scripts.** `opcodeCheckSig` refines the
Lean rule on `0xac` for every represented engine running the witness script of
a version 0 spend with no policy bit set, given signature and hash cache views
of the extras, the dependencies, the crypto and sighash contracts and the
`[32]byte` comparison step, for states whose script code is not a P2WPKH
program (module header). -/
theorem refines_opcodeCheckSig_witnessV0
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (S : SigRep X) (H : HashCacheRep S) :
    SigHandlerRefines I X (WitnessV0SigCover I S) (WitnessV0SigPre I S)
      txscript.v2.opcodeCheckSig (· = W8 0xac) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hcs, hp2⟩ hv hpre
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
  icases H.view_hashCache vm F.mode F.extra $$ Hx with ⟨Hx, #Hhc⟩
  icases S.view_link vm F.mode F.extra ctx.checker Hrel.checker $$ Hx with ⟨Hx, %hlink⟩
  icases S.scripts_open vm F.mode F.extra $$ Hx with ⟨Hscr, Hx⟩
  obtain ⟨sc, annex, leaf, hsl, hscTx, -, hspent, hidxv, hidxlt, hamt, -⟩ := hlink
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
  wp_apply wpOpcodeCheckSigWitnessV0 D C K (SigOps.ofSpend sc annex leaf) vm opp dataSl
    F.mode s (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) lcs hcov.taproot
    hcov.program hcov.version hcov.policy.toMinimal (scriptIdx_nonneg hcov.scriptIdxWitness)
    Hlcsv hcs hp2 (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (S.prevOutEntries F.extra) hcov.prevOuts hspent
    hcov.v0Inputs (by have := hpre.small; omega) (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx, hamt]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (
    isplitr; iexact Hview; isplitr; iexact Htx; isplitr
    · iexact Hpo
    isplitr; iexact Hhc
    iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
      toU8 (S.view F.extra).scriptBytes⟩
    ctx s false hcov.policy.toSigPolicyOff Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_witnessV0 hcov.taproot hcov.program hcov.version
          hcov.scriptIdxWitness]
        exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hagree
  iapply HΦ
  unfold ModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
      toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · -- The model fails: so does the rule.
    obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx false s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx false s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    rw [he', handlerPost_error]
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
      ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
        toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl hres
    rw [hrule, handlerPost_ok]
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


/-- **`OP_CHECKSIGVERIFY` in witness v0 scripts.** `opcodeCheckSigVerify`
refines the Lean rule on `0xad` under the same cover, precondition and
hypotheses as `refines_opcodeCheckSig_witnessV0`. -/
theorem refines_opcodeCheckSigVerify_witnessV0
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (S : SigRep X) (H : HashCacheRep S) :
    SigHandlerRefines I X (WitnessV0SigCover I S) (WitnessV0SigPre I S)
      txscript.v2.opcodeCheckSigVerify (· = W8 0xad) := by
  intro vm opp dataSl F ctx s value name data hcov ⟨hcs, hp2⟩ hv hpre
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
  icases H.view_hashCache vm F.mode F.extra $$ Hx with ⟨Hx, #Hhc⟩
  icases S.view_link vm F.mode F.extra ctx.checker Hrel.checker $$ Hx with ⟨Hx, %hlink⟩
  icases S.scripts_open vm F.mode F.extra $$ Hx with ⟨Hscr, Hx⟩
  obtain ⟨sc, annex, leaf, hsl, hscTx, -, hspent, hidxv, hidxlt, hamt, -⟩ := hlink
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
  wp_apply wpOpcodeCheckSigWitnessV0 D C K (SigOps.ofSpend sc annex leaf) vm opp dataSl
    F.mode s (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) lcs hcov.taproot
    hcov.program hcov.version hcov.policy.toMinimal (scriptIdx_nonneg hcov.scriptIdxWitness)
    Hlcsv hcs hp2 (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (S.prevOutEntries F.extra) hcov.prevOuts hspent
    hcov.v0Inputs (by have := hpre.small; omega) (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx, hamt]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (
    isplitr; iexact Hview; isplitr; iexact Htx; isplitr
    · iexact Hpo
    isplitr; iexact Hhc
    iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
      toU8 (S.view F.extra).scriptBytes⟩
    ctx s true hcov.policy.toSigPolicyOff Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_witnessV0 hcov.taproot hcov.program hcov.version
          hcov.scriptIdxWitness]
        exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [↓reduceIte, checkSigVerify, bind, Except.bind] at hagree
  unfold ModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
      toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · -- `OP_CHECKSIG` fails: so does the rule.
    obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    dsimp only
    icases Hpost with ⟨%Hne, %st, Hd⟩
    cases err
    all_goals first | exact absurd rfl Hne | skip
    wp_auto
    iapply HΦ
    rw [he', handlerPost_error]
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
      ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
        toU8 (S.view F.extra).scriptBytes⟩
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
          ⟨F.mode.flags, F.mode.dstackMinimal, false, true, false,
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
      obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
          .error e' := by
        revert hagree
        cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
        | error e' => intro _; exact ⟨e', rfl⟩
        | ok a => intro h; exact h.elim
      rw [he', handlerPost_error]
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
        obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
            .error e' := by
          revert hagree
          simp only [abstractVerify, popBool, popByteArray, bind, Except.bind, hb, Bool.not_false,
            ↓reduceIte]
          cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
          | error e' => intro _; exact ⟨e', rfl⟩
          | ok a => intro h; exact h.elim
        rw [he', handlerPost_error]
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
