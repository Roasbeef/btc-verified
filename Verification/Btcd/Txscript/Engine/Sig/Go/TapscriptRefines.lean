import Txscript.Engine.Sig.Go.TapscriptCheckSig
import Txscript.Engine.Sig.Go.TapscriptRep
import Txscript.Engine.Sig.Go.RefinesCheckSig

/-!
  # `OP_CHECKSIG` refines the Lean rule in tapscripts

  `refines_opcodeCheckSig_tapscript`: the fork's `opcodeCheckSig` refines the
  Lean `runOpcode` on `OP_CHECKSIG` (`0xac`) in the handler template's sense,
  for engines running a tapscript (a taproot context and a witness program of
  a version other than 0), under `PolicyOff`. It composes
  `wpOpcodeCheckSigTapscript` (the Go handler returns the Go-order model) with
  `checkSig_agrees` (the model gives the rule's verdict and state).
  `refines_opcodeCheckSigVerify_tapscript` does the same for
  `OP_CHECKSIGVERIFY` (`0xad`).

  The statement is `SigHandlerRefines` with the state precondition
  `TapBudgetFits`: the validation-weight budget is at least `-2 ^ 31 + 50`
  (`tallysigOp` subtracts 50 from an `int32`). The extras are read through a
  `SigRep` and a `TapSigRep` (the hash cache), the dependencies through
  `SigDeps` and `TapSigDeps`.

  The cover (`TapSigCover`): a taproot context, a witness program whose
  version is not 0, a policy-free flag word, the running script is the
  context's, the signed input's previous-output entry is resolved to its
  spent output (the sighash reads it under `SIGHASH_ANYONECANPAY`), and the
  hash cache is not `nil`.

  Checked claims:
  * `checkSig_tap_frame`: in a tapscript the model changes only the data
    stack and the budget, and shortens the stack.
  * `refines_opcodeCheckSig_tapscript`, `refines_opcodeCheckSigVerify_tapscript`.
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

/-- In a tapscript, a successful `OP_CHECKSIG` model run changes only the data
stack and the budget, and shortens the data stack (two items popped, one
pushed). -/
theorem checkSig_tap_frame (ops : SigOps) (env : SigEnv) (s s' : ExecState)
    (hp : env.witnessProgramNil = false) (hv : env.witnessV0Active = false)
    (ht : env.taprootActive = true) (h : checkSig ops env s = .ok s') :
    s' = { s with stack := s'.stack, validationWeight := s'.validationWeight } ∧
      s'.stack.length < s.stack.length := by
  obtain ⟨st, a, c, o, p, cs, w⟩ := s
  rcases st with _ | ⟨pk, _ | ⟨sig, rest⟩⟩ <;>
    simp only [checkSig, popByteArray, bind, Except.bind, reduceCtorEq] at h
  simp only [ht, hp, hv, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    selectVerifier, tallySigOp] at h
  by_cases hl : sig.length > 0 <;> by_cases hw : w - 50 < 0 <;>
    cases hK : checkTapscriptPubKeyEncoding env pk <;> by_cases hs : sig.length = 0 <;>
    cases hN : newBaseTapscriptSigVerifier ops pk sig <;>
    simp only [hl, hw, hK, hs, hN, ↓reduceIte, bind, Except.bind, reduceCtorEq] at h
  all_goals first
    | (exfalso; omega)
    | (simp at h; done)
    | (cases h; simp [pushByteArray])
    | (obtain ⟨b, rfl⟩ := finishCheckSig_ok ops env sig _ _ s' h; simp [pushBool, pushByteArray])


section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The tapscript cover of the signature handlers (module header). -/
structure TapSigCover (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context) :
    Prop where
  /-- A taproot context. -/
  taproot : F.mode.taprootCtx ≠ null
  /-- A witness program. -/
  prog : F.mode.witnessProgram ≠ slice.nil
  /-- Of a version other than 0. -/
  version : F.mode.witnessVersion ≠ W64 0
  /-- No policy bit is set. -/
  policy : PolicyOff F.mode.flags
  /-- The running script is the context's. -/
  script : toU8 (S.view F.extra).scriptBytes = ctx.script
  /-- The signed input's previous-output entry is resolved to its spent
  output. -/
  prevOut : ∀ o, (S.spentOutputs F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some o →
    (S.prevOutEntries F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some (some o)
  /-- The hash cache is not `nil`. -/
  hashCache : (S.view F.extra).hashCache ≠ null

/-- The state precondition of the tapscript signature handlers: the
validation-weight budget is at least `-2 ^ 31 + 50`. -/
def TapBudgetFits (_F : EngineFrame I.State X.State) (_ctx : Context) (s : ExecState) : Prop :=
  -2 ^ 31 + 50 ≤ s.validationWeight

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] in
/-- A mode with a taproot context runs the tapscript rules. -/
theorem sigVersion_tapscript {m : EngineMode} (h : m.taprootCtx ≠ null) :
    m.sigVersion = .tapscript :=
  (EngineMode.sigVersion_eq_tapscript_iff m).mpr h

variable [txscript.v2.taprootExecutionCtx.TypeAssumptions] in
/-- With a taproot context, the code-separator ownership is `lastCodeSep` and
the taproot context's `codeSepPos`. -/
theorem ownCodeSep_tap_open (vm : Loc) (m : EngineMode)
    (cs : Option _root_.BtcLean.Script.CodeSeparator) (h : m.taprootCtx ≠ null) :
    ownCodeSep (GF := GF) vm m cs ⊢
      (∃ w : w64, engineField go!"lastCodeSep" vm ↦ w ∗
        ⌜sint.Z w = ((cs.map (·.byteAfter)).getD 0 : Nat)⌝) ∗
      tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos cs := by
  unfold ownCodeSep
  simp only [h, ↓reduceIte]
  exact .rfl

variable [txscript.v2.taprootExecutionCtx.TypeAssumptions] in
/-- The converse of `ownCodeSep_tap_open`. -/
theorem ownCodeSep_tap_close (vm : Loc) (m : EngineMode)
    (cs : Option _root_.BtcLean.Script.CodeSeparator) (h : m.taprootCtx ≠ null) :
    (∃ w : w64, engineField go!"lastCodeSep" vm ↦ w ∗
        ⌜sint.Z w = ((cs.map (·.byteAfter)).getD 0 : Nat)⌝) ∗
      tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos cs ⊢ ownCodeSep (GF := GF) vm m cs := by
  unfold ownCodeSep
  simp only [h, ↓reduceIte]
  exact .rfl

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

/-- **`OP_CHECKSIG` in tapscripts.** `opcodeCheckSig` refines the Lean rule on
`0xac` for every represented engine running a tapscript with no policy bit set
and a budget of at least `-2 ^ 31 + 50`, given a signature view and the hash
cache of the extras, the dependencies and the contracts (module header). -/
theorem refines_opcodeCheckSig_tapscript
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (R : TapSigRep S) :
    SigHandlerRefines I X (TapSigCover I S) (TapBudgetFits I) txscript.v2.opcodeCheckSig
      (· = W8 0xac) := by
  intro vm opp dataSl F ctx s value name data hcov hbud hv hpre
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
  wp_apply wpOpcodeCheckSigTapscript D T C K (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) (S.prevOutEntries F.extra)
    leaf hcov.taproot hcov.prog hcov.version hcov.policy.toMinimal hbud
    (by have := hpre.small; omega)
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
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    ctx s false hcov.policy.toSigPolicyOff Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_tapscript hcov.taproot]; exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hagree
  iapply HΦ
  unfold TapModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  rcases res with e | s'
  · obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx false s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx false s with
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
  · have hrule : _root_.BtcLean.Script.Interpreter.checkSig ctx false s = .ok s' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx false s with
      | error e' => intro h; exact h.elim
      | ok a => intro h; exact congrArg _ h.symm
    have hfr := (checkSig_tap_frame (SigOps.ofSpend sc annex leaf)
      ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl rfl rfl hres).1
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

/-- **`OP_CHECKSIGVERIFY` in tapscripts.** `opcodeCheckSigVerify` refines the
Lean rule on `0xad` under the same cover, precondition and hypotheses as
`refines_opcodeCheckSig_tapscript`. -/
theorem refines_opcodeCheckSigVerify_tapscript
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (S : SigRep X) (R : TapSigRep S) :
    SigHandlerRefines I X (TapSigCover I S) (TapBudgetFits I) txscript.v2.opcodeCheckSigVerify
      (· = W8 0xad) := by
  intro vm opp dataSl F ctx s value name data hcov hbud hv hpre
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
  wp_auto
  wp_apply wpOpcodeCheckSigTapscript D T C K (SigOps.ofSpend sc annex leaf) vm opp dataSl F.mode s
    (S.view F.extra) (S.tx F.extra) (S.spentOutputs F.extra) (S.prevOutEntries F.extra)
    leaf hcov.taproot hcov.prog hcov.version hcov.policy.toMinimal hbud
    (by have := hpre.small; omega)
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
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    ctx s true hcov.policy.toSigPolicyOff Hrel.flags
    (by rw [Hrel.sigVersion, sigVersion_tapscript hcov.taproot]; exact ⟨rfl, rfl, rfl⟩)
    hcov.script (by rw [Hrel.sigVersion]; exact hsl)
  simp only [↓reduceIte, checkSigVerify, bind, Except.bind] at hagree
  unfold TapModelPost
  revert hagree
  generalize hres : checkSig (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
    s = res
  intro hagree
  ihave Hcs := ownCodeSep_tap_close vm F.mode s.codeSeparator hcov.taproot $$ [$Hlcs $Htcs]
  rcases res with e | s'
  · -- `OP_CHECKSIG` fails: so does the rule.
    obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
        .error e' := by
      revert hagree
      cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok a => intro h; exact h.elim
    dsimp only
    icases Hpost with ⟨%Hne, %st, %w, Hd, Hb⟩
    cases err
    all_goals first | exact absurd rfl Hne | skip
    wp_auto
    iapply HΦ
    rw [he', handlerPost_error]
    isplitr
    · ipureintro; exact Hne
    iexists { s with stack := st, validationWeight := w }
    unfold ownEngine
    iframe
    ipureintro; exact Hrel
  · -- `OP_CHECKSIG` succeeds: `abstractVerify` pops its Boolean.
    have hfr := checkSig_tap_frame (SigOps.ofSpend sc annex leaf)
      ⟨F.mode.flags, F.mode.dstackMinimal, false, false, true, toU8 (S.view F.extra).scriptBytes⟩
      s s' rfl rfl rfl hres
    dsimp only
    icases Hpost with ⟨%Heq, Hd, Hb⟩
    subst Heq
    wp_auto
    simp only [txscript.v2.ErrCheckSigVerify]
    wp_apply wpAbstractVerify vm opp (W8 0xad) name F.mode.dstackMinimal (s'.stack.map ofU8)
      _ (by
        have := hpre.small
        have := hfr.2
        simp only [List.length_map]; omega) $$ [$Hd] as %err2 Hpost2
    on_goal 1 => iexact Hop
    iapply HΦ
    dsimp only at hagree
    obtain ⟨st', a', c', o', p', cs', w'⟩ := s'
    have hfr1 := hfr.1
    simp only [_root_.BtcLean.Script.ExecState.mk.injEq] at hfr1
    obtain ⟨-, ha, hc, ho, hp, hcs', -⟩ := hfr1
    subst ha hc ho hp hcs'
    rcases st' with _ | ⟨x, rest⟩
    · obtain ⟨e', he'⟩ : ∃ e', _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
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
      iexists { s with stack := [], validationWeight := w' }
      unfold ownEngine
      dsimp only
      iframe
      isplitl [Hd]
      · iExactEq Hd; rfl
      · ipureintro; exact Hrel
    · simp only [List.map_cons, TxscriptCrypto.toU8_ofU8]
      icases Hpost2 with ⟨Herr2, Hd⟩
      cases hb : _root_.BtcLean.Script.castToBool x
      · simp only [Bool.false_eq_true, ↓reduceIte]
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
        iexists { s with stack := rest, validationWeight := w' }
        unfold ownEngine
        iframe
        ipureintro; exact Hrel
      · simp only [↓reduceIte]
        icases Herr2 with %Heq2
        have hrule : _root_.BtcLean.Script.Interpreter.checkSig ctx true s =
            .ok { s with stack := rest, validationWeight := w' } := by
          revert hagree
          simp only [abstractVerify, popBool, popByteArray, bind, Except.bind, hb, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          cases _root_.BtcLean.Script.Interpreter.checkSig ctx true s with
          | error e' => intro h; exact h.elim
          | ok a => intro h; exact congrArg _ h.symm
        rw [hrule, handlerPost_ok]
        isplitr
        · ipureintro; exact Heq2
        unfold ownEngine
        iframe
        ipureintro; exact Hrel

end

end Sig
end TxscriptEngine
end Perennial
