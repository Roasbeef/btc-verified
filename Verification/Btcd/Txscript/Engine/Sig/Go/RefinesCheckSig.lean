import Txscript.Engine.Sig.Go.CheckSigLegacy

/-!
  # `OP_CHECKSIG` refines the Lean rule in legacy scripts

  `refines_opcodeCheckSig_legacy`: the fork's `opcodeCheckSig` refines the
  Lean `runOpcode` on `OP_CHECKSIG` (`0xac`) in the handler template's sense,
  for engines running a legacy script (no witness program, no taproot
  context), under `PolicyOff`. It composes `wpOpcodeCheckSigLegacy` (the Go
  handler returns the Go-order model) with `checkSig_agrees` (the model gives
  the rule's verdict and state).

  The statement is `HandlerRefines` with one more argument, a precondition on
  the Lean state (`SigHandlerRefines`), here `LegacySigPre`: `lastCodeSep`
  lies inside the running script (`vm.subScript()` slices it), and
  `LegacyCodeFits`: the stack elements have at most `0xffff` bytes and the
  script code is shorter than `2 ^ 31` bytes and tokenizes to its end, which
  the proved `removeSignature` and `calcSignatureHash` triples need
  (`RemovalFits`). The extras are read through a `SigRep`, the dependencies
  through `SigDeps`.

  The cover (`LegacySigCover`): the mode has no taproot context and no witness
  program, the flag word is policy-free, the running script `scripts[scriptIdx]`
  is the context's and `scriptIdx` is non-negative.

  Checked claims:
  * `checkSig_legacy_frame`: in a legacy script the model changes only the
    data stack.
  * `LegacyCodeFits.removal`: `LegacyCodeFits` gives `RemovalFits` for a
    non-empty signature second on the stack.
  * `refines_opcodeCheckSig_legacy`, `refines_opcodeCheckSigVerify_legacy`.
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

/-- Without a taproot context the verifier switch returns the given state,
with or without a verifier. -/
theorem selectVerifier_legacy (ops : SigOps) (env : SigEnv) (pk sig : List UInt8) (s : ExecState)
    (ht : env.taprootActive = false) (r : ExecState ⊕ (Option SigVerifier × ExecState))
    (h : selectVerifier ops env pk sig s = .ok r) :
    ∃ v, r = .inr (v, s) := by
  unfold selectVerifier at h
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | (split at h
       all_goals (try split_ifs at h)
       all_goals first
         | (cases h; done)
         | (cases h; exact ⟨_, rfl⟩))

/-- A successful run of the verdict tests pushes the verdict onto the given
state. -/
theorem finishValid_ok (env : SigEnv) (fs : List UInt8) (b : Bool) (s s' : ExecState)
    (h : finishValid env fs b s = .ok s') : s' = pushBool b s := by
  unfold finishValid at h
  split_ifs at h <;> cases h
  rfl

/-- A successful end of `OP_CHECKSIG` pushes a Boolean onto the given
state. -/
theorem finishCheckSig_ok (ops : SigOps) (env : SigEnv) (fs : List UInt8)
    (v : Option SigVerifier) (s s' : ExecState) (h : finishCheckSig ops env fs v s = .ok s') :
    ∃ b, s' = pushBool b s := by
  cases v with
  | none => exact ⟨_, finishValid_ok env fs _ s s' h⟩
  | some v =>
    simp only [finishCheckSig, bind, Except.bind] at h
    split at h
    · cases h
    · exact ⟨_, finishValid_ok env fs _ s s' h⟩

/-- In a legacy script (no taproot context), a successful `OP_CHECKSIG`
model run changes only the data stack. -/
theorem checkSig_legacy_frame (ops : SigOps) (env : SigEnv) (s s' : ExecState)
    (ht : env.taprootActive = false) (h : checkSig ops env s = .ok s') :
    s' = { s with stack := s'.stack } := by
  obtain ⟨st, a, c, o, p, cs, w⟩ := s
  rcases st with _ | ⟨pk, _ | ⟨sig, rest⟩⟩ <;>
    simp only [checkSig, popByteArray, bind, Except.bind, reduceCtorEq] at h
  simp only [ht, Bool.not_false, Bool.true_and] at h
  split_ifs at h
  · split at h <;> cases h; rfl
  · split at h
    · cases h
    · rename_i r hr
      obtain ⟨v, rfl⟩ := selectVerifier_legacy ops env pk sig _ ht r hr
      obtain ⟨b, rfl⟩ := finishCheckSig_ok ops env sig v _ s' h; rfl

/-- In a legacy script, a successful `OP_CHECKSIG` model run shortens the
data stack (two items popped, one pushed). -/
theorem checkSig_legacy_len (ops : SigOps) (env : SigEnv) (s s' : ExecState)
    (ht : env.taprootActive = false) (h : checkSig ops env s = .ok s') :
    s'.stack.length < s.stack.length := by
  obtain ⟨st, a, c, o, p, cs, w⟩ := s
  rcases st with _ | ⟨pk, _ | ⟨sig, rest⟩⟩ <;>
    simp only [checkSig, popByteArray, bind, Except.bind, reduceCtorEq] at h
  simp only [ht, Bool.not_false, Bool.true_and] at h
  split_ifs at h
  · split at h <;> cases h; simp [pushBool, pushByteArray]
  · split at h
    · cases h
    · rename_i r hr
      obtain ⟨v, rfl⟩ := selectVerifier_legacy ops env pk sig _ ht r hr
      obtain ⟨b, rfl⟩ := finishCheckSig_ok ops env sig v _ s' h; simp [pushBool, pushByteArray]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `HandlerRefines` with a precondition on the Lean state (module header). -/
def SigHandlerRefines (cover : EngineFrame I.State X.State → Context → Prop)
    (pre : EngineFrame I.State X.State → Context → ExecState → Prop) (h : GoString)
    (handles : w8 → Prop) : Prop :=
  ∀ (vm opp : Loc) (dataSl : GoSlice) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) (value : w8) (name : GoString) (data : List w8),
    cover F ctx → pre F ctx s → handles value → HandlerPre I X F s value →
    {{ (ownEngine I X vm F ctx s ∗ ownOpcode opp value name ∗ dataSl ↦*□ data : IProp GF) }}
      (App (App (App (Val #(functions h [])) (Val #opp)) (Val #dataSl)) (Val #vm))
    {{ (err : GoInterface), RET #err;
        HandlerPost I X vm F ctx
          (runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec value)) s)
          err }}

variable {X}

/-- The legacy-script cover of the signature handlers (module header). -/
structure LegacySigCover (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context) :
    Prop where
  /-- No taproot context. -/
  taproot : F.mode.taprootCtx = null
  /-- No witness program. -/
  noWitness : F.mode.witnessProgram = slice.nil
  /-- No policy bit is set. -/
  policy : PolicyOff F.mode.flags
  /-- The running script is the context's. -/
  script : toU8 (S.view F.extra).scriptBytes = ctx.script
  /-- The running script's index is non-negative. -/
  scriptIdx : 0 ≤ sint.Z F.mode.scriptIdx

/-- The state precondition of the signature handlers: the last code
separator lies inside the running script. -/
def CodeSepInScript (S : SigRep X) (F : EngineFrame I.State X.State) (_ctx : Context)
    (s : ExecState) : Prop :=
  SigEnv.lastCodeSep s ≤ (S.view F.extra).scriptBytes.length

/-- What signature removal and the legacy sighash need of a legacy state:
every stack element has at most `0xffff` bytes, and the script code (the
running script from `lastCodeSep` on) is shorter than `2 ^ 31` bytes and
tokenizes to its end. -/
def LegacyCodeFits (S : SigRep X) (F : EngineFrame I.State X.State) (_ctx : Context)
    (s : ExecState) : Prop :=
  (∀ x ∈ s.stack, x.length ≤ 0xffff) ∧
    ((toU8 (S.view F.extra).scriptBytes).drop (SigEnv.lastCodeSep s)).length < 2 ^ 31 ∧
    (_root_.BtcLean.Script.Token.tokenize
      ((toU8 (S.view F.extra).scriptBytes).drop (SigEnv.lastCodeSep s))).isSome

/-- The state precondition of the legacy `OP_CHECKSIG(VERIFY)` handlers:
`CodeSepInScript` and `LegacyCodeFits`. -/
def LegacySigPre (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context)
    (s : ExecState) : Prop :=
  CodeSepInScript I S F ctx s ∧ LegacyCodeFits I S F ctx s

/-- Under `LegacyCodeFits`, a non-empty signature second on the stack fits
`RemovalFits` with the script code. -/
theorem LegacyCodeFits.removal {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} {s : ExecState} (h : LegacyCodeFits I S F ctx s) :
    ∀ (pk sig : List UInt8) (rest : List (List UInt8)), s.stack = pk :: sig :: rest →
      sig ≠ [] →
        RemovalFits ((toU8 (S.view F.extra).scriptBytes).drop (SigEnv.lastCodeSep s)) sig := by
  intro pk sig rest hst _
  exact removalFits_of_tokenize h.2.2 h.2.1 (h.1 sig (by rw [hst]; simp))

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] in
/-- A legacy mode's Lean signature version is `base`. -/
theorem sigVersion_legacy {m : EngineMode} (ht : m.taprootCtx = null)
    (hw : m.witnessProgram = slice.nil) : m.sigVersion = .base := by
  unfold EngineMode.sigVersion EngineMode.witnessActive
  simp [ht, hw]

variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]

/-- A represented transaction has fewer than `2 ^ 63` inputs. -/
theorem ownMsgTx_inputs_lt (ml : Loc) (tx : _root_.BtcLean.Tx) :
    TxscriptSighash.ownMsgTx (GF := GF) ml tx ⊢ ⌜tx.body.inputs.val.length < 2 ^ 63⌝ := by
  unfold TxscriptSighash.ownMsgTx
  iintro ⟨%v, %ins, %outs, -, #Hins, -, %Hrel, -, -⟩
  ihave %Hlen := ownSlice_len $$ Hins
  ipureintro
  rw [← Hrel.2.2.1, Hlen.1]
  unfold sint.nat
  have := BitVec.toInt_lt (x := v.TxIn'.len)
  have h3 : sint.Z v.TxIn'.len = BitVec.toInt v.TxIn'.len := rfl
  simp at this; omega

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
variable [txscript.v2.sigVerifierKind.TypeAssumptions] [txscript.v2.taprootSigVerifier.TypeAssumptions]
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

/-- **`OP_CHECKSIG` in legacy scripts.** `opcodeCheckSig` refines the Lean
rule on `0xac` for every represented engine running a legacy script with no
policy bit set, given a signature view of the extras, the dependencies and the
crypto contracts (module header). -/
theorem refines_opcodeCheckSig_legacy
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefines I X (LegacySigCover I S) (LegacySigPre I S) txscript.v2.opcodeCheckSig
      (· = W8 0xac) := by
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
    (S.view F.extra) (S.tx F.extra) lcs hcov.taproot hcov.noWitness hcov.policy.toMinimal
    hcov.scriptIdx
    Hlcsv hcs (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.removal (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    ctx s false hcov.policy.toSigPolicyOff Hrel.flags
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
      ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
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


/-- **`OP_CHECKSIGVERIFY` in legacy scripts.** `opcodeCheckSigVerify` refines
the Lean rule on `0xad` under the same cover and precondition as
`refines_opcodeCheckSig_legacy`. -/
theorem refines_opcodeCheckSigVerify_legacy
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    [txscript.v2.opcode.TypeAssumptions]
    (D : SigDeps GF) (C : ScriptCryptoContracts GF) (S : SigRep X) :
    SigHandlerRefines I X (LegacySigCover I S) (LegacySigPre I S)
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
    (S.view F.extra) (S.tx F.extra) lcs hcov.taproot hcov.noWitness hcov.policy.toMinimal
    hcov.scriptIdx
    Hlcsv hcs (by rw [hidxZ]; omega) (by rw [hidxZ, ← hscTx]; simpa using hidxlt)
    (by have := hpre.small; omega) hfits.removal (fun _ => rfl) rfl (fun _ _ _ => rfl)
    (fun code ht => by rw [hidxZ, ← hscTx]; rfl) $$ [$Hm $Hd $Hlcs $Hscr]
    as %err ⟨Hm, Hlcs, Hscr, Hpost⟩
  on_goal 1 => (isplitr; iexact Hview; isplitr; iexact Htx; iexact Hg)
  ispecialize Hx $$ Hscr
  have hagree := checkSig_agrees (SigOps.ofSpend sc annex leaf)
    ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
    ctx s true hcov.policy.toSigPolicyOff Hrel.flags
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
          ⟨F.mode.flags, F.mode.dstackMinimal, true, false, false, toU8 (S.view F.extra).scriptBytes⟩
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
