import Txscript.Engine.Sig.PolicyClear
import Txscript.Engine.Sig.Go.CheckSigLegacy
import Txscript.Engine.Sig.Go.VerifySegwitV0
import TxscriptScriptNum

/-!
  # `opcodeCheckSig` in a witness v0 script returns the Go-order model

  `wpOpcodeCheckSigWitnessV0`: with a version 0 witness program and no
  taproot context, the translated `opcodeCheckSig` (`opcode.go`, commit
  `9c971df`) on a data stack holding `s.stack` returns nil exactly when the
  Go-order model `Sig.checkSig ops env s` succeeds, and then the data stack
  holds the model's new stack; otherwise a non-nil error. `ops` is any
  instantiation whose ECDSA fields are the Lean functions the Go calls compute
  (the contracts' parses, `Ecdsa.verifyEncoded false`, and the BIP143 sighash
  of the represented transaction at the engine's input index and input
  amount); `env` is read from the mode fields and the running script. The
  cover is `PolicyOffMinimal` of the flag word.

  The proof follows the Go as `wpOpcodeCheckSigLegacy` does, with the second
  case of the verifier switch (`vm.isWitnessVersionActive(0)`):
  `newBaseSegwitSigVerifier`, then `Verify` of a verifier of kind `2`
  (`wpVerifyWitnessV0`).

  Before `Verify`, the fork checks that the cache `verifySegwitV0` reads can
  be built: when the verifier was built, with no hash cache, and when
  `newTxSigHashes(&vm.tx, vm.prevOuts)` returns `nil` (a previous output it
  reads is unresolved), the handler returns the script error
  `ErrMissingPrevOut` (code `82`).

  `wpOpcodeCheckSigWitnessV0_any` assumes:
  * the hash cache is `nil` or built for the represented transaction and
    spent outputs (`ownHashCache`), and with no cache the previous-output
    entries are one per input and agree with the spent outputs; they need
    not be resolved;
  * some input counts as version 0 (`hasV0Inputs`);
  * the script code `vm.subScript()` is not a P2WPKH program, so that
    `witnessScriptCode` leaves it unchanged.

  It returns the Go-order model's outcome, or, with no hash cache and an
  unresolved previous output that `newTxSigHashes` reads, `ErrMissingPrevOut`.
  `wpOpcodeCheckSigWitnessV0` is the corollary for fully resolved previous
  outputs when the cache is `nil`, where only the model's outcome remains.

  Checked claims:
  * `wpOpcodeCheckSigWitnessV0_any`, `wpOpcodeCheckSigWitnessV0`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptSighash (ownPrevOuts allPrevOuts hasV0Inputs isP2WPKHProgram witnessScriptCode
  SighashContracts)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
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
variable [FuncUnfold txscript.v2.newBaseSegwitSigVerifier []
  txscript.v2.newBaseSegwitSigVerifier.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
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

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- **`opcodeCheckSig` in a witness v0 script, with previous outputs that may
be unresolved** (module header): the Go-order model's outcome, or, with no
hash cache and a previous output `newTxSigHashes` reads unresolved, the
script error `ErrMissingPrevOut` and some data stack. -/
theorem wpOpcodeCheckSigWitnessV0_any
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (lcs : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram ≠ slice.nil)
    (hwv : m.witnessVersion = W64 0)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hp2wpkh : isP2WPKHProgram (v.scriptBytes.drop (SigEnv.lastCodeSep s)) = false)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (outs : List (Option _root_.BtcLean.TxOut))
    (hent : v.hashCache = null → outs.length = tx.body.inputs.val.length ∧
      ∀ (i : Nat) (o : _root_.BtcLean.TxOut), outs[i]? = some (some o) → spent[i]? = some o)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0 : hasV0Inputs tx.body spent = true)
    (hsmall : s.stack.length < 2 ^ 30)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hW : ∀ code ht, ops.witnessV0Sighash code ht =
      some (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
        (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownPrevOuts v.prevOuts outs ∗ ownHashCache v.hashCache tx spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSig [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        (ModelPost vm m (checkSig ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := false,
            witnessV0Active := true, taprootActive := false, script := toU8 v.scriptBytes } s)
          err ∨
        (⌜v.hashCache = null ∧ ¬ TxscriptSighash.SigHashesBuildable tx.body spent outs ∧
            ∃ d, err = interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d)⌝ ∗
          ∃ st, ownDStack vm m st)) }} := by
  wp_start as ⟨Hm, Hd, Hlcs, #Hview, Hscripts, #Htx, #Hprev, #Hcache, #Hg⟩
  set env : SigEnv := ⟨m.flags, m.dstackMinimal, false, true, false, toU8 v.scriptBytes⟩
    with henv
  have eT : env.taprootActive = false := rfl
  have eW : env.witnessV0Active = true := rfl
  have eP : env.witnessProgramNil = false := rfl
  have eF : env.flags = m.flags := rfl
  icases ownMode_sigFields vm m $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hlcs hlcs2 hp2wpkh ⊢
  unfold checkSig
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err Hpost
  rcases st with _ | ⟨pk, rest⟩
  · -- An empty stack.
    simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    simp only [popByteArray, bind, Except.bind, ModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists []; iExactEq Hd; rfl
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hpk, Hd⟩
  subst Herr
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (rest.map ofU8)
    (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %so2 %err2 Hpost
  rcases rest with _ | ⟨sig, rest⟩
  · simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    simp only [popByteArray, bind, Except.bind, ModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists []; iExactEq Hd; rfl
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hsig, Hd⟩
  subst Herr
  wp_auto
  -- CONST_SCRIPTCODE is read only with no witness program.
  rw [show decide (m.witnessProgram = slice.nil) = false by simp [hprog]]
  wp_auto
  rw [htap]
  ihave %HlenSig := ownSlice_len $$ Hsig
  have env_v0 : decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0) = true := by
    simp [hprog, hwv]
  simp only [popByteArray, bind, Except.bind, eP, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  rcases sig with _ | ⟨b0, sigt⟩
  · -- An empty signature: the key's encoding check, then `false`.
    have hz : sint.Z so2.len < sint.Z (W64 1) := by
      have := sliceLen_Z HlenSig; simp at this; rw [this]; decide
    wp_auto
    rw [decide_eq_true hz]
    wp_auto
    wp_apply wpCheckPubKeyEncoding vm m.flags m.witnessProgram m.witnessVersion so (ofU8 pk)
      DFrac.discard $$ [$Hf $Hwp $Hwv] as %err ⟨Hf, Hwp, Hwv, -, %Herr⟩
    on_goal 1 => iexact Hpk
    rw [env_v0, TxscriptCrypto.toU8_ofU8] at Herr
    have hpeE : checkPubKeyEncoding env.flags env.witnessV0Active pk =
        checkPubKeyEncoding m.flags true pk := rfl
    rcases hpe : checkPubKeyEncoding m.flags true pk with e0 | u0
    · -- A key encoding error (STRICTENC or WITNESS_PUBKEYTYPE).
      rw [hpe] at Herr
      obtain ⟨c, d, rfl⟩ := Herr
      simp only [interface.mkOk]
      wp_auto
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      ileft
      simp only [eT, eW, Bool.not_false, Bool.true_and, List.length_nil, Nat.lt_one_iff,
        decide_true, ↓reduceIte, hpeE, hpe, ModelPost, bind, Except.bind]
      isplitr
      · ipureintro; exact scriptErrorValue_ne_nil _ _
      · iexists _; iexact Hd
    rw [hpe] at Herr
    change err = interface.nil at Herr
    subst Herr
    wp_auto
    wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    ileft
    simp only [eT, eW, eF, Bool.not_false, Bool.true_and, List.length_nil, Nat.lt_one_iff,
      decide_true, ↓reduceIte, hpeE, hpe, ModelPost, pushBool, bind, Except.bind,
      pushByteArray]
    isplitr
    · ipureintro; trivial
    · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
  · -- A non-empty signature: the witness v0 verifier.
    have hnz : ¬ sint.Z so2.len < sint.Z (W64 1) := by
      have := sliceLen_Z HlenSig; simp at this; rw [this]; simp
    wp_auto
    rw [decide_eq_false hnz]
    wp_auto
    rw [show decide (true = decide (m.witnessProgram = slice.nil)) = false by simp [hprog]]
    wp_auto
    wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0)
      $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
    rw [env_v0]
    wp_auto
    simp only [eT, eP, eW, Bool.not_false, Bool.true_and, List.length_cons, Nat.lt_one_iff,
      Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, selectVerifier,
      newBaseSegwitSigVerifier, bind, Except.bind]
    unfold ownSigView
    icases Hview with ⟨#HtxIdx, #Hamt, #Hpo, #Hsc, #Hhc, #HsList, #Hscript, %Hget, -⟩
    have hne : ofU8 (b0 :: sigt) ≠ [] := by simp
    have hlcs' : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ (v.scriptBytes.length : Int) := by omega
    wp_apply wpNewBaseSegwitSigVerifier C ops env hP hS vm m.flags m.witnessProgram
      m.witnessVersion rfl env_v0.symm v.scripts v.scriptList m.scriptIdx v.script v.scriptBytes
      lcs hsi Hget hlcs' so so2 (ofU8 pk) (ofU8 (b0 :: sigt)) hne D.ecdsaErr D.ecdsaErr_ne_nil
      $$ [Hf Hwp Hwv Hscripts Hsi Hlcs] as %vr %err ⟨Hfs, Hpost⟩
    on_goal 1 => (
      unfold ownBaseFields
      isplitl [Hf Hwp Hwv Hscripts Hsi Hlcs]
      · iframe; isplitr; iexact HsList; iexact Hscript
      isplitr; iexact Hpk; isplitr; iexact Hsig
      unfold ownSigGlobals; icases Hg with ⟨Hpg, -⟩; iexact Hpg)
    rw [TxscriptCrypto.toU8_ofU8, TxscriptCrypto.toU8_ofU8]
    unfold ownBaseFields
    icases Hfs with ⟨Hf, Hwp, Hwv, Hscripts, -, -, Hsi, Hlcs⟩
    unfold BaseOutcome
    obtain ⟨init, last, hil⟩ := List.eq_nil_or_concat (b0 :: sigt) |>.resolve_left (by simp)
    simp only [List.concat_eq_append] at hil
    rcases hr : parseBaseSigAndPubkey ops env pk (b0 :: sigt) with e | h
    · icases Hpost with %Hrel
      rcases parseBaseSigAndPubkey_error_cases hr with ⟨hse, hne⟩ | rfl
      · -- A script error, which `errors.As` recognizes.
        obtain ⟨-, hsv⟩ := SigErrRel.of_ne Hrel hne
        obtain ⟨c, d, rfl⟩ := hsv hse
        simp only [interface.mkOk]
        wp_auto
        rw [show (GoInterface.ok ⟨txscript.v2.Error.ty, #(txscript.v2.Error.mk c d)⟩) =
          interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk c d) from rfl]
        wp_apply D.errorsAsScript c d scriptErr_ptr _ $$ [$scriptErr] as -
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        simp only [hse, ↓reduceIte, ModelPost]
        isplitr
        · ipureintro; exact scriptErrorValue_ne_nil _ _
        · iexists _; iExactEq Hd; rfl
      · -- A parse failure: `errECDSAParse`, not a script error; push false.
        change err = D.ecdsaErr at Hrel
        subst Hrel
        have hEA := D.errorsAsEcdsa
        obtain ⟨ie, hie⟩ : ∃ ie, D.ecdsaErr = GoInterface.ok ie := by
          cases h : D.ecdsaErr with
          | nil => exact absurd h D.ecdsaErr_ne_nil
          | ok ie => exact ⟨ie, rfl⟩
        rw [hie] at hEA ⊢
        dsimp only
        wp_auto
        wp_apply hEA scriptErr_ptr _ $$ [$scriptErr] as -
        simp only [txscript.v2.ScriptVerifyNullFail]
        wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
        cases hnfb : hasFlagBit m.flags (W32 512)
        · wp_auto
          wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) false $$ [$Hd] as Hd
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          ileft
          have hnf' : env.hasFlag flagNullFail = false := hnfb
          simp only [SigError.isScriptError, Bool.false_eq_true, ↓reduceIte, ModelPost, pushBool,
            pushByteArray, finishCheckSig, finishValid, eT, hnf', Bool.not_false,
            Bool.false_and, Bool.and_false]
          isplitr
          · ipureintro; trivial
          · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
        · -- NULLFAIL set and a non-empty signature: `ErrNullFail`.
          wp_auto
          have hpos : sint.Z (W64 0) < sint.Z so2.len := by
            have h0 : sint.Z (W64 0) = 0 := rfl
            have h1 : sint.Z (W64 1) = 1 := rfl
            omega
          rw [show decide (true = decide (sint.Z (W64 0) < sint.Z so2.len)) = true by
            rw [decide_eq_true hpos]; rfl]
          wp_auto
          simp only [txscript.v2.ErrNullFail]
          wp_apply wpScriptError
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          ileft
          have hnf' : env.hasFlag flagNullFail = true := hnfb
          simp only [SigError.isScriptError, Bool.false_eq_true, ↓reduceIte, ModelPost,
            finishCheckSig, finishValid, eT, hnf', Bool.not_false, Bool.false_and,
            Bool.true_and, List.length_cons, gt_iff_lt, Nat.zero_lt_succ, _root_.decide_true]
          isplitr
          · ipureintro; exact scriptErrorValue_ne_nil _ _
          · iexists _; iexact Hd
    · -- A parsed verifier: verify, then the policy tests, then push the verdict.
      icases Hpost with ⟨%Herr, %Hk, #Hrep⟩
      subst Herr
      dsimp only
      ihave #Hle : (globalAddr encoding.binary.LittleEndian ↦□ D.le : IProp GF) $$ []
      · unfold ownSigGlobals; icases Hg with ⟨-, -, #H, -⟩; iexact H
      wp_auto
      wp_join (Q := fun r => iprop(
          (⌜r = executeVal⌝ ∗ vm_ptr ↦ vm ∗ «$res0_ptr» ↦ (interface.nil : GoInterface) ∗
            ⌜BuildsCache v.hashCache tx.body spent outs⌝) ∨
          (⌜r = returnVal #()⌝ ∗ vm_ptr ↦ vm ∗
            (∃ d : GoString, «$res0_ptr» ↦
              (interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk (W64 82) d))) ∗
            ⌜v.hashCache = null ∧ ¬ TxscriptSighash.SigHashesBuildable tx.body spent outs⌝)))
        at (if: _ then _ else _) with [vm «$res0»]
      · by_cases hhcn : v.hashCache = null
        · obtain ⟨hl, hag⟩ := hent hhcn
          rw [decide_eq_true hhcn]
          wp_auto
          wp_apply (TxscriptSighash.wpNewTxSigHashes_entries C K _ tx D.le v.prevOuts spent outs
            hspent hl hag) $$ [] as %sh0 Hpost0
          · isplitr; iexact Htx; isplitr; iexact Hprev; iexact Hle
          icases Hpost0 with (%Hn | ⟨#Hsh0, %Hb⟩)
          · rw [decide_eq_true Hn.1]
            wp_auto
            simp only [txscript.v2.ErrMissingPrevOut]
            wp_apply wpScriptError
            iright
            isplitr
            · ipureintro; first | rfl | trivial
            iframe
            ipureintro
            exact ⟨hhcn, Hn.2⟩
          · ihave %Hsh0n : ⌜sh0 ≠ null⌝ $$ []
            · unfold TxscriptSighash.ownTxSigHashes; icases Hsh0 with ⟨%h, -⟩; ipureintro; exact h
            rw [decide_eq_false Hsh0n]
            wp_auto
            ileft
            isplitr
            · ipureintro; first | rfl | trivial
            iframe
            ipureintro
            intro _; exact ⟨hl, hag, Hb⟩
        · rw [decide_eq_false hhcn]
          wp_auto
          ileft
          isplitr
          · ipureintro; first | rfl | trivial
          iframe
          ipureintro
          intro h; exact absurd h hhcn
      iintro HQ
      icases HQ with (⟨%Hv, vm, «$res0», %HB⟩ | ⟨%Hv, vm, ⟨%d, «$res0»⟩, %Hmiss⟩)
      rotate_left
      · subst Hv
        wp_auto
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        iright
        isplitr
        · ipureintro; exact ⟨Hmiss.1, Hmiss.2, d, rfl⟩
        iexists _
        iframe
      subst Hv
      wp_auto
      wp_apply wpVerifyWitnessV0 D C K verifier_ptr vr Hk vm so so2 h (ofU8 pk)
        (ofU8 (b0 :: sigt)).dropLast (v.scriptBytes.drop (sint.Z lcs).toNat) tx spent v.txIdx
        v.inputAmount v.sigCache v.hashCache v.prevOuts outs HB hspent hv0 hidx hidx2
        $$ [$verifier] as verifier
      on_goal 1 => (
        isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Htx; isplitr; iexact HtxIdx
        isplitr; iexact Hamt; isplitr; iexact Hsc; isplitr; iexact Hhc; isplitr; iexact Hpo
        isplitr; iexact Hprev; isplitr; iexact Hcache; iexact Hg)
      have e1 : (sint.Z lcs).toNat =
          SigEnv.lastCodeSep ⟨rest, alt, conds, opc, opos, csep, wt⟩ := by
        rw [hlcs]; simp [SigEnv.lastCodeSep]
      have hcode : witnessScriptCode (v.scriptBytes.drop (sint.Z lcs).toNat) =
          env.subScript ⟨rest, alt, conds, opc, opos, csep, wt⟩ := by
        have hp : isP2WPKHProgram (v.scriptBytes.drop (sint.Z lcs).toNat) = false := by
          rw [e1]; simpa [SigEnv.lastCodeSep] using hp2wpkh
        rw [witnessScriptCode, hp]
        simp only [Bool.false_eq_true, ↓reduceIte, e1, SigEnv.subScript, henv,
          TxscriptCrypto.toU8, List.map_drop]
      rw [hcode]
      generalize hval : _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 (ofU8 pk))
        (toU8 (ofU8 (b0 :: sigt)).dropLast)
        (_root_.BtcLean.Script.Sighash.witnessV0
          (env.subScript ⟨rest, alt, conds, opc, opos, csep, wt⟩)
          (UInt64.ofBitVec v.inputAmount) tx (sint.Z v.txIdx).toNat h).bytes = val
      have hvalid : ops.witnessV0Sighash (env.subScript ⟨rest, alt, conds, opc, opos, csep, wt⟩)
          h = some (_root_.BtcLean.Script.Sighash.witnessV0
            (env.subScript ⟨rest, alt, conds, opc, opos, csep, wt⟩)
            (UInt64.ofBitVec v.inputAmount) tx (sint.Z v.txIdx).toNat h).bytes := hW _ _
      have hvalid2 : ops.ecdsaVerify pk (b0 :: sigt).dropLast
          (_root_.BtcLean.Script.Sighash.witnessV0
            (env.subScript ⟨rest, alt, conds, opc, opos, csep, wt⟩)
            (UInt64.ofBitVec v.inputAmount) tx (sint.Z v.txIdx).toNat h).bytes = val := by
        rw [hV, ← hval]
        simp only [TxscriptCrypto.toU8_ofU8, TxscriptCrypto.toU8, List.map_dropLast]
      cases val
      · -- An invalid signature: the NULLFAIL test, then `false`.
        try wp_auto
        simp only [txscript.v2.ScriptVerifyNullFail]
        wp_apply wpHasFlag vm m.flags (W32 512) $$ [$Hf] as Hf
        cases hnfb : hasFlagBit m.flags (W32 512)
        · wp_auto
          wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) _ $$ [$Hd] as Hd
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          ileft
          have hnf' : env.hasFlag flagNullFail = false := hnfb
          simp only [finishCheckSig, finishValid, SigVerifier.verify, hvalid, hvalid2, hnf', eT,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
            ModelPost, pushBool, pushByteArray]
          isplitr
          · ipureintro; trivial
          · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
        · -- NULLFAIL set and a non-empty signature: `ErrNullFail`.
          wp_auto
          have hpos : sint.Z (W64 0) < sint.Z so2.len := by
            have h0 : sint.Z (W64 0) = 0 := rfl
            have h1 : sint.Z (W64 1) = 1 := rfl
            omega
          rw [show decide (true = decide (sint.Z (W64 0) < sint.Z so2.len)) = true by
            rw [decide_eq_true hpos]; rfl]
          wp_auto
          simp only [txscript.v2.ErrNullFail]
          wp_apply wpScriptError
          iapply HΦ
          ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
          iframe
          ileft
          have hnf' : env.hasFlag flagNullFail = true := hnfb
          simp only [finishCheckSig, finishValid, SigVerifier.verify, hvalid, hvalid2, hnf', eT,
            Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind,
            Except.bind, ModelPost, List.length_cons, gt_iff_lt, Nat.zero_lt_succ,
            _root_.decide_true]
          isplitr
          · ipureintro; exact scriptErrorValue_ne_nil _ _
          · iexists _; iexact Hd
      · -- A valid signature: `true`.
        try wp_auto
        wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) _ $$ [$Hd] as Hd
        iapply HΦ
        ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
        iframe
        ileft
        simp only [finishCheckSig, finishValid, SigVerifier.verify, hvalid, hvalid2, eT,
          Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
          ModelPost, pushBool, pushByteArray]
        isplitr
        · ipureintro; trivial
        · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl

/-- **`opcodeCheckSig` in a witness v0 script** (module header): with fully
resolved previous outputs when the hash cache is `nil`, the Go-order model's
outcome. -/
theorem wpOpcodeCheckSigWitnessV0
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (D : SigDeps GF) (C : ScriptCryptoContracts GF)
    (K : SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut) (lcs : w64)
    (htap : m.taprootCtx = null) (hprog : m.witnessProgram ≠ slice.nil)
    (hwv : m.witnessVersion = W64 0)
    (hpol : PolicyOffMinimal m.flags) (hsi : 0 ≤ sint.Z m.scriptIdx)
    (hlcs : sint.Z lcs = (SigEnv.lastCodeSep s : Int))
    (hlcs2 : SigEnv.lastCodeSep s ≤ v.scriptBytes.length)
    (hp2wpkh : isP2WPKHProgram (v.scriptBytes.drop (SigEnv.lastCodeSep s)) = false)
    (hidx : 0 ≤ sint.Z v.txIdx) (hidx2 : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length)
    (outs : List (Option _root_.BtcLean.TxOut))
    (houts : v.hashCache = null → outs = allPrevOuts spent)
    (hspent : spent.length = tx.body.inputs.val.length)
    (hv0 : hasV0Inputs tx.body spent = true)
    (hsmall : s.stack.length < 2 ^ 30)
    (hP : ∀ pk, ops.ecdsaPubKeyParses pk = (_root_.BtcLean.Secp256k1.parseSec1 pk).isSome)
    (hS : ops.ecdsaSignatureParses = laxSignatureParses)
    (hV : ∀ pk sig hash, ops.ecdsaVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false pk sig hash)
    (hW : ∀ code ht, ops.witnessV0Sighash code ht =
      some (_root_.BtcLean.Script.Sighash.witnessV0 code (UInt64.ofBitVec v.inputAmount) tx
        (sint.Z v.txIdx).toNat ht).bytes) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        ownSigView vm m v ∗ engineField go!"scripts" vm ↦ v.scripts ∗
        TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        ownPrevOuts v.prevOuts outs ∗ ownHashCache v.hashCache tx spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSig [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗ engineField go!"lastCodeSep" vm ↦ lcs ∗
        engineField go!"scripts" vm ↦ v.scripts ∗
        ModelPost vm m (checkSig ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := false,
            witnessV0Active := true, taprootActive := false, script := toU8 v.scriptBytes } s)
          err }} := by
  iintro %Φ Hpre HΦ
  have hb := buildsCache_of_allPrevOuts (body := tx.body) hspent houts
  iapply (wpOpcodeCheckSigWitnessV0_any D C K ops vm opp dataSl m s v tx spent lcs htap hprog
    hwv hpol hsi hlcs hlcs2 hp2wpkh hidx hidx2 outs
    (fun h => ⟨(hb h).1, (hb h).2.1⟩) hspent hv0 hsmall hP hS hV hW) $$ [$Hpre]
  inext
  iintro %err ⟨H1, H2, H3, Hpost⟩
  icases Hpost with (Hpost | ⟨%Hmiss, -⟩)
  · iapply HΦ; iframe
  · exact absurd (hb Hmiss.1).2.2 Hmiss.2.1

end

end Sig
end TxscriptEngine
end Perennial
