import Txscript.Engine.Loop.ExecWitnessCall
import Txscript.Engine.Loop.ExecWitnessBetweenMinimal
import Txscript.Engine.Sig.Go.TapscriptAny

/-!
  # `verifyWitnessProgram` between two engine representations, MINIMALDATA free

  `native_stack` and `nested_stack` of `ExecWitnessCall.lean` over the
  `StageRel` of the namespace `Exec.Minimal`, with the same proofs, and
  `wpWitnessCall` with `PolicyOffMinimal` in place of `PolicyOff` (the call
  reads only the three DISCOURAGE bits of the flag word, which
  `PolicyOffMinimal` clears) and without the resolution of the signed
  input's previous output or a hash cache on the key path: it composes
  `wpVerifyWitnessProgram_any`, so its post is `callPost` or a non-`nil`
  error.

  Checked claims:
  * `Exec.Minimal.native_stack`, `Exec.Minimal.nested_stack`: the statements
    of `ExecWitnessCall.lean`.
  * `Exec.Minimal.wpWitnessCall`: the statement of `wpWitnessCall` under
    `PolicyOffMinimal`, with previous outputs that need not resolve and a
    hash cache that may be `nil`, accept-only: `callPost` or a non-`nil`
    error.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcLean.Script (SpendContext)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState ownExtras extrasChecker ownExtrasRest)


/-- **The stack at a native call.** In the scriptPubKey stage without BIP16
and with a recorded program `(v, p)`, the stage started on the empty stack of
an empty scriptSig, the scripts are that scriptSig and the scriptPubKey, the
version is at most 16, and a successful run leaves the program on top of the
version push, which has at most one byte and is true exactly for a version
other than 0. -/
theorem native_stack [GooseExts] (P : SpendParams) (F : EngineFrame TokenizerState ExtrasState)
    (ctx : _root_.BtcLean.Script.Context) (BL st0 : List (List UInt8))
    (s : _root_.BtcLean.Script.ExecState) {v : Nat} {p : List UInt8}
    (hrel : StageRel P (.pk st0) F ctx BL st0 0) (hb : P.bip16 = false)
    (hw : P.wp = some (v, p))
    (hfin : run ctx ctx.script (_root_.BtcLean.Script.ExecState.initial st0 0) = .ok s) :
    st0 = [] ∧ BL = [[], P.pk] ∧ v ≤ 16 ∧ ∃ x, s.stack = [p, x] ∧ x.length ≤ 1 ∧
      _root_.BtcLean.Script.castToBool x = decide (v ≠ 0) := by
  obtain ⟨-, -, hBL, hctx, -, -, h0⟩ := hrel.facts
  have hc := hrel.checks
  rw [hw, hb] at hc
  obtain ⟨hpk, hsig⟩ := native_of_checks hc
  have h00 : st0 = [] := by
    rw [hsig] at h0
    simpa [runScript, _root_.BtcLean.Script.Interpreter.run_nil,
      _root_.BtcLean.Script.ExecState.initial, Except.map] using h0
  subst h00
  rw [hctx] at hfin
  have hr := runScript_of_run P _ _ _ hfin
  obtain ⟨x, hx, hxl, hxb⟩ := runScript_witnessProgram_bottom P.flags P.chk hpk
    (stack := []) (by simp)
  rw [hr] at hx
  simp only [Except.ok.injEq] at hx
  exact ⟨rfl, by rw [hBL, hsig], version_le_of_witnessProgram? hpk, x, hx, hxl, hxb⟩

/-- **The stack at a nested call.** In the redeem stage with a recorded
program `(v, p)`, the saved stack is the redeem script alone, which is that
witness program, the version is at most 16, and a successful run leaves the
program on top of the version push. -/
theorem nested_stack [GooseExts] (P : SpendParams) (F : EngineFrame TokenizerState ExtrasState)
    (ctx : _root_.BtcLean.Script.Context) (BL st0 rest : List (List UInt8))
    (s : _root_.BtcLean.Script.ExecState) {v : Nat} {p : List UInt8}
    (hrel : StageRel P (.redeem st0) F ctx BL rest 0) (hw : P.wp = some (v, p))
    (hfin : run ctx ctx.script (_root_.BtcLean.Script.ExecState.initial rest 0) = .ok s) :
    rest = [] ∧ v ≤ 16 ∧ (∃ redeem, BL = [P.sig, P.pk, redeem]) ∧
      ∃ x, s.stack = [p, x] ∧ x.length ≤ 1 ∧
        _root_.BtcLean.Script.castToBool x = decide (v ≠ 0) := by
  obtain ⟨-, -, hb, ⟨redeem, rest', hst0, hBL, hctx, hrest⟩, -, h0⟩ := hrel.facts
  subst hrest
  have hc := hrel.checks
  rw [hw, hb] at hc
  obtain ⟨redeem', hst, hwr, -⟩ := nested_of_checks (sc := P.sc) hc h0
  rw [hst0] at hst
  simp only [List.cons.injEq] at hst
  obtain ⟨rfl, rfl⟩ := hst
  rw [hctx] at hfin
  have hr := runScript_of_run P _ _ _ hfin
  obtain ⟨x, hx, hxl, hxb⟩ := runScript_witnessProgram_bottom P.flags P.chk hwr
    (stack := []) (by simp)
  rw [hr] at hx
  simp only [Except.ok.injEq] at hx
  exact ⟨rfl, version_le_of_witnessProgram? hwr, ⟨redeem, hBL⟩, x, hx, hxl, hxb⟩

noncomputable section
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

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx


/-- **The call over the engine representation** (module header). With the
three DISCOURAGE bits clear (`PolicyOffMinimal`), no taproot context, script
version 0, a recorded program, a data stack and witness of fewer than
`2 ^ 31` items, a witness Go size below `2 ^ 31 - 50`, extras consistent
with the spend `sc` (index below `2 ^ 63`, whose witness is `wit`), and,
when the key path's inputs are needed, some input counting as spending a
version 1 output, with a hash cache that may be `nil` and previous outputs
that need not resolve: `vm.verifyWitnessProgram(wsl)` returns `err` and
leaves the engine as `callPost` of `callOutcome` says, or returns a non-`nil`
error. -/
theorem wpWitnessCall (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : Setup.WitnessProgramDeps T)
    (sc : SpendContext) (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (m : EngineMode)
    (j : w64) (ex : ExtrasState) (st : List (List UInt8)) (tbl : Loc) (stagL stagB : GoSlice)
    (htap : m.taprootCtx = null) (hv0 : m.version = W16 0) (hwp : m.witnessProgram ≠ slice.nil)
    (hpol : PolicyOffMinimal m.flags) (hstk : st.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : Setup.goWitnessSize wit + 50 < 2 ^ 31) (hcons : Setup.ExtrasConsistent sc ex)
    (hidx63 : sc.index < 2 ^ 63) (hwit : wit = sc.tx.inputWitness sc.index)
    (hkey : Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16 →
      TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true) :
    {{ (ownMode vm m ∗ ownDStack vm m st ∗ ownExtras GF sc vm { m with scriptIdx := j } ex ∗
        ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗
        Setup.ownWitnessGlobals tbl stagL stagB T D TD ∗ Setup.ownWitnessItems wsl wit :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"verifyWitnessProgram"))
        (Val #wsl))
    {{ (err : GoInterface), RET #err;
        callPost sc vm m j ex st (callOutcome sc W.ops m wit st) err ∨
          ⌜err ≠ interface.nil⌝ }} := by
  obtain ⟨hin, hsp, htxi, -, -, -, -, -, -⟩ := hcons
  have hidxZ : sint.Z ex.sig.txIdx = sc.index := by rw [htxi]; exact sint_ofNat_small _ hidx63
  obtain ⟨inp, hinp⟩ : ∃ inp, sc.tx.body.inputs.val[sc.index]? = some inp :=
    ⟨_, List.getElem?_eq_getElem hin⟩
  obtain ⟨w, hw⟩ : ∃ w, sc.tx.witnesses[sc.index]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [_root_.BtcLean.Tx.length_witnesses]; exact hin)⟩
  have hwit' : wit = w.val.map (·.val) := by
    rw [hwit]; exact Setup.inputWitness_of_witnesses hw
  have ho : callOutcome sc W.ops m wit st =
      Setup.goWitnessOutcome (hasFlagBit m.flags flagTaproot) m.witnessVersion.toNat
        (toU8 m.witnessProgramBytes) m.bip16 wit ((st.map ofU8).map toU8)
        (fun sig => Setup.keySpendVerdict W.ops sc.spentOutputs sc.tx
          (sint.Z ex.sig.txIdx).toNat (_root_.BtcLean.Script.Taproot.annex? wit)
          (toU8 m.witnessProgramBytes) sig) := by
    rw [map_toU8_ofU8, hidxZ]; rfl
  rw [ho]
  wp_start_folded as ⟨Hm, Hds, Hx, Hcap, #Hglob, #Hwit⟩
  unfold ownMode
  icases Hm with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb, Htp⟩
  unfold ownExtras
  icases Hx with ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htaph, Hrest, %Hf⟩
  obtain ⟨hag, -⟩ := Hf
  have hag' : (sint.Z ex.sig.txIdx).toNat < sc.tx.body.inputs.val.length → ∀ o,
      ex.prevOutEntries[(sint.Z ex.sig.txIdx).toNat]? = some (some o) →
      sc.spentOutputs[(sint.Z ex.sig.txIdx).toNat]? = some o :=
    fun _ o h => hag _ o h
  unfold ownSigView
  icases Hs with ⟨#H1, #H2, #H3, #H4, #H5, #Hsl, #H7, %H8, -⟩
  ihave #Hkey : Setup.ownKeySpendInputsWith (GF := GF) vm sc.tx ex.sig.txIdx ex.sig.prevOuts
      ex.prevOutEntries ex.sig.hashCache ex.sig.sigCache
      (Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16)
      iprop(⌜ex.sig.hashCache = null⌝ ∨
        TxscriptSighash.sigHashesV1 ex.sig.hashCache sc.tx.body sc.spentOutputs) $$ []
  · unfold Setup.ownKeySpendInputsWith
    iframe Htx H1 H3 Hpo H5 H4
    by_cases hk : Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16
    · simp only [hk, ↓reduceIte]
      iapply Sig.ownHashCache_sigHashesV1 _ _ _ (hkey hk)
      iexact Hhc
    · simp only [hk, ↓reduceIte]
      itrivial
  have spec := Setup.wpVerifyWitnessProgram_any C K T D TD W vm wsl wit m.witnessProgram
      m.witnessProgramBytes m.witnessVersion m.flags m.bip16 ex.sig.scripts ex.sig.scriptList
      m.dstackMinimal (st.map ofU8) tbl stagL stagB sc.tx ex.sig.txIdx ex.sig.prevOuts
      ex.prevOutEntries ex.sig.hashCache ex.sig.sigCache sc.spentOutputs inp w
      (hpol _ (by decide)) (hpol _ (by decide)) (hpol _ (by decide)) hwp
      (by simpa using hstk) hwl hsize (by rw [hidxZ]; omega)
      (by rw [hidxZ]; simpa using hinp) (by rw [hidxZ]; simpa using hw) hwit' hsp hag'
  unfold Setup.VerifyWitnessProgramSpecAny Setup.VerifyWitnessProgramSpecWith at spec
  iapply wp_fupd
  wp_apply spec $$ [Hfl Hv Hbp Hwv Hwp Hscr Hcap Htp Hds] as %err ⟨Hmode, Hpost⟩
  · unfold Setup.ownWitnessMode
    rw [htap, hv0]
    iframe
    iframe Hwpb Hsl Hwit Hglob Hkey
  icases Hpost with (Hpost | ⟨-, Hpost⟩)
  rotate_left
  · unfold Setup.witnessPost
    icases Hpost with ⟨%Herr, -⟩
    imodintro
    iapply HΦ
    iright
    ipureintro; exact Herr
  rw [← ho]
  have hshape := fun a l w' script st' (h : callOutcome sc W.ops m wit st =
      .run script st' (some (a, l, w'))) => outcome_run_tap h
  generalize callOutcome sc W.ops m wit st = O at hshape ⊢
  unfold Setup.ownWitnessMode
  icases Hmode with ⟨Hwp, #Hwpb', Hwv, Hfl, Hv, Hbp⟩
  rcases O with _ | _ | _ | a | b | ⟨script, st', _ | ⟨annex, l, w'⟩⟩
  · -- reject
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, -⟩
    imodintro
    iapply HΦ
    ileft
    ipureintro; exact Herr
  · -- rejectStack
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, -⟩
    imodintro
    iapply HΦ
    ileft
    ipureintro; exact Herr
  · -- accept
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, Hscr, Htp, Hds⟩
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact Herr
    isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
    · unfold ownMode
      rw [htap, hv0]
      iframe
      iexact Hwpb
    iframe
  · -- succeed
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, Hscr, Hds, %t, Htp, %Ht, Hmust, -, -, -, -⟩
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact Herr
    iexists t
    isplitr
    · ipureintro; exact Ht
    isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
    · unfold ownMode
      rw [hv0]
      iframe
      iexact Hwpb
    isplitl [Hds]
    · iexact Hds
    isplitl [Hscr]
    · iexact Hscr
    unfold ownMust
    simp only [Ht, ↓reduceIte]
    iexact Hmust
  · -- keepBottom
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, Hscr, Htp, Hds⟩
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact Herr
    isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
    · unfold ownMode
      rw [htap, hv0]
      iframe
      iexact Hwpb
    isplitl [Hds]
    · iExactEq Hds; rfl
    iexact Hscr
  · -- a witness v0 run
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, ⟨%ss', %x, Hscr, #Hss, Hcap, #Hx⟩, Hds, Htp⟩
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact Herr
    iexists ss', x
    isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
    · unfold ownMode
      rw [htap, hv0]
      iframe
      iexact Hwpb
    isplitl [Hds]
    · iexact Hds
    isplitl [Hscr Hrest]
    · unfold ownExtras ownSigView
      simp only [runExtras, htap, ↓reduceIte]
      isplitl []
      · iframe H1 H2 H3 H4 H5
        isplitl []
        · iexact Hss
        isplitl []
        · iexact H7
        ipureintro
        refine ⟨?_, trivial⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp H8).1]
        exact H8
      isplitl [Hscr]
      · iexact Hscr
      isplitl []
      · iexact Hl
      isplitl []
      · iexact Htx
      isplitl []
      · iexact Hpo
      isplitl []
      · iexact Hhc
      isplitl []
      · iExactEq Htaph; rfl
      isplitl [Hrest]
      · iExactEq Hrest; rfl
      ipureintro
      exact ⟨hag, fun h => absurd rfl h⟩
    isplitl [Hcap]
    · iexact Hcap
    iexact Hx
  · -- a tapscript run
    obtain ⟨hv1, hl32, hb16, htf, -, -, -, -⟩ := hshape annex l w' script st' rfl
    have hkp : Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16 := by
      refine ⟨?_, by simpa [toU8] using hl32, hb16, htf⟩
      apply BitVec.eq_of_toNat_eq
      rw [hv1]; rfl
    have hv1in := hkey hkp
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, ⟨%ss', %x, Hscr, #Hss, Hcap, #Hx⟩, Hds, %t, Htp, %Ht, Hann, Hleaf,
      Hbud, Hcsp, Hmust⟩
    unfold Setup.ownTapAnnex
    icases Hann with ⟨%a, %ab, Hann, #Hab, %Hannex⟩
    ipersist Hann
    ipersist Hleaf
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact Herr
    iexists ss', x, a, ab, t
    isplitr
    · ipureintro; exact Ht
    isplitl [Hfl Hv Hbp Hsi Hwv Hwp Htp]
    · unfold ownMode
      rw [hv0]
      iframe
      iexact Hwpb
    isplitl [Hds]
    · iexact Hds
    isplitl [Hcap]
    · iexact Hcap
    isplitl []
    · iexact Hx
    isplitl [Hbud]
    · unfold ownTapBudget
      simp only [Ht, ↓reduceIte]
      iexact Hbud
    isplitl [Hcsp]
    · iexact Hcsp
    isplitr
    · ipureintro; exact Hannex
    iintro %h %hb
    unfold ownExtras ownSigView
    simp only [tapExtras, Ht, ↓reduceIte]
    isplitl []
    · iframe H1 H2 H3 H4 H5
      isplitl []
      · iexact Hss
      isplitl []
      · iexact H7
      isplitl []
      · ipureintro
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp H8).1]
        exact H8
      iframe Hann Hab Hleaf
    isplitl [Hscr]
    · iexact Hscr
    isplitl []
    · iexact Hl
    isplitl []
    · iexact Htx
    isplitl []
    · iexact Hpo
    isplitl []
    · iexact Hhc
    isplitl []
    · unfold Setup.ownTapHashCache
      simp only [Ht, ↓reduceIte]
      iexact Hhc
    isplitl [Hrest Hmust]
    · unfold ownExtrasRest
      icases Hrest with ⟨Hi, Hsv, Hcb, -⟩
      simp only [Ht, ↓reduceIte]
      iframe
    ipureintro
    exact ⟨hag, fun _ => ⟨rfl, hv1in⟩⟩

end
end

end Minimal
end Exec
end TxscriptEngine
end Perennial
