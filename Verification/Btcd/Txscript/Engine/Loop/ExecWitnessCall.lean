import Txscript.Engine.Loop.ExecWitnessBetween
import Txscript.Engine.Setup.WitnessProgram

/-!
  # `verifyWitnessProgram` over the engine representation

  `wpVerifyWitnessProgram` (`Setup/WitnessProgram.lean`) is stated over the
  engine fields the method touches. `wpWitnessCall` restates it over the
  pieces of `ownEngine` that `Step` holds at the call: the mode fields
  (`ownMode`), the data stack, the concrete extras of the finished script
  (`ownExtras` at index `j`), the capacity of `scripts`, the globals and the
  input's witness. Before the call it opens the extras into the
  method's precondition: the key path's inputs come from the extras' views,
  their hash cache, and the assumption that, when the key path applies, the
  cache is not `nil` and some input counts as spending a version 1 output.
  After the call it closes them again, by outcome (`callPost`):

  * a rejection: a non-`nil` error;
  * `accept`, `keepBottom`: the mode fields, the data stack (for `keepBottom`
    its bottom element) and `scripts` unchanged, what `CheckErrorCondition`
    reads;
  * `succeed`: the same with a new taproot context marked to succeed;
  * a witness v0 run: the mode fields, the new data stack, and the extras
    with the script appended to `scripts` (`runExtras`);
  * a tapscript run: the mode fields with the new taproot context, the data
    stack, the budget, `codeSepPos` `0xFFFFFFFF`, and, for any tapleaf hash
    with the outcome's bytes, the extras of the new context (`tapExtras`):
    the annex and tapleaf hash recorded read-only, `mustSucceed` false, the
    hash cache built for the spend.

  The outcome is `callOutcome`: `goWitnessOutcome` of the mode's TAPROOT bit,
  witness version, program and P2SH bit, the witness, the data stack, and the
  key-path verdict of the spend.

  Checked claims:
  * `map_toU8_ofU8`: converting byte lists to Go bytes and back is the
    identity.
  * `sint_ofNat_small`: the signed value of a small natural number's word is
    that number.
  * `wpWitnessCall`: the triple above.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcVerified.Script (SpendContext)
open _root_.BtcVerified.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState ownExtras extrasChecker ownExtrasRest)

/-- Converting byte lists to Go bytes and back is the identity. -/
theorem map_toU8_ofU8 (st : List (List UInt8)) : (st.map ofU8).map toU8 = st := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id st]
  apply List.map_congr_left
  intro x _
  exact TxscriptCrypto.toU8_ofU8 x

/-- The signed value of a small natural number's word is that number. -/
theorem sint_ofNat_small (n : Nat) (h : n < 2 ^ 63) : sint.Z (BitVec.ofNat 64 n) = n := by
  have : sint.Z (BitVec.ofNat 64 n) = (BitVec.ofNat 64 n).toInt := rfl
  rw [this, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  split <;> omega

/-- The outcome of the call (module header). -/
noncomputable def callOutcome [GooseExts] (sc : SpendContext) (ops : Sig.SigOps) (m : EngineMode)
    (wit st : List (List UInt8)) : Setup.WitnessOutcome :=
  Setup.goWitnessOutcome (hasFlagBit m.flags flagTaproot) m.witnessVersion.toNat
    (toU8 m.witnessProgramBytes) m.bip16 wit st
    (fun sig => Setup.keySpendVerdict ops sc.spentOutputs sc.tx sc.index
      (_root_.BtcVerified.Script.Taproot.annex? wit) (toU8 m.witnessProgramBytes) sig)

/-- The extras after a witness v0 run: `ss` holds the scripts with `x`
appended. -/
def runExtras [GooseExts] (ex : ExtrasState) (ss x : GoSlice) : ExtrasState :=
  { ex with sig := { ex.sig with scripts := ss, scriptList := ex.sig.scriptList ++ [x] } }

/-- The extras after a tapscript run: the scripts appended, the context's
annex slice and tapleaf hash in the view, the Lean annex and tapleaf hash,
and `mustSucceed` false. -/
def tapExtras [GooseExts] (ex : ExtrasState) (ss x a : GoSlice) (ab : List w8)
    (l : List UInt8) (annex : Option (List UInt8)) (h : _root_.BtcVerified.Hash256) :
    ExtrasState :=
  { ex with
    sig := { ex.sig with
      scripts := ss, scriptList := ex.sig.scriptList ++ [x], annex := a, annexBytes := ab,
      tapLeafHash := array.mk 32 (ofU8 l) }
    annex := annex
    leaf := some h
    mustSucceed := false }

/-- A witness program's version is at most 16. -/
theorem version_le_of_witnessProgram? {s : List UInt8} {v : Nat} {p : List UInt8}
    (h : _root_.BtcVerified.Script.witnessProgram? s = some (v, p)) : v ≤ 16 := by
  unfold _root_.BtcVerified.Script.witnessProgram? at h
  rcases s with _ | ⟨op, _ | ⟨size, program⟩⟩
  · cases h
  · cases h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨-, -, hop, -⟩ := hc
    split
    · omega
    · rename_i h0
      rcases hop with h1 | h1
      · exact absurd h1 h0
      · omega
  · cases h

/-- The word of a version is that version. -/
theorem toNat_W64_small (n : Nat) (h : n ≤ 16) : (W64 (n : Int)).toNat = n := by
  have e : W64 (n : Int) = BitVec.ofInt 64 n := rfl
  rw [e, BitVec.toNat_ofInt]
  omega

/-- **The verdict at the call.** For a mode holding the spend's flag word and
the recorded program `(v, p)`, when the verdict is the rule's
`verifyWitnessProgram` succeeding, each outcome of `callOutcome` decides the
verdict as in `verdict_of_outcome`. -/
theorem verdict_call [GooseExts] (P : SpendParams) (sc : SpendContext) (hsc : P.sc = sc)
    (ops : Sig.SigOps)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses)
    (m : EngineMode) {v : Nat} {p : List UInt8} (hfl : m.flags = P.word)
    (hwv : m.witnessVersion = W64 v) (hv16 : v ≤ 16) (hbytes : m.witnessProgramBytes = ofU8 p)
    (st : List (List UInt8))
    (hver : P.verdict =
      okB (_root_.BtcVerified.Script.verifyWitnessProgram P.flags P.sc P.witness v p m.bip16)) :
    match callOutcome sc ops m P.witness st with
    | .reject => P.verdict = false
    | .run script st' none => P.verdict = finishClean
        (run ⟨P.flags, .witnessV0, P.sc.signatureChecker none none, script⟩ script
          (_root_.BtcVerified.Script.ExecState.initial st' 0))
    | .run script st' (some (annex, leaf, w)) =>
        ∃ h : _root_.BtcVerified.Hash256, h.bytes = leaf ∧ P.verdict = finishClean
          (run ⟨P.flags, .tapscript, P.sc.signatureChecker annex (some h), script⟩ script
            (_root_.BtcVerified.Script.ExecState.initial st' w))
    | _ => P.verdict = true := by
  subst hsc
  have hvn : m.witnessVersion.toNat = v := by
    rw [hwv]; exact toNat_W64_small v hv16
  have e : callOutcome P.sc ops m P.witness st =
      Setup.goWitnessOutcome P.flags.taproot v p m.bip16 P.witness st
        (fun sig => Setup.keySpendVerdict ops P.sc.spentOutputs P.sc.tx P.sc.index
          (_root_.BtcVerified.Script.Taproot.annex? P.witness) p sig) := by
    unfold callOutcome
    rw [hvn, hbytes, TxscriptCrypto.toU8_ofU8, hfl]
    rfl
  rw [e]
  exact verdict_of_outcome P m.bip16 st
    (fun sig => Setup.keySpendVerdict_eq ops hP hS P.sc _ p sig) hver

/-- **The stack at a native call.** In the scriptPubKey stage without BIP16
and with a recorded program `(v, p)`, the stage started on the empty stack of
an empty scriptSig, the scripts are that scriptSig and the scriptPubKey, the
version is at most 16, and a successful run leaves the program on top of the
version push, which has at most one byte and is true exactly for a version
other than 0. -/
theorem native_stack [GooseExts] (P : SpendParams) (F : EngineFrame TokenizerState ExtrasState)
    (ctx : _root_.BtcVerified.Script.Context) (BL st0 : List (List UInt8))
    (s : _root_.BtcVerified.Script.ExecState) {v : Nat} {p : List UInt8}
    (hrel : StageRel P (.pk st0) F ctx BL st0 0) (hb : P.bip16 = false)
    (hw : P.wp = some (v, p))
    (hfin : run ctx ctx.script (_root_.BtcVerified.Script.ExecState.initial st0 0) = .ok s) :
    st0 = [] ∧ BL = [[], P.pk] ∧ v ≤ 16 ∧ ∃ x, s.stack = [p, x] ∧ x.length ≤ 1 ∧
      _root_.BtcVerified.Script.castToBool x = decide (v ≠ 0) := by
  obtain ⟨-, -, hBL, hctx, -, -, h0⟩ := hrel.facts
  have hc := hrel.checks
  rw [hw, hb] at hc
  obtain ⟨hpk, hsig⟩ := native_of_checks hc
  have h00 : st0 = [] := by
    rw [hsig] at h0
    simpa [runScript, _root_.BtcVerified.Script.Interpreter.run_nil,
      _root_.BtcVerified.Script.ExecState.initial, Except.map] using h0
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
    (ctx : _root_.BtcVerified.Script.Context) (BL st0 rest : List (List UInt8))
    (s : _root_.BtcVerified.Script.ExecState) {v : Nat} {p : List UInt8}
    (hrel : StageRel P (.redeem st0) F ctx BL rest 0) (hw : P.wp = some (v, p))
    (hfin : run ctx ctx.script (_root_.BtcVerified.Script.ExecState.initial rest 0) = .ok s) :
    rest = [] ∧ v ≤ 16 ∧ (∃ redeem, BL = [P.sig, P.pk, redeem]) ∧
      ∃ x, s.stack = [p, x] ∧ x.length ≤ 1 ∧
        _root_.BtcVerified.Script.castToBool x = decide (v ≠ 0) := by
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

/-- **What the call leaves** (module header), by outcome. -/
def callPost (sc : SpendContext) (vm : Loc) (m : EngineMode) (j : w64) (ex : ExtrasState)
    (st : List (List UInt8)) (o : Setup.WitnessOutcome) (err : GoInterface) : IProp GF :=
  match o with
  | .reject | .rejectStack => iprop(⌜err ≠ interface.nil⌝)
  | .accept => iprop(⌜err = interface.nil⌝ ∗ ownMode vm m ∗ ownDStack vm m st ∗
      engineField go!"scripts" vm ↦ ex.sig.scripts)
  | .keepBottom b => iprop(⌜err = interface.nil⌝ ∗ ownMode vm m ∗ ownDStack vm m [b] ∗
      engineField go!"scripts" vm ↦ ex.sig.scripts)
  | .succeed _ => iprop(⌜err = interface.nil⌝ ∗ ∃ t : Loc, ⌜t ≠ null⌝ ∗
      ownMode vm { m with taprootCtx := t } ∗ ownDStack vm { m with taprootCtx := t } st ∗
      engineField go!"scripts" vm ↦ ex.sig.scripts ∗ ownMust { m with taprootCtx := t } true)
  | .run script st' none => iprop(⌜err = interface.nil⌝ ∗ ∃ ss x : GoSlice,
      ownMode vm m ∗ ownDStack vm m st' ∗
      ownExtras GF sc vm { m with scriptIdx := j } (runExtras ex ss x) ∗
      ownSliceCap GoSlice ss (DFrac.own 1) ∗ x ↦*□ ofU8 script)
  | .run script st' (some (annex, l, w)) => iprop(⌜err = interface.nil⌝ ∗
      ∃ (ss x a : GoSlice) (ab : List w8) (t : Loc), ⌜t ≠ null⌝ ∗
      ownMode vm { m with taprootCtx := t } ∗ ownDStack vm { m with taprootCtx := t } st' ∗
      ownSliceCap GoSlice ss (DFrac.own 1) ∗ x ↦*□ ofU8 script ∗
      ownTapBudget { m with taprootCtx := t } w ∗
      tapField go!"codeSepPos" t ↦ W32 0xFFFFFFFF ∗
      ⌜(if a = slice.nil then none else some (toU8 ab)) = annex⌝ ∗
      (∀ h : _root_.BtcVerified.Hash256, ⌜h.bytes = l⌝ -∗
        ownExtras GF sc vm { m with scriptIdx := j, taprootCtx := t }
          (tapExtras ex ss x a ab l annex h)))

/-- A hash cache field that is not `nil` holds the cache built for the
spend. -/
theorem ownHashCache_built (hc : Loc) (tx : _root_.BtcVerified.Tx)
    (spent : List _root_.BtcVerified.TxOut) (h : hc ≠ null) :
    Sig.ownHashCache (GF := GF) hc tx spent ⊢ TxscriptSighash.ownTxSigHashes hc tx spent := by
  unfold Sig.ownHashCache
  simp only [h, ↓reduceIte]
  iintro H
  iexact H

/-- **The call over the engine representation** (module header). With the
three DISCOURAGE bits clear (`PolicyOff`), no taproot context, script
version 0, a recorded program, a data stack and witness of fewer than
`2 ^ 31` items, a witness Go size below `2 ^ 31 - 50`, extras consistent
with the spend `sc` (index below `2 ^ 63`, whose witness is `wit`), the
signed input's previous-output entry resolved, and, when the key path's
inputs are needed, a hash cache that is not `nil` and some input counting as
spending a version 1 output: `vm.verifyWitnessProgram(wsl)` returns `err`
and leaves the engine as `callPost` of `callOutcome` says. -/
theorem wpWitnessCall (C : ScriptCryptoContracts GF) (K : TxscriptSighash.SighashContracts GF)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF)
    (TD : Sig.TapSigDeps GF D) (W : Setup.WitnessProgramDeps T)
    (sc : SpendContext) (vm : Loc) (wsl : GoSlice) (wit : List (List UInt8)) (m : EngineMode)
    (j : w64) (ex : ExtrasState) (st : List (List UInt8)) (tbl : Loc) (stagL stagB : GoSlice)
    (htap : m.taprootCtx = null) (hv0 : m.version = W16 0) (hwp : m.witnessProgram ≠ slice.nil)
    (hpol : PolicyOff m.flags) (hstk : st.length < 2 ^ 31) (hwl : wit.length < 2 ^ 31)
    (hsize : Setup.goWitnessSize wit + 50 < 2 ^ 31) (hcons : Setup.ExtrasConsistent sc ex)
    (hidx63 : sc.index < 2 ^ 63) (hwit : wit = sc.tx.inputWitness sc.index)
    (hres : ∃ o, ex.prevOutEntries[sc.index]? = some (some o))
    (hkey : Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16 →
      ex.sig.hashCache ≠ null ∧ TxscriptSighash.hasV1Inputs sc.tx.body sc.spentOutputs = true) :
    {{ (ownMode vm m ∗ ownDStack vm m st ∗ ownExtras GF sc vm { m with scriptIdx := j } ex ∗
        ownSliceCap GoSlice ex.sig.scripts (DFrac.own 1) ∗
        Setup.ownWitnessGlobals tbl stagL stagB T D TD ∗ Setup.ownWitnessItems wsl wit :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"verifyWitnessProgram"))
        (Val #wsl))
    {{ (err : GoInterface), RET #err;
        callPost sc vm m j ex st (callOutcome sc W.ops m wit st) err }} := by
  obtain ⟨hin, hsp, htxi, -, -, -, -, -, -⟩ := hcons
  have hidxZ : sint.Z ex.sig.txIdx = sc.index := by rw [htxi]; exact sint_ofNat_small _ hidx63
  obtain ⟨inp, hinp⟩ : ∃ inp, sc.tx.body.inputs.val[sc.index]? = some inp :=
    ⟨_, List.getElem?_eq_getElem hin⟩
  obtain ⟨w, hw⟩ : ∃ w, sc.tx.witnesses[sc.index]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [_root_.BtcVerified.Tx.length_witnesses]; exact hin)⟩
  have hwit' : wit = w.val.map (·.val) := by
    rw [hwit]; exact Setup.inputWitness_of_witnesses hw
  have ho : callOutcome sc W.ops m wit st =
      Setup.goWitnessOutcome (hasFlagBit m.flags flagTaproot) m.witnessVersion.toNat
        (toU8 m.witnessProgramBytes) m.bip16 wit ((st.map ofU8).map toU8)
        (fun sig => Setup.keySpendVerdict W.ops sc.spentOutputs sc.tx
          (sint.Z ex.sig.txIdx).toNat (_root_.BtcVerified.Script.Taproot.annex? wit)
          (toU8 m.witnessProgramBytes) sig) := by
    rw [map_toU8_ofU8, hidxZ]; rfl
  rw [ho]
  wp_start_folded as ⟨Hm, Hds, Hx, Hcap, #Hglob, #Hwit⟩
  unfold ownMode
  icases Hm with ⟨Hfl, Hv, Hbp, Hsi, Hwv, Hwp, #Hwpb, Htp⟩
  unfold ownExtras
  icases Hx with ⟨#Hs, Hscr, #Hl, #Htx, #Hpo, #Hhc, #Htaph, Hrest, %Hf⟩
  obtain ⟨hag, -⟩ := Hf
  have hprev : ∀ o, sc.spentOutputs[(sint.Z ex.sig.txIdx).toNat]? = some o →
      ex.prevOutEntries[(sint.Z ex.sig.txIdx).toNat]? = some (some o) := by
    rw [hidxZ]
    simp only [Int.toNat_natCast]
    obtain ⟨o, hoe⟩ := hres
    exact Setup.prevOutEntry_of_resolved hag hoe
  unfold ownSigView
  icases Hs with ⟨#H1, #H2, #H3, #H4, #H5, #Hsl, #H7, %H8, -⟩
  ihave #Hkey : Setup.ownKeySpendInputs (GF := GF) vm sc.tx ex.sig.txIdx ex.sig.prevOuts
      ex.prevOutEntries ex.sig.hashCache ex.sig.sigCache sc.spentOutputs
      (Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16) $$ []
  · unfold Setup.ownKeySpendInputs
    iframe Htx H1 H3 Hpo H5 H4
    by_cases hk : Setup.keyPathInputs m.witnessProgramBytes m.witnessVersion m.flags m.bip16
    · obtain ⟨hnn, hv1⟩ := hkey hk
      simp only [hk, ↓reduceIte]
      iapply TxscriptSighash.ownTxSigHashes_sigHashesV1 _ _ _ hv1
      iapply ownHashCache_built _ _ _ hnn
      iexact Hhc
    · simp only [hk, ↓reduceIte]
      itrivial
  have spec := Setup.wpVerifyWitnessProgram C K T D TD W vm wsl wit m.witnessProgram
      m.witnessProgramBytes m.witnessVersion m.flags m.bip16 ex.sig.scripts ex.sig.scriptList
      m.dstackMinimal (st.map ofU8) tbl stagL stagB sc.tx ex.sig.txIdx ex.sig.prevOuts
      ex.prevOutEntries ex.sig.hashCache ex.sig.sigCache sc.spentOutputs inp w
      (hpol _ (by decide)) (hpol _ (by decide)) (hpol _ (by decide)) hwp
      (by simpa using hstk) hwl hsize (by rw [hidxZ]; omega)
      (by rw [hidxZ]; simpa using hinp) (by rw [hidxZ]; simpa using hw) hwit' hsp hprev
  unfold Setup.VerifyWitnessProgramSpec at spec
  iapply wp_fupd
  wp_apply spec $$ [Hfl Hv Hbp Hwv Hwp Hscr Hcap Htp Hds] as %err ⟨Hmode, Hpost⟩
  · unfold Setup.ownWitnessMode
    rw [htap, hv0]
    iframe
    iframe Hwpb Hsl Hwit Hglob Hkey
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
    ipureintro; exact Herr
  · -- rejectStack
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, -⟩
    imodintro
    iapply HΦ
    ipureintro; exact Herr
  · -- accept
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, Hscr, Htp, Hds⟩
    imodintro
    iapply HΦ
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
    obtain ⟨hnn, hv1in⟩ := hkey hkp
    unfold Setup.witnessPost callPost
    icases Hpost with ⟨%Herr, ⟨%ss', %x, Hscr, #Hss, Hcap, #Hx⟩, Hds, %t, Htp, %Ht, Hann, Hleaf,
      Hbud, Hcsp, Hmust⟩
    unfold Setup.ownTapAnnex
    icases Hann with ⟨%a, %ab, Hann, #Hab, %Hannex⟩
    ipersist Hann
    ipersist Hleaf
    imodintro
    iapply HΦ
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
      iapply ownHashCache_built _ _ _ hnn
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

end Exec
end TxscriptEngine
end Perennial
