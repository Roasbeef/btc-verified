import Txscript.Engine.Sig.Go.TapscriptVerify
import Txscript.Engine.Sig.Go.CheckSigLegacy

/-!
  # `opcodeCheckSig` in a tapscript returns the Go-order model

  `wpOpcodeCheckSigTapscript`: with a taproot context and a witness program
  of a version other than 0, the translated `opcodeCheckSig` (`opcode.go`,
  commit `9c971df`) on a data stack holding `s.stack` and a signature-operation
  budget holding `s.validationWeight` returns nil exactly when the Go-order
  model `Sig.checkSig ops env s` succeeds, and then the data stack and the
  budget hold the model's new values; otherwise a non-nil error
  (`TapModelPost`). `ops` is any instantiation whose Schnorr fields are the
  contracts' and the Lean `Schnorr.verify`, and whose tapscript sighash is the
  Lean `Sighash.taproot` of the represented transaction and spent outputs at
  the engine's input index, with the taproot context's annex and tapleaf
  hash; `env` is read from the mode fields and the running script.

  The flag word is arbitrary (a key of unknown type with
  DISCOURAGE_UPGRADEABLE_PUBKEYTYPE set returns that error, as the model
  does). The triple assumes a budget of at least
  `-2 ^ 31 + 50` (`tallysigOp` does not wrap), a hash cache holding the BIP341
  sub-hashes (`sigHashesV1`), and `prevOuts` holding the signed input's spent
  output.

  The proof follows the Go: two `PopByteArray`, the verifier switch (the
  witness-program and version-0 tests fail), `tallysigOp` for a non-empty
  signature, the key check `checkTapscriptPubKeyEncoding` (an empty key
  fails; the unknown-key-type bit is clear), the empty-signature push,
  `newBaseTapscriptSigVerifier`, `Verify`, and the BIP342 and NULLFAIL tests.
  The CONST_SCRIPTCODE test is read only with no witness program.

  Checked claims:
  * `wpOpcodeCheckSigTapscript`.
  * `wpOpcodeCheckSigTapscript_any`: the same with a cache that may be `nil` and previous outputs
    that need not be resolved, for a `SigOps` whose tapscript sighash is
    undefined where `TapReady` fails (`wpVerifyTapscriptKind_any`); `wpOpcodeCheckSigTapscript`
    is its corollary.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8 ScriptCryptoContracts)
open _root_.BtcLean.Script (ExecState)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- The Go outcome of a tapscript handler against a Go-order model result: on
success the nil error, the new data stack and the new budget; on failure a
non-nil error and some data stack and budget. -/
noncomputable def TapModelPost (vm : Loc) (m : EngineMode) (r : Except SigError ExecState)
    (err : GoInterface) : IProp GF :=
  match r with
  | .ok s' => iprop(⌜err = interface.nil⌝ ∗ ownDStack vm m s'.stack ∗
      ownTapBudget m s'.validationWeight)
  | .error _ => iprop(⌜err ≠ interface.nil⌝ ∗ ∃ st w, ownDStack vm m st ∗ ownTapBudget m w)

/-- Lend out the mode fields the signature handlers read (flags, witness
version and program, taproot context, script index), with a wand that closes
the mode. -/
theorem ownMode_tapFields (vm : Loc) (m : EngineMode) :
    ownMode (GF := GF) vm m ⊢
      (engineField go!"flags" vm ↦ m.flags ∗
        engineField go!"witnessProgram" vm ↦ m.witnessProgram ∗
        engineField go!"witnessVersion" vm ↦ m.witnessVersion ∗
        engineField go!"taprootCtx" vm ↦ m.taprootCtx ∗
        engineField go!"scriptIdx" vm ↦ m.scriptIdx) ∗
      (engineField go!"flags" vm ↦ m.flags -∗
        engineField go!"witnessProgram" vm ↦ m.witnessProgram -∗
        engineField go!"witnessVersion" vm ↦ m.witnessVersion -∗
        engineField go!"taprootCtx" vm ↦ m.taprootCtx -∗
        engineField go!"scriptIdx" vm ↦ m.scriptIdx -∗ ownMode vm m) := by
  unfold ownMode
  iintro ⟨Hf, Hver, Hbip, Hsi, Hwv, Hwp, #Hwpb, Htap⟩
  iframe
  iintro Hf Hwp Hwv Htap Hsi
  iframe
  iexact Hwpb

variable [txscript.v2.taprootExecutionCtx.TypeAssumptions] in
/-- With a taproot context, the budget ownership is the `sigOpsBudget` field
holding a word whose signed value is the weight. -/
theorem ownTapBudget_open (m : EngineMode) (w : Int) (h : m.taprootCtx ≠ null) :
    ownTapBudget (GF := GF) m w ⊢
      ∃ b : w32, tapField go!"sigOpsBudget" m.taprootCtx ↦ b ∗ ⌜sint.Z b = w⌝ := by
  unfold ownTapBudget
  simp only [h, ↓reduceIte]
  exact .rfl

variable [txscript.v2.taprootExecutionCtx.TypeAssumptions] in
/-- With a taproot context, the `sigOpsBudget` field holding a word whose
signed value is `w` is the budget ownership of `w`. -/
theorem ownTapBudget_close (m : EngineMode) (h : m.taprootCtx ≠ null) (b : w32) (w : Int)
    (hb : sint.Z b = w) :
    tapField go!"sigOpsBudget" m.taprootCtx ↦ b ⊢ ownTapBudget (GF := GF) m w := by
  unfold ownTapBudget
  simp only [h, ↓reduceIte]
  iintro Hb
  iexists b
  iframe
  ipureintro; exact hb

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

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.Semantics] in
/-- A tapscript verifier the transcription's constructor returns carries the
key it was given. -/
theorem newBaseTapscript_ok_pk {ops : SigOps}
    {pk raw pk' sig full : List UInt8} {h : UInt8}
    (hr : newBaseTapscriptSigVerifier ops pk raw = .ok (.tapscript pk' sig full h)) :
    pk' = pk := by
  unfold newBaseTapscriptSigVerifier at hr
  split_ifs at hr
  all_goals try (cases hr)

  revert hr
  cases parseTaprootSigAndPubKey ops pk raw with
  | error e => intro hr; cases hr
  | ok p => obtain ⟨a, b⟩ := p; intro hr; cases hr; rfl


attribute [-instance] go.SliceSemantics.composite_literal_slice in
open Classical in
/-- **`opcodeCheckSig` in a tapscript** (module header).
The cache may be `nil` and the previous outputs need not be resolved; the
tapscript sighash of `ops` is undefined where `TapReady` fails. -/
theorem wpOpcodeCheckSigTapscript_any
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut)) (leaf : _root_.BtcLean.Hash256)
    (htap : m.taprootCtx ≠ null) (hprog : m.witnessProgram ≠ slice.nil)
    (hver : m.witnessVersion ≠ W64 0)
    (hbud : -2 ^ 31 + 50 ≤ s.validationWeight) (hsmall : s.stack.length < 2 ^ 30)
    (hidx : 0 ≤ sint.Z v.txIdx) (hspent : spent.length = tx.body.inputs.val.length)
    (hag : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z v.txIdx).toNat]? = some (some o) → spent[(sint.Z v.txIdx).toNat]? = some o)
    (hleaf : toU8 v.tapLeafHash.arr = leaf.bytes)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      if TxscriptSighash.TapReady v.hashCache outs tx.body.inputs.val.length
          (sint.Z v.txIdx).toNat h then
        (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z v.txIdx).toNat h
          (if v.annex = slice.nil then Option.none else some (toU8 v.annexBytes))
          (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes)
      else Option.none)
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ ownTapBudget m s.validationWeight ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        ownSigView vm m v ∗ TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        TxscriptSighash.ownPrevOuts v.prevOuts outs ∗
        (⌜v.hashCache = null⌝ ∨ TxscriptSighash.sigHashesV1 v.hashCache tx.body spent) ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSig [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        TapModelPost vm m (checkSig ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := false,
            witnessV0Active := false, taprootActive := true, script := toU8 v.scriptBytes } s)
          err }} := by
  wp_start as ⟨Hm, Hd, Hbud, Hpos, #Hview, #Htx, #Hpo, Hsh, #Hg, #Htg⟩
  icases ownMode_tapFields vm m $$ Hm
 with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  icases ownTapBudget_open m _ htap $$ Hbud with ⟨%b, Hb, %Hbv⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hbud Hbv ⊢
  unfold checkSig
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err Hpost
  rcases st with _ | ⟨pk, rest⟩
  · simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [popByteArray, bind, Except.bind, TapModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists [], wt
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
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
    simp only [popByteArray, bind, Except.bind, TapModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists [], wt
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
  simp only [List.map_cons]
  icases Hpost with ⟨%Herr, #Hsig, Hd⟩
  subst Herr
  wp_auto
  -- CONST_SCRIPTCODE is read only with no witness program.
  rw [show decide (m.witnessProgram = slice.nil) = false by simp [hprog]]
  wp_auto
  ihave %HlenSig := ownSlice_len $$ Hsig
  ihave %HlenPk := ownSlice_len $$ Hpk
  simp only [popByteArray, bind, Except.bind, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, selectVerifier]
  rw [decide_eq_false htap]
  wp_auto
  rw [show decide (true = decide (m.witnessProgram = slice.nil)) = false by simp [hprog]]
  wp_auto
  wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion (W64 0) $$ [$Hwp $Hwv]
    as ⟨Hwp, Hwv⟩
  rw [show decide (true = decide (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0)) =
    false by simp; exact fun _ => hver]
  wp_auto
  rw [show decide (true = !decide (m.taprootCtx = null)) = true by simp [htap]]
  wp_auto
  have hLpk := sliceLen_Z HlenPk
  have hLsig := sliceLen_Z HlenSig
  simp only [List.length_map] at hLpk hLsig
  have e0sig : so2.len = W64 0 ↔ (ofU8 sig).length = 0 := sliceLen_eq_iff HlenSig 0 (by norm_num)
  -- The key check: an empty key fails, and a key that is not 32 bytes long
  -- fails with the unknown-key-type bit set.
  have hK : ∀ pk : List UInt8, checkTapscriptPubKeyEncoding
      ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ pk =
        if pk.length = 0 then .error .taprootPubkeyIsEmpty
        else if pk.length ≠ 32 ∧ hasFlagBit m.flags 524288#32 = true then
          .error .discourageUpgradeablePubKeyType
        else .ok () := fun _ => rfl
  rcases sig with _ | ⟨b0, sigt⟩
  · -- An empty signature: no budget, then the key test and the empty push.
    rw [decide_eq_false (by rw [hLsig]; decide)]
    simp only [List.length_nil, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
    wp_auto
    wp_apply wpCheckTapscriptPubKeyEncoding
      ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ vm m.flags rfl so
      (ofU8 pk) DFrac.discard $$ [$Hf] as %kerr ⟨Hf, -, %Hkerr⟩
    on_goal 1 => iexact Hpk
    rw [TxscriptCrypto.toU8_ofU8, hK] at Hkerr
    rcases pk with _ | ⟨p0, pkt⟩
    · rw [show checkTapscriptPubKeyEncoding
          ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ [] =
          .error .taprootPubkeyIsEmpty from rfl]
      simp only [List.length_nil, ↓reduceIte, ScriptErrRel] at Hkerr
      obtain ⟨kc, kd, rfl⟩ := Hkerr
      simp only [interface.mkOk]
      wp_auto
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [TapModelPost]
      isplitr
      · ipureintro; simp
      · iexists _, wt
        isplitl [Hd]
        · iExactEq Hd; rfl
        · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, ScriptErrRel] at Hkerr
    by_cases hdk : pkt.length + 1 ≠ 32 ∧ hasFlagBit m.flags 524288#32 = true
    · -- An unknown key type with DISCOURAGE_UPGRADEABLE_PUBKEYTYPE set.
      rw [ite_eq_left hdk] at Hkerr
      rw [show checkTapscriptPubKeyEncoding
          ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ (p0 :: pkt) =
          .error .discourageUpgradeablePubKeyType by
        rw [hK]; simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
        exact ite_eq_left hdk]
      obtain ⟨kc, kd, rfl⟩ := Hkerr
      simp only [interface.mkOk]
      wp_auto
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [TapModelPost]
      isplitr
      · ipureintro; simp
      · iexists _, wt
        isplitl [Hd]
        · iExactEq Hd; rfl
        · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
    rw [ite_eq_right hdk] at Hkerr
    change kerr = interface.nil at Hkerr
    rw [show checkTapscriptPubKeyEncoding
        ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ (p0 :: pkt) =
        .ok () by
      rw [hK]; simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
      exact ite_eq_right hdk]
    subst Hkerr
    wp_auto
    rw [decide_eq_true (e0sig.mpr rfl)]
    wp_auto
    wp_apply wp_slice_literal ([] : List w8)
    isplitr
    · ipureintro; rfl
    iintro %esl ⟨He, -⟩
    imod ownSlice_persist $$ He with #He
    wp_auto
    wp_apply
 wpPushByteArray (dstackRef vm) m.dstackMinimal (rest.map ofU8) _ [] $$ [$Hd $He]
      as Hd
    iapply HΦ

    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost,
      pushByteArray]
    isplitr
    · ipureintro; trivial
    isplitl [Hd]
    · iExactEq Hd; rfl
    · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
  -- A non-empty signature: the budget first.
  rw [decide_eq_true (by rw [hLsig]; simp)]
  wp_auto
  wp_apply wpTallysigOp m.taprootCtx b (by omega) $$ [$Hb] as %terr ⟨%b', Hb, %Htal⟩
  obtain ⟨hb', htal⟩ := Htal
  rw [Hbv] at hb' htal
  have hgt : (b0 :: sigt).length > 0 := by simp
  simp only [hgt, ↓reduceIte, tallySigOp]
  by_cases hw : wt - 50 < 0
  · rw [ite_of_pos hw] at htal
    obtain ⟨cd, ds, rfl⟩ := htal
    simp only [hw, ↓reduceIte, interface.mkOk]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists _, (wt - 50)
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  rw [ite_of_neg hw] at htal
  change terr = interface.nil at htal
  subst htal
  simp only [hw, ↓reduceIte]
  wp_auto
  wp_apply wpCheckTapscriptPubKeyEncoding
    ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ vm m.flags rfl so
    (ofU8 pk) DFrac.discard $$ [$Hf] as %kerr ⟨Hf, -, %Hkerr⟩
  on_goal 1 => iexact Hpk
  rw [TxscriptCrypto.toU8_ofU8, hK] at Hkerr
  rcases pk with _ | ⟨p0, pkt⟩
  · rw [show checkTapscriptPubKeyEncoding
        ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ [] =
        .error .taprootPubkeyIsEmpty from rfl]
    simp only [List.length_nil, ↓reduceIte, ScriptErrRel] at Hkerr
    obtain ⟨kc, kd, rfl⟩ := Hkerr
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
    isplitr
    · ipureintro; simp
    · iexists _, (wt - 50)
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, ScriptErrRel] at Hkerr
  by_cases hdk : pkt.length + 1 ≠ 32 ∧ hasFlagBit m.flags 524288#32 = true
  · -- An unknown key type with DISCOURAGE_UPGRADEABLE_PUBKEYTYPE set.
    rw [ite_eq_left hdk] at Hkerr
    rw [show checkTapscriptPubKeyEncoding
        ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ (p0 :: pkt) =
        .error .discourageUpgradeablePubKeyType by
      rw [hK]; simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
      exact ite_eq_left hdk]
    obtain ⟨kc, kd, rfl⟩ := Hkerr
    simp only [interface.mkOk]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
    isplitr
    · ipureintro; simp
    · iexists _, (wt - 50)
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  rw [ite_eq_right hdk] at Hkerr
  change kerr = interface.nil at Hkerr
  rw [show checkTapscriptPubKeyEncoding
      ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ (p0 :: pkt) =
        .ok () by
    rw [hK]; simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
    exact ite_eq_right hdk]
  subst Hkerr
  wp_auto
  rw [decide_eq_false (fun h => by simpa using e0sig.mp h)]
  wp_auto
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
  unfold ownSigView
  rw [if_neg htap]
  icases Hview with ⟨#HtxIdx, #Hamt, #HpoS, #Hsc, #Hhc, #HsList, #Hscript, %Hget,
    #Han, #Hanb, #Hlf⟩
  wp_apply wpNewBaseTapscriptSigVerifier C ops hP hS vm m.flags
    m.taprootCtx ⟨engineField go!"tx" vm, v.txIdx, v.prevOuts, v.sigCache, v.hashCache, v.annex⟩
    rfl so so2 (ofU8 (p0 :: pkt)) (ofU8 (b0 :: sigt)) $$ [$Hf $Htap] as %vr %err Hout
  on_goal 1 => (
    isplitr; iexact HtxIdx; isplitr; iexact HpoS; isplitr; iexact Hsc; isplitr; iexact Hhc
    isplitr; iexact Han; isplitr; iexact Hpk; iexact Hsig)
  simp only [TxscriptCrypto.toU8_ofU8]
  have hcs : UInt32.ofBitVec (tapCodeSepPos csep) =
      SigEnv.codeSepPos ⟨rest, alt, conds, opc, opos, csep, wt - 50⟩ := rfl
  unfold TapOutcome
  rcases hr : newBaseTapscriptSigVerifier ops (p0 :: pkt) (b0 :: sigt) with e | vv
  · icases Hout with ⟨Hf, Htap, %Hne⟩
    cases err with
    | nil => exact absurd rfl Hne
    | ok i =>
      wp_auto
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [TapModelPost]
      isplitr
      · ipureintro; exact Hne
      · iexists _, (wt - 50)
        isplitl [Hd]
        · iExactEq Hd; rfl
        · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  rcases vv with _ | _ | ⟨pk', sig', full', h⟩ | _ | _
  · icases Hout with ⟨-, -, %Hf⟩; exact Hf.elim
  · icases Hout with ⟨-, -, %Hf⟩; exact Hf.elim
  · icases Hout with ⟨Hf, Htap, ⟨%Hok, #Hrep⟩⟩
    obtain ⟨rfl, hk, hvm⟩ := Hok
    have hpk' := newBaseTapscript_ok_pk hr
    subst hpk'
    wp_auto
    wp_apply wpVerifyTapscriptKind_any D T C K ops verifier_ptr vr hk vm m.taprootCtx hvm so so2
      (ofU8 (p0 :: pkt))
      ⟨engineField go!"tx" vm, v.txIdx, v.prevOuts, v.sigCache, v.hashCache, v.annex⟩ sig' h
      (tapCodeSepPos csep) v.tapLeafHash leaf hleaf v.annexBytes tx

      spent outs hidx hspent hag hT hV $$ [$verifier $Htap $Hpos $Hsh] as ⟨verifier, Htap, Hpos⟩
    on_goal 1 => (
      isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Hlf; isplitr; iexact Han
      isplitr; iexact Hanb; isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hg
      iexact Htg)
    rw [TxscriptCrypto.toU8_ofU8, hcs]
    simp only [bind, Except.bind, finishCheckSig, finishValid, verify_tapscript]
    generalize hval : (tapscriptResult ops
      (SigEnv.codeSepPos ⟨rest, alt, conds, opc, opos, csep, wt - 50⟩) (p0 :: pkt) sig' h) = res
    obtain ⟨val⟩ := res
    simp only [Bool.and_true, List.length_cons, decide_true, Bool.and_false]
    cases val
    · wp_auto
      rw [decide_eq_false htap]
      wp_auto
      have hn : ¬ so2.len = W64 0 := fun h => absurd (e0sig.mp h) (by simp)
      rw [decide_eq_false hn]
      wp_auto
      wp_apply wpScriptError
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, Nat.add_one_ne_zero,
        not_false_eq_true, _root_.decide_true, ↓reduceIte, TapModelPost]


      isplitr
      · ipureintro; simp [interface.mkOk]
      · iexists _, (wt - 50)
        isplitl [Hd]
        · iExactEq Hd; rfl
        · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
    · wp_auto
      wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) true $$ [$Hd] as Hd
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, TapModelPost,
        pushBool, pushByteArray]

      isplitr
      · ipureintro; trivial
      isplitl [Hd]
      · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
      · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  · icases Hout with ⟨Hf, Htap, %Hok⟩
    obtain ⟨rfl, hk⟩ := Hok
    wp_auto
    wp_apply wpVerifyUnknownKey verifier_ptr vr hk $$ [$verifier] as verifier
    wp_apply wpPushBool (dstackRef vm) m.dstackMinimal (rest.map ofU8) true $$ [$Hd] as Hd
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [bind, Except.bind, finishCheckSig, finishValid, SigVerifier.verify,
      SigEnv.hasFlag, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, TapModelPost,
      pushBool, pushByteArray]
    isplitr
    · ipureintro; trivial
    isplitl [Hd]
    · iExactEq Hd; rw [boolBytes_eq_ofU8]; rfl
    · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  · icases Hout with ⟨-, -, %Hf⟩; exact Hf.elim







/-- **`opcodeCheckSig` in a tapscript** (module header). -/
theorem wpOpcodeCheckSigTapscript
    [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut)) (leaf : _root_.BtcLean.Hash256)
    (htap : m.taprootCtx ≠ null) (hprog : m.witnessProgram ≠ slice.nil)
    (hver : m.witnessVersion ≠ W64 0)
    (hbud : -2 ^ 31 + 50 ≤ s.validationWeight) (hsmall : s.stack.length < 2 ^ 30)
    (hidx : 0 ≤ sint.Z v.txIdx) (hspent : spent.length = tx.body.inputs.val.length)
    (hprev : ∀ o, spent[(sint.Z v.txIdx).toNat]? = some o →
      outs[(sint.Z v.txIdx).toNat]? = some (some o))
    (hleaf : toU8 v.tapLeafHash.arr = leaf.bytes)
    (hP : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome)
    (hS : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses)
    (hT : ∀ h pos, ops.tapscriptSighash h pos =
      (_root_.BtcLean.Script.Sighash.taproot spent tx (sint.Z v.txIdx).toNat h
        (if v.annex = slice.nil then Option.none else some (toU8 v.annexBytes))
        (some { tapleafHash := leaf, codeSeparatorPosition := pos })).map (·.bytes))
    (hV : ∀ pk sig hash, ops.schnorrVerify pk sig hash =
      _root_.BtcLean.Secp256k1.Schnorr.verify pk hash sig) :
    {{ (ownMode vm m ∗ ownDStack vm m s.stack ∗ ownTapBudget m s.validationWeight ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        ownSigView vm m v ∗ TxscriptSighash.ownMsgTx (engineField go!"tx" vm) tx ∗
        TxscriptSighash.ownPrevOuts v.prevOuts outs ∗
        TxscriptSighash.sigHashesV1 v.hashCache tx.body spent ∗
        ownSigGlobals GF D.ecdsaErr D.le D.errIdx ∗
        ownTapGlobals GF T.errType T.errSingle T.stag : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSig [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        TapModelPost vm m (checkSig ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := false,
            witnessV0Active := false, taprootActive := true, script := toU8 v.scriptBytes } s)
          err }} := by
  iintro %Φ ⟨Hm, Hd, Hbud, Hpos, #Hview, #Htx, #Hpo, #Hsh, #Hg, #Htg⟩ HΦ
  ihave %Hshnn : ⌜v.hashCache ≠ null⌝ $$ []
  · unfold TxscriptSighash.sigHashesV1; icases Hsh with ⟨%h, -⟩; ipureintro; exact h
  have hag : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length → ∀ o,
      outs[(sint.Z v.txIdx).toNat]? = some (some o) → spent[(sint.Z v.txIdx).toNat]? = some o := by
    intro hi o ho
    obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z v.txIdx).toNat]? = some so :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hprev so hso] at ho
    cases ho
    exact hso
  have hR' : ∀ h, TxscriptSighash.TapReady v.hashCache outs tx.body.inputs.val.length
      (sint.Z v.txIdx).toNat h := by
    intro h
    by_cases hi : (sint.Z v.txIdx).toNat < tx.body.inputs.val.length
    · obtain ⟨so, hso⟩ : ∃ so, spent[(sint.Z v.txIdx).toNat]? = some so :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact Or.inr (Or.inr ⟨fun _ => Hshnn, fun _ => ⟨so, hprev so hso⟩⟩)
    · exact Or.inr (Or.inl (by omega))
  iapply (wpOpcodeCheckSigTapscript_any D T C K ops vm opp dataSl m s v tx spent outs leaf htap
    hprog hver hbud hsmall hidx hspent hag hleaf hP hS
    (fun h pos => by simp only [hR' h, ↓reduceIte]; exact hT h pos)
    hV) $$ [Hm Hd Hbud Hpos Hsh]
  · isplitl [Hm]; iexact Hm
    isplitl [Hd]; iexact Hd
    isplitl [Hbud]; iexact Hbud
    isplitl [Hpos]; iexact Hpos
    isplitr; iexact Hview
    isplitr; iexact Htx
    isplitr; iexact Hpo
    isplitr; iright; iexact Hsh
    isplitr; iexact Hg
    iexact Htg
  iexact HΦ


end

end Sig
end TxscriptEngine
end Perennial
