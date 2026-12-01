import Txscript.Engine.Sig.Go.TapscriptCheckSig
import Txscript.Engine.Sig.CheckSigAdd
import Txscript.Engine.Numeric

/-!
  # `opcodeCheckSigAdd` in a tapscript returns the Go-order model

  `wpOpcodeCheckSigAdd`: with a taproot context and MINIMALDATA off on the data
  stack, the translated `opcodeCheckSigAdd` (`opcode.go`, commit `9c971df`)
  returns nil exactly when the Go-order model `Sig.checkSigAdd ops env s`
  succeeds, and then the data stack and the budget hold the model's new
  values; otherwise a non-nil error (`TapModelPost`). `ops` and `env` are as
  in `wpOpcodeCheckSigTapscript`, under the same assumptions (a
  budget of at least `-2 ^ 31 + 50`, the BIP341 sub-hashes in the cache, the
  signed input's spent output in `prevOuts`).

  The proof follows the Go: `PopByteArray`, `PopInt` (a number of at most four
  bytes, so the accumulator and its successor are exact `int64` values),
  `PopByteArray`, `tallysigOp` for a non-empty signature, the empty-key
  failure, the empty-signature `PushInt`, `newBaseTapscriptSigVerifier`,
  `Verify`, the BIP342 failure on an invalid signature, and `PushInt` of the
  successor.

  Snapshot bodies unfolded: `opcodeCheckSigAdd` and, through their triples,
  the stack methods, `tallysigOp`, the verifier constructor and `Verify`.

  Checked claims:
  * `wpOpcodeCheckSigAdd`.
  * `wpOpcodeCheckSigAdd_any`: the same with a cache that may be `nil` and previous outputs
    that need not be resolved, for a `SigOps` whose tapscript sighash is
    undefined where `TapReady` fails (`wpVerifyTapscriptKind_any`); `wpOpcodeCheckSigAdd`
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

attribute [-instance] go.SliceSemantics.composite_literal_slice in
open Classical in
/-- **`opcodeCheckSigAdd` in a tapscript** (module header).
The cache may be `nil` and the previous outputs need not be resolved; the
tapscript sighash of `ops` is undefined where `TapReady` fails. -/
theorem wpOpcodeCheckSigAdd_any
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.scriptNum.TypeAssumptions]
    [FuncUnfold txscript.v2.checkMinimalDataEncoding []
      txscript.v2.checkMinimalDataEncoding.impl]
    [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut)) (leaf : _root_.BtcLean.Hash256)
    (htap : m.taprootCtx ≠ null)
    (hmin : m.dstackMinimal = false)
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
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSigAdd [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        TapModelPost vm m (checkSigAdd ops
          { flags := m.flags, dstackMinimal := m.dstackMinimal, witnessProgramNil := false,
            witnessV0Active := false, taprootActive := true, script := toU8 v.scriptBytes } s)
          err }} := by
  wp_start as ⟨Hm, Hd, Hbud, Hpos, #Hview, #Htx, #Hpo, Hsh, #Hg, #Htg⟩
  icases ownMode_tapFields vm m $$ Hm with ⟨⟨Hf, Hwp, Hwv, Htap, Hsi⟩, Hmc⟩
  icases ownTapBudget_open m _ htap $$ Hbud with ⟨%b, Hb, %Hbv⟩
  obtain ⟨st, alt, conds, opc, opos, csep, wt⟩ := s
  simp only at hsmall hbud Hbv ⊢
  unfold checkSigAdd
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, popByteArray, popInt, bind,
    Except.bind]
  wp_auto
  rw [decide_eq_false htap]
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
    simp only [TapModelPost]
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
  wp_apply wpPopInt (dstackRef vm) m.dstackMinimal (rest.map ofU8)
    (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %n %err2 Hpost
  rcases rest with _ | ⟨num, rest⟩
  · simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists [], wt
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
  simp only [List.map_cons]
  icases Hpost with ⟨%Hres, Hd⟩
  rw [hmin, show List.map UInt8.ofBitVec (ofU8 num) = num from
    TxscriptCrypto.toU8_ofU8 num] at Hres
  cases hread : _root_.BtcLean.Script.ScriptNum.read false 4 num with
  | none =>
    have hread' : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 num = none := by
      rw [hmin]; exact hread
    simp only [hread']
    rw [hread] at Hres
    obtain ⟨rfl, Herr⟩ := Hres
    cases err2
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
    isplitr
    · ipureintro; exact Herr
    · iexists _, wt
      isplitl [Hd]
      · iExactEq Hd; rfl
      · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
  | some k =>
  have hread' : _root_.BtcLean.Script.ScriptNum.read m.dstackMinimal 4 num = some k := by
    rw [hmin]; exact hread
  simp only [hread']
  rw [hread] at Hres
  obtain ⟨rfl, Hn⟩ := Hres
  have hk := abs_lt_of_readNumber hread
  rw [abs_lt] at hk
  have hn64 : sint.Z n ≠ -2 ^ 63 := by rw [Hn]; omega
  have hsum : sint.Z (n + W64 1) = k + 1 := by rw [← Hn] at hk ⊢; word
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal (rest.map ofU8)
    (by simp only [List.length_map]; simp at hsmall; omega) $$ [$Hd] as %so2 %err3 Hpost
  rcases rest with _ | ⟨sig, rest⟩
  · simp only [List.map_nil]
    icases Hpost with ⟨%Hpost, Hd⟩
    obtain ⟨rfl, rfl⟩ := Hpost
    simp only [stackError]
    wp_auto
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost]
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
  ihave %HlenSig := ownSlice_len $$ Hsig
  ihave %HlenPk := ownSlice_len $$ Hpk
  have hLpk := sliceLen_Z HlenPk
  have hLsig := sliceLen_Z HlenSig
  simp only [List.length_map] at hLpk hLsig
  have e0sig : so2.len = W64 0 ↔ (ofU8 sig).length = 0 := sliceLen_eq_iff HlenSig 0 (by norm_num)
  rcases sig with _ | ⟨b0, sigt⟩
  · rw [decide_eq_true (e0sig.mpr rfl)]
    simp only [List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wpCheckTapscriptPubKeyEncoding
      ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ vm m.flags rfl so
      (ofU8 pk) DFrac.discard $$ [$Hf] as %kerr ⟨Hf, -, %Hkerr⟩
    on_goal 1 => iexact Hpk
    rw [TxscriptCrypto.toU8_ofU8] at Hkerr
    rcases hK : checkTapscriptPubKeyEncoding
        ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ pk with ke | ku
    · simp only [hK, ScriptErrRel] at Hkerr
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
    simp only [hK, ScriptErrRel] at Hkerr
    subst Hkerr
    wp_auto
    rw [decide_eq_true (e0sig.mpr rfl)]
    wp_auto
    wp_apply wpPushInt (dstackRef vm) m.dstackMinimal (rest.map ofU8) n hn64 $$ [$Hd]
      as ⟨%bs, %Hbs, Hd⟩
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [TapModelPost, pushInt, pushByteArray]
    isplitr
    · ipureintro; trivial
    isplitl [Hd]
    · iExactEq Hd
      rw [Hn] at Hbs
      rw [← Hbs]
      simp only [ownDStack, List.map_cons, TxscriptCrypto.ofU8_toU8]
    · iapply ownTapBudget_close m htap b _ Hbv $$ Hb
  -- A non-empty signature: the budget first.
  have hsz : ¬ so2.len = W64 0 := fun h => by simpa using e0sig.mp h
  rw [decide_eq_false hsz]
  wp_auto
  wp_apply wpTallysigOp m.taprootCtx b (by omega) $$ [$Hb] as %terr ⟨%b', Hb, %Htal⟩
  obtain ⟨hb', htal⟩ := Htal
  rw [Hbv] at hb' htal
  have hgt : ((b0 :: sigt).length != 0) = true := by simp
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
  rw [TxscriptCrypto.toU8_ofU8] at Hkerr
  rcases hK : checkTapscriptPubKeyEncoding
      ⟨m.flags, m.dstackMinimal, false, false, true, toU8 v.scriptBytes⟩ pk with ke | ku
  · simp only [hK, ScriptErrRel] at Hkerr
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
  simp only [hK, ScriptErrRel] at Hkerr
  subst Hkerr
  wp_auto
  rw [decide_eq_false hsz]
  wp_auto
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
  unfold ownSigView
  rw [if_neg htap]
  icases Hview with ⟨#HtxIdx, #Hamt, #HpoS, #Hsc, #Hhc, #HsList, #Hscript, %Hget,
    #Han, #Hanb, #Hlf⟩
  wp_apply wpNewBaseTapscriptSigVerifier C ops hP hS vm m.flags
    m.taprootCtx ⟨engineField go!"tx" vm, v.txIdx, v.prevOuts, v.sigCache, v.hashCache, v.annex⟩
    rfl so so2 (ofU8 pk) (ofU8 (b0 :: sigt)) $$ [$Hf $Htap] as %vr %err Hout
  on_goal 1 => (
    isplitr; iexact HtxIdx; isplitr; iexact HpoS; isplitr; iexact Hsc; isplitr; iexact Hhc
    isplitr; iexact Han; isplitr; iexact Hpk; iexact Hsig)
  simp only [TxscriptCrypto.toU8_ofU8]
  have hcs : UInt32.ofBitVec (tapCodeSepPos csep) =
      SigEnv.codeSepPos ⟨rest, alt, conds, opc, opos, csep, wt - 50⟩ := rfl
  unfold TapOutcome
  rcases hr : newBaseTapscriptSigVerifier ops pk (b0 :: sigt) with e | vv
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
    obtain ⟨rfl, hk3, hvm⟩ := Hok
    have hpk' := newBaseTapscript_ok_pk hr
    subst hpk'
    wp_auto
    wp_apply wpVerifyTapscriptKind_any D T C K ops verifier_ptr vr hk3 vm m.taprootCtx hvm so so2
      (ofU8 pk')
      ⟨engineField go!"tx" vm, v.txIdx, v.prevOuts, v.sigCache, v.hashCache, v.annex⟩ sig' h
      (tapCodeSepPos csep) v.tapLeafHash leaf hleaf v.annexBytes tx
      spent outs hidx hspent hag hT hV $$ [$verifier $Htap $Hpos $Hsh] as ⟨verifier, Htap, Hpos⟩
    on_goal 1 => (
      isplitr; iexact Hrep; isplitr; iexact Hpk; isplitr; iexact Hlf; isplitr; iexact Han
      isplitr; iexact Hanb; isplitr; iexact Htx; isplitr; iexact Hpo; isplitr; iexact Hg
      iexact Htg)
    rw [TxscriptCrypto.toU8_ofU8, hcs]
    simp only [verify_tapscript]
    generalize hval : (tapscriptResult ops
      (SigEnv.codeSepPos ⟨rest, alt, conds, opc, opos, csep, wt - 50⟩) pk' sig' h) = res
    obtain ⟨val⟩ := res
    simp only [goVerifyResult]
    cases val
    · wp_auto
      wp_apply wpScriptError
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [Bool.not_false, ↓reduceIte, TapModelPost]
      isplitr
      · ipureintro; simp [interface.mkOk]
      · iexists _, (wt - 50)
        isplitl [Hd]
        · iExactEq Hd; rfl
        · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
    · wp_auto
      wp_apply wpPushInt (dstackRef vm) m.dstackMinimal (rest.map ofU8) (n + W64 1)
        (by rw [hsum]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
      iframe
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TapModelPost, pushInt,
        pushByteArray]
      isplitr
      · ipureintro; trivial
      isplitl [Hd]
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [← Hbs]
        simp only [ownDStack, List.map_cons, TxscriptCrypto.ofU8_toU8]
      · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  · icases Hout with ⟨Hf, Htap, %Hok⟩
    obtain ⟨rfl, hk4⟩ := Hok
    wp_auto
    wp_apply wpVerifyUnknownKey verifier_ptr vr hk4 $$ [$verifier] as verifier
    simp only [goVerifyResult]
    wp_apply wpPushInt (dstackRef vm) m.dstackMinimal (rest.map ofU8) (n + W64 1)
      (by rw [hsum]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
    iapply HΦ
    ispecialize Hmc $$ Hf Hwp Hwv Htap Hsi
    iframe
    simp only [SigVerifier.verify, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TapModelPost,
      pushInt, pushByteArray]
    isplitr
    · ipureintro; trivial
    isplitl [Hd]
    · iExactEq Hd
      rw [hsum] at Hbs
      rw [← Hbs]
      simp only [ownDStack, List.map_cons, TxscriptCrypto.ofU8_toU8]
    · iapply ownTapBudget_close m htap b' _ hb' $$ Hb
  · icases Hout with ⟨-, -, %Hf⟩; exact Hf.elim

/-- **`opcodeCheckSigAdd` in a tapscript** (module header). -/
theorem wpOpcodeCheckSigAdd
    [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
    [txscript.v2.scriptNum.TypeAssumptions]
    [FuncUnfold txscript.v2.checkMinimalDataEncoding []
      txscript.v2.checkMinimalDataEncoding.impl]
    [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
    (D : SigDeps GF) (T : TapSigDeps GF D) (C : ScriptCryptoContracts GF)
    (K : TxscriptSighash.SighashContracts GF) (ops : SigOps)
    (vm opp : Loc) (dataSl : GoSlice) (m : EngineMode) (s : ExecState) (v : SigView)
    (tx : _root_.BtcLean.Tx) (spent : List _root_.BtcLean.TxOut)
    (outs : List (Option _root_.BtcLean.TxOut)) (leaf : _root_.BtcLean.Hash256)
    (htap : m.taprootCtx ≠ null)
    (hmin : m.dstackMinimal = false)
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
      (App (App (App (Val #(functions txscript.v2.opcodeCheckSigAdd [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
    {{ (err : GoInterface), RET #err; ownMode vm m ∗
        tapField go!"codeSepPos" m.taprootCtx ↦ tapCodeSepPos s.codeSeparator ∗
        TapModelPost vm m (checkSigAdd ops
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
  iapply (wpOpcodeCheckSigAdd_any D T C K ops vm opp dataSl m s v tx spent outs leaf htap hmin hbud
    hsmall hidx hspent hag hleaf hP hS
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
