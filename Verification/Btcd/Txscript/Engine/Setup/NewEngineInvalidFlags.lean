import Txscript.Engine.Setup.NewEngineFull

/-!
  # `NewEngine` on the flag words it rejects outright

  btcd's `NewEngine` (`engine.go`) returns `ErrInvalidFlags` when the
  CLEANSTACK bit is set and both the P2SH and the WITNESS bits are clear
  (before it reads either script), and when the WITNESS bit is set without
  the P2SH bit (after it has built the scripts). On such words btcd rejects
  every spend, so the accept-only relation (btcd accepts only what the rule
  accepts) holds trivially. The theorems prove the rejections from the
  translated body; each proof follows `wpNewEngine` (`NewEngineFull.lean`)
  to the check, where every earlier exit also returns an error.

  Snapshot bodies unfolded: `NewEngine` (to the flag check), `Engine.hasFlag`,
  `scriptError`.

  Checked claims:
  * `wpNewEngine_cleanStack_invalid`: under the caller facts of
    `wpNewEngine`, with CLEANSTACK set and P2SH and WITNESS clear,
    `NewEngine` returns a non-`nil` error.
  * `wpNewEngine_witness_noP2sh_invalid`: under the caller facts of
    `wpNewEngine` and `PolicyOffMinimal`, with WITNESS set and P2SH clear,
    `NewEngine` returns a non-`nil` error.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptSighash
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]
variable [FuncUnfold txscript.v2.IsPushOnlyScript [] txscript.v2.IsPushOnlyScript.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [txscript.v2.ScriptBuilder.TypeAssumptions]
variable [txscript.v2.ScriptBuilderOpt.TypeAssumptions]
variable [FuncUnfold txscript.v2.canonicalDataPushScript []
  txscript.v2.canonicalDataPushScript.impl]
variable [FuncUnfold txscript.v2.finalOpcodeData [] txscript.v2.finalOpcodeData.impl]
variable [FuncUnfold txscript.v2.IsWitnessProgram [] txscript.v2.IsWitnessProgram.impl]
variable [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
  txscript.v2.ExtractWitnessProgramInfo.impl]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.fetchInputPrevOut [] txscript.v2.fetchInputPrevOut.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- **`NewEngine` rejects CLEANSTACK without P2SH and WITNESS.** For an index
naming input `inp` of a represented transaction, under the caller facts of
`wpNewEngine`, a flag word with the CLEANSTACK bit set and both the P2SH and
the WITNESS bits clear makes `NewEngine` return a non-`nil` error. -/
theorem wpNewEngine_cleanStack_invalid (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF))
    (hIsSH : IsScriptHashScriptContract (GF := GF))
    (hIsWit : IsWitnessProgramScriptContract (GF := GF))
    (hExtract : ExtractWitnessProgramInfoContract (GF := GF))
    (builder : Loc → List UInt8 → IProp GF) (hBuilder : ScriptBuilderContract builder)
    (hEqual : BytesEqualContract (GF := GF))
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (C : TxscriptCrypto.ScriptCryptoContracts GF)
    (K : SighashContracts GF)
    (pk : GoSlice) (pkBytes : List w8) (m tbl : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (le : encoding.binary.littleEndian) (inp : _root_.BtcLean.TxIn)
    (spent : List _root_.BtcLean.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) (hagree : FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount =
      (⟨spent, (sint.Z idx).toNat, tx⟩ : _root_.BtcLean.Script.SpendContext).amount.toBitVec)
    (hcs : hasFlagBit flags flagCleanStack = true) (hb : hasFlagBit flags flagBip16 = false)
    (hwit : hasFlagBit flags flagWitness = false) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗ isOpcodeTable tbl ∗ FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx spent ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vmp : Loc) (err : GoInterface), RET (PairV #vmp #err); ⌜err ≠ interface.nil⌝ }} := by
  unfold newEngineCall
  wp_start as ⟨#Htx, #Hpk, #Htbl, #Hf, #Hhc, #Hle⟩
  ihave #Htx0 := Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hpklen := ownSlice_len $$ Hpk
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : (sint.Z idx).toNat < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcLean.Tx.length_witnesses]; exact hk')⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  ihave %Hsiglen := ownSlice_len $$ Hsig
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  have hidxlt : sint.Z idx < sint.Z v.TxIn'.len := by omega
  have hfl : ∀ f : w32, hasFlagBit flags f = decide (flags &&& f = f) := fun _ => rfl
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  rw [ite_eq_left ⟨hpos, by omega⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  -- the empty-scripts check
  by_cases hboth : inp.scriptSig.code.val = [] ∧ pkBytes = []
  · have hs0 : vi.SignatureScript'.len = W64 0 := by
      have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
      simp only [hboth.1, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
      word
    have hp0 : pk.len = W64 0 := by
      have e : sint.nat pk.len = (sint.Z pk.len).toNat := rfl
      simp only [hboth.2, List.length_nil] at Hpklen
      word
    rw [decide_eq_true hs0]
    wp_auto
    rw [hp0]
    wp_auto
    simp only [txscript.v2.ErrEvalFalse]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]
  have hnotboth : ¬ (vi.SignatureScript'.len = W64 0 ∧ pk.len = W64 0) := by
    rintro ⟨h1, h2⟩
    have z : sint.nat (W64 0) = 0 := rfl
    have hs := Hsiglen.1
    have hq := Hpklen.1
    rw [h1, z] at hs
    rw [h2, z] at hq
    simp only [TxscriptCrypto.ofU8, List.length_map] at hs
    exact hboth ⟨List.eq_nil_of_length_eq_zero hs, List.eq_nil_of_length_eq_zero hq⟩
  wp_join with [scriptPubKey]
  · rw [decide_eq_false (fun h => hnotboth ⟨Hif, h⟩)]
    wp_auto
    wp_join_done
  ihave ⟨Hvf, HvTx, HvIdx, HvVer, HvB16, HvSC, HvHC, HvPO, HvScr, HvSI, HvOI, HvLCS, HvTok,
    HvSFS, HvD, HvA, HvCS, HvNO, HvWV, HvWP, HvIA, HvTap, HvStep⟩ := Engine_fields vm_ptr _ _ $$ vm
  have hcs' : hasFlagBit flags (W32 32) = true := hcs
  have hb' : hasFlagBit flags (W32 1) = false := hb
  have hw' : hasFlagBit flags (W32 4096) = false := hwit
  simp only [txscript.v2.ScriptVerifyCleanStack, txscript.v2.ScriptBip16,
    txscript.v2.ScriptVerifyWitness]
  wp_apply wpHasFlag vm_ptr _ (W32 32) $$ [Hvf] as Hvf
  · iexact Hvf
  rw [hcs']
  wp_auto
  wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
  · iexact Hvf
  rw [hb']
  wp_auto
  wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
  · iexact Hvf
  rw [hw']
  wp_auto
  simp only [txscript.v2.ErrInvalidFlags]
  wp_apply wpScriptError
  iapply HΦ
  ipureintro
  simp [interface.mkOk]

/-- **`NewEngine` rejects WITNESS without P2SH.** For an index naming input
`inp` of a represented transaction, under the caller facts of `wpNewEngine`
and `PolicyOffMinimal`, a flag word with the WITNESS bit set and the P2SH bit
clear makes `NewEngine` return a non-`nil` error. -/
theorem wpNewEngine_witness_noP2sh_invalid (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF))
    (hIsSH : IsScriptHashScriptContract (GF := GF))
    (hIsWit : IsWitnessProgramScriptContract (GF := GF))
    (hExtract : ExtractWitnessProgramInfoContract (GF := GF))
    (builder : Loc → List UInt8 → IProp GF) (hBuilder : ScriptBuilderContract builder)
    (hEqual : BytesEqualContract (GF := GF))
    [FuncUnfold bytes.Equal [] bytes.Equal.impl] (C : TxscriptCrypto.ScriptCryptoContracts GF)
    (K : SighashContracts GF)
    (pk : GoSlice) (pkBytes : List w8) (m tbl : Loc)
    (tx : _root_.BtcLean.Tx) (idx : w64) (flags : w32) (sigCache hashCache : Loc)
    (amount : w64) (ii : GoInterfaceOk)
    (lookup : _root_.BtcLean.OutPoint → Option _root_.BtcLean.TxOut)
    (le : encoding.binary.littleEndian) (inp : _root_.BtcLean.TxIn)
    (spent : List _root_.BtcLean.TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) (hagree : FetcherAgrees lookup tx spent)
    (hpos : 0 ≤ sint.Z idx) (hinp : tx.body.inputs.val[(sint.Z idx).toNat]? = some inp)
    (hsiglen : inp.scriptSig.code.val.length < 2 ^ 31)
    (hamount : amount =
      (⟨spent, (sint.Z idx).toNat, tx⟩ : _root_.BtcLean.Script.SpendContext).amount.toBitVec)
    (hpol : PolicyOffMinimal flags)
    (hwit : hasFlagBit flags flagWitness = true) (hb : hasFlagBit flags flagBip16 = false) :
    {{ (ownMsgTx m tx ∗ pk ↦*□ pkBytes ∗ isOpcodeTable tbl ∗ FetcherSpec ii lookup ∗
        Sig.ownHashCache hashCache tx spent ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (newEngineCall pk m idx flags sigCache hashCache amount (interface.ok ii))
    {{ (vmp : Loc) (err : GoInterface), RET (PairV #vmp #err); ⌜err ≠ interface.nil⌝ }} := by
  unfold newEngineCall
  wp_start as ⟨#Htx, #Hpk, #Htbl, #Hf, #Hhc, #Hle⟩
  ihave #Htx0 := Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hpklen := ownSlice_len $$ Hpk
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.mp hinp
  have hk : (sint.Z idx).toNat < ins.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by rw [BtcLean.Tx.length_witnesses]; exact hk')⟩
  ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
    (i := (sint.Z idx).toNat) (x := (p, inp, w))
    (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
  unfold ownTxIn
  icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
  ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
  ihave %Hsiglen := ownSlice_len $$ Hsig
  have h0 : sint.Z (W64 0) = 0 := rfl
  have e2 : sint.nat v.TxIn'.len = (sint.Z v.TxIn'.len).toNat := rfl
  have hidxlt : sint.Z idx < sint.Z v.TxIn'.len := by omega
  have hfl : ∀ f : w32, hasFlagBit flags f = decide (flags &&& f = f) := fun _ => rfl
  wp_auto
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; omega
  rw [ite_eq_left ⟨hpos, by omega⟩]
  wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hpos $$ [] as -
  · iframe Hins; ipureintro; exact hp
  -- the empty-scripts check
  by_cases hboth : inp.scriptSig.code.val = [] ∧ pkBytes = []
  · have hs0 : vi.SignatureScript'.len = W64 0 := by
      have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
      simp only [hboth.1, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
      word
    have hp0 : pk.len = W64 0 := by
      have e : sint.nat pk.len = (sint.Z pk.len).toNat := rfl
      simp only [hboth.2, List.length_nil] at Hpklen
      word
    rw [decide_eq_true hs0]
    wp_auto
    rw [hp0]
    wp_auto
    simp only [txscript.v2.ErrEvalFalse]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]
  have hnotboth : ¬ (vi.SignatureScript'.len = W64 0 ∧ pk.len = W64 0) := by
    rintro ⟨h1, h2⟩
    have z : sint.nat (W64 0) = 0 := rfl
    have hs := Hsiglen.1
    have hq := Hpklen.1
    rw [h1, z] at hs
    rw [h2, z] at hq
    simp only [TxscriptCrypto.ofU8, List.length_map] at hs
    exact hboth ⟨List.eq_nil_of_length_eq_zero hs, List.eq_nil_of_length_eq_zero hq⟩
  wp_join with [scriptPubKey]
  · rw [decide_eq_false (fun h => hnotboth ⟨Hif, h⟩)]
    wp_auto
    wp_join_done
  ihave ⟨Hvf, HvTx, HvIdx, HvVer, HvB16, HvSC, HvHC, HvPO, HvScr, HvSI, HvOI, HvLCS, HvTok,
    HvSFS, HvD, HvA, HvCS, HvNO, HvWV, HvWP, HvIA, HvTap, HvStep⟩ := Engine_fields vm_ptr _ _ $$ vm
  have hCS : hasFlagBit flags (W32 32) = false := hpol _ (by decide)
  have hSPO : hasFlagBit flags (W32 1024) = false := hpol _ (by decide)
  simp only [txscript.v2.ScriptVerifyCleanStack, txscript.v2.ScriptBip16,
    txscript.v2.ScriptVerifyWitness, txscript.v2.ScriptVerifySigPushOnly,
    txscript.v2.ScriptVerifyMinimalData]
  wp_apply wpHasFlag vm_ptr _ (W32 32) $$ [Hvf] as Hvf
  · iexact Hvf
  rw [hCS]
  wp_auto
  wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
  · iexact Hvf
  rw [hSPO]
  wp_auto
  have hsigU : (ofU8 inp.scriptSig.code.val).map UInt8.ofBitVec = inp.scriptSig.code.val :=
    TxscriptCrypto.toU8_ofU8 _
  have hsigL : (ofU8 inp.scriptSig.code.val).length < 2 ^ 31 := by
    simpa [TxscriptCrypto.ofU8] using hsiglen
  by_cases hbad : hasFlagBit flags (W32 1) = true ∧
      _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes) = true ∧
      _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = false
  · obtain ⟨hb1, hsh, hpo⟩ := hbad
    wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hb1]
    wp_auto
    wp_apply hIsSH pk pkBytes DFrac.discard $$ [$Hpk] as -
    rw [goIsScriptHash_eq, hsh]
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hSPO]
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
    wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
    rw [hsigU, ← isPushOnly_eq_token, hpo]
    wp_auto
    simp only [txscript.v2.ErrNotPushOnly]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]
  wp_join (iprop(engineField go!"flags" vm_ptr ↦ flags ∗
      engineField go!"bip16" vm_ptr ↦ (hasFlagBit flags (W32 1) &&
        _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)) ∗
      scriptPubKey_ptr ↦ pk ∗ scriptSig_ptr ↦ vi.SignatureScript' : IProp GF))
    at next with [Hvf HvB16 scriptPubKey scriptSig] as ⟨Hvf, HvB16, scriptPubKey, scriptSig⟩
  · wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    cases hb1 : hasFlagBit flags (W32 1)
    · wp_auto
      simp only [Bool.false_and]
      wp_join_done
    · wp_auto
      wp_apply hIsSH pk pkBytes DFrac.discard $$ [$Hpk] as -
      rw [goIsScriptHash_eq]
      cases hsh : _root_.BtcLean.Script.isPayToScriptHash (toU8 pkBytes)
      · wp_auto
        simp only [Bool.and_false]
        wp_join_done
      · wp_auto
        wp_apply wpHasFlag vm_ptr _ (W32 1024) $$ [Hvf] as Hvf
        · iexact Hvf
        rw [hSPO]
        wp_auto
        rw [FuncUnfold.func_unfold (f := txscript.v2.IsPushOnlyScript) (type_args := [])]
        wp_apply wpIsPushOnlyScript le16 le32 tbl _ _ hsigL $$ [$Htbl $Hsig]
        have hpo : _root_.BtcLean.Script.isPushOnly inp.scriptSig.code.val = true := by
          by_contra h
          exact hbad ⟨hb1, hsh, by simpa using h⟩
        rw [hsigU, ← isPushOnly_eq_token, hpo]
        wp_auto
        simp only [Bool.and_self]
        wp_join_done
  wp_apply wp_slice_literal [vi.SignatureScript', pk]
  isplitr
  · ipureintro; rfl
  iintro %scrPtr ⟨Hscripts, Hcap⟩
  have hsz : go.arrayLiteralSize
      [KeyedElement none (ElementExpression go.byte.SliceType #vi.SignatureScript'),
        KeyedElement none (ElementExpression go.byte.SliceType #pk)] = 2 := rfl
  simp only [hsz]
  wp_auto
  let L : List (List UInt8) := [inp.scriptSig.code.val, toU8 pkBytes]
  let SL : List GoSlice := [vi.SignatureScript', pk]
  ihave HI : iprop(∃ (n : w64) (cur : GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "scr" ∷ scr_ptr ↦ cur ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 2 ∧ ∀ k s, k < (sint.Z n).toNat → L[k]? = some s →
        s.length ≤ 10000 ∧ (_root_.BtcLean.Script.Token.tokenize s).isSome⌝)
    $$ [i scr]
  · iexists (W64 0), _
    iframe
    ipureintro
    refine ⟨by decide, by decide, fun k s hk => absurd hk (by simp)⟩
  have hfail : ∀ (k : Nat) (s : List UInt8), L[k]? = some s →
      (10000 < s.length ∨ _root_.BtcLean.Script.Token.tokenize s = none) →
      ∃ e, _root_.BtcLean.Script.verifyScript (flagsOf flags)
        ⟨spent, (sint.Z idx).toNat, tx⟩ inp.scriptSig.code.val (toU8 pkBytes)
        (tx.inputWitness (sint.Z idx).toNat) = .error e := by
    intro k s hk hbad
    rcases k with _ | _ | k
    · simp only [L, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases hbad with h | h
      · exact verifyScript_error_of_scriptSize _ _ _ (Or.inl h)
      · exact verifyScript_error_of_unparsed _ _ _ (Or.inl h)
    · simp only [L, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rcases hbad with h | h
      · exact verifyScript_error_of_scriptSize _ _ _ (Or.inr h)
      · exact verifyScript_error_of_unparsed _ _ _ (Or.inr h)
    · simp [L] at hk
  wp_for HI
  by_cases live : sint.Z n < sint.Z (W64 2)
  · rw [decide_eq_true live]
    cleanup_bool_decide
    wp_auto
    have h2 : sint.Z (W64 2) = 2 := rfl
    have hn01 : (sint.Z n).toNat = 0 ∨ (sint.Z n).toNat = 1 := by omega
    obtain ⟨sl, bs, hsl, hL⟩ : ∃ sl bs, SL[(sint.Z n).toNat]? = some sl ∧
        L[(sint.Z n).toNat]? = some (toU8 bs) ∧ True := by
      rcases hn01 with h | h
      · refine ⟨vi.SignatureScript', ofU8 inp.scriptSig.code.val, by simp [SL, h], ?_, trivial⟩
        rw [h]; simp only [L, List.getElem?_cons_zero, TxscriptCrypto.toU8_ofU8]
      · exact ⟨pk, pkBytes, by simp [SL, h], by simp [L, h], trivial⟩
    ihave #Hel : (sl ↦*□ bs : IProp GF) $$ []
    · rcases hn01 with h | h
      · simp only [SL, h, List.getElem?_cons_zero, Option.some.injEq] at hsl
        simp only [L, h, List.getElem?_cons_zero, Option.some.injEq] at hL
        subst hsl
        have : bs = ofU8 inp.scriptSig.code.val := by
          rw [← TxscriptCrypto.ofU8_toU8 bs, ← hL.1]
        subst this
        iexact Hsig
      · simp only [SL, h, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hsl
        simp only [L, h, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hL
        subst hsl
        have : bs = pkBytes := by
          rw [← TxscriptCrypto.ofU8_toU8 bs, ← hL.1, TxscriptCrypto.ofU8_toU8]
        subst this
        iexact Hpk
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index _ (sint.Z n) SL (DFrac.own 1) sl Hn.1 $$ [Hscripts] as Hscripts
    · iframe Hscripts; ipureintro; exact hsl
    ihave %Hbslen := ownSlice_len $$ Hel
    have hbsL : (toU8 bs).length = bs.length := by simp [TxscriptCrypto.toU8]
    have h10k : sint.Z (W64 10000) = 10000 := rfl
    have esl : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
    wp_if_destruct
    · simp only [txscript.v2.ErrScriptTooBig]
      wp_apply wpScriptError
      wp_for_post
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
    rw [FuncUnfold.func_unfold (f := txscript.v2.checkScriptParses) (type_args := [])]
    wp_apply wpCheckScriptParses le16 le32 tbl (W16 0) sl bs (by omega) $$ [$Htbl $Hel]
      as %err %Herr
    cases err with
    | ok ei =>
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      simp [interface.mkOk]
    | nil =>
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      ipureintro
      refine ⟨by omega, by omega, ?_⟩
      intro k s' hk hs'
      rw [advance] at hk
      by_cases hkn : k < (sint.Z n).toNat
      · exact Hn.2.2 k s' hkn hs'
      · have hkeq : k = (sint.Z n).toNat := by omega
        subst hkeq
        rw [hL.1, Option.some.injEq] at hs'
        subst hs'
        refine ⟨by omega, ?_⟩
        have := (Herr.mp rfl).2
        simpa [TxscriptCrypto.toU8] using this
  · rw [decide_eq_false live]
    cleanup_bool_decide
    have h2 : sint.Z (W64 2) = 2 := rfl
    have hok0 := Hn.2.2 0 _ (by omega) rfl
    have hok1 := Hn.2.2 1 _ (by omega) rfl
    wp_auto
    wp_join (iprop(engineField go!"scriptIdx" vm_ptr ↦
        (if inp.scriptSig.code.val = [] then W64 1 else W64 0) : IProp GF))
      at next with [HvSI] as HvSI
    · by_cases hse : inp.scriptSig.code.val = []
      · have hs0 : vi.SignatureScript'.len = W64 0 := by
          have e : sint.nat vi.SignatureScript'.len = (sint.Z vi.SignatureScript'.len).toNat := rfl
          simp only [hse, TxscriptCrypto.ofU8, List.map_nil, List.length_nil] at Hsiglen
          word
        rw [decide_eq_true hs0]
        wp_auto
        rw [ite_eq_left hse]
        wp_join_done
      · have hs0 : vi.SignatureScript'.len ≠ W64 0 := by
          intro h
          rw [h] at Hsiglen
          apply hse
          have : (ofU8 inp.scriptSig.code.val).length = 0 := by rw [Hsiglen.1]; rfl
          simpa [TxscriptCrypto.ofU8] using this
        rw [decide_eq_false hs0]
        wp_auto
        rw [ite_eq_right hse]
        wp_join_done
    ihave ⟨HdStk, HdMin⟩ := stack_fields _ _ _ $$ HvD
    ihave ⟨HaStk, HaMin⟩ := stack_fields _ _ _ $$ HvA
    -- MINIMALDATA: both stacks' minimal-data flags become the flag bit
    wp_join (iprop(engineField go!"flags" vm_ptr ↦ flags ∗
        structFieldRef txscript.v2.stack go!"verifyMinimalData"
          (engineField go!"dstack" vm_ptr) ↦ hasFlagBit flags (W32 256) ∗
        structFieldRef txscript.v2.stack go!"verifyMinimalData"
          (engineField go!"astack" vm_ptr) ↦ hasFlagBit flags (W32 256) : IProp GF))
      at next with [Hvf HdMin HaMin] as ⟨Hvf, HdMin, HaMin⟩
    · wp_apply wpHasFlag vm_ptr _ (W32 256) $$ [Hvf] as Hvf
      · iexact Hvf
      cases hMD : hasFlagBit flags (W32 256)
      · wp_auto
        wp_join_done
      · wp_auto
        wp_join_done
    wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 1003) ⟨by word, by word⟩
      as %dsl ⟨Hdsl, Hdcap, -⟩
    wp_apply wp_slice_make3 (V := GoSlice) (W64 0) (W64 1000) ⟨by word, by word⟩
      as %asl ⟨Hasl, Hacap, -⟩
    unfold ownWitness
    icases Hwit with ⟨%witems, #Hwitems, %Hwil, -⟩
    ihave %Hwlen := ownSlice_len $$ Hwitems
    have hwin := inputWitness_of_witnesses hw
    have hhasW : (!decide (vi.Witness'.len = W64 0)) =
        !(tx.inputWitness (sint.Z idx).toNat).isEmpty := by
      rw [hwin]
      have e : sint.nat vi.Witness'.len = (sint.Z vi.Witness'.len).toNat := rfl
      by_cases hz : vi.Witness'.len = W64 0
      · rw [hz] at Hwlen
        have : w.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [← Hwil, Hwlen.1]; rfl
        simp [hz, this]
      · have : w.val ≠ [] := by
          intro h
          apply hz
          rw [h, List.length_nil] at Hwil
          rw [Hwil] at Hwlen
          word
        cases hwv : w.val with
        | nil => exact absurd hwv this
        | cons a t =>
          have hz' : ¬ vi.Witness'.len = 0#64 := hz
          simp [hz']
    have hsigB : toU8 (ofU8 inp.scriptSig.code.val) = inp.scriptSig.code.val :=
      TxscriptCrypto.toU8_ofU8 _
    have hsig31 : (ofU8 inp.scriptSig.code.val).length < 2 ^ 31 := hsigL
    have hw1 : hasFlagBit flags (W32 4096) = true := hwit
    have hb0 : hasFlagBit flags (W32 1) = false := hb
    wp_apply wpHasFlag vm_ptr _ (W32 4096) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hw1]
    wp_auto
    wp_apply wpHasFlag vm_ptr _ (W32 1) $$ [Hvf] as Hvf
    · iexact Hvf
    rw [hb0]
    wp_auto
    simp only [txscript.v2.ErrInvalidFlags]
    wp_apply wpScriptError
    iapply HΦ
    ipureintro
    simp [interface.mkOk]

end

end Setup
end TxscriptEngine
end Perennial
