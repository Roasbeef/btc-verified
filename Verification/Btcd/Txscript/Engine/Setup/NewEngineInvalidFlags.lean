import Txscript.Engine.Setup.NewEngineFull

/-!
  # `NewEngine` on the flag words it rejects outright

  btcd's `NewEngine` (`engine.go`) returns `ErrInvalidFlags` before it reads
  either script when the CLEANSTACK bit is set and both the P2SH and the
  WITNESS bits are clear. The Lean rule has no CLEANSTACK flag (it models
  the policy bits as off), so on such words btcd rejects every spend, and the
  accept-only relation (btcd accepts only what the rule accepts) holds
  trivially. `wpNewEngine_cleanStack_invalid` proves the rejection from the
  translated body: the proof follows `wpNewEngine` (`NewEngineFull.lean`) to
  the check, through the input-index and empty-scripts checks, which also
  return errors.

  Snapshot bodies unfolded: `NewEngine` (to the flag check), `Engine.hasFlag`,
  `scriptError`.

  Checked claims:
  * `wpNewEngine_cleanStack_invalid`: under the caller facts of
    `wpNewEngine`, with CLEANSTACK set and P2SH and WITNESS clear,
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

end

end Setup
end TxscriptEngine
end Perennial
