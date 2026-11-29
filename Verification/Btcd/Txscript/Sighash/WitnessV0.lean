import Txscript.Sighash.Serialize

/-!
  # The BIP143 signature hash

  `calcWitnessSignatureHashRaw(subScript, sigHashes, hashType, tx, idx, amt)`
  serializes the BIP143 preimage into the writer `chainhash.DoubleHashRaw`
  hands its closure, reading `hashPrevouts`, `hashSequence` and `hashOutputs`
  from the cache's BIP143 midstate (`sigHashesV0`), and returns the double
  SHA-256. The proof applies `DoubleHashRawContract` and proves the closure
  for an arbitrary writer; each conditional field is joined (`wp_join`) at the
  Lean value of that field, so the rest of the closure is verified once.

  The script code it serializes is `witnessScriptCode sub`: for a P2WPKH
  program the P2PKH code of its key hash, otherwise `sub` itself. The triple
  assumes a non-negative index; for an index naming an input it returns the
  Lean `witnessV0` digest and `nil`, and otherwise the package's
  `errSigHashInputIndex` value.

  Checked claims:
  * `wpCalcWitnessSignatureHashRaw`: as above.
  * `ofU8_serializeScriptCode_p2wpkh`, `serializeScriptCode_not_p2wpkh`: the
    serialized script code, byte by byte.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash
noncomputable section

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

/-- The P2PKH script code BIP143 commits to for a P2WPKH spend with key hash
`keyHash`: `OP_DUP OP_HASH160 OP_DATA_20 <keyHash> OP_EQUALVERIFY OP_CHECKSIG`. -/
def p2pkhCode (keyHash : List UInt8) : List UInt8 :=
  [0x76, 0xa9, 0x14] ++ keyHash ++ [0x88, 0xac]

/-- The script code `calcWitnessSignatureHashRaw` serializes for the script
`sub` it is given: the P2PKH code of the key hash when `sub` is a P2WPKH
program, otherwise `sub` itself. -/
def witnessScriptCode [GooseExts] (sub : List w8) : List UInt8 :=
  if isP2WPKHProgram sub then p2pkhCode (toU8 (sub.drop 2)) else toU8 sub

/-- For a P2WPKH program, the serialized script code is the length byte `0x19`
and the P2PKH code of the program's key hash, byte by byte as Go writes it. -/
theorem ofU8_serializeScriptCode_p2wpkh [GooseExts] (code : List w8)
    (h : isP2WPKHProgram code = true) :
    ofU8 (Script.Sighash.serializeScriptCode (witnessScriptCode code)) =
      [W8 25] ++ [W8 118] ++ [W8 169] ++ [W8 20] ++ code.drop 2 ++ [W8 136] ++ [W8 172] := by
  have hl : code.length = 22 := by
    simp only [isP2WPKHProgram, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
  have hd : (toU8 (code.drop 2)).length = 20 := by simp [hl]
  simp only [witnessScriptCode, h, ↓reduceIte, Script.Sighash.serializeScriptCode, p2pkhCode,
    List.length_append, hd]
  simp [CompactSize.encode, ofU8, toU8, Function.comp_def]

/-- For any other script, the serialized script code is the script with its
CompactSize length. -/
theorem serializeScriptCode_not_p2wpkh [GooseExts] (code : List w8)
    (h : isP2WPKHProgram code = false) :
    Script.Sighash.serializeScriptCode (witnessScriptCode code) =
      Script.Sighash.serializeScriptCode (toU8 code) := by
  simp [witnessScriptCode, h]

/-- The first `n` elements of `a ++ b`, when `a` has `n` elements, are `a`. -/
theorem take_append_of_length_eq {α : Type} (a b : List α) {n : Nat} (h : a.length = n) :
    (a ++ b).take n = a := by
  subst h; simp

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]

/-- The BIP143 midstate of the hash cache at `sh` holds the Lean sub-hashes of
the body: `hashPrevouts`, `hashSequence` and `hashOutputs` for `SIGHASH_ALL`,
the double SHA-256 of every input's outpoint, every input's sequence and
every output. Read-only. -/
def sigHashesV0 (sh : Loc) (body : TxBody) : IProp GF :=
  iprop(∃ seg : txscript.v2.SegwitSigHashMidstate,
    structFieldRef txscript.v2.TxSigHashes go!"SegwitSigHashMidstate" sh ↦□ seg ∗
    ⌜seg.HashPrevOutsV0'.arr = ofU8 (Sha256.sha256d
        (encodeElems ((Script.Sighash.inputCommitments body).map Prod.fst))) ∧
      seg.HashSequenceV0'.arr = ofU8 (Sha256.sha256d
        (encodeElems ((Script.Sighash.inputCommitments body).map Prod.snd))) ∧
      seg.HashOutputsV0'.arr = ofU8 (Sha256.sha256d (encodeElems body.outputs.val))⌝)

set_option hygiene false in
/-- Write a one-byte slice literal `[]byte{b}` to the writer `Hw`, updating
the writer state `HS`. -/
local macro "lit_write" b:term : tactic => `(tactic| (
  wp_apply wp_slice_literal [$b]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hl, -⟩
  (try wp_auto)
  wp_apply (writeSpec_write _ _ _ _ (DFrac.own 1) _) $$ [HS Hl] as ⟨HS, -⟩
  · iframe Hw HS Hl))

-- `wp_slice_literal` needs the one-element slice literals folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- With a read-only script `code`, a cache whose BIP143 midstate holds the
Lean sub-hashes, a represented transaction, the initialized `LittleEndian`
and `errSigHashInputIndex` variables and a non-negative index,
`calcWitnessSignatureHashRaw` returns the Lean `witnessV0` digest of
`witnessScriptCode code` (as a fresh slice) and `nil` when the index names an
input, and the `errSigHashInputIndex` value otherwise. -/
theorem wpCalcWitnessSignatureHashRaw
    [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
      txscript.v2.calcWitnessSignatureHashRaw.impl]
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    (K : SighashContracts GF) (sub : GoSlice) (code : List w8) (sh : Loc) (hashType : w32)
    (m : Loc) (tx : Tx) (idx amt : w64) (le : encoding.binary.littleEndian) (errIdx : GoInterface)
    (hidx : 0 ≤ sint.Z idx) :
    {{ (sub ↦*□ code ∗ sigHashesV0 sh tx.body ∗ ownMsgTx m tx ∗
        globalAddr encoding.binary.LittleEndian ↦□ le ∗
        globalAddr txscript.v2.errSigHashInputIndex ↦□ errIdx : IProp GF) }}
      (App (App (App (App (App (App (Val #(functions txscript.v2.calcWitnessSignatureHashRaw []))
        (Val #sub)) (Val #sh)) (Val #hashType)) (Val #m)) (Val #idx)) (Val #amt))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err);
        if (sint.Z idx).toNat < tx.body.inputs.val.length then
          ⌜err = interface.nil⌝ ∗
            r ↦* ofU8 (Script.Sighash.witnessV0 (witnessScriptCode code) (UInt64.ofBitVec amt) tx
              (sint.Z idx).toNat (UInt32.ofBitVec hashType)).bytes
        else ⌜err = errIdx⌝ }} := by
  wp_start as ⟨#Hsub, Hsh, Htx, #Hle, #Herr⟩
  unfold ownMsgTx sigHashesV0
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  icases Hsh with ⟨%seg, #Hseg, %Hsegv⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  ihave ⟨#HhpV0, #HhsV0, #HhoV0⟩ := SegwitSigHashMidstate_fields _ seg _ $$ Hseg
  ihave %Hlen := ownSlice_len $$ Hins
  wp_auto
  by_cases hin : (sint.Z idx).toNat < tx.body.inputs.val.length
  · have hlt : ¬ sint.Z (v.TxIn'.len - W64 1) < sint.Z idx := by
      have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
      word
    rw [decide_eq_false hlt]
    wp_auto
    have hk : (sint.Z idx).toNat < ins.length := by omega
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z idx).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z idx).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hin⟩
    obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z idx).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [Tx.length_witnesses]; exact hin)⟩
    ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
      (i := (sint.Z idx).toNat) (x := (p, inp, w))
      (by simp [List.getElem?_zip_eq_some, hp, hinp, hw]) $$ Hinputs
    unfold ownTxIn
    icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
    simp only at Hvi
    ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
    ihave ⟨#Hhash, #Hidx⟩ := OutPoint_fields _ vi.PreviousOutPoint' _ $$ Hprev
    let pre := Script.Sighash.witnessV0Preimage (witnessScriptCode code) (UInt64.ofBitVec amt)
      tx.body (sint.Z idx).toNat (UInt32.ofBitVec hashType)
    wp_apply (K.doubleHashRaw _
      (iprop(tx_ptr ↦ m ∗ hashType_ptr ↦ hashType ∗ sigHashes_ptr ↦ sh ∗ idx_ptr ↦ idx ∗
        amt_ptr ↦ amt ∗ subScript_ptr ↦ sub))
      (fun bs => iprop(⌜bs = ofU8 pre⌝))) $$ [tx hashType sigHashes idx amt subScript]
      as %bs %Hbs
    · iframe
      iintro %ii %S #Hw HS ⟨tx, hashType, sigHashes, idx, amt, subScript⟩
      wp_auto
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ w with #w
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ tx with #tx
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ hashType with #hashType
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ sigHashes with #sigHashes
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ idx with #idx
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ amt with #amt
      imod (typedPointsto_dfractional _ _).dfractional_persist _ $$ subScript with #subScript
      rw [show zero_val (GoArray w8 8) = array.mk 8 (List.replicate 8 (W8 0)) from rfl]
      ihave Hsc := slice_array (GF := GF) scratch_ptr 8 _ (by decide) $$ scratch
      rw [slice_full_array]
      wp_apply (wpPutUint32 le (slice.mk scratch_ptr (W64 8) (W64 8))
        ((List.replicate 8 (W8 0)).take 4) ((List.replicate 8 (W8 0)).drop 4) v.Version'
        rfl) $$ [Hsc] as Hsc
      · rw [List.take_append_drop]; iframe Hle Hsc
      wp_apply (writeSpec_prefix ii S [] scratch_ptr
        (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++ (List.replicate 8 (W8 0)).drop 4)
        4 8 ⟨by decide, by decide⟩ (by simp; rfl) (by decide)) $$ [HS Hsc] as ⟨HS, Hsc⟩
      · iframe Hw HS Hsc
      rw [show zero_val (GoArray w8 32) = array.mk 32 (List.replicate 32 (W8 0)) from rfl]
      ihave Hz := slice_array (GF := GF) zeroHash_ptr 32 _ (by decide) $$ zeroHash
      have hzero : List.replicate 32 (W8 0) = ofU8 Script.Sighash.zeroHash := rfl
      wp_join (iprop(S ([] ++ List.take 4 (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
          List.drop 4 (List.replicate 8 (W8 0))) ++
          ofU8 (Script.Sighash.hashPrevouts (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType))) ∗
          slice.mk zeroHash_ptr (W64 32) (W64 32) ↦* List.replicate 32 (W8 0)))
        with [HS Hz] as ⟨HS, Hz⟩
      · have hhp : seg.HashPrevOutsV0'.arr.length = 32 := by
          rw [Hsegv.1]; simp [ofU8, Sha256.sha256d_length]
        ihave #Hhp := slice_array_dq (GF := GF) _ 32 seg.HashPrevOutsV0' DFrac.discard
          (by omega) $$ HhpV0
        rw [slice_full_array]
        wp_apply (writeSpec_write ii S _ _ DFrac.discard _) $$ [HS] as ⟨HS, -⟩
        · iframe Hw HS; iexact Hhp
        simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashPrevouts,
          anyoneCanPay_ofBitVec, decide_eq_true Hif, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, ← Hsegv.1]
        wp_join_done
      · rw [slice_full_array]
        wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
        · iframe Hw HS Hz
        simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashPrevouts,
          anyoneCanPay_ofBitVec, decide_eq_false Hif, Bool.not_false, ↓reduceIte, ← hzero]
        wp_join_done
      simp only [txscript.v2.sigHashMask, txscript.v2.SigHashSingle, txscript.v2.SigHashNone]
      have hhs : seg.HashSequenceV0'.arr.length = 32 := by
        rw [Hsegv.2.1]; simp [ofU8, Sha256.sha256d_length]
      ihave #Hhsq := slice_array_dq (GF := GF) _ 32 seg.HashSequenceV0' DFrac.discard
        (by omega) $$ HhsV0
      wp_join (iprop(S ([] ++ List.take 4 (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
          List.drop 4 (List.replicate 8 (W8 0))) ++
          ofU8 (Script.Sighash.hashPrevouts (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType)) ++
          ofU8 (Script.Sighash.hashSequence (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType))) ∗
          slice.mk zeroHash_ptr (W64 32) (W64 32) ↦* List.replicate 32 (W8 0)))
        at next with [HS Hz] as ⟨HS, Hz⟩
      · by_cases hacp : hashType &&& W32 128 = W32 0
        · rw [decide_eq_true hacp]
          wp_auto
          by_cases hs : hashType &&& W32 31 = W32 3
          · simp only [decide_eq_true hs, Bool.not_true]
            wp_auto
            rw [slice_full_array]
            wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
            · iframe Hw HS Hz
            simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashSequence,
              anyoneCanPay_ofBitVec, isSingle_ofBitVec, decide_eq_true hacp, decide_eq_true hs,
              Bool.not_true, Bool.false_or, Bool.true_or, ↓reduceIte, ← hzero]
            wp_join_done
          · simp only [decide_eq_false hs, Bool.not_false]
            wp_auto
            by_cases hn : hashType &&& W32 31 = W32 2
            · simp only [decide_eq_true hn, Bool.not_true]
              wp_auto
              rw [slice_full_array]
              wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
              · iframe Hw HS Hz
              simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashSequence,
                anyoneCanPay_ofBitVec, isSingle_ofBitVec, isNone_ofBitVec, decide_eq_true hacp,
                decide_eq_false hs, decide_eq_true hn,
                Bool.not_true, Bool.false_or, Bool.or_true, ↓reduceIte, ← hzero]
              wp_join_done
            · simp only [decide_eq_false hn, Bool.not_false]
              wp_auto
              rw [slice_full_array]
              wp_apply (writeSpec_write ii S _ _ DFrac.discard _) $$ [HS] as ⟨HS, -⟩
              · iframe Hw HS; iexact Hhsq
              simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashSequence,
                anyoneCanPay_ofBitVec, isSingle_ofBitVec, isNone_ofBitVec, decide_eq_true hacp,
                decide_eq_false hs, decide_eq_false hn,
                Bool.not_true, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                ← Hsegv.2.1]
              wp_join_done
        · rw [decide_eq_false hacp]
          wp_auto
          rw [slice_full_array]
          wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
          · iframe Hw HS Hz
          simp only [show (4 : Int).toNat = 4 from rfl, Script.Sighash.hashSequence,
            anyoneCanPay_ofBitVec, decide_eq_false hacp, Bool.not_false, Bool.true_or,
            ↓reduceIte, ← hzero]
          wp_join_done
      have hidx' : sint.Z idx < sint.Z v.TxIn'.len := by
        have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
        word
      rw [ite_eq_left ⟨hidx, hidx'⟩]
      wp_apply wp_load_slice_index v.TxIn' (sint.Z idx) ins DFrac.discard p hidx $$ [] as -
      · iframe Hins; ipureintro; exact hp
      have hhl : vi.PreviousOutPoint'.Hash'.arr.length = 32 := by
        rw [Hvi.1.1]; simp [ofU8, inp.prevout.txid.property]
      ihave #Hhs := slice_array_dq (GF := GF) _ 32 vi.PreviousOutPoint'.Hash' DFrac.discard
        (by omega) $$ Hhash
      rw [slice_full_array]
      wp_apply (writeSpec_write ii S _ _ DFrac.discard _) $$ [HS] as ⟨HS, -⟩
      · iframe Hw HS; iexact Hhs
      rw [show zero_val (GoArray w8 4) = array.mk 4 (List.replicate 4 (W8 0)) from rfl]
      ihave Hbi := slice_array (GF := GF) bIndex_ptr 4 _ (by decide) $$ bIndex
      rw [slice_full_array]
      wp_apply (wpPutUint32 le (slice.mk bIndex_ptr (W64 4) (W64 4)) (List.replicate 4 (W8 0)) []
        vi.PreviousOutPoint'.Index' rfl) $$ [Hbi] as Hbi
      · rw [List.append_nil]; iframe Hle Hbi
      rw [List.append_nil, slice_full_array]
      wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hbi] as ⟨HS, -⟩
      · iframe Hw HS Hbi
      wp_apply (K.isWitnessPubKeyHashScript sub code DFrac.discard) $$ [] as -
      · iexact Hsub
      generalize hb : isP2WPKHProgram code = b
      wp_join (iprop(S ([] ++ List.take 4 (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
          List.drop 4 (List.replicate 8 (W8 0))) ++
          ofU8 (Script.Sighash.hashPrevouts (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType)) ++
          ofU8 (Script.Sighash.hashSequence (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType)) ++
          vi.PreviousOutPoint'.Hash'.arr ++
          ofU8 (Codec.encode (UInt32.ofBitVec vi.PreviousOutPoint'.Index')) ++
          ofU8 (Script.Sighash.serializeScriptCode (witnessScriptCode code)))))
        with [HS] as HS
      · wp_apply (wpWriteVarBytes K ii S _ (W32 0) sub code DFrac.discard) $$ [HS] as ⟨HS, -⟩
        · iframe Hw HS; iexact Hsub
        rw [serializeScriptCode_not_p2wpkh code hb]
        wp_join_done
      · simp only [txscript.v2.OP_DUP, txscript.v2.OP_HASH160, txscript.v2.OP_DATA_20,
          txscript.v2.OP_EQUALVERIFY, txscript.v2.OP_CHECKSIG]
        lit_write (W8 25)
        lit_write (W8 118)
        lit_write (W8 169)
        lit_write (W8 20)
        wp_apply (K.extractWitnessPubKeyHash sub code hb) $$ [] as %r #Hr
        · iexact Hsub
        wp_apply (writeSpec_write ii S _ r DFrac.discard _) $$ [HS] as ⟨HS, -⟩
        · iframe Hw HS; iexact Hr
        lit_write (W8 136)
        lit_write (W8 172)
        rw [ofU8_serializeScriptCode_p2wpkh code hb]
        simp only [List.append_assoc]
        wp_join_done
      rw [slice_full_array]
      wp_apply (wpPutUint64 le (slice.mk scratch_ptr (W64 8) (W64 8))
        (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++ (List.replicate 8 (W8 0)).drop 4) []
        amt (by simp only [List.length_append, length_ofU8_encode_uint32, List.length_drop,
          List.length_replicate])) $$ [Hsc] as Hsc
      · rw [List.append_nil]; iframe Hle Hsc
      rw [List.append_nil]
      wp_apply (writeSpec_prefix ii S _ scratch_ptr (ofU8 (Codec.encode (UInt64.ofBitVec amt)))
        8 8 ⟨by decide, by decide⟩ (by simp only [length_ofU8_encode_uint64]; rfl) (by decide))
        $$ [HS Hsc] as ⟨HS, Hsc⟩
      · iframe Hw HS Hsc
      wp_auto
      rw [slice_full_array]
      wp_apply (wpPutUint32 le (slice.mk scratch_ptr (W64 8) (W64 8))
        ((ofU8 (Codec.encode (UInt64.ofBitVec amt))).take 4)
        ((ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4) vi.Sequence'
        (by simp only [List.length_take, length_ofU8_encode_uint64]; rfl)) $$ [Hsc] as Hsc
      · rw [List.take_append_drop]; iframe Hle Hsc
      wp_apply (writeSpec_prefix ii S _ scratch_ptr
        (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++
          (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4)
        4 8 ⟨by decide, by decide⟩
        (by simp only [List.length_append, length_ofU8_encode_uint32, List.length_drop, length_ofU8_encode_uint64]; rfl) (by decide)) $$ [HS Hsc] as ⟨HS, Hsc⟩
      · iframe Hw HS Hsc
      have hho : seg.HashOutputsV0'.arr.length = 32 := by
        rw [Hsegv.2.2]; simp [ofU8, Sha256.sha256d_length]
      ihave #Hhoq := slice_array_dq (GF := GF) _ 32 seg.HashOutputsV0' DFrac.discard
        (by omega) $$ HhoV0
      wp_join (iprop(S ([] ++ List.take 4 (ofU8 (Codec.encode (UInt32.ofBitVec v.Version')) ++
          List.drop 4 (List.replicate 8 (W8 0))) ++
          ofU8 (Script.Sighash.hashPrevouts (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType)) ++
          ofU8 (Script.Sighash.hashSequence (Script.Sighash.inputCommitments tx.body)
            (UInt32.ofBitVec hashType)) ++
          vi.PreviousOutPoint'.Hash'.arr ++
          ofU8 (Codec.encode (UInt32.ofBitVec vi.PreviousOutPoint'.Index')) ++
          ofU8 (Script.Sighash.serializeScriptCode (witnessScriptCode code)) ++
          List.take (Int.toNat 8) (ofU8 (Codec.encode (UInt64.ofBitVec amt))) ++
          List.take (Int.toNat 4) (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++
            List.drop 4 (ofU8 (Codec.encode (UInt64.ofBitVec amt)))) ++
          ofU8 (Script.Sighash.hashOutputs tx.body.outputs.val (sint.Z idx).toNat
            (UInt32.ofBitVec hashType))) ∗
          slice.mk zeroHash_ptr (W64 32) (W64 32) ↦* List.replicate 32 (W8 0)))
        at next with [HS Hz] as ⟨HS, Hz⟩
      · by_cases hs : hashType &&& W32 31 = W32 3
        · simp only [decide_eq_true hs, Bool.not_true]
          wp_auto
          rw [decide_eq_true hs]
          wp_auto
          ihave %HlenO := ownSlice_len $$ Houts
          by_cases hout : sint.Z idx < sint.Z v.TxOut'.len
          · rw [decide_eq_true hout]
            wp_auto
            have hko : (sint.Z idx).toNat < outs.length := by word
            obtain ⟨q, hq⟩ : ∃ q, outs[(sint.Z idx).toNat]? = some q :=
              ⟨_, List.getElem?_eq_getElem hko⟩
            obtain ⟨o, ho⟩ : ∃ o, tx.body.outputs.val[(sint.Z idx).toNat]? = some o :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            ihave #Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxOut (GF := GF) x.1 x.2))
              (i := (sint.Z idx).toNat) (x := (q, o))
              (by simp [List.getElem?_zip_eq_some, hq, ho]) $$ Houtputs
            wp_apply (K.doubleHashRaw _ (iprop(True))
              (fun bs => iprop(⌜bs = ofU8 (Codec.encode o)⌝))) $$ [] as %bs2 %Hbs2
            · isplitl []
              · itrivial
              iintro %ii2 %S2 #Hw2 HS2 -
              wp_auto
              rw [ite_eq_left ⟨hidx, hout⟩]
              wp_apply wp_load_slice_index v.TxOut' (sint.Z idx) outs DFrac.discard q hidx $$ []
                as -
              · iframe Houts; ipureintro; exact hq
              wp_apply (wpWriteTxOut K ii2 S2 [] (W32 0) (W32 0) q o DFrac.discard) $$ [HS2]
                as ⟨HS2, -⟩
              · rw [show txOutAt (GF := GF) DFrac.discard q o = ownTxOut q o from rfl]
                iframe; iframe Hw2; iexact Ho
              iexists _, _
              iframe
              ipureintro
              exact ⟨rfl, rfl⟩
            ihave Hh := slice_array (GF := GF) h_ptr 32 _ (by simp [Sha256.sha256d_length]) $$ h
            rw [slice_full_array]
            wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hh] as ⟨HS, -⟩
            · iframe Hw HS Hh
            simp only [Script.Sighash.hashOutputs, isSingle_ofBitVec, decide_eq_true hs,
              ↓reduceIte, ho, Hbs2, toU8_ofU8]
            wp_join_done
          · rw [decide_eq_false hout]
            wp_auto
            have hnone : tx.body.outputs.val[(sint.Z idx).toNat]? = none :=
              List.getElem?_eq_none (by word)
            rw [slice_full_array]
            wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
            · iframe Hw HS Hz
            simp only [Script.Sighash.hashOutputs, isSingle_ofBitVec, decide_eq_true hs, hnone,
              ↓reduceIte, ← hzero]
            wp_join_done
        · simp only [decide_eq_false hs, Bool.not_false]
          wp_auto
          by_cases hn : hashType &&& W32 31 = W32 2
          · simp only [decide_eq_true hn, Bool.not_true]
            wp_auto
            simp only [decide_eq_false hs]
            wp_auto
            rw [slice_full_array]
            wp_apply (writeSpec_write ii S _ _ (DFrac.own 1) _) $$ [HS Hz] as ⟨HS, Hz⟩
            · iframe Hw HS Hz
            simp only [Script.Sighash.hashOutputs, isSingle_ofBitVec, isNone_ofBitVec, decide_eq_false hs, decide_eq_true hn,
              Bool.false_eq_true,
              ↓reduceIte, ← hzero]
            wp_join_done
          · simp only [decide_eq_false hn, Bool.not_false]
            wp_auto
            rw [slice_full_array]
            wp_apply (writeSpec_write ii S _ _ DFrac.discard _) $$ [HS] as ⟨HS, -⟩
            · iframe Hw HS; iexact Hhoq
            simp only [Script.Sighash.hashOutputs, isSingle_ofBitVec, isNone_ofBitVec,
              decide_eq_false hs, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte,
              ← Hsegv.2.2]
            wp_join_done
      have hcur : ∀ (a : UInt32) (b : List w8), b.length = 8 →
          (ofU8 (Codec.encode a) ++ b.drop 4 : List w8).length = 8 := by
        intro a b hb
        simp only [List.length_append, length_ofU8_encode_uint32, List.length_drop, hb]
      have hc1 := hcur (UInt32.ofBitVec vi.Sequence') _ (length_ofU8_encode_uint64 (UInt64.ofBitVec amt))
      have hc2 := hcur (UInt32.ofBitVec v.LockTime') _ hc1
      have hlen8 : ∀ (a : UInt32) (b : List w8), b.length = 8 →
          (ofU8 (Codec.encode a) ++ b.drop 4 : List w8).length = (8 : Int) := by
        intro a b hb
        simp only [List.length_append, length_ofU8_encode_uint32, List.length_drop, hb]; rfl
      have hlen4 : ∀ (b : List w8), b.length = 8 → (b.take 4).length = 4 := by
        intro b hb; simp [hb]
      rw [slice_full_array]
      wp_apply (wpPutUint32 le (slice.mk scratch_ptr (W64 8) (W64 8))
        ((ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).take 4)
        ((ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).drop 4) v.LockTime'
        (hlen4 _ (by first | exact hc1 | exact hc2))) $$ [Hsc] as Hsc
      · rw [List.take_append_drop]; iframe Hle Hsc
      wp_apply (writeSpec_prefix ii S _ scratch_ptr
        (ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime')) ++ (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).drop 4)
        4 8 ⟨by decide, by decide⟩ (hlen8 _ _ (by first | exact hc1 | exact hc2)) (by decide)) $$ [HS Hsc] as ⟨HS, Hsc⟩
      · iframe Hw HS Hsc
      rw [slice_full_array]
      wp_apply (wpPutUint32 le (slice.mk scratch_ptr (W64 8) (W64 8))
        ((ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime')) ++ (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).drop 4).take 4)
        ((ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime')) ++ (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).drop 4).drop 4) hashType
        (hlen4 _ (by first | exact hc1 | exact hc2))) $$ [Hsc] as Hsc
      · rw [List.take_append_drop]; iframe Hle Hsc
      wp_apply (writeSpec_prefix ii S _ scratch_ptr
        (ofU8 (Codec.encode (UInt32.ofBitVec hashType)) ++ (ofU8 (Codec.encode (UInt32.ofBitVec v.LockTime')) ++ (ofU8 (Codec.encode (UInt32.ofBitVec vi.Sequence')) ++ (ofU8 (Codec.encode (UInt64.ofBitVec amt))).drop 4).drop 4).drop 4)
        4 8 ⟨by decide, by decide⟩ (hlen8 _ _ (by first | exact hc1 | exact hc2)) (by decide)) $$ [HS Hsc] as ⟨HS, Hsc⟩
      · iframe Hw HS Hsc
      iexists _, _
      iframe
      ipureintro
      refine ⟨rfl, ?_⟩
      show _ = ofU8 (Script.Sighash.witnessV0Preimage (witnessScriptCode code)
        (UInt64.ofBitVec amt) tx.body (sint.Z idx).toNat (UInt32.ofBitVec hashType))
      rw [Script.Sighash.witnessV0Preimage_eq _ _ _ _ hinp]
      simp only [show (4 : Int).toNat = 4 from rfl, show (8 : Int).toNat = 8 from rfl,
        take_append_of_length_eq _ _ (length_ofU8_encode_uint32 _),
        List.take_of_length_le (le_of_eq (length_ofU8_encode_uint64 _)), List.nil_append,
        Hvi.1.1, Hvi.1.2, Hvi.2, Hrel.1, Hrel.2.1, encode_outPoint, ofU8, List.map_append,
        List.append_assoc]
      done
    ihave Hr := slice_array (GF := GF) sigHashBytes_ptr 32 _ (by simp [Sha256.sha256d_length]) $$
      sigHashBytes
    rw [slice_full_array]
    iapply HΦ
    rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
    isplitr
    · ipureintro; rfl
    rw [Script.Sighash.witnessV0_eq_digest _ _ _ _ hin, Hbs, toU8_ofU8]
    simp only [Script.Sighash.digest, Hash256.bytes]
    iexact Hr
  · have hlt : sint.Z (v.TxIn'.len - W64 1) < sint.Z idx := by
      have : ins.length = tx.body.inputs.val.length := Hrel.2.2.1
      word
    rw [decide_eq_true hlt]
    wp_auto
    iapply HΦ
    rw [ite_eq_right_iff.mpr (fun h => absurd h hin)]
    ipureintro; rfl

end
end
end TxscriptSighash
end Perennial
