import Txscript.Sighash.Serialize

/-!
  # The hash-cache sub-hashes

  `hashcache.go`'s five helpers each serialize one field of every input (or
  output, or spent output) into a `bytes.Buffer` in a range loop and return
  `chainhash.HashH` (single SHA-256) of the buffer. Each triple takes a
  represented transaction (`ownMsgTx`) and, for the spent-output helpers, the
  fully resolved previous outputs (`ownPrevOuts sl (allPrevOuts spent)` with
  one spent output per input), and returns the BIP341 sub-hash of the Lean
  rule. The loop invariant is that the buffer holds the encoding of the
  prefix processed so far; the measure is the slice length minus the counter.

  Checked claims:
  * `wpCalcHashPrevOuts`: `Taproot.shaPrevouts` of the input commitments.
  * `wpCalcHashSequence`: `Taproot.shaSequences`.
  * `wpCalcHashOutputs`: `Taproot.shaOutputs` of the outputs.
  * `wpCalcHashInputAmounts`: `Taproot.shaAmounts` of the spent outputs.
  * `wpCalcHashInputScripts`: `Taproot.shaScriptPubKeys` of the spent outputs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcVerified _root_.BtcVerified.Serialize

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
variable [io.Writer.TypeAssumptions]

/-- For a represented transaction and the initialized `LittleEndian` variable,
`calcHashSequence` returns the SHA-256 of every input's sequence
(`Taproot.shaSequences`). -/
theorem wpCalcHashSequence
    [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) :
    {{ (ownMsgTx m tx ∗ globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (Val #(functions txscript.v2.calcHashSequence [])) (Val #m))
    {{ RET #(array.mk 32 (ofU8 (Script.Sighash.Taproot.shaSequences
          (Script.Sighash.inputCommitments tx.body))) : chainhash.v2.Hash); True }} := by
  wp_start as ⟨#Htx, #Hle⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hins
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  let seqs : List UInt32 := tx.body.inputs.val.map (·.sequence)
  ihave HI : iprop(∃ (n : w64) (cur : Loc) (done : List w8),
      "i" ∷ i_ptr ↦ n ∗ "Hin" ∷ in_ptr ↦ cur ∗ "Hbuf" ∷ ownBuffer GF b_ptr done ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
      "%Hdone" ∷ ⌜done = ofU8 (encodeElems (seqs.take (sint.Z n).toNat))⌝) $$ [i «in» Hbuf]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    simp [encodeElems]
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < tx.body.inputs.val.length := by omega
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [Tx.length_witnesses]; exact hk')⟩
    ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
      (i := (sint.Z n).toNat) (x := (p, inp, w)) (by simp [List.getElem?_zip_eq_some, hp, hinp, hw])
      $$ Hinputs
    unfold ownTxIn
    icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
    ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    simp only at Hvi
    ihave Hsl := slice_array (GF := GF) buf_ptr 4 (zero_val (GoArray w8 4)) (by decide) $$ buf
    rw [slice_full_array]
    wp_apply (wpPutUint32 le (slice.mk buf_ptr (W64 4) (W64 4)) (zero_val (GoArray w8 4)).arr []
      vi.Sequence' rfl) $$ [Hsl] as Hsl
    · rw [List.append_nil]; iframe Hle Hsl
    rw [List.append_nil, slice_full_array]
    wp_apply (K.bufferWrite b_ptr done (slice.mk buf_ptr (W64 4) (W64 4)) (DFrac.own 1) _)
      $$ [Hbuf Hsl] as ⟨Hbuf, -⟩
    · iframe
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hdone, advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      ofU8_encodeElems_take_succ seqs _ inp.sequence (by simp [seqs, hinp]), Hvi.2]
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    wp_apply (K.bufferBytes b_ptr done) $$ [Hbuf] as %s ⟨Hs, -⟩
    · iframe
    wp_apply (wpHashH C s done (DFrac.own 1)) $$ [Hs] as -
    · iframe
    have hend : (sint.Z n).toNat = seqs.length := by simp [seqs]; word
    rw [Hdone, encodeElems_take_length _ _ hend.symm.le, toU8_ofU8]
    have hseq : (Script.Sighash.inputCommitments tx.body).map Prod.snd = seqs := by
      simp [Script.Sighash.inputCommitments, seqs]
    rw [Script.Sighash.Taproot.shaSequences, hseq]
    iapply HΦ
    itrivial

/-- For a represented transaction and the initialized `LittleEndian` variable,
`calcHashPrevOuts` returns the SHA-256 of every input's outpoint
(`Taproot.shaPrevouts`). -/
theorem wpCalcHashPrevOuts
    [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) :
    {{ (ownMsgTx m tx ∗ globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (Val #(functions txscript.v2.calcHashPrevOuts [])) (Val #m))
    {{ RET #(array.mk 32 (ofU8 (Script.Sighash.Taproot.shaPrevouts
          (Script.Sighash.inputCommitments tx.body))) : chainhash.v2.Hash); True }} := by
  wp_start as ⟨#Htx, #Hle⟩
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hins
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  let seqs : List OutPoint := tx.body.inputs.val.map (·.prevout)
  ihave HI : iprop(∃ (n : w64) (cur : Loc) (done : List w8),
      "i" ∷ i_ptr ↦ n ∗ "Hin" ∷ in_ptr ↦ cur ∗ "Hbuf" ∷ ownBuffer GF b_ptr done ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
      "%Hdone" ∷ ⌜done = ofU8 (encodeElems (seqs.take (sint.Z n).toNat))⌝) $$ [i «in» Hbuf]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    simp [encodeElems]
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < tx.body.inputs.val.length := by omega
    obtain ⟨inp, hinp⟩ : ∃ inp, tx.body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨w, hw⟩ : ∃ w, tx.witnesses[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [Tx.length_witnesses]; exact hk')⟩
    ihave Hinp := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxIn (GF := GF) x.1 x.2.1 x.2.2))
      (i := (sint.Z n).toNat) (x := (p, inp, w)) (by simp [List.getElem?_zip_eq_some, hp, hinp, hw])
      $$ Hinputs
    unfold ownTxIn
    icases Hinp with ⟨%vi, #Hp, #Hsig, #Hwit, %Hvi⟩
    ihave ⟨#Hprev, #HsigF, #HwitF, #Hseq⟩ := TxIn_fields p vi _ $$ Hp
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    simp only at Hvi
    ihave ⟨#Hhash, #Hidx⟩ := OutPoint_fields _ vi.PreviousOutPoint' _ $$ Hprev
    have hhlen : vi.PreviousOutPoint'.Hash'.arr.length = 32 := by
      rw [Hvi.1.1]; simp [ofU8, inp.prevout.txid.property]
    ihave #Hhs := slice_array_dq (GF := GF) _ 32 vi.PreviousOutPoint'.Hash' DFrac.discard
      (by omega) $$ Hhash
    rw [slice_full_array]
    wp_apply (K.bufferWrite b_ptr done _ DFrac.discard _) $$ [Hbuf] as ⟨Hbuf, -⟩
    · iframe; iexact Hhs
    ihave Hsl := slice_array (GF := GF) buf_ptr 4 (zero_val (GoArray w8 4)) (by decide) $$ buf
    rw [slice_full_array]
    wp_apply (wpPutUint32 le (slice.mk buf_ptr (W64 4) (W64 4)) (zero_val (GoArray w8 4)).arr []
      vi.PreviousOutPoint'.Index' rfl) $$ [Hsl] as Hsl
    · rw [List.append_nil]; iframe Hle Hsl
    rw [List.append_nil, slice_full_array]
    wp_apply (K.bufferWrite b_ptr _ (slice.mk buf_ptr (W64 4) (W64 4)) (DFrac.own 1) _)
      $$ [Hbuf Hsl] as ⟨Hbuf, -⟩
    · iframe
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hdone, advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      ofU8_encodeElems_take_succ seqs _ inp.prevout (by simp [seqs, hinp]), encode_outPoint,
      Hvi.1.1, Hvi.1.2]
    simp [ofU8, List.map_append]
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    wp_apply (K.bufferBytes b_ptr done) $$ [Hbuf] as %s ⟨Hs, -⟩
    · iframe
    wp_apply (wpHashH C s done (DFrac.own 1)) $$ [Hs] as -
    · iframe
    have hend : (sint.Z n).toNat = seqs.length := by simp [seqs]; word
    rw [Hdone, encodeElems_take_length _ _ hend.symm.le, toU8_ofU8]
    have hseq : (Script.Sighash.inputCommitments tx.body).map Prod.fst = seqs := by
      simp [Script.Sighash.inputCommitments, seqs]
    rw [Script.Sighash.Taproot.shaPrevouts, hseq]
    iapply HΦ
    itrivial

/-- For a represented transaction, `calcHashOutputs` returns the SHA-256 of
every serialized output (`Taproot.shaOutputs`). -/
theorem wpCalcHashOutputs
    [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
    [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx) :
    {{ (ownMsgTx m tx : IProp GF) }}
      (App (Val #(functions txscript.v2.calcHashOutputs [])) (Val #m))
    {{ RET #(array.mk 32 (ofU8 (Script.Sighash.Taproot.shaOutputs tx.body.outputs.val)) :
          chainhash.v2.Hash); True }} := by
  wp_start as #Htx
  unfold ownMsgTx
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  ihave %Hlen := ownSlice_len $$ Houts
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  ihave #Hw := buffer_writeSpec K.bufferWrite b_ptr
  let outputs := tx.body.outputs.val
  ihave HI : iprop(∃ (n : w64) (cur : Loc) (done : List w8),
      "i" ∷ i_ptr ↦ n ∗ "Hout" ∷ out_ptr ↦ cur ∗ "Hbuf" ∷ ownBuffer GF b_ptr done ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxOut'.len⌝ ∗
      "%Hdone" ∷ ⌜done = ofU8 (encodeElems (outputs.take (sint.Z n).toNat))⌝) $$ [i out Hbuf]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    simp [encodeElems]
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxOut'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < outs.length := by word
    obtain ⟨p, hp⟩ : ∃ p, outs[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < outputs.length := by simp only [outputs]; omega
    obtain ⟨o, ho⟩ : ∃ o, outputs[(sint.Z n).toNat]? = some o :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    ihave #Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (ownTxOut (GF := GF) x.1 x.2))
      (i := (sint.Z n).toNat) (x := (p, o)) (by simp [List.getElem?_zip_eq_some, hp, ho, outputs])
      $$ Houtputs
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxOut' (sint.Z n) outs DFrac.discard p Hn.1 $$ [] as -
    · iframe Houts; ipureintro; exact hp
    wp_apply (wpWriteTxOut K ⟨go.GoType.PointerType bytes.Buffer.ty, #b_ptr⟩ (ownBuffer GF b_ptr)
      done (W32 0) (W32 0) p o DFrac.discard) $$ [Hbuf] as ⟨Hbuf, -⟩
    · rw [show txOutAt (GF := GF) DFrac.discard p o = ownTxOut p o from rfl]
      iframe; iframe Hw; iexact Ho
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hdone, advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      ofU8_encodeElems_take_succ outputs _ o ho]
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    wp_apply (K.bufferBytes b_ptr done) $$ [Hbuf] as %s ⟨Hs, -⟩
    · iframe
    wp_apply (wpHashH C s done (DFrac.own 1)) $$ [Hs] as -
    · iframe
    have hend' : outs.length ≤ (sint.Z n).toNat := by word
    have hend : outputs.length ≤ (sint.Z n).toNat := by simp only [outputs]; omega
    rw [Hdone, encodeElems_take_length _ _ hend, toU8_ofU8]
    rw [Script.Sighash.Taproot.shaOutputs]
    iapply HΦ
    itrivial

/-- For a represented transaction, fully resolved previous outputs `spent` (one
per input) and the initialized `LittleEndian` variable,
`calcHashInputAmounts` returns the SHA-256 of every spent amount
(`Taproot.shaAmounts`). -/
theorem wpCalcHashInputAmounts [encoding.binary.ByteOrder.TypeAssumptions]
    [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (le : encoding.binary.littleEndian) (sl : GoSlice) (spent : List TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) :
    {{ (ownMsgTx m tx ∗ ownPrevOuts sl (allPrevOuts spent) ∗
        globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) }}
      (App (App (Val #(functions txscript.v2.calcHashInputAmounts [])) (Val #m)) (Val #sl))
    {{ RET #(array.mk 32 (ofU8 (Script.Sighash.Taproot.shaAmounts spent)) :
          chainhash.v2.Hash); True }} := by
  wp_start as ⟨#Htx, #Hprev, #Hle⟩
  unfold ownMsgTx ownPrevOuts
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  icases Hprev with ⟨%ps, #Hps, %Hpslen, #Hpouts⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hplen := ownSlice_len $$ Hps
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  ihave #Hw := buffer_writeSpec K.bufferWrite b_ptr
  let amts : List UInt64 := spent.map TxOut.value
  ihave HI : iprop(∃ (n k : w64) (done : List w8),
      "i" ∷ i_ptr ↦ n ∗ "key" ∷ key_ptr ↦ k ∗ "Hbuf" ∷ ownBuffer GF b_ptr done ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
      "%Hdone" ∷ ⌜done = ofU8 (encodeElems (amts.take (sint.Z n).toNat))⌝) $$ [i key Hbuf]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    simp [encodeElems]
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < ps.length := by
      rw [Hpslen, allPrevOuts, List.length_map, hspent]; omega
    obtain ⟨q, hq⟩ : ∃ q, ps[(sint.Z n).toNat]? = some q := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨o, ho⟩ : ∃ o, spent[(sint.Z n).toNat]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
      (i := (sint.Z n).toNat) (x := (q, some o))
      (by simp [List.getElem?_zip_eq_some, hq, ho, allPrevOuts]) $$ Hpouts
    unfold prevOutEntry ownTxOut txOutAt
    icases Ho with ⟨%vo, #Hq, #Hpk, %Hval⟩
    ihave ⟨#HvalF, #HpkF⟩ := TxOut_fields q vo _ $$ Hq
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    have hsl : sint.Z n < sint.Z sl.len := by
      have : ps.length = ins.length := by
        rw [Hpslen, allPrevOuts, List.length_map, hspent, Hrel.2.2.1]
      word
    rw [ite_eq_left ⟨Hn.1, hsl⟩]
    wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
    · iframe Hps; ipureintro; exact hq
    wp_apply (K.binaryWrite ⟨go.GoType.PointerType bytes.Buffer.ty, #b_ptr⟩ (ownBuffer GF b_ptr)
      done le _ _ (BinaryWriteData.int64 vo.Value')) $$ [Hbuf] as Hbuf
    · iframe Hw Hbuf
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hdone, advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      ofU8_encodeElems_take_succ amts _ o.value (by simp [amts, ho]), Hval]
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    wp_apply (K.bufferBytes b_ptr done) $$ [Hbuf] as %s ⟨Hs, -⟩
    · iframe
    wp_apply (wpHashH C s done (DFrac.own 1)) $$ [Hs] as -
    · iframe
    have hend' : ins.length ≤ (sint.Z n).toNat := by word
    have hend : amts.length ≤ (sint.Z n).toNat := by
      simp only [amts, List.length_map]; omega
    rw [Hdone, encodeElems_take_length _ _ hend, toU8_ofU8]
    rw [Script.Sighash.Taproot.shaAmounts]
    iapply HΦ
    itrivial

/-- For a represented transaction and fully resolved previous outputs `spent`
(one per input), `calcHashInputScripts` returns the SHA-256 of every spent
CompactSize-prefixed `scriptPubKey` (`Taproot.shaScriptPubKeys`). -/
theorem wpCalcHashInputScripts
    [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
    [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
    (C : ScriptCryptoContracts GF) (K : SighashContracts GF) (m : Loc) (tx : Tx)
    (sl : GoSlice) (spent : List TxOut)
    (hspent : spent.length = tx.body.inputs.val.length) :
    {{ (ownMsgTx m tx ∗ ownPrevOuts sl (allPrevOuts spent) : IProp GF) }}
      (App (App (Val #(functions txscript.v2.calcHashInputScripts [])) (Val #m)) (Val #sl))
    {{ RET #(array.mk 32 (ofU8 (Script.Sighash.Taproot.shaScriptPubKeys spent)) :
          chainhash.v2.Hash); True }} := by
  wp_start as ⟨#Htx, #Hprev⟩
  unfold ownMsgTx ownPrevOuts
  icases Htx with ⟨%v, %ins, %outs, #Hm, #Hins, #Houts, %Hrel, #Hinputs, #Houtputs⟩
  icases Hprev with ⟨%ps, #Hps, %Hpslen, #Hpouts⟩
  ihave ⟨#Hver, #HtxIn, #HtxOut, #Hlock⟩ := MsgTx_fields m v _ $$ Hm
  wp_auto
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  ihave %Hlen := ownSlice_len $$ Hins
  ihave %Hplen := ownSlice_len $$ Hps
  ihave Hbuf := ownBuffer_new b_ptr $$ b
  ihave #Hw := buffer_writeSpec K.bufferWrite b_ptr
  let amts : List Script := spent.map TxOut.scriptPubKey
  ihave HI : iprop(∃ (n k : w64) (done : List w8),
      "i" ∷ i_ptr ↦ n ∗ "key" ∷ key_ptr ↦ k ∗ "Hbuf" ∷ ownBuffer GF b_ptr done ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.TxIn'.len⌝ ∗
      "%Hdone" ∷ ⌜done = ofU8 (encodeElems (amts.take (sint.Z n).toNat))⌝) $$ [i key Hbuf]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    simp [encodeElems]
  wp_for HI
  by_cases live : sint.Z n < sint.Z v.TxIn'.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < ps.length := by
      rw [Hpslen, allPrevOuts, List.length_map, hspent]; omega
    obtain ⟨q, hq⟩ : ∃ q, ps[(sint.Z n).toNat]? = some q := ⟨_, List.getElem?_eq_getElem hk'⟩
    obtain ⟨o, ho⟩ : ∃ o, spent[(sint.Z n).toNat]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave Ho := BigSepL.bigSepL_lookup (Φ := fun _ x => (prevOutEntry (GF := GF) x.1 x.2))
      (i := (sint.Z n).toNat) (x := (q, some o))
      (by simp [List.getElem?_zip_eq_some, hq, ho, allPrevOuts]) $$ Hpouts
    unfold prevOutEntry ownTxOut txOutAt
    icases Ho with ⟨%vo, #Hq, #Hpk, %Hval⟩
    ihave ⟨#HvalF, #HpkF⟩ := TxOut_fields q vo _ $$ Hq
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index v.TxIn' (sint.Z n) ins DFrac.discard p Hn.1 $$ [] as -
    · iframe Hins; ipureintro; exact hp
    have hsl : sint.Z n < sint.Z sl.len := by
      have : ps.length = ins.length := by
        rw [Hpslen, allPrevOuts, List.length_map, hspent, Hrel.2.2.1]
      word
    rw [ite_eq_left ⟨Hn.1, hsl⟩]
    wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard q Hn.1 $$ [] as -
    · iframe Hps; ipureintro; exact hq
    wp_apply (wpWriteVarBytes K ⟨go.GoType.PointerType bytes.Buffer.ty, #b_ptr⟩
      (ownBuffer GF b_ptr) done (W32 0) vo.PkScript' _ DFrac.discard) $$ [Hbuf] as ⟨Hbuf, -⟩
    · iframe Hw Hbuf; iexact Hpk
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hdone, advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
      ofU8_encodeElems_take_succ amts _ o.scriptPubKey (by simp [amts, ho]), toU8_ofU8,
      Script.Sighash.serializeScriptCode_eq_encode]
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    wp_apply (K.bufferBytes b_ptr done) $$ [Hbuf] as %s ⟨Hs, -⟩
    · iframe
    wp_apply (wpHashH C s done (DFrac.own 1)) $$ [Hs] as -
    · iframe
    have hend' : ins.length ≤ (sint.Z n).toNat := by word
    have hend : amts.length ≤ (sint.Z n).toNat := by
      simp only [amts, List.length_map]; omega
    rw [Hdone, encodeElems_take_length _ _ hend, toU8_ofU8]
    rw [Script.Sighash.Taproot.shaScriptPubKeys]
    iapply HΦ
    itrivial

end
end TxscriptSighash
end Perennial
