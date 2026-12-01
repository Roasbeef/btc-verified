import Txscript.Sighash.StdWire
import Txscript.Sighash.LegacyBody

/-!
  # `MsgTx.SerializeNoWitness`, from the translated bodies

  The legacy sighash serializes its modified copy of the transaction with
  `txCopy.SerializeNoWitness(w)`, which is `msg.BtcEncode(w, 0,
  BaseEncoding)` (`wire/v2` v2.0.0, `msgtx.go`): `BtcEncode` borrows an
  8-byte scratch slice from the free list, defers its return and calls
  `btcEncode`, which writes the version, the CompactSize input count, each
  input (`writeTxInBuf`: outpoint, CompactSize-prefixed `SignatureScript`,
  sequence), the output count, each output (`WriteTxOutBuf`) and the lock
  time; the witness branch is not taken, since `BaseEncoding` (`1`) is not
  `WitnessEncoding` (`2`). `generate_txscript.py` translates `BtcEncode`,
  `btcEncode`, `writeTxInBuf`, `MessageEncoding` and the two encoding
  constants (`WIRE_DECLS`); this module proves the method against the Lean
  transaction codec (`Codec.encode` of the `TxBody`), with the workers of
  `StdWire.lean` and the free list's `Borrow` and `Return` contracts, given
  wire's `littleEndian` variable.

  Checked claims:
  * `list_set_self`: setting an entry to the value it holds leaves a list.
  * `encode_txBody`: a body encodes to its version, its counted inputs and
    outputs and its lock time.
  * `uint64_ofBitVec_len`: a non-negative slice length as a 64-bit word.
  * `wpWriteTxInBuf`: `writeTxInBuf` appends the input's encoding.
  * `wpBtcEncodeBase`: `btcEncode` with `BaseEncoding` appends the body's
    encoding.
  * `serializeNoWitnessContract_of`: `SerializeNoWitnessContract` holds,
    given the free list's contracts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]
variable [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
variable [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
variable [FuncUnfold wire.v2.writeOutPointBuf [] wire.v2.writeOutPointBuf.impl]
variable [FuncUnfold wire.v2.WriteTxOutBuf [] wire.v2.WriteTxOutBuf.impl]
variable [FuncUnfold wire.v2.writeTxInBuf [] wire.v2.writeTxInBuf.impl]
variable [wire.v2.MessageEncoding.TypeAssumptions]

/-- Setting an entry of a list to the value it holds leaves the list. -/
theorem list_set_self {α : Type} (l : List α) (i : Nat) (x : α) (h : l[i]? = some x) :
    l.set i x = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · subst_vars
    obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.1 h
    simp [hlt, hx]
  · rfl

/-- A transaction body encodes to its version, its CompactSize-counted
inputs, its CompactSize-counted outputs and its lock time. -/
theorem encode_txBody (b : _root_.BtcLean.TxBody) :
    Codec.encode b = Codec.encode b.version ++
      (CompactSize.encode (UInt64.ofNat b.inputs.val.length) ++ encodeElems b.inputs.val) ++
      (CompactSize.encode (UInt64.ofNat b.outputs.val.length) ++ encodeElems b.outputs.val) ++
      Codec.encode b.lockTime := by
  change Codec.encode b.version ++ (encodeCountedList b.inputs ++
    (encodeCountedList b.outputs ++ Codec.encode b.lockTime)) = _
  simp [encodeCountedList, List.append_assoc]

/-- The length of a slice whose length field is non-negative, as an
unsigned 64-bit word, is the natural number `n` it holds. -/
theorem uint64_ofBitVec_len (sl : GoSlice) (n : Nat) (h1 : n = sint.nat sl.len)
    (h2 : 0 ≤ sint.Z sl.len) : UInt64.ofBitVec sl.len = UInt64.ofNat n := by
  apply UInt64.toBitVec_inj.mp
  have h : (sint.Z sl.len).toNat = sl.len.toNat := by
    simp only [sint.Z] at h2 ⊢
    rw [BitVec.toInt_eq_toNat_cond] at h2 ⊢
    split <;> omega
  subst h1
  simp only [sint.nat, h]
  apply BitVec.eq_of_toNat_eq
  simp

/-- Discharge the bounds check of a constant reslice `buf[low:high]` of an
8-byte scratch slice (as `StdWire.lean`). -/
local macro "slice_if" hcap:term : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      have := $hcap
      simp (disch := decide) only [sint_W64_lit']
      omega⟩)]))

/-- With the variable `wire.littleEndian` initialised, `writeTxInBuf(w, pver,
version, ti, buf)` on an input as the witness-free serialization reads it
and an 8-byte scratch `buf` appends the input's encoding (outpoint,
CompactSize-prefixed `scriptSig`, sequence) and returns `nil`. -/
theorem wpWriteTxInBuf (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF))
    (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver ver : w32)
    (p : Loc) (input : _root_.BtcLean.TxIn) (q : DFrac) (buf : GoSlice) (scratch : List w8)
    (hs : scratch.length = 8) :
    {{ writeSpec GF ii S ∗ S bs ∗ txInBodyAt (GF := GF) q p input ∗ buf ↦* scratch }}
      (App (App (App (App (App (Val #(functions wire.v2.writeTxInBuf []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #ver)) (Val #p)) (Val #buf))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode input)) ∗
        txInBodyAt (GF := GF) q p input ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }} := by
  wp_start as ⟨#Hw, HS, Hti, Hb⟩
  ihave #Hle := hle
  unfold txInBodyAt
  icases Hti with ⟨%v, Hp, #Hsig, %Hrel⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  obtain ⟨op, sig, wit, sq⟩ := v
  obtain ⟨hop, hsq⟩ := Hrel
  simp only at hop hsq ⊢
  iStructNamed Hp
  wp_auto
  wp_apply (writeOutPointBufContract_of le hle ii S bs pver ver _ op input.prevout q buf scratch
    hs hop) $$ [HS PreviousOutPoint Hb] as ⟨HS, Hop, %scratch₁, Hb, %hs₁⟩
  · iframe Hw HS PreviousOutPoint Hb
  wp_apply (writeVarBytesBufContract_of le hle ii S _ pver sig _ DFrac.discard buf scratch₁ hs₁)
    $$ [HS Hb] as ⟨HS, -, %scratch₂, Hb, %hs₂⟩
  · iframe Hw HS Hsig Hb
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, scratch₂ = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match scratch₂, hs₂ with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have hl8 : sint.Z buf.len = 8 := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons, List.length_nil] at h1; word
  have hcap : 8 ≤ sint.Z buf.cap := by omega
  slice_if hcap
  icases (ownSlice_split_all (W64 4) buf (DFrac.own 1) _ ⟨by decide, by rw [hl8]; decide⟩).1
    $$ Hb with ⟨H1, H2⟩
  wp_auto
  have n4 : sint.nat (W64 4) = 4 := by decide
  simp only [n4, List.take, List.drop]
  wp_apply (wpPutUint32At _ le _ [a0, a1, a2, a3] [] sq rfl) $$ [H1] as H1
  · iframe Hle; iExactEq H1; simp
  ihave Hb := (ownSlice_split_all (W64 4) buf (DFrac.own 1)
    (ofU8 (Codec.encode (UInt32.ofBitVec sq)) ++ [a4, a5, a6, a7])
    ⟨by decide, by rw [hl8]; decide⟩).2 $$ [H1 H2]
  · simp only [n4, List.append_nil]
    rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8]),
      List.drop_left' (by simp [Codec.encode, encodeBitVecLE, ofU8])]
    iframe
  slice_if hcap
  wp_auto
  wp_apply (writeSpec_slicePrefix ii S _ buf _ (W64 4) ⟨by decide, by rw [hl8]; decide⟩)
    $$ [HS Hb] as ⟨HS, Hb⟩
  · iframe Hw HS Hb
  wp_auto
  iapply HΦ
  isplitl [HS]
  · iExactEq HS
    rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8]), encode_txIn,
      ← Script.Sighash.serializeScriptCode_eq_encode, TxscriptCrypto.toU8_ofU8, hsq]
    simp [ofU8, List.append_assoc]
  isplitl [Hop SignatureScript Witness Sequence]
  · iexists ⟨op, sig, wit, sq⟩
    iframe Hsig
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · ipureintro; exact ⟨hop, hsq⟩
  · iexists _
    iframe Hb
    ipureintro; simp [Codec.encode, encodeBitVecLE]


/-- With the variable `wire.littleEndian` initialised,
`msg.btcEncode(w, pver, BaseEncoding, buf)` on a body as the witness-free
serialization reads it and an 8-byte scratch `buf` appends the body's
`Codec` encoding (version, counted inputs, counted outputs, lock time) and
returns `nil`. -/
theorem wpBtcEncodeBase (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF))
    (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver : w32)
    (m : Loc) (body : _root_.BtcLean.TxBody) (q : DFrac) (buf : GoSlice) (scratch : List w8)
    (hs : scratch.length = 8) :
    {{ writeSpec GF ii S ∗ S bs ∗ msgTxBodyAt (GF := GF) q m body ∗ buf ↦* scratch }}
      (App (App (App (App (Val (m @!! go.GoType.PointerType wire.v2.MsgTx.ty @!! go!"btcEncode"))
        (Val #(interface.ok ii))) (Val #pver)) (Val wire.v2.BaseEncoding)) (Val #buf))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode body)) ∗
        msgTxBodyAt (GF := GF) q m body ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }} := by
  wp_start as ⟨#Hw, HS, Hm, Hb⟩
  ihave #Hle := hle
  unfold msgTxBodyAt
  icases Hm with ⟨%v, %ins, %outs, Hm, Hins, Houts, %Hrel, Hinputs, Houtputs⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hm
  obtain ⟨ver, txin, txout, lock⟩ := v
  simp only at Hrel ⊢
  icases MsgTx_fields m _ _ $$ Hm with ⟨Version, TxIn, TxOut, LockTime⟩
  simp only [wire.v2.BaseEncoding, wire.v2.WitnessEncoding]
  wp_auto
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, scratch = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match scratch, hs with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have hl8 : sint.Z buf.len = 8 := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons, List.length_nil] at h1; word
  have hcap : 8 ≤ sint.Z buf.cap := by omega
  slice_if hcap
  icases (ownSlice_split_all (W64 4) buf (DFrac.own 1) _ ⟨by decide, by rw [hl8]; decide⟩).1
    $$ Hb with ⟨H1, H2⟩
  wp_auto
  have n4 : sint.nat (W64 4) = 4 := by decide
  simp only [n4, List.take, List.drop]
  wp_apply (wpPutUint32At _ le _ [a0, a1, a2, a3] [] ver rfl) $$ [H1] as H1
  · iframe Hle; iExactEq H1; simp
  ihave Hb := (ownSlice_split_all (W64 4) buf (DFrac.own 1)
    (ofU8 (Codec.encode (UInt32.ofBitVec ver)) ++ [a4, a5, a6, a7])
    ⟨by decide, by rw [hl8]; decide⟩).2 $$ [H1 H2]
  · simp only [n4, List.append_nil]
    rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8]),
      List.drop_left' (by simp [Codec.encode, encodeBitVecLE, ofU8])]
    iframe
  slice_if hcap
  wp_auto
  wp_apply (writeSpec_slicePrefix ii S _ buf _ (W64 4) ⟨by decide, by rw [hl8]; decide⟩)
    $$ [HS Hb] as ⟨HS, Hb⟩
  · iframe Hw HS Hb
  rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8])]
  wp_auto
  wp_apply (wpWriteVarIntBuf le ii S _ pver txin.len buf
      (ofU8 (Codec.encode (UInt32.ofBitVec ver)) ++ [a4, a5, a6, a7])
      (by simp [Codec.encode, encodeBitVecLE, ofU8])) $$ [HS Hb]
    as ⟨HS, %scr₁, Hb, %hs₁⟩
  · iframe Hle Hw HS Hb
  ihave %Hlins := ownSlice_len $$ Hins
  generalize hbs1 : bs ++ ofU8 (Codec.encode (UInt32.ofBitVec ver)) ++
    ofU8 (CompactSize.encode (UInt64.ofBitVec txin.len)) = bs1
  ihave HI : iprop(∃ (n : w64) (cur : Loc) (e : GoInterface) (scr : List w8),
      "i" ∷ i_ptr ↦ n ∗ "ti" ∷ ti_ptr ↦ cur ∗ "err" ∷ err_ptr ↦ e ∗
      "HS" ∷ S (bs1 ++ ofU8 (encodeElems (body.inputs.val.take (sint.Z n).toNat))) ∗
      "Hb" ∷ buf ↦* scr ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z txin.len ∧ scr.length = 8⌝)
      $$ [i ti err HS Hb]
  · iexists _, _, _, _
    iframe i ti err Hb
    isplitl [HS]
    · iExactEq HS; simp [encodeElems]
    ipureintro
    refine ⟨by word, by word, hs₁⟩
  wp_for HI
  by_cases live : sint.Z n < sint.Z txin.len
  · rw [decide_eq_true live]
    simp only [ite_true]
    wp_auto
    have hk : (sint.Z n).toNat < ins.length := by word
    obtain ⟨p, hp⟩ : ∃ p, ins[(sint.Z n).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    have hk' : (sint.Z n).toNat < body.inputs.val.length := by omega
    obtain ⟨inp, hinp⟩ : ∃ inp, body.inputs.val[(sint.Z n).toNat]? = some inp :=
      ⟨_, List.getElem?_eq_getElem hk'⟩
    have hz : (ins.zip body.inputs.val)[(sint.Z n).toNat]? = some (p, inp) := by
      simp [List.getElem?_zip_eq_some, hp, hinp]
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index txin (sint.Z n) ins q p Hn.1 $$ [Hins] as Hins
    · iframe Hins; ipureintro; exact hp
    icases (BigSepL.bigSepL_lookup_acc hz).1 $$ Hinputs with ⟨Hti, Hrest⟩
    wp_apply (wpWriteTxInBuf le hle ii S _ pver ver p inp q buf scr Hn.2.2)
      $$ [HS Hti Hb] as ⟨HS, Hti, %scr', Hb, %hs'⟩
    · iframe Hw HS Hti Hb
    ihave Hinputs := Hrest $$ %(p, inp) Hti
    rw [list_set_self _ _ _ hz]
    wp_for_post
    iframe
    iexists _, _, _, _
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    isplitl [HS]
    · iExactEq HS
      rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
        ofU8_encodeElems_take_succ _ _ inp hinp, List.append_assoc]
    ipureintro
    refine ⟨by word, by word, hs'⟩
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    have hend : (sint.Z n).toNat = body.inputs.val.length := by word
    rw [hend, List.take_length] at *
    wp_apply (wpWriteVarIntBuf le ii S _ pver txout.len buf scr Hn.2.2) $$ [HS Hb]
      as ⟨HS, %scr₂, Hb, %hs₂⟩
    · iframe Hle Hw HS Hb
    ihave %Hlouts := ownSlice_len $$ Houts
    generalize hbs2 : bs1 ++ ofU8 (encodeElems body.inputs.val) ++
      ofU8 (CompactSize.encode (UInt64.ofBitVec txout.len)) = bs2
    ihave HI : iprop(∃ (n : w64) (cur : Loc) (e : GoInterface) (scr : List w8),
        "i" ∷ i_ptr ↦ n ∗ "Hto" ∷ to_ptr ↦ cur ∗ "err" ∷ err_ptr ↦ e ∗
        "HS" ∷ S (bs2 ++ ofU8 (encodeElems (body.outputs.val.take (sint.Z n).toNat))) ∗
        "Hb" ∷ buf ↦* scr ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z txout.len ∧ scr.length = 8⌝)
        $$ [i «to» err HS Hb]
    · iexists _, _, _, _
      iframe i «to» err Hb
      isplitl [HS]
      · iExactEq HS; simp [encodeElems]
      ipureintro
      refine ⟨by word, by word, hs₂⟩
    wp_for HI
    by_cases live : sint.Z n < sint.Z txout.len
    · rw [decide_eq_true live]
      simp only [ite_true]
      wp_auto
      have hk : (sint.Z n).toNat < outs.length := by word
      obtain ⟨p, hp⟩ : ∃ p, outs[(sint.Z n).toNat]? = some p :=
        ⟨_, List.getElem?_eq_getElem hk⟩
      have hk' : (sint.Z n).toNat < body.outputs.val.length := by omega
      obtain ⟨out, hout⟩ : ∃ out, body.outputs.val[(sint.Z n).toNat]? = some out :=
        ⟨_, List.getElem?_eq_getElem hk'⟩
      have hz : (outs.zip body.outputs.val)[(sint.Z n).toNat]? = some (p, out) := by
        simp [List.getElem?_zip_eq_some, hp, hout]
      rw [ite_eq_left ⟨Hn.1, live⟩]
      wp_apply wp_load_slice_index txout (sint.Z n) outs q p Hn.1 $$ [Houts] as Houts
      · iframe Houts; ipureintro; exact hp
      icases (BigSepL.bigSepL_lookup_acc hz).1 $$ Houtputs with ⟨Hto, Hrest⟩
      wp_apply (writeTxOutBufContract_of le hle ii S _ pver ver p out q buf scr Hn.2.2)
        $$ [HS Hto Hb] as ⟨HS, Hto, %scr', Hb, %hs'⟩
      · iframe Hw HS Hto Hb
      ihave Houtputs := Hrest $$ %(p, out) Hto
      rw [list_set_self _ _ _ hz]
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
      isplitl [HS]
      · iExactEq HS
        rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
          ofU8_encodeElems_take_succ _ _ out hout, List.append_assoc]
      ipureintro
      refine ⟨by word, by word, hs'⟩
    · rw [decide_eq_false live]
      simp only [Bool.false_eq_true, ite_false]
      wp_auto
      have hend : (sint.Z n).toNat = body.outputs.val.length := by word
      rw [hend, List.take_length] at *
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
          ∃ a0 a1 a2 a3 a4 a5 a6 a7, scr = [a0, a1, a2, a3, a4, a5, a6, a7] := by
        match scr, Hn.2.2 with
        | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
      ihave %Hlen := ownSlice_len _ _ _ $$ Hb
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
      have hl8 : sint.Z buf.len = 8 := by
        obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons, List.length_nil] at h1; word
      have hcap : 8 ≤ sint.Z buf.cap := by omega
      slice_if hcap
      icases (ownSlice_split_all (W64 4) buf (DFrac.own 1) _ ⟨by decide, by rw [hl8]; decide⟩).1
        $$ Hb with ⟨H1, H2⟩
      wp_auto
      have n4 : sint.nat (W64 4) = 4 := by decide
      simp only [n4, List.take, List.drop]
      wp_apply (wpPutUint32At _ le _ [a0, a1, a2, a3] [] lock rfl) $$ [H1] as H1
      · iframe Hle; iExactEq H1; simp
      ihave Hb := (ownSlice_split_all (W64 4) buf (DFrac.own 1)
        (ofU8 (Codec.encode (UInt32.ofBitVec lock)) ++ [a4, a5, a6, a7])
        ⟨by decide, by rw [hl8]; decide⟩).2 $$ [H1 H2]
      · simp only [n4, List.append_nil]
        rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8]),
          List.drop_left' (by simp [Codec.encode, encodeBitVecLE, ofU8])]
        iframe
      slice_if hcap
      wp_auto
      wp_apply (writeSpec_slicePrefix ii S _ buf _ (W64 4) ⟨by decide, by rw [hl8]; decide⟩)
        $$ [HS Hb] as ⟨HS, Hb⟩
      · iframe Hw HS Hb
      rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8])]
      wp_auto
      iapply HΦ
      isplitl [HS]
      · iExactEq HS
        subst hbs2 hbs1
        obtain ⟨hv, hlk, hli, hlo⟩ := Hrel
        rw [uint64_ofBitVec_len txin body.inputs.val.length (by omega) Hlins.2,
          uint64_ofBitVec_len txout body.outputs.val.length (by omega) Hlouts.2, hv, hlk,
          encode_txBody]
        simp [ofU8, List.append_assoc]
      isplitl [Version TxIn TxOut LockTime Hins Houts Hinputs Houtputs]
      · iexists ⟨ver, txin, txout, lock⟩, ins, outs
        iframe Hins Houts Hinputs Houtputs
        isplitl
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        · ipureintro; exact Hrel
      · iexists _
        iframe Hb
        ipureintro; simp [Codec.encode, encodeBitVecLE, ofU8]


/-- **`SerializeNoWitness` from its translated body.** With the variable
`wire.littleEndian` initialised and the free list's `Borrow` and `Return`
contracts, `SerializeNoWitnessContract` holds. -/
theorem serializeNoWitnessContract_of (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF))
    (borrow : BorrowContract GF) (ret : ReturnContract GF) :
    SerializeNoWitnessContract GF := by
  intro ii S bs m body q
  unfold BorrowContract at borrow
  unfold ReturnContract at ret
  wp_start as ⟨#Hw, HS, Hm⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  iapply wp_with_defer
  iintro %dfr Hdfr
  simp only [wire.v2.BaseEncoding]
  wp_auto
  wp_apply borrow as %buf %scratch ⟨Hb, %hs⟩
  wp_apply (wpBtcEncodeBase le hle ii S bs (W32 0) m body q buf scratch hs) $$ [HS Hm Hb]
    as ⟨HS, Hm, %scr, Hb, %hs'⟩
  · iframe Hw HS Hm Hb
  wp_apply (ret buf scr) $$ [Hb]
  · iexact Hb
  iapply HΦ
  iframe

end

end TxscriptSighash
end Perennial
