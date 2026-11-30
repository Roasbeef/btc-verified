import Txscript.Sighash.StdBufferGrow
import Txscript.Sighash.ContractsProved

/-!
  # `bytes.Buffer.Write`, `WriteByte` and `Bytes`, from the standard library's bodies

  The three `bytes.Buffer` fields of `SighashContracts` (`BufferWriteContract`,
  `BufferWriteByteContract`, `BufferBytesContract`) restate Perennial's
  `bytes.Buffer.Write.spec`, `WriteByte.spec` and `Bytes.spec` over the
  predicate `ownBuffer`. This module proves them from the translated bodies
  (`Perennial.Code.bytes`, built), with Perennial's proofs
  (`Perennial/Proof/bytes/Buffer__Write.lean`, `Buffer__WriteByte.lean`,
  `Buffer__Bytes.lean`, not built here) copied, and `grow` and its helpers
  from `StdBufferGrow.lean`. The only premise beyond the `TypeAssumptions`
  already in scope is the `FuncUnfold` instance of `growSlice`.
  `SighashContracts.ofStd` then builds the sighash hypothesis structure
  without the three buffer fields.

  Checked claims:
  * `bufferBytesContract_proved`: `BufferBytesContract` holds.
  * `bufferWriteContract_of`, `bufferWriteByteContract_of`: `Write` and
    `WriteByte` from the specifications of `tryGrowByReslice` and `grow`.
  * `bufferWriteContract_proved`, `bufferWriteByteContract_proved`:
    `BufferWriteContract` and `BufferWriteByteContract` hold.
  * `SighashContracts.ofStd`: the structure from the digest predicate and
    the remaining contracts of groups 2 and 3.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]

/-- `b.Bytes()` returns a slice of the unread bytes, aliasing the buffer, and
the buffer comes back with whatever the slice then holds
(`BufferBytesContract`). -/
theorem bufferBytesContract_proved : BufferBytesContract GF := by
  intro l bs
  wp_start as Hown
  unfold ownBuffer
  icases Hown with ⟨%b, %all, Hl, Hbuf, Hcap, %Hoff⟩
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hoff Hlen Hwf ⊢
  iStructNamed Hl
  wp_auto
  have Hb : 0 ≤ sint.Z off ∧ sint.Z off ≤ sint.Z bb.len ∧ sint.Z bb.len ≤ sint.Z bb.cap :=
    ⟨Hoff.1, by word, Hwf.2⟩
  simp only [Hb, _root_.and_self, ↓reduceIte]
  icases (ownSlice_split_all off bb _ _ ⟨Hoff.1, by word⟩).1 $$ Hbuf with ⟨Hbuf1, Hbuf2⟩
  wp_auto
  iapply HΦ
  rw [← Hoff.2.2]
  iframe Hbuf2
  iintro %bs' Hbuf2
  ihave %Hlen' := ownSlice_len $$ Hbuf2
  ihave Hbuf := ownSlice_combine (GF := GF) (V := w8) off bb (DFrac.own 1) _ bs' (W64 0) bb.len
      ⟨by rw [List.length_take]; word, by decide, Hoff.1, by word⟩ $$ Hbuf1 Hbuf2
  ihave Hbuf := ownSlice_trivial_slice_2 $$ Hbuf
  iexists ⟨bb, off, lr⟩, all.take (sint.nat off) ++ bs'
  iframe Hbuf Hcap
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro
  simp only [List.length_append, List.length_take]
  refine ⟨Hoff.1, by omega, ?_⟩
  rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
  simp

/-- `BufferWriteContract` holds, given the specifications of `tryGrowByReslice`
and `grow`. -/
theorem bufferWriteContract_of (wp_tryGrowByReslice : BufferTryGrowSpec (GF := GF))
    (wp_grow : BufferGrowSpec (GF := GF)) : BufferWriteContract GF := by
  intro l bs p dq d
  wp_start as ⟨Hown, Hp⟩
  unfold ownBuffer
  icases Hown with ⟨%b, %all, Hl, Hbuf, Hcap, %Hoff⟩
  ihave %Hlenp := ownSlice_len $$ Hp
  ihave %Hpb := ownSlice_bytes_len_le $$ Hp
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hoff ⊢
  iStructNamed Hl
  wp_auto
  simp only [bytes.opInvalid]
  wp_auto
  ihave Hl : l ↦ (⟨bb, off, W8 0⟩ : bytes.Buffer) $$ [buf off lastRead]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  rw [Hoff.2.2]
  wp_apply wp_tryGrowByReslice l ⟨bb, off, W8 0⟩ all p.len $$ [$Hl $Hbuf $Hcap] as %i %ok Hres
  · ipureintro; exact ⟨Hlenp.2, Hoff.1, Hoff.2.1⟩
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hres with ⟨-, Hl, Hbuf, Hcap⟩
    try wp_auto
    wp_apply wp_grow l ⟨bb, off, W8 0⟩ all p.len $$ [$Hl $Hbuf $Hcap] as %i Hg
    · ipureintro; exact ⟨Hlenp.2, Hpb, Hoff.1, Hoff.2.1⟩
    iunfold bufferGrown at Hg
    icases Hg with ⟨%b2, %all2, Hl, Hbuf, Hcap, %Hg⟩
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Hl
    ihave %Hlen2 := ownSlice_len $$ Hbuf
    ihave %Hwf2 := ownSlice_wf $$ Hbuf
    obtain ⟨bb2, off2, lr2⟩ := b2
    simp only at Hg Hlen2 Hwf2 ⊢
    iStructNamed Hl
    try wp_auto
    have Hi2 : sint.Z bb2.len = sint.Z i + sint.Z p.len := by
      have := Hg.2.2.1; rw [this] at Hlen2; have := Hlen2.1; word
    have Hb : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z bb2.len ∧ sint.Z bb2.len ≤ sint.Z bb2.cap :=
      ⟨by omega, by omega, Hwf2.2⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases (ownSlice_split_all i bb2 _ _ ⟨by omega, by omega⟩).1 $$ Hbuf with ⟨Hbuf1, Hbuf2⟩
    try wp_auto
    wp_apply wp_slice_copy_int $$ [$Hbuf2 $Hp] as %k ⟨%Hk, Hbuf2, Hp⟩
    have Hdl : (all2.drop (sint.nat i)).length = d.length := by
      rw [List.length_drop, Hg.2.2.1, ← Hlenp.1]; omega
    have hz : List.drop d.length (List.drop (sint.nat i) all2) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hz, List.append_nil, Hdl, List.take_of_length_le (l := d) (Nat.le_refl _)]
    have hil : (all2.take (sint.nat i)).length = sint.nat i := by
      rw [List.length_take]; have := Hg.2.2.1; omega
    ihave Hbuf := ownSlice_combine (GF := GF) (V := w8) i bb2 (DFrac.own 1) _ d (W64 0) bb2.len
      ⟨by rw [hil, show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero], by decide, Hb.1, Hb.2.1⟩ $$
          Hbuf1 Hbuf2
    ihave Hbuf := ownSlice_trivial_slice_2 $$ Hbuf
    have Hkd : k = W64 (d.length : Int) := by
      have hdb : (d.length : Int) ≤ 2 ^ 47 := by
        have := Hpb; unfold maxAddr at this; rw [Hlenp.1]; word
      apply BitVec.eq_of_toInt_eq; change sint.Z k = sint.Z (W64 _); rw [Hk]; word
    rw [Hkd]
    iapply HΦ
    iframe Hp
    iexists ⟨bb2, off2, lr2⟩, all2.take (sint.nat i) ++ d
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨Hg.1, by simp only [List.length_append, hil]; word, ?_⟩
    rw [List.drop_append_of_le_length (by rw [hil]; word), Hg.2.2.2]
  · simp only [↓reduceIte]
    irename Hres => Hg
    iunfold bufferGrown at Hg
    icases Hg with ⟨%b2, %all2, Hl, Hbuf, Hcap, %Hg⟩
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Hl
    ihave %Hlen2 := ownSlice_len $$ Hbuf
    ihave %Hwf2 := ownSlice_wf $$ Hbuf
    obtain ⟨bb2, off2, lr2⟩ := b2
    simp only at Hg Hlen2 Hwf2 ⊢
    iStructNamed Hl
    try wp_auto
    have Hi2 : sint.Z bb2.len = sint.Z i + sint.Z p.len := by
      have := Hg.2.2.1; rw [this] at Hlen2; have := Hlen2.1; word
    have Hb : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z bb2.len ∧ sint.Z bb2.len ≤ sint.Z bb2.cap :=
      ⟨by omega, by omega, Hwf2.2⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases (ownSlice_split_all i bb2 _ _ ⟨by omega, by omega⟩).1 $$ Hbuf with ⟨Hbuf1, Hbuf2⟩
    try wp_auto
    wp_apply wp_slice_copy_int $$ [$Hbuf2 $Hp] as %k ⟨%Hk, Hbuf2, Hp⟩
    have Hdl : (all2.drop (sint.nat i)).length = d.length := by
      rw [List.length_drop, Hg.2.2.1, ← Hlenp.1]; omega
    have hz : List.drop d.length (List.drop (sint.nat i) all2) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hz, List.append_nil, Hdl, List.take_of_length_le (l := d) (Nat.le_refl _)]
    have hil : (all2.take (sint.nat i)).length = sint.nat i := by
      rw [List.length_take]; have := Hg.2.2.1; omega
    ihave Hbuf := ownSlice_combine (GF := GF) (V := w8) i bb2 (DFrac.own 1) _ d (W64 0) bb2.len
      ⟨by rw [hil, show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero], by decide, Hb.1, Hb.2.1⟩ $$
          Hbuf1 Hbuf2
    ihave Hbuf := ownSlice_trivial_slice_2 $$ Hbuf
    have Hkd : k = W64 (d.length : Int) := by
      have hdb : (d.length : Int) ≤ 2 ^ 47 := by
        have := Hpb; unfold maxAddr at this; rw [Hlenp.1]; word
      apply BitVec.eq_of_toInt_eq; change sint.Z k = sint.Z (W64 _); rw [Hk]; word
    rw [Hkd]
    iapply HΦ
    iframe Hp
    iexists ⟨bb2, off2, lr2⟩, all2.take (sint.nat i) ++ d
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨Hg.1, by simp only [List.length_append, hil]; word, ?_⟩
    rw [List.drop_append_of_le_length (by rw [hil]; word), Hg.2.2.2]

/-- `BufferWriteByteContract` holds, given the specifications of
`tryGrowByReslice` and `grow`. -/
theorem bufferWriteByteContract_of (wp_tryGrowByReslice : BufferTryGrowSpec (GF := GF))
    (wp_grow : BufferGrowSpec (GF := GF)) : BufferWriteByteContract GF := by
  intro l bs c
  wp_start as Hown
  unfold ownBuffer
  icases Hown with ⟨%b, %all, Hl, Hbuf, Hcap, %Hoff⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hoff ⊢
  iStructNamed Hl
  wp_auto
  simp only [bytes.opInvalid]
  wp_auto
  ihave Hl : l ↦ (⟨bb, off, W8 0⟩ : bytes.Buffer) $$ [buf off lastRead]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  rw [Hoff.2.2]
  wp_apply wp_tryGrowByReslice l ⟨bb, off, W8 0⟩ all (W64 1) $$ [$Hl $Hbuf $Hcap] as %i %ok Hres
  · ipureintro; exact ⟨by decide, Hoff.1, Hoff.2.1⟩
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hres with ⟨-, Hl, Hbuf, Hcap⟩
    try wp_auto
    wp_apply wp_grow l ⟨bb, off, W8 0⟩ all (W64 1) $$ [$Hl $Hbuf $Hcap] as %i Hg
    · ipureintro; exact ⟨by decide, by unfold maxAddr; decide, Hoff.1, Hoff.2.1⟩
    iunfold bufferGrown at Hg
    icases Hg with ⟨%b2, %all2, Hl, Hbuf, Hcap, %Hg⟩
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Hl
    ihave %Hlen2 := ownSlice_len $$ Hbuf
    obtain ⟨bb2, off2, lr2⟩ := b2
    simp only at Hg Hlen2 ⊢
    iStructNamed Hl
    try wp_auto
    have Hi : 0 ≤ sint.Z i ∧ sint.Z i < all2.length := by
      have := Hg.2.2.1; constructor <;> word
    have Hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z bb2.len := by
      have := Hlen2.1; constructor <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index bb2 (sint.Z i) all2 c $$ [Hbuf] as Hbuf
    · iframe; ipureintro; exact Hi
    try wp_auto
    iapply HΦ
    iexists ⟨bb2, off2, lr2⟩, all2.set (sint.nat i) c
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    have hlen : all2.length = sint.nat i + 1 := by have := Hg.2.2.1; word
    have hset : all2.set (sint.nat i) c = all2.take (sint.nat i) ++ [c] := by
      rw [List.set_eq_take_append_cons_drop, if_pos (by omega),
        List.drop_eq_nil_of_le (by omega)]
    refine ⟨Hg.1, by rw [List.length_set]; word, ?_⟩
    rw [hset, List.drop_append_of_le_length (by simp; word), Hg.2.2.2]
  · simp only [↓reduceIte]
    irename Hres => Hg
    iunfold bufferGrown at Hg
    icases Hg with ⟨%b2, %all2, Hl, Hbuf, Hcap, %Hg⟩
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Hl
    ihave %Hlen2 := ownSlice_len $$ Hbuf
    obtain ⟨bb2, off2, lr2⟩ := b2
    simp only at Hg Hlen2 ⊢
    iStructNamed Hl
    try wp_auto
    have Hi : 0 ≤ sint.Z i ∧ sint.Z i < all2.length := by
      have := Hg.2.2.1; constructor <;> word
    have Hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z bb2.len := by
      have := Hlen2.1; constructor <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index bb2 (sint.Z i) all2 c $$ [Hbuf] as Hbuf
    · iframe; ipureintro; exact Hi
    try wp_auto
    iapply HΦ
    iexists ⟨bb2, off2, lr2⟩, all2.set (sint.nat i) c
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    have hlen : all2.length = sint.nat i + 1 := by have := Hg.2.2.1; word
    have hset : all2.set (sint.nat i) c = all2.take (sint.nat i) ++ [c] := by
      rw [List.set_eq_take_append_cons_drop, if_pos (by omega),
        List.drop_eq_nil_of_le (by omega)]
    refine ⟨Hg.1, by rw [List.length_set]; word, ?_⟩
    rw [hset, List.drop_append_of_le_length (by simp; word), Hg.2.2.2]

/-- With the body of `growSlice`, `b.Write(p)` appends `p`'s bytes to the buffer
and returns `(len(p), nil)` (`BufferWriteContract`). -/
theorem bufferWriteContract_proved [FuncUnfold bytes.growSlice [] bytes.growSlice.impl] :
    BufferWriteContract GF :=
  bufferWriteContract_of wpBufferTryGrowByReslice wpBufferGrow

/-- With the body of `growSlice`, `b.WriteByte(c)` appends `c` and returns `nil`
(`BufferWriteByteContract`). -/
theorem bufferWriteByteContract_proved [FuncUnfold bytes.growSlice [] bytes.growSlice.impl] :
    BufferWriteByteContract GF :=
  bufferWriteByteContract_of wpBufferTryGrowByReslice wpBufferGrow

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]

/-- The contracts the sighash proofs assume, with the three `bytes.Buffer`
methods proved from their bodies (as well as the three `standard.go`
script-template tests, by `SighashContracts.ofSnapshot`), given the digest
predicate and the remaining contracts of groups 2 and 3. -/
def SighashContracts.ofStd
    [FuncUnfold bytes.growSlice [] bytes.growSlice.impl]
    [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
      txscript.v2.isWitnessPubKeyHashScript.impl]
    [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
      txscript.v2.extractWitnessPubKeyHash.impl]
    [FuncUnfold txscript.v2.isWitnessTaprootScript []
      txscript.v2.isWitnessTaprootScript.impl]
    [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
      txscript.v2.extractWitnessV1KeyBytes.impl]
    (digest : GoInterfaceOk → List w8 → IProp GF)
    (sha256New : Sha256NewContract GF digest)
    (digestSumNil : DigestSumNilContract GF digest) (binaryWrite : BinaryWriteContract GF)
    (doubleHashRaw : DoubleHashRawContract GF) (borrow : BorrowContract GF)
    (ret : ReturnContract GF) (writeTxOutBuf : WriteTxOutBufContract GF)
    (writeOutPointBuf : WriteOutPointBufContract GF)
    (writeVarBytesBuf : WriteVarBytesBufContract GF)
    (serializeNoWitness : SerializeNoWitnessContract GF) :
    SighashContracts GF :=
  SighashContracts.ofSnapshot digest bufferWriteContract_proved bufferWriteByteContract_proved
    bufferBytesContract_proved sha256New digestSumNil binaryWrite doubleHashRaw borrow ret
    writeTxOutBuf writeOutPointBuf writeVarBytesBuf serializeNoWitness

end
end TxscriptSighash
end Perennial
