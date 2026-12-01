import Txscript.Sighash.Serialize
import Txscript.Sighash.Struct

/-!
  # The `wire/v2` serialization workers, from their translated bodies

  The sighash code serializes outpoints, outputs and scripts through the
  `wire/v2` workers `writeOutPointBuf`, `WriteTxOutBuf` and
  `WriteVarBytesBuf` (which calls `WriteVarIntBuf`), each with an 8-byte
  scratch slice borrowed from the free list. The snapshot translates their
  bodies (`generate_txscript.py`, `WIRE_DECLS`), together with wire's
  package variable `littleEndian` (`binary.LittleEndian` under another
  name, a struct with no fields). This module proves the three contracts of
  `Contracts.lean` (group 3) from those bodies, given that the variable's
  address is not null, against the repository's CompactSize encoder and
  `Codec` encoders. The `littleEndian.PutUint16/32/64` value methods are
  Perennial's translation of `encoding/binary`, with the proofs of
  `Writer.lean` restated for any variable holding the value.

  Checked claims:
  * `ofU8_compactSize_lt`, `ofU8_compactSize_16`, `ofU8_compactSize_32`,
    `ofU8_compactSize_64`: the CompactSize encoding of a 64-bit value in each
    of its four ranges, as the bytes the Go branches write.
  * `wpPutUint16At`, `wpPutUint32At`, `wpPutUint64At`: `PutUint16/32/64`
    through a variable holding a `littleEndian` value store the value's
    little-endian bytes.
  * `littleEndian_at`: a `littleEndian` variable at a non-null address holds
    any value read-only.
  * `writeSpec_slicePrefix`: writing `buf[:k]` appends the first `k` bytes.
  * `wpWriteVarIntBuf`: `WriteVarIntBuf` appends `CompactSize.encode val`.
  * `writeVarBytesBufContract_of`, `writeOutPointBufContract_of`,
    `writeTxOutBufContract_of`: `WriteVarBytesBufContract`,
    `WriteOutPointBufContract` and `WriteTxOutBufContract` hold, given the
    read-only points-to of `wire.littleEndian`.
  * `array32_of_slice`: the full slice of a 32-byte array gives the array
    back.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

/-- A value below `253` is its own one-byte CompactSize encoding. -/
theorem ofU8_compactSize_lt [GooseExts] (val : w64) (h : uint.Z val < 253) :
    ofU8 (CompactSize.encode ⟨val⟩) = [W8 (uint.Z val)] := by
  have h' : (⟨val⟩ : UInt64) < 253 := by
    rw [UInt64.lt_iff_toNat_lt]; simp only [uint.Z] at h; simp; omega
  simp only [CompactSize.encode, h', ↓reduceIte, ofU8, List.map_cons, List.map_nil, List.cons.injEq,
    and_true]
  apply BitVec.eq_of_toNat_eq
  simp [W8, uint.Z]

/-- A value from `253` to `65535` encodes as `0xfd` and its two low bytes. -/
theorem ofU8_compactSize_16 [GooseExts] (val : w64) (h1 : 253 ≤ uint.Z val)
    (h2 : uint.Z val ≤ 65535) :
    ofU8 (CompactSize.encode ⟨val⟩) =
      [W8 253, W8 (uint.Z (W16 (uint.Z val))), W8 (uint.Z (W16 (uint.Z val) >>> W64 8))] := by
  simp only [uint.Z] at h1 h2
  have h1' : ¬ (⟨val⟩ : UInt64) < 253 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  have h2' : (⟨val⟩ : UInt64) < 65536 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  simp only [CompactSize.encode, show (2 : UInt64) ^ 16 = 65536 from rfl, h1', h2',
    ↓reduceIte, CompactSize.encodeFixedWidth, encodeBitVecLE, ofU8, List.map_cons, List.map_nil,
    List.cons.injEq]
  refine ⟨rfl, ?_, ?_, trivial⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp [W8, W16, W64, uint.Z, Nat.shiftRight_eq_div_pow]; omega)

/-- A value from `65536` to `2 ^ 32 - 1` encodes as `0xfe` and its four low
bytes. -/
theorem ofU8_compactSize_32 [GooseExts] (val : w64) (h1 : ¬ uint.Z val ≤ 65535)
    (h2 : uint.Z val ≤ 4294967295) :
    ofU8 (CompactSize.encode ⟨val⟩) =
      W8 254 :: ofU8 (Codec.encode (UInt32.ofBitVec (W32 (uint.Z val)))) := by
  simp only [uint.Z] at h1 h2
  have h0 : ¬ (⟨val⟩ : UInt64) < 253 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  have h1' : ¬ (⟨val⟩ : UInt64) < 65536 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  have h2' : (⟨val⟩ : UInt64) < 4294967296 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  simp only [CompactSize.encode, show (2 : UInt64) ^ 16 = 65536 from rfl,
    show (2 : UInt64) ^ 32 = 4294967296 from rfl, h0, h1', h2', ↓reduceIte,
    CompactSize.encodeFixedWidth, ofU8, List.map_cons, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  congr 1

/-- A value of `2 ^ 32` or more encodes as `0xff` and its eight bytes. -/
theorem ofU8_compactSize_64 [GooseExts] (val : w64) (h1 : ¬ uint.Z val ≤ 4294967295) :
    ofU8 (CompactSize.encode ⟨val⟩) = W8 255 :: ofU8 (Codec.encode (UInt64.ofBitVec val)) := by
  simp only [uint.Z] at h1
  have h0 : ¬ (⟨val⟩ : UInt64) < 253 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  have h1' : ¬ (⟨val⟩ : UInt64) < 65536 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  have h2' : ¬ (⟨val⟩ : UInt64) < 4294967296 := by
    rw [UInt64.lt_iff_toNat_lt]; simp; omega
  simp only [CompactSize.encode, show (2 : UInt64) ^ 16 = 65536 from rfl,
    show (2 : UInt64) ^ 32 = 4294967296 from rfl, h0, h1', h2', ↓reduceIte,
    CompactSize.encodeFixedWidth, ofU8, List.map_cons, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]

/-- Discharge the bounds check of a constant `IndexRef` (Perennial's
`encoding.binary.idx_if`). -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [sint_W64_lit']
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

/-- With a variable at `l` holding a `littleEndian` value read-only,
`(*l).PutUint16(b, x)` on a slice of at least two bytes overwrites the first two
with the low and the high byte of `x`. -/
theorem wpPutUint16At (l : Loc) (le : encoding.binary.littleEndian) (b : GoSlice)
    (space rem : List w8) (x : w16) (hlen : space.length = 2) :
    {{ (l ↦□ le ∗ b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (l @!! go.GoType.PointerType encoding.binary.littleEndian.ty @!!
        go!"PutUint16")) (Val #b)) (Val #x))
    {{ RET #(); b ↦* ([W8 (uint.Z x), W8 (uint.Z (x >>> W64 8))] ++ rem) }} := by
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, space = [w0, w1] := by
    match space, hlen with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  wp_start as ⟨#Hle, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_method_call
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero, List.nil_append]
  iexact Hb

/-- With a variable at `l` holding a `littleEndian` value read-only,
`PutUint32(b, x)` on a slice of at least four bytes overwrites the first
four with the Lean codec's bytes of `x`. -/
theorem wpPutUint32At (l : Loc) (le : encoding.binary.littleEndian) (b : GoSlice)
    (space rem : List w8) (x : w32) (hlen : space.length = 4) :
    {{ (l ↦□ le ∗ b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (l @!! go.GoType.PointerType encoding.binary.littleEndian.ty @!!
        go!"PutUint32")) (Val #b)) (Val #x))
    {{ RET #(); b ↦* (ofU8 (Codec.encode (UInt32.ofBitVec x)) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, space = [w0, w1, w2, w3] := by
    match space, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as ⟨#Hle, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_method_call
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero]
  rw [show UInt32.ofBitVec x = ⟨x⟩ from rfl, ofU8_encode_uint32]
  simp only [List.nil_append, List.cons_append]
  iexact Hb

/-- With a variable at `l` holding a `littleEndian` value read-only,
`PutUint64(b, x)` on a slice of at least eight bytes overwrites the first
eight with the Lean codec's
bytes of `x`. -/
theorem wpPutUint64At (l : Loc) (le : encoding.binary.littleEndian) (b : GoSlice)
    (space rem : List w8) (x : w64) (hlen : space.length = 8) :
    {{ (l ↦□ le ∗ b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (l @!! go.GoType.PointerType encoding.binary.littleEndian.ty @!!
        go!"PutUint64")) (Val #b)) (Val #x))
    {{ RET #(); b ↦* (ofU8 (Codec.encode (UInt64.ofBitVec x)) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, space = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match space, hlen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as ⟨#Hle, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_method_call
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w7 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit']
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero]
  rw [show UInt64.ofBitVec x = ⟨x⟩ from rfl, ofU8_encode_uint64]
  simp only [List.nil_append, List.cons_append]
  iexact Hb

/-- A variable of the field-less struct type `littleEndian` at a non-null
address holds any `littleEndian` value read-only (as
`TxscriptInit.littleEndian_global` for `binary.LittleEndian`). -/
theorem littleEndian_at (l : Loc) (le : encoding.binary.littleEndian) (hnn : l ≠ null) :
    ⊢ (l ↦□ le : IProp GF) := by
  rw [typedPointsto_unseal_eq]
  iintro
  isplitl
  · change iprop(emp) ⊢ iprop("_" ∷ True)
    iintro _; unfold named; itrivial
  · ipureintro; exact hnn

variable [io.Writer.TypeAssumptions]

/-- Discharge the bounds check of a constant reslice `buf[low:high]` of an
8-byte scratch slice. -/
local macro "slice_if" hcap:term : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
      have := $hcap
      simp (disch := decide) only [sint_W64_lit']
      omega⟩)]))

/-- Writing the prefix `buf[:k]` of a slice holding `L` appends the first `k`
bytes of `L` and gives the slice back. -/
theorem writeSpec_slicePrefix (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (buf : GoSlice) (L : List w8) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z buf.len) :
    {{ writeSpec GF ii S ∗ S bs ∗ buf ↦* L }}
      (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #(slice.slice buf w8 (W64 0) k)))
    {{ RET (PairV #(W64 ((L.take (sint.nat k)).length : Int)) #interface.nil);
        S (bs ++ L.take (sint.nat k)) ∗ buf ↦* L }} := by
  iintro %Φ ⟨#Hw, HS, Hb⟩ HΦ
  icases (ownSlice_split_all k buf (DFrac.own 1) L hk).1 $$ Hb with ⟨H1, H2⟩
  wp_apply (writeSpec_write ii S bs _ (DFrac.own 1) _) $$ [HS H1] as ⟨HS, H1⟩
  · iframe Hw HS H1
  iapply HΦ
  iframe HS
  iapply (ownSlice_split_all k buf (DFrac.own 1) L hk).2
  iframe

/-- `WriteVarIntBuf(w, pver, val, buf)` with an 8-byte scratch `buf` writes the
CompactSize encoding of `val` and returns `nil`. -/
theorem wpWriteVarIntBuf [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
    (le : encoding.binary.littleEndian)
    (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8) (pver : w32) (val : w64)
    (buf : GoSlice) (scratch : List w8) (hs : scratch.length = 8) :
    {{ globalAddr wire.v2.littleEndian ↦□ le ∗ writeSpec GF ii S ∗ S bs ∗ buf ↦* scratch }}
      (App (App (App (App (Val #(functions wire.v2.WriteVarIntBuf []))
        (Val #(interface.ok ii))) (Val #pver)) (Val #val)) (Val #buf))
    {{ RET #interface.nil;
        S (bs ++ ofU8 (CompactSize.encode (UInt64.ofBitVec val))) ∗
        ∃ scratch' : List w8, buf ↦* scratch' ∗ ⌜scratch'.length = 8⌝ }} := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, scratch = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match scratch, hs with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  wp_start as ⟨#Hle, #Hw, HS, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have hl8 : sint.Z buf.len = 8 := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons, List.length_nil] at h1; word
  have hcap : 8 ≤ sint.Z buf.cap := by omega
  have n1 : sint.nat (W64 1) = 1 := by decide
  have n3 : sint.nat (W64 3) = 3 := by decide
  have n5 : sint.nat (W64 5) = 5 := by decide
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl8]; decide⟩)]
    wp_pures
    wp_apply wp_store_slice_index buf _ _ _ $$ [Hb] with Hb
    · iframe Hb; ipureintro; simp
    wp_auto
    slice_if hcap
    wp_auto
    wp_apply (writeSpec_slicePrefix ii S bs buf _ (W64 1) ⟨by decide, by rw [hl8]; decide⟩)
      $$ [HS Hb] as ⟨HS, Hb⟩
    · iframe Hw HS Hb
    have hv : uint.Z val < 253 := by
      have := Hif.symm; rw [decide_eq_true_iff] at this; exact this
    iapply HΦ
    isplitl [HS]
    · iExactEq HS
      rw [show UInt64.ofBitVec val = ⟨val⟩ from rfl, ofU8_compactSize_lt val hv]
      rfl
    · iexists _
      iframe Hb
      ipureintro; rfl
  · have hge : 253 ≤ uint.Z val := by
      by_contra hc; apply Hif; simp only [uint.Z] at hc ⊢; simp; omega
    wp_if_destruct
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl8]; decide⟩)]
      wp_pures
      wp_apply wp_store_slice_index buf _ _ _ $$ [Hb] with Hb
      · iframe Hb; ipureintro; simp
      slice_if hcap
      icases (ownSlice_slice (W64 1) (W64 3) buf _ _
        ⟨by decide, by decide, by rw [hl8]; decide⟩).1 $$ Hb with ⟨H0, H1, H2⟩
      wp_auto
      simp only [n1, n3, subslice, List.set_cons_zero, List.take, List.drop]
      wp_apply (wpPutUint16At _ le _ [a1, a2] [] _ rfl) $$ [H1] as H1
      · iframe Hle; iExactEq H1; simp
      ihave Hb : buf ↦* ([W8 253] ++ ([W8 (uint.Z (W16 (uint.Z val))),
          W8 (uint.Z (W16 (uint.Z val) >>> W64 8))] ++ []) ++ [a3, a4, a5, a6, a7])
        $$ [H0 H1 H2]
      · iapply (ownSlice_slice (W64 1) (W64 3) buf _ _
          ⟨by decide, by decide, by rw [hl8]; decide⟩).2
        simp only [n1, n3, subslice, List.take, List.drop, List.cons_append, List.nil_append,
          List.append_nil]
        iframe
      slice_if hcap
      wp_auto
      wp_apply (writeSpec_slicePrefix ii S bs buf _ (W64 3) ⟨by decide, by rw [hl8]; decide⟩)
        $$ [HS Hb] as ⟨HS, Hb⟩
      · iframe Hw HS Hb
      iapply HΦ
      isplitl [HS]
      · iExactEq HS
        have h2 : uint.Z val ≤ 65535 := by
          have := Hif.symm; rw [decide_eq_true_iff] at this; exact this
        rw [show UInt64.ofBitVec val = ⟨val⟩ from rfl, ofU8_compactSize_16 val hge h2]
        simp
      · iexists _
        iframe Hb
        ipureintro; rfl
    · have hgt : ¬ uint.Z val ≤ 65535 := by
        intro hc; apply Hif; simp only [uint.Z] at hc ⊢; simp; omega
      wp_if_destruct
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl8]; decide⟩)]
        wp_pures
        wp_apply wp_store_slice_index buf _ _ _ $$ [Hb] with Hb
        · iframe Hb; ipureintro; simp
        slice_if hcap
        icases (ownSlice_slice (W64 1) (W64 5) buf _ _
          ⟨by decide, by decide, by rw [hl8]; decide⟩).1 $$ Hb with ⟨H0, H1, H2⟩
        wp_auto
        simp only [n1, n5, subslice, List.set_cons_zero, List.take, List.drop]
        wp_apply (wpPutUint32At _ le _ [a1, a2, a3, a4] [] _ rfl) $$ [H1] as H1
        · iframe Hle; iExactEq H1; simp
        simp only [ofU8_encode_uint32]
        ihave Hb : buf ↦* ([W8 254] ++ ([W8 (uint.Z (W32 (uint.Z val))),
            W8 (uint.Z (W32 (uint.Z val) >>> W64 8)), W8 (uint.Z (W32 (uint.Z val) >>> W64 16)),
            W8 (uint.Z (W32 (uint.Z val) >>> W64 24))] ++ []) ++ [a5, a6, a7])
          $$ [H0 H1 H2]
        · iapply (ownSlice_slice (W64 1) (W64 5) buf _ _
            ⟨by decide, by decide, by rw [hl8]; decide⟩).2
          simp only [n1, n5, subslice, List.take, List.drop, List.cons_append, List.nil_append,
            List.append_nil]
          iframe
        slice_if hcap
        wp_auto
        wp_apply (writeSpec_slicePrefix ii S bs buf _ (W64 5) ⟨by decide, by rw [hl8]; decide⟩)
          $$ [HS Hb] as ⟨HS, Hb⟩
        · iframe Hw HS Hb
        iapply HΦ
        isplitl [HS]
        · iExactEq HS
          have h2 : uint.Z val ≤ 4294967295 := by
            have := Hif.symm; rw [decide_eq_true_iff] at this; exact this
          rw [show UInt64.ofBitVec val = ⟨val⟩ from rfl, ofU8_compactSize_32 val hgt h2,
            ofU8_encode_uint32]
          simp
        · iexists _
          iframe Hb
          ipureintro; rfl
      · have hbig : ¬ uint.Z val ≤ 4294967295 := by
          intro hc; apply Hif; simp only [uint.Z] at hc ⊢; simp; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl8]; decide⟩)]
        wp_pures
        wp_apply wp_store_slice_index buf _ _ _ $$ [Hb] with Hb
        · iframe Hb; ipureintro; simp
        slice_if hcap
        wp_auto
        wp_apply (writeSpec_slicePrefix ii S bs buf _ (W64 1) ⟨by decide, by rw [hl8]; decide⟩)
          $$ [HS Hb] as ⟨HS, Hb⟩
        · iframe Hw HS Hb
        wp_auto
        simp only [List.set_cons_zero]
        wp_apply (wpPutUint64At _ le buf [W8 255, a1, a2, a3, a4, a5, a6, a7] [] val rfl)
          $$ [Hb] as Hb
        · iframe Hle; iExactEq Hb; simp
        wp_apply (writeSpec_write ii S _ buf (DFrac.own 1) _) $$ [HS Hb] as ⟨HS, Hb⟩
        · iframe Hw HS Hb
        iapply HΦ
        isplitl [HS]
        · iExactEq HS
          rw [show UInt64.ofBitVec val = ⟨val⟩ from rfl, ofU8_compactSize_64 val hbig]
          simp
        · iexists _
          iframe Hb
          ipureintro; simp [Codec.encode, encodeBitVecLE]

/-- With the variable `wire.littleEndian` initialised, `WriteVarBytesBuf`
meets its contract (`WriteVarBytesBufContract`). -/
theorem writeVarBytesBufContract_of
    [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
    [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
    (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF)) :
    WriteVarBytesBufContract GF := by
  intro ii S bs pver sl d dq buf scratch hs
  wp_start as ⟨#Hw, HS, Hd, Hb⟩
  ihave #Hle := hle
  ihave %Hlen := ownSlice_len _ _ _ $$ Hd
  wp_auto
  wp_apply (wpWriteVarIntBuf le ii S bs pver _ buf scratch hs) $$ [HS Hb]
    as ⟨HS, %scratch', Hb, %hs'⟩
  · iframe Hle Hw HS Hb
  wp_apply (writeSpec_write ii S _ sl dq d) $$ [HS Hd] as ⟨HS, Hd⟩
  · iframe Hw HS Hd
  have hl : UInt64.ofNat (toU8 d).length = ⟨sl.len⟩ := by
    rw [show (toU8 d).length = d.length by simp [toU8], Hlen.1]
    apply UInt64.toBitVec_inj.mp
    have h0 := Hlen.2
    have h : (sint.Z sl.len).toNat = sl.len.toNat := by
      simp only [sint.Z] at h0 ⊢
      rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢
      split <;> omega
    simp only [sint.nat, h]
    apply BitVec.eq_of_toNat_eq
    simp
  wp_auto
  iapply HΦ
  iframe Hd
  isplitl [HS]
  · iExactEq HS
    simp only [Script.Sighash.serializeScriptCode, hl, ofU8, List.map_append, List.append_assoc]
    rw [show List.map UInt8.toBitVec (toU8 d) = ofU8 (toU8 d) from rfl, ofU8_toU8]
  · iexists _
    iframe Hb
    ipureintro; exact hs'

/-- The full slice of a 32-byte array gives the array back. -/
theorem array32_of_slice (l : Loc) (a : GoArray w8 32) (dq : DFrac) (hnn : l ≠ null) :
    (slice.mk l (W64 32) (W64 32) ↦*{dq} a.arr : IProp GF) ⊢ typedPointsto l a dq := by
  obtain ⟨arr⟩ := a
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%Hnil | ⟨H, -⟩)
  · exfalso; apply hnn
    have := Hnil.1
    rw [slice_mk_eq_nil] at this
    exact this.1
  · iExactEq H
    rfl

variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]

/-- With the variable `wire.littleEndian` initialised, `writeOutPointBuf`
meets its contract (`WriteOutPointBufContract`). -/
theorem writeOutPointBufContract_of
    [FuncUnfold wire.v2.writeOutPointBuf [] wire.v2.writeOutPointBuf.impl]
    (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF)) :
    WriteOutPointBufContract GF := by
  intro ii S bs pver ver op v lop q buf scratch hs hrel
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, scratch = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match scratch, hs with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  wp_start as ⟨#Hw, HS, Hop, Hb⟩
  ihave #Hle := hle
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hop
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have hl8 : sint.Z buf.len = 8 := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons, List.length_nil] at h1; word
  have hcap : 8 ≤ sint.Z buf.cap := by omega
  obtain ⟨h, idx⟩ := v
  obtain ⟨hh, hi⟩ := hrel
  simp only at hh hi
  have hhl : h.arr.length = 32 := by rw [hh]; simp [ofU8, lop.txid.property]
  iStructNamed Hop
  wp_auto
  rw [slice_full_array]
  ihave %Hhnn := typedPointsto_not_null _ _ _ $$ Hash
  ihave Hhs := slice_array_dq (GF := GF) _ 32 h q (by omega) $$ Hash
  wp_apply (writeSpec_write ii S bs _ q _) $$ [HS Hhs] as ⟨HS, Hhs⟩
  · iframe Hw HS Hhs
  ihave Hash := array32_of_slice _ h q Hhnn $$ Hhs
  slice_if hcap
  icases (ownSlice_split_all (W64 4) buf (DFrac.own 1) _ ⟨by decide, by rw [hl8]; decide⟩).1
    $$ Hb with ⟨H1, H2⟩
  wp_auto
  have n4 : sint.nat (W64 4) = 4 := by decide
  simp only [n4, List.take, List.drop]
  wp_apply (wpPutUint32At _ le _ [a0, a1, a2, a3] [] idx rfl) $$ [H1] as H1
  · iframe Hle; iExactEq H1; simp
  ihave Hb := (ownSlice_split_all (W64 4) buf (DFrac.own 1)
    (ofU8 (Codec.encode (UInt32.ofBitVec idx)) ++ [a4, a5, a6, a7])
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
    rw [List.take_left' (by simp [Codec.encode, encodeBitVecLE, ofU8]), encode_outPoint, hh, hi,
      List.append_assoc]
    simp [ofU8]
  isplitl [Hash Index]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · iexists _
    iframe Hb
    ipureintro; simp [Codec.encode, encodeBitVecLE]

variable [wire.v2.TxOut.TypeAssumptions]

/-- With the variable `wire.littleEndian` initialised, `WriteTxOutBuf` meets
its contract (`WriteTxOutBufContract`). -/
theorem writeTxOutBufContract_of
    [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
    [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
    [FuncUnfold wire.v2.WriteTxOutBuf [] wire.v2.WriteTxOutBuf.impl]
    (le : encoding.binary.littleEndian)
    (hle : ⊢ (globalAddr wire.v2.littleEndian ↦□ le : IProp GF)) :
    WriteTxOutBufContract GF := by
  intro ii S bs pver ver pto out q buf scratch hs
  wp_start as ⟨#Hw, HS, Hto, Hb⟩
  ihave #Hle := hle
  unfold txOutAt
  icases Hto with ⟨%v, Hp, #Hscript, %Hval⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  obtain ⟨value, pk⟩ := v
  simp only at Hval ⊢
  iStructNamed Hp
  wp_auto
  wp_apply (wpPutUint64At _ le buf scratch [] _ hs) $$ [Hb] as Hb
  · iframe Hle; iExactEq Hb; simp
  wp_apply (writeSpec_write ii S bs buf (DFrac.own 1) _) $$ [HS Hb] as ⟨HS, Hb⟩
  · iframe Hw HS Hb
  wp_auto
  wp_apply (writeVarBytesBufContract_of le hle ii S _ pver pk _ DFrac.discard buf
    (ofU8 (Codec.encode (UInt64.ofBitVec value)) ++ [])
    (by simp [Codec.encode, encodeBitVecLE, ofU8])) $$ [HS Hb] as ⟨HS, -, %scratch', Hb, %hs'⟩
  · iframe Hw HS Hb Hscript
  iapply HΦ
  isplitl [HS]
  · iExactEq HS
    rw [encode_txOut, ← Script.Sighash.serializeScriptCode_eq_encode, Hval,
      TxscriptCrypto.toU8_ofU8]
    simp [ofU8, List.append_assoc]
  isplitl [Value PkScript]
  · iexists ⟨value, pk⟩
    iframe Hscript
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · ipureintro; exact Hval
  · iexists _
    iframe Hb
    ipureintro; exact hs'

end

end TxscriptSighash
end Perennial
