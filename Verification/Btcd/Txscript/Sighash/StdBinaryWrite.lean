import Txscript.Sighash.StdWire

/-!
  # `binary.Write` on the fast path, from the standard library's bodies

  The sighash code calls `binary.Write(w, binary.LittleEndian, x)` with `x`
  of type `uint32` (the code-separator position, the lock time, a sequence,
  the input index), `int32` (the version), `int64` (an output value, in
  `calcHashInputAmounts`) and the named `SigHashType` (the legacy hash type).
  For the first three, Go's `Write` takes its fast path: `intDataSize`
  returns the width, `encodeFast` stores the value with
  `order.PutUint32`/`PutUint64` into a fresh slice, and one `w.Write` writes
  it. Perennial translates `encoding/binary`
  (`Perennial.Code.encoding.binary`); this module proves those cases from the
  translated bodies, a lemma per type for each of the two type switches. A
  named type has no case in `intDataSize`, so a `SigHashType` goes through
  `reflect`, which Perennial does not model: that case stays a contract,
  `BinaryWriteSigHashContract`.

  Checked claims:
  * `wpPutUint32Val`, `wpPutUint64Val`: the `littleEndian` value methods
    store the value's little-endian bytes (as `StdWire.lean`'s pointer
    versions).
  * `wpIntDataSize_uint32`, `wpIntDataSize_int32`, `wpIntDataSize_int64`:
    `intDataSize` returns `4`, `4`, `8` and a nil slice.
  * `wpEncodeFast_uint32`, `wpEncodeFast_int32`, `wpEncodeFast_int64`:
    `encodeFast` with the little-endian order stores the value's
    little-endian bytes in the slice.
  * `wpBinaryWrite_of`: given `intDataSize` returning a positive width and
    `encodeFast` storing `enc`, `Write` writes `enc` and returns `nil`.
  * `binaryWriteContract_of`: `BinaryWriteContract` follows from its
    `SigHashType` case.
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
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [FuncUnfold encoding.binary.intDataSize [] encoding.binary.intDataSize.impl]
variable [FuncUnfold encoding.binary.encodeFast [] encoding.binary.encodeFast.impl]

/-- Discharge the bounds check of a constant `IndexRef` (as `StdWire.lean`). -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [sint_W64_lit']
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

/-- The value method of a `littleEndian` value:
`PutUint32(b, x)` on a slice of at least four bytes overwrites the first
four with the Lean codec's bytes of `x`. -/
theorem wpPutUint32Val (le : encoding.binary.littleEndian) (b : GoSlice)
    (space rem : List w8) (x : w32) (hlen : space.length = 4) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.littleEndian.ty go!"PutUint32" #le)) (Val #b))
        (Val #x))
    {{ RET #(); b ↦* (ofU8 (Codec.encode (UInt32.ofBitVec x)) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, space = [w0, w1, w2, w3] := by
    match space, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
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

/-- The value method of a `littleEndian` value:
`PutUint64(b, x)` on a slice of at least eight bytes overwrites the first
eight with the Lean codec's
bytes of `x`. -/
theorem wpPutUint64Val (le : encoding.binary.littleEndian) (b : GoSlice)
    (space rem : List w8) (x : w64) (hlen : space.length = 8) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.littleEndian.ty go!"PutUint64" #le)) (Val #b))
        (Val #x))
    {{ RET #(); b ↦* (ofU8 (Codec.encode (UInt64.ofBitVec x)) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, space = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match space, hlen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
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


/-- `intDataSize` of a `uint32` is `4`, with a nil slice. -/
theorem wpIntDataSize_uint32 (x : w32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions encoding.binary.intDataSize [])) (Val #(interface.mkOk go.uint32 #x)))
    {{ RET (PairV #(W64 4) #slice.nil); True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `encodeFast(b, binary.LittleEndian, x)` for a `uint32` `x` and a slice of
four bytes stores the four little-endian bytes of `x`. -/
theorem wpEncodeFast_uint32 (le : encoding.binary.littleEndian) (x : w32) (b : GoSlice)
    (space : List w8) (hlen : space.length = 4) :
    {{ (b ↦* space : IProp GF) }}
      (App (App (App (Val #(functions encoding.binary.encodeFast [])) (Val #b))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le)))
        (Val #(interface.mkOk go.uint32 #x)))
    {{ RET #(); b ↦* ofU8 (Codec.encode (UInt32.ofBitVec x)) }} := by
  wp_start as Hb
  wp_auto
  wp_apply (wpPutUint32Val le b space [] x hlen) $$ [Hb] as Hb
  · simp only [List.append_nil]; iexact Hb
  iapply HΦ
  simp only [List.append_nil] at *
  iexact Hb


/-- `intDataSize` of an `int32` is `4`, with a nil slice. -/
theorem wpIntDataSize_int32 (x : w32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions encoding.binary.intDataSize [])) (Val #(interface.mkOk go.int32 #x)))
    {{ RET (PairV #(W64 4) #slice.nil); True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `intDataSize` of an `int64` is `8`, with a nil slice. -/
theorem wpIntDataSize_int64 (x : w64) :
    {{ (True : IProp GF) }}
      (App (Val #(functions encoding.binary.intDataSize [])) (Val #(interface.mkOk go.int64 #x)))
    {{ RET (PairV #(W64 8) #slice.nil); True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `encodeFast(b, binary.LittleEndian, x)` for an `int32` `x` and a slice of
four bytes stores the four little-endian bytes of `x`. -/
theorem wpEncodeFast_int32 (le : encoding.binary.littleEndian) (x : w32) (b : GoSlice)
    (space : List w8) (hlen : space.length = 4) :
    {{ (b ↦* space : IProp GF) }}
      (App (App (App (Val #(functions encoding.binary.encodeFast [])) (Val #b))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le)))
        (Val #(interface.mkOk go.int32 #x)))
    {{ RET #(); b ↦* ofU8 (Codec.encode (UInt32.ofBitVec x)) }} := by
  wp_start as Hb
  wp_auto
  wp_apply (wpPutUint32Val le b space [] x hlen) $$ [Hb] as Hb
  · simp only [List.append_nil]; iexact Hb
  iapply HΦ
  simp only [List.append_nil] at *
  iexact Hb

/-- `encodeFast(b, binary.LittleEndian, x)` for an `int64` `x` and a slice of
eight bytes stores the eight little-endian bytes of `x`. -/
theorem wpEncodeFast_int64 (le : encoding.binary.littleEndian) (x : w64) (b : GoSlice)
    (space : List w8) (hlen : space.length = 8) :
    {{ (b ↦* space : IProp GF) }}
      (App (App (App (Val #(functions encoding.binary.encodeFast [])) (Val #b))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le)))
        (Val #(interface.mkOk go.int64 #x)))
    {{ RET #(); b ↦* ofU8 (Codec.encode (UInt64.ofBitVec x)) }} := by
  wp_start as Hb
  wp_auto
  wp_apply (wpPutUint64Val le b space [] x hlen) $$ [Hb] as Hb
  · simp only [List.append_nil]; iexact Hb
  iapply HΦ
  simp only [List.append_nil] at *
  iexact Hb

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [FuncUnfold encoding.binary.Write [] encoding.binary.Write.impl]

/-- **`Write` on the fast path.** If `intDataSize(data)` returns a positive
width `n` and a nil slice, and `encodeFast` on a fresh slice of `n` zero
bytes stores `enc` in it, then `binary.Write(w, binary.LittleEndian, data)`
on a writer `w` appends `enc` and returns `nil`. -/
theorem wpBinaryWrite_of (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (le : encoding.binary.littleEndian) (data : GoInterface) (n : w64) (enc : List w8)
    (hn : 0 < sint.Z n)
    (hsize : {{ (True : IProp GF) }}
      (App (Val #(functions encoding.binary.intDataSize [])) (Val #data))
      {{ RET (PairV #n #slice.nil); True }})
    (henc : ∀ b : GoSlice, {{ (b ↦* List.replicate (sint.nat n) (zero_val w8) : IProp GF) }}
      (App (App (App (Val #(functions encoding.binary.encodeFast [])) (Val #b))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le))) (Val #data))
      {{ RET #(); b ↦* enc }}) :
    {{ writeSpec GF ii S ∗ S bs }}
      (App (App (App (Val #(functions encoding.binary.Write [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le))) (Val #data))
    {{ RET #interface.nil; S (bs ++ enc) }} := by
  wp_start as ⟨#Hw, HS⟩
  wp_auto
  wp_apply hsize
  have hn0 : n ≠ W64 0 := by
    intro h; subst h; simp [sint.Z] at hn
  rw [decide_eq_false hn0]
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) n) as %sl ⟨Hsl, -⟩
  · ipureintro; omega
  wp_apply (henc sl) $$ [Hsl] as Hsl
  · iexact Hsl
  wp_apply (writeSpec_write ii S bs sl (DFrac.own 1) enc) $$ [HS Hsl] as ⟨HS, -⟩
  · iframe Hw HS Hsl
  iapply HΦ $$ HS

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `encoding/binary.Write(w, binary.LittleEndian, x)` for a `SigHashType`
`x`: writes its four little-endian bytes and returns `nil`. The one case of
`BinaryWriteContract` with no proof: `intDataSize` has no case for a named
type, so Go encodes it through `reflect`, which Perennial does not model. -/
def BinaryWriteSigHashContract : Prop :=
  ∀ (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (le : encoding.binary.littleEndian) (x : w32),
    {{ writeSpec GF ii S ∗ S bs }}
      (App (App (App (Val #(functions encoding.binary.Write [])) (Val #(interface.ok ii)))
        (Val #(interface.mkOk encoding.binary.littleEndian.ty #le)))
        (Val #(interface.mkOk txscript.v2.SigHashType.ty #x)))
    {{ RET #interface.nil; S (bs ++ ofU8 (Codec.encode (UInt32.ofBitVec x))) }}

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [FuncUnfold encoding.binary.Write [] encoding.binary.Write.impl]
variable [FuncUnfold encoding.binary.intDataSize [] encoding.binary.intDataSize.impl]
variable [FuncUnfold encoding.binary.encodeFast [] encoding.binary.encodeFast.impl]

/-- **`binary.Write` from the standard library's bodies.** The `uint32`,
`int32` and `int64` cases of `BinaryWriteContract` hold (the fast path,
`intDataSize` and `encodeFast`), so the whole contract follows from its
`SigHashType` case. -/
theorem binaryWriteContract_of (h : BinaryWriteSigHashContract GF) :
    BinaryWriteContract GF := by
  intro ii S bs le data enc hd
  cases hd with
  | uint32 x =>
    exact wpBinaryWrite_of ii S bs le _ (W64 4) _ (by decide) (wpIntDataSize_uint32 x)
      (fun b => wpEncodeFast_uint32 le x b _ (by simp [sint.nat]))
  | int32 x =>
    exact wpBinaryWrite_of ii S bs le _ (W64 4) _ (by decide) (wpIntDataSize_int32 x)
      (fun b => wpEncodeFast_int32 le x b _ (by simp [sint.nat]))
  | int64 x =>
    exact wpBinaryWrite_of ii S bs le _ (W64 8) _ (by decide) (wpIntDataSize_int64 x)
      (fun b => wpEncodeFast_int64 le x b _ (by simp [sint.nat]))
  | sigHashType x => exact h ii S bs le x

end

end TxscriptSighash
end Perennial
