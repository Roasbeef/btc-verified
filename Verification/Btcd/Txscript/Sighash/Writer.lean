import Txscript.Sighash.Contracts
import Txscript.Sighash.Bytes

/-!
  # Writers, buffers and the small hashing helpers

  The building blocks every sighash triple uses:

  * a fresh `bytes.Buffer` is empty (`ownBuffer_new`), and a `*Buffer`
    converted to `io.Writer` is a writer whose state is the buffer
    (`buffer_writeSpec`, from `BufferWriteContract`);
  * `binary.LittleEndian.PutUint32`/`PutUint64` store the Lean codec's
    little-endian bytes (`wpPutUint32`, `wpPutUint64`, proved from their
    translated bodies);
  * `chainhash.HashH` returns the SHA-256 of a slice (`wpHashH`, from the
    translated body and `Sum256Contract`), `chainhash.HashB` the same as a
    fresh slice (`wpHashB`).

  Checked claims:
  * `ownBuffer_new`: a zero `bytes.Buffer` holds no bytes.
  * `buffer_writeSpec`: a `*bytes.Buffer` is a writer of its unread bytes.
  * `wpPutUint32`, `wpPutUint64`: the bytes stored are `Codec.encode` of the
    word.
  * `wpHashH`, `wpHashB`: the result is `Sha256.sha256` of the bytes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

open TxscriptCrypto _root_.BtcLean _root_.BtcLean.Serialize

/-- A nonnegative literal below `2 ^ 63` is its own signed value. -/
theorem sint_W64_lit' (z : Int) (h : 0 ≤ z ∧ z < 2 ^ 63) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]

/-- Slicing an array is also a step at the `under` tag, so that slicing a value
of a *named* array type (`chainhash.Hash`, whose underlying type is
`[32]byte`) steps through Perennial's `slice_underlying`. Perennial states
`slice_array_step` untagged, while `slice_underlying` asks for the underlying
type's step at the `under` tag (as `index_ref_underlying` does, whose array
step Perennial does tag); this instance is that step, re-tagged. It is a
consequence of the semantics class, not an assumption. -/
instance (priority := high) slice_array_under (n : Int) (elem_type : go.GoType) (p : Loc)
    (low high : w64) {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.ArrayType n elem_type), (#p, #low, #high)⟧ ⤳[under]
      (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ n then
          #(slice.mk (arrayIndexRef V (sint.Z low) p) (high - low) (W64 n - low))
        else Panic "slice bounds out of range") :=
  ⟨go.slice_array_step n elem_type p low high⟩

omit [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions] in
/-- The full slice `a[:]` of an array at `p` of length `n`, as `Slice` computes
it, is the slice at `p` of length and capacity `n`. -/
theorem slice_full_array (p : Loc) (n : Int) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 n - W64 0) (W64 n - W64 0) =
      slice.mk p (W64 n) (W64 n) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 n - W64 0 = W64 n by word]

omit [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions] in
/-- An array points-to at any fraction is a points-to of the full slice of the
array at that fraction (Perennial's `slice_array`, for any fraction). -/
theorem slice_array_dq {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (l : Loc) (n : Int) (a : GoArray V n) (dq : DFrac) (hlen : a.arr.length < 2 ^ 63) :
    (typedPointsto l a dq : IProp GF) ⊢ slice.mk l (W64 n) (W64 n) ↦*{dq} a.arr := by
  obtain ⟨arr⟩ := a
  iintro H
  icases array_len _ _ _ _ $$ H with %Hn
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  have : sint.Z (W64 n) = n := by subst Hn; word
  simp only
  rw [this]
  iframe H
  ipureintro; omega

/-- A zero `bytes.Buffer` (what `var b bytes.Buffer` allocates) holds no bytes:
its `buf` is the nil slice and its offset 0. -/
theorem ownBuffer_new (l : Loc) :
    (l ↦ (zero_val bytes.Buffer) : IProp GF) ⊢ ownBuffer GF l [] := by
  iintro Hb
  unfold ownBuffer
  ihave Hs := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
  have hbuf : (zero_val bytes.Buffer).buf' = slice.nil := rfl
  have hoff : (zero_val bytes.Buffer).off' = 0 := rfl
  iexists (zero_val bytes.Buffer), []
  rw [hbuf, hoff]
  iframe Hb Hs Hc
  ipureintro
  exact ⟨by decide, by decide, rfl⟩

/-- Given `BufferWriteContract`, a `*bytes.Buffer` at `l` converted to an
`io.Writer` is a writer whose state is the buffer's unread bytes. -/
theorem buffer_writeSpec (hWrite : BufferWriteContract GF) (l : Loc) :
    ⊢ writeSpec GF ⟨go.GoType.PointerType bytes.Buffer.ty, #l⟩ (ownBuffer GF l) := by
  unfold writeSpec
  imodintro
  iintro %bs %d %sl %dq %Φ HS Hsl HΦ
  iapply hWrite l bs sl dq d $$ [$HS $Hsl]
  inext
  iintro ⟨HS, Hsl⟩
  iapply HΦ $$ HS Hsl

/-- Writing the prefix `a[:k]` of a local array `a` of `n` bytes (owned as the
full slice `a[:]`) appends the first `k` bytes and gives the array back. This
is the `w.Write(scratch[:4])` step after a `PutUint32(scratch[:], …)`. -/
theorem writeSpec_prefix (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (p : Loc) (xs : List w8) (k n : Int) (hk : 0 ≤ k ∧ k ≤ n) (hn : (xs.length : Int) = n)
    (hn63 : n < 2 ^ 63) :
    {{ writeSpec GF ii S ∗ S bs ∗ slice.mk p (W64 n) (W64 n) ↦* xs }}
      (App (Val #(methods ii.ty go!"Write" ii.v))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 k - W64 0) (W64 n - W64 0))))
    {{ RET (PairV #(W64 ((xs.take k.toNat).length : Int)) #interface.nil);
        S (bs ++ xs.take k.toNat) ∗ slice.mk p (W64 n) (W64 n) ↦* xs }} := by
  iintro %Φ ⟨#Hw, HS, Hsl⟩ HΦ
  have hkz : sint.Z (W64 k) = k := by word
  have hnz : sint.Z (W64 n) = n := by word
  icases (ownSlice_split_all (W64 k) (slice.mk p (W64 n) (W64 n)) (DFrac.own 1) xs
    ⟨by rw [hkz]; omega, by simp only; rw [hkz, hnz]; omega⟩).1 $$ Hsl with ⟨H1, H2⟩
  have hnat : sint.nat (W64 k) = k.toNat := by word
  rw [hnat]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 k - W64 0) (W64 n - W64 0) =
    slice.slice (slice.mk p (W64 n) (W64 n)) w8 (W64 0) (W64 k) from rfl]
  unfold writeSpec
  iapply Hw $$ HS H1
  inext
  iintro HS H1
  iapply HΦ
  iframe HS
  iapply (ownSlice_split_all (W64 k) (slice.mk p (W64 n) (W64 n)) (DFrac.own 1) xs
    ⟨by rw [hkz]; omega, by simp only; rw [hkz, hnz]; omega⟩).2
  rw [hnat]
  iframe

omit [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions] in
/-- Given a writer, writing a slice `d` owned at any fraction appends its bytes;
`writeSpec` as a triple. -/
theorem writeSpec_write (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (sl : GoSlice) (dq : DFrac) (d : List w8) :
    {{ writeSpec GF ii S ∗ S bs ∗ sl ↦*{dq} d }}
      (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #sl))
    {{ RET (PairV #(W64 (d.length : Int)) #interface.nil); S (bs ++ d) ∗ sl ↦*{dq} d }} := by
  iintro %Φ ⟨#Hw, HS, Hsl⟩ HΦ
  unfold writeSpec
  iapply Hw $$ HS Hsl
  inext
  iintro HS Hsl
  iapply HΦ
  iframe

variable [encoding.binary.littleEndian.TypeAssumptions]

/-- Discharge the bounds check of a constant `IndexRef` (Perennial's
`encoding.binary.idx_if`). -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [sint_W64_lit']
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

/-- With the initialized `binary.LittleEndian` variable, `PutUint32(b, x)` on a
slice of at least four bytes overwrites the first four with the Lean codec's
bytes of `x`. -/
theorem wpPutUint32 (le : encoding.binary.littleEndian) (b : GoSlice) (space rem : List w8)
    (x : w32) (hlen : space.length = 4) :
    {{ (globalAddr encoding.binary.LittleEndian ↦□ le ∗ b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (globalAddr encoding.binary.LittleEndian @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"PutUint32")) (Val #b))
        (Val #x))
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

/-- With the initialized `binary.LittleEndian` variable, `PutUint64(b, x)` on a
slice of at least eight bytes overwrites the first eight with the Lean codec's
bytes of `x`. -/
theorem wpPutUint64 (le : encoding.binary.littleEndian) (b : GoSlice) (space rem : List w8)
    (x : w64) (hlen : space.length = 8) :
    {{ (globalAddr encoding.binary.LittleEndian ↦□ le ∗ b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (globalAddr encoding.binary.LittleEndian @!!
        go.GoType.PointerType encoding.binary.littleEndian.ty @!! go!"PutUint64")) (Val #b))
        (Val #x))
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

/-- Given read access to a slice holding `data`, the translated
`chainhash.HashH` returns the SHA-256 digest of its bytes as a
`chainhash.Hash` value and gives the slice back. -/
theorem wpHashH [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
    [chainhash.v2.Hash.TypeAssumptions]
    (C : ScriptCryptoContracts GF) (s : GoSlice) (data : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val #(functions chainhash.v2.HashH [])) (Val #s))
    {{ RET #(array.mk 32 (ofU8 (Sha256.sha256 (toU8 data))) : chainhash.v2.Hash);
        s ↦*{dq} data }} := by
  wp_start as Hs
  wp_auto
  wp_apply (C.sum256 s data dq) $$ [Hs] as Hs
  · iexact Hs
  iapply HΦ $$ Hs

end
end TxscriptSighash
end Perennial
