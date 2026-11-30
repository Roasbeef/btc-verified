import Txscript.Sighash.Contracts
import Txscript.Sighash.Struct

/-!
  # `bytes.Buffer.grow` and its helpers, from the standard library's bodies

  `bytes.Buffer.Write` and `WriteByte` make room with
  `tryGrowByReslice(n)` and, when that fails, `grow(n)`, which calls `Len`,
  possibly `Reset`, and `growSlice`. Perennial proves the four specs
  (`Perennial/Proof/bytes/`, with the byte-slice bounds of
  `Perennial/Golang/Theory/Plain.lean` and the lemmas of `BufferBasics.lean`);
  those modules are not built here, so this module re-proves them, with the
  proofs copied and the statements restated over this repository's copy of
  `ownBuffer` (`Contracts.lean`). The bodies are those of Perennial's
  translation of `bytes` (`Perennial.Code.bytes`, built), reached through the
  `MethodUnfold` instances of `bytes.Buffer.TypeAssumptions` and the
  `FuncUnfold` instance of `growSlice` (a field of Perennial's
  `bytes.Assumptions`).

  Checked claims:
  * `bytesPointsto_pos`, `arrayElems_bytes_bounds`,
    `typedPointsto_byte_array_bounds`: a non-empty byte points-to lies at
    addresses in `(0, maxAddr]`.
  * `ownSlice_bytes_len_le`, `ownSliceCap_bytes_le`, `ownSlice_bytes_cap_le`:
    an owned byte slice, its spare capacity, and its capacity are bounded by
    `maxAddr` (twice that for the capacity).
  * `ownSlice_reslice`: reslicing `s[:high]` within the capacity keeps the
    owned prefix.
  * `wpBufferLen`, `wpBufferTryGrowByReslice`, `wpGrowSlice`, `wpBufferGrow`:
    the specifications `BufferLenSpec`, `BufferTryGrowSpec`, `GrowSliceSpec`
    and `BufferGrowSpec` hold.
-/

set_option maxHeartbeats 800000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptSighash

section pos
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- A points-to of at least one byte is at a positive address. -/
theorem bytesPointsto_pos (l : Loc) (dq : DFrac) (bs : List w8) (h : bs ≠ []) :
    bytesPointsto (GF := GF) l dq bs ⊢ ⌜0 < l.addr⌝ := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs =>
    unfold bytesPointsto
    iintro ⟨Hb, _⟩
    iapply heapPointsto_pos l dq _ $$ Hb

/-- The element points-tos of at least one byte from `l` lie in `(0, maxAddr]`: each is a heap
points-to, and consecutive bytes are at consecutive addresses (`arrayIndexRef_plain`). -/
theorem arrayElems_bytes_bounds [GoSemanticsFunctions] [go.PreSemantics] (l : Loc) (bs : List w8)
    (dq : DFrac) (h : bs ≠ []) :
    arrayElems (GF := GF) l bs dq ⊢ ⌜0 < l.addr ∧ l.addr + bs.length ≤ maxAddr⌝ := by
  have head : ∀ (l : Loc) (b : w8), typedPointsto (GF := GF) (arrayIndexRef w8 0 l) b dq ⊢
      ⌜0 < l.addr ∧ l.addr < maxAddr⌝ := by
    intro l b
    rw [go.arrayIndexRef_0, typedPointsto_unseal]
    unfold typedPointstoWrap
    simp only [typedPointstoDef_heap]
    iintro ⟨Hb, _⟩
    icases heapPointsto_pos l dq _ $$ Hb with %H1
    icases heapPointsto_lt_maxAddr l dq _ $$ Hb with %H2
    ipureintro; exact ⟨H1, H2⟩
  induction bs generalizing l with
  | nil => exact absurd rfl h
  | cons b bs ih =>
    iintro He
    icases (arrayElems_cons l b bs dq).1 $$ He with ⟨Hb, Hbs⟩
    icases head l b $$ Hb with %Hl
    cases bs with
    | nil => ipureintro; simp; omega
    | cons b' bs' =>
      have e1 : arrayIndexRef w8 1 l = l +ₗ 1 := by
        have := go.arrayIndexRef_plain go.uint8 w8 1 1 1 l (.scalar _ _ .isPlainScalar_uint8)
          Hl.1 (by decide)
        simpa using this
      rw [e1]
      icases ih (l +ₗ 1) (by simp) $$ Hbs with %Ht
      ipureintro
      simp only [Loc.add, List.length_cons] at Ht ⊢
      omega

/-- An array of `n ≥ 1` bytes at `l` lies in `(0, maxAddr]`. -/
theorem typedPointsto_byte_array_bounds [GoSemanticsFunctions] [go.PreSemantics] (l : Loc)
    (n : Int) (a : GoArray w8 n) (dq : DFrac) (h : a.arr ≠ []) :
    typedPointsto (GF := GF) l a dq ⊢ ⌜0 < l.addr ∧ l.addr + n ≤ maxAddr⌝ := by
  obtain ⟨arr⟩ := a
  iintro H
  icases typedPointsto_split l _ dq $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨%Hlen, He⟩
  icases arrayElems_bytes_bounds l arr dq h $$ He with %Hb
  ipureintro
  omega

end pos

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An owned byte slice is at most `maxAddr` long: its bytes are at distinct addresses in
`(0, maxAddr]` (`typedPointsto_byte_array_bounds`). -/
theorem ownSlice_bytes_len_le (s : GoSlice) (dq : DFrac) (bs : List w8) :
    (s ↦*{dq} bs : IProp GF) ⊢ ⌜sint.Z s.len ≤ maxAddr⌝ := by
  iintro Hs
  ihave %Hlen := ownSlice_len $$ Hs
  by_cases h : bs = []
  · subst h
    ipureintro
    simp only [List.length_nil] at Hlen
    unfold maxAddr
    have : sint.Z s.len = 0 := by
      have h1 := Hlen.1; word
    omega
  rw [ownSlice_unseal]; unfold ownSliceDef
  icases Hs with (%H | ⟨H, %_⟩)
  · exact absurd H.2 h
  icases typedPointsto_byte_array_bounds _ _ (array.mk (sint.Z s.len) bs) dq h $$ H with %Hb
  ipureintro; omega

/-- An owned byte capacity is at most `maxAddr` long (as `ownSlice_bytes_len_le`). -/
theorem ownSliceCap_bytes_le (s : GoSlice) (dq : DFrac) :
    ownSliceCap (GF := GF) w8 s dq ⊢ ⌜sint.Z s.cap - sint.Z s.len ≤ maxAddr⌝ := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  iintro (%H | ⟨%H, %a, Ha⟩)
  · ipureintro; rw [H.2.2]; unfold maxAddr; omega
  · obtain ⟨arr⟩ := a
    by_cases h : arr = []
    · subst h
      icases array_len _ _ _ _ $$ Ha with %Hl
      ipureintro; simp only [List.length_nil] at Hl; unfold maxAddr; omega
    · icases typedPointsto_byte_array_bounds _ _ (array.mk _ arr) dq h $$ Ha with %Hb
      ipureintro; omega

/-- An owned byte slice with its capacity has a capacity of at most `2 * maxAddr`. -/
theorem ownSlice_bytes_cap_le (s : GoSlice) (bs : List w8) (dq dq' : DFrac) :
    (s ↦*{dq} bs ∗ ownSliceCap w8 s dq' : IProp GF) ⊢ ⌜sint.Z s.cap ≤ 2 * maxAddr⌝ := by
  iintro ⟨Hs, Hc⟩
  ihave %H1 := ownSlice_bytes_len_le $$ Hs
  ihave %H2 := ownSliceCap_bytes_le $$ Hc
  ipureintro; omega

/-- Reslicing `s` to `s[:high]` within its capacity: the new slice's first `len(s)` elements
are `s`'s (as far as it goes), the rest arbitrary, and it keeps the capacity. -/
theorem ownSlice_reslice {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (vs : List V) (high : w64)
    (hb : 0 ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap) :
    (s ↦* vs ∗ ownSliceCap V s (DFrac.own 1) : IProp GF) ⊢
      ∃ vs' : List V, slice.slice s V (W64 0) high ↦* vs' ∗
        ownSliceCap V (slice.slice s V (W64 0) high) (DFrac.own 1) ∗
        ⌜vs'.take vs.length = vs.take (sint.nat high)⌝ := by
  iintro ⟨Hs, Hc⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  by_cases h : sint.Z high ≤ sint.Z s.len
  · icases ownSlice_slice_with_cap (W64 0) high s vs ⟨by decide, by word, h⟩ $$ [$Hs $Hc]
      with ⟨-, Hs, Hc⟩
    iexists _
    iframe Hs Hc
    ipureintro
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
    rw [List.take_take]
    have : (sint.nat high : Int) = sint.Z high := by word
    have : (sint.nat s.len : Int) = sint.Z s.len := by word
    congr 1; omega
  · icases ownSlice_slice_into_capacity (W64 0) high s vs $$ [$Hs $Hc] with ⟨%vc, -, Hs, Hc⟩
    · ipureintro; exact ⟨by decide, hb.1, by omega, hb.2⟩
    iexists _
    iframe Hs Hc
    ipureintro
    simp only [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.take_left]
    have : (sint.nat high : Int) = sint.Z high := by word
    have : (sint.nat s.len : Int) = sint.Z s.len := by word
    rw [List.take_of_length_le (by omega)]

end lemmas

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]

/-- The `*Buffer` at `l` after growing it for `n` more bytes at the index `i`
(Perennial's `bytes.bufferGrown`): `buf` holds `i + n` bytes, of which
`buf[off:i]` are the unread bytes `bs`, with its spare capacity. -/
noncomputable def bufferGrown (l : Loc) (bs : List w8) (i n : w64) : IProp GF :=
  iprop(∃ (b : bytes.Buffer) (all : List w8), l ↦ b ∗ b.buf' ↦* all ∗
    ownSliceCap w8 b.buf' (DFrac.own 1) ∗
    ⌜0 ≤ sint.Z b.off' ∧ sint.Z b.off' ≤ sint.Z i ∧ all.length = sint.nat i + sint.nat n ∧
      (all.take (sint.nat i)).drop (sint.nat b.off') = bs⌝)

/-- `b.Len()` returns `len(b.buf) - b.off` (Perennial's `bytes.Buffer.Len.spec`). -/
abbrev BufferLenSpec : Prop :=
  ∀ (l : Loc) (b : bytes.Buffer) (dq : DFrac),
    {{ (l ↦{dq} b : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"Len")) (Val #()))
    {{ RET #(b.buf'.len - b.off'); l ↦{dq} b }}

/-- `b.tryGrowByReslice(n)` reslices `buf` for `n` more bytes when they fit in its
capacity (Perennial's `bytes.Buffer.tryGrowByReslice.spec`). -/
abbrev BufferTryGrowSpec : Prop :=
  ∀ (l : Loc) (b : bytes.Buffer) (all : List w8) (n : w64),
    {{ l ↦ b ∗ b.buf' ↦* all ∗ ownSliceCap w8 b.buf' (DFrac.own 1) ∗
        ⌜0 ≤ sint.Z n ∧ 0 ≤ sint.Z b.off' ∧ sint.nat b.off' ≤ all.length⌝ }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"tryGrowByReslice"))
        (Val #n))
    {{ (i : w64) (ok : Bool), RET (PairV #i #ok);
        if ok then bufferGrown (GF := GF) l (all.drop (sint.nat b.off')) i n
        else iprop(⌜sint.Z b.buf'.cap - sint.Z b.buf'.len < sint.Z n ∧ i = W64 0⌝ ∗
          l ↦ b ∗ b.buf' ↦* all ∗ ownSliceCap w8 b.buf' (DFrac.own 1)) }}

/-- `growSlice(s, n)` returns a fresh copy of `s` with room for `n` more bytes
(Perennial's `bytes.growSlice.spec`). -/
abbrev GrowSliceSpec : Prop :=
  ∀ (s : GoSlice) (dq : DFrac) (bs : List w8) (n : w64),
    {{ (s ↦*{dq} bs : IProp GF) ∗
        ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 2 * maxAddr ∧ sint.Z s.cap ≤ 2 * maxAddr⌝ }}
      (App (App (Val #(functions bytes.growSlice [])) (Val #s)) (Val #n))
    {{ (s' : GoSlice), RET #s';
        s ↦*{dq} bs ∗ s' ↦* bs ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        ⌜sint.Z s.len + sint.Z n ≤ sint.Z s'.cap⌝ }}

/-- `b.grow(n)` makes room for `n` more bytes and returns the index to write them
at (Perennial's `bytes.Buffer.grow.spec`). -/
abbrev BufferGrowSpec : Prop :=
  ∀ (l : Loc) (b : bytes.Buffer) (all : List w8) (n : w64),
    {{ l ↦ b ∗ b.buf' ↦* all ∗ ownSliceCap w8 b.buf' (DFrac.own 1) ∗
        ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ maxAddr ∧ 0 ≤ sint.Z b.off' ∧ sint.nat b.off' ≤ all.length⌝ }}
      (App (Val (l @!! go.GoType.PointerType bytes.Buffer.ty @!! go!"grow")) (Val #n))
    {{ (i : w64), RET #i; bufferGrown (GF := GF) l (all.drop (sint.nat b.off')) i n }}

/-- `BufferLenSpec` holds. -/
theorem wpBufferLen : BufferLenSpec (GF := GF) := by
  intro l b dq
  wp_start as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  iStructNamed Hl
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- `BufferTryGrowSpec` holds. -/
theorem wpBufferTryGrowByReslice : BufferTryGrowSpec (GF := GF) := by
  intro l b all n
  wp_start as ⟨Hl, Hbuf, Hcap, %Hpre⟩
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hpre Hlen Hwf ⊢
  iStructNamed Hl
  wp_auto
  wp_if_destruct
  · -- `n` more bytes fit: `b.buf = b.buf[:l+n]`
    have Hn : sint.Z (bb.len + n) = sint.Z bb.len + sint.Z n := by word
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (bb.len + n) ∧
        sint.Z (bb.len + n) ≤ sint.Z bb.cap := ⟨by decide, by word, by word⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_reslice bb all (bb.len + n) ⟨by word, by word⟩ $$ [$Hbuf $Hcap]
      with ⟨%all', Hbuf, Hcap, %Htk⟩
    ihave %Hlen' := ownSlice_len $$ Hbuf
    wp_auto
    iapply HΦ
    simp only [↓reduceIte]
    unfold bufferGrown
    iexists ⟨slice.slice bb w8 (W64 0) (bb.len + n), off, lr⟩, all'
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    simp only [slice.slice] at Hlen' ⊢
    have Hl1 : all'.length = sint.nat bb.len + sint.nat n := by
      rw [Hlen'.1]; word
    refine ⟨Hpre.2.1, by word, Hl1, ?_⟩
    rw [← Hlen.1, Htk, List.take_of_length_le (by rw [Hlen.1]; word)]
  · iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hbuf Hcap
    isplitr
    · ipureintro; exact ⟨by word, trivial⟩
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

/-- `GrowSliceSpec` holds, given the body of `growSlice`. -/
theorem wpGrowSlice [FuncUnfold bytes.growSlice [] bytes.growSlice.impl] :
    GrowSliceSpec (GF := GF) := by
  intro s dq bs n
  wp_start as ⟨Hs, %Hpre⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_auto
  wp_apply wp_with_defer_recover
  iintro %defer %pnc Hdefer Hpnc
  wp_auto
  have Hsl : sint.Z s.len ≤ 2 * maxAddr := by omega
  unfold maxAddr at Hpre Hsl
  wp_if_destruct
  · have Hcv : sint.Z s.len + sint.Z n ≤ sint.Z (W64 2 * s.cap) ∧ sint.Z (W64 2 * s.cap) ≤ 2 ^
      50 := by constructor <;> word
    wp_apply wp_slice_make2 (V := w8) (W64 2 * s.cap) $$ [] as %m ⟨Hm, Hmc⟩
    · ipureintro; omega
    ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
    wp_apply wp_slice_append slice.nil [] m _ (DFrac.own 1) $$ [$Hnil $Hnilc $Hm] as %b2 ⟨Hb2,
        Hb2c, -⟩
    ihave %Hb2l := ownSlice_len $$ Hb2
    ihave %Hb2w := ownSlice_wf $$ Hb2
    wp_apply wp_slice_copy_int b2 _ s bs dq $$ [$Hb2 $Hs] as %i ⟨%Hi, Hb2, Hs⟩
    simp only [List.nil_append, List.length_replicate] at Hb2l Hi ⊢
    have hL : (bs.length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    have hC : (sint.nat (W64 2 * s.cap) : Int) = sint.Z (W64 2 * s.cap) := by word
    have hle : bs.length ≤ sint.nat (W64 2 * s.cap) := by omega
    rw [Nat.min_eq_right hle] at Hi
    have Hi' : sint.Z i = sint.Z s.len := by rw [Hi, hL]
    have hi : sint.nat i = bs.length := by word
    rw [List.take_of_length_le hle] at *
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b2.cap :=
      ⟨by decide, by word, by word⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_slice_with_cap (W64 0) i b2 _ ⟨by decide, by word, by word⟩ $$ [$Hb2 $Hb2c]
      with ⟨-, Hb2, Hb2c⟩
    wp_auto
    wp_apply wp_recoverPanic $$ [$Hpnc] as Hpnc
    iapply HΦ
    iframe Hs Hb2c
    isplitl
    · rw [show subslice (sint.nat (W64 0)) (sint.nat i) _ = bs from ?_]
      · iexact Hb2
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
      rw [hi, List.take_left]
    · ipureintro; simp only [slice.slice]; word
  · have Hcv : sint.Z s.len + sint.Z n ≤ sint.Z (s.len + n) ∧ sint.Z (s.len + n) ≤ 2 ^ 50 := by
      constructor <;> word
    wp_apply wp_slice_make2 (V := w8) (s.len + n) $$ [] as %m ⟨Hm, Hmc⟩
    · ipureintro; omega
    ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
    ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
    wp_apply wp_slice_append slice.nil [] m _ (DFrac.own 1) $$ [$Hnil $Hnilc $Hm] as %b2 ⟨Hb2,
        Hb2c, -⟩
    ihave %Hb2l := ownSlice_len $$ Hb2
    ihave %Hb2w := ownSlice_wf $$ Hb2
    wp_apply wp_slice_copy_int b2 _ s bs dq $$ [$Hb2 $Hs] as %i ⟨%Hi, Hb2, Hs⟩
    simp only [List.nil_append, List.length_replicate] at Hb2l Hi ⊢
    have hL : (bs.length : Int) = sint.Z s.len := by rw [Hlen.1]; word
    have hC : (sint.nat (s.len + n) : Int) = sint.Z (s.len + n) := by word
    have hle : bs.length ≤ sint.nat (s.len + n) := by omega
    rw [Nat.min_eq_right hle] at Hi
    have Hi' : sint.Z i = sint.Z s.len := by rw [Hi, hL]
    have hi : sint.nat i = bs.length := by word
    rw [List.take_of_length_le hle] at *
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b2.cap :=
      ⟨by decide, by word, by word⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_slice_with_cap (W64 0) i b2 _ ⟨by decide, by word, by word⟩ $$ [$Hb2 $Hb2c]
      with ⟨-, Hb2, Hb2c⟩
    wp_auto
    wp_apply wp_recoverPanic $$ [$Hpnc] as Hpnc
    iapply HΦ
    iframe Hs Hb2c
    isplitl
    · rw [show subslice (sint.nat (W64 0)) (sint.nat i) _ = bs from ?_]
      · iexact Hb2
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
      rw [hi, List.take_left]
    · ipureintro; simp only [slice.slice]; word

/-- What `copy(b.buf, b.buf[b.off:])` leaves in `buf` (`wp_slice_copy_within`): its first
`len - off` bytes are the unread ones. -/
private theorem slide_contents (all : List w8) (z off len m : Nat) (hz : z = 0)
    (hlen : all.length = len) (hoff : off ≤ len) (hm : m = len - off) :
    m ≤ (all.take z ++ ((subslice off len all).take (len - z) ++
      (subslice z len all).drop (len - off)) ++ all.drop len).length ∧
    (all.take z ++ ((subslice off len all).take (len - z) ++
      (subslice z len all).drop (len - off)) ++ all.drop len).take m = all.drop off := by
  subst hz hm
  have h1 : (subslice off len all).take len = all.drop off := by
    simp only [subslice]
    rw [List.take_of_length_le (l := all) (by omega)]
    rw [List.take_of_length_le (by simp; omega)]
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, h1, List.append_assoc]
  constructor
  · simp; omega
  · exact List.take_left' (by simp; omega)

/-- `BufferGrowSpec` holds, given the specifications of `Len`,
`tryGrowByReslice` and `growSlice`. -/
theorem wpBufferGrow_of (wp_Len : BufferLenSpec (GF := GF))
    (wp_tryGrowByReslice : BufferTryGrowSpec (GF := GF))
    (wp_growSlice : GrowSliceSpec (GF := GF)) :
    BufferGrowSpec (GF := GF) := by
  intro l b all n
  wp_start as ⟨Hl, Hbuf, Hcap, %Hpre⟩
  wp_auto
  wp_apply wp_Len l b (DFrac.own 1) $$ [$Hl] as Hl
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hpre Hlen Hwf ⊢
  iStructNamed Hl
  -- `if m == 0 && b.off != 0 { b.Reset() }`: join with the buffer's unread bytes unchanged
  wp_join (iprop(∃ (b1 : bytes.Buffer) (all1 : List w8), b_ptr ↦ l ∗ l ↦ b1 ∗ b1.buf' ↦* all1 ∗
      ownSliceCap w8 b1.buf' (DFrac.own 1) ∗
      ⌜0 ≤ sint.Z b1.off' ∧ sint.nat b1.off' ≤ all1.length ∧
        all1.drop (sint.nat b1.off') = all.drop (sint.nat off) ∧
        b1.buf'.len - b1.off' = bb.len - off⌝) : IProp GF)
    with [b buf off lastRead Hbuf Hcap] as ⟨%b1, %all1, b, Hl, Hbuf, Hcap, %Hb1⟩
  · have Hm0' : bb.len - off = W64 0 := Hif
    have Hm0 : sint.Z bb.len = sint.Z off := by
      have := congrArg sint.Z Hif; word
    wp_if_destruct
    · wp_join_done
      iexists ⟨bb, W64 0, lr⟩, all
      iframe b Hbuf Hcap
      isplitl
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      exact ⟨Hpre.2.2.1, Hpre.2.2.2, rfl, rfl⟩
    · -- `b.Reset()`: `b.buf = b.buf[:0]`, `b.off = 0`
      wp_method_call
      wp_call
      wp_auto
      simp only [bytes.opInvalid]
      have Hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z bb.cap := ⟨by decide, by decide, by word⟩
      simp only [Hb0, _root_.and_self, ↓reduceIte]
      wp_auto
      icases ownSlice_slice_with_cap (W64 0) (W64 0) bb all ⟨by decide, by decide, by word⟩
        $$ [$Hbuf $Hcap] with ⟨Hbuf, -, Hcap⟩
      wp_join_done
      iexists ⟨slice.slice bb w8 (W64 0) (W64 0), W64 0, W8 0⟩, all.take (sint.nat (W64 0))
      iframe b Hbuf Hcap
      isplitl
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      simp only [slice.slice]
      have h0 : sint.nat (W64 0) = 0 := rfl
      have hal : all.length ≤ sint.nat off := by
        have := Hlen.1; have : sint.nat bb.len = sint.nat off := by word
        omega
      refine ⟨by decide, by simp [h0], ?_, by rw [Hm0']; word⟩
      rw [List.drop_eq_nil_of_le hal]
      simp [h0]
  · iexists ⟨bb, off, lr⟩, all
    iframe b Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    exact ⟨Hpre.2.2.1, Hpre.2.2.2, rfl, rfl⟩
  rw [← Hb1.2.2.1]
  wp_apply wp_tryGrowByReslice l b1 all1 n $$ [$Hl $Hbuf $Hcap] as %i %ok Hres
  · ipureintro; exact ⟨Hpre.1, Hb1.1, Hb1.2.1⟩
  cases ok
  rotate_left
  · -- the bytes fit: `return i`
    simp only [↓reduceIte]
    wp_auto
    iapply HΦ $$ Hres
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hres with ⟨%Hfit, Hl, Hbuf, Hcap⟩
  ihave %Hlb := ownSlice_bytes_len_le $$ Hbuf
  ihave %Hcb := ownSliceCap_bytes_le $$ Hcap
  ihave %Hlen1 := ownSlice_len $$ Hbuf
  ihave %Hwf1 := ownSlice_wf $$ Hbuf
  obtain ⟨bb1, off1, lr1⟩ := b1
  simp only at Hb1 Hfit Hlb Hcb Hlen1 Hwf1 ⊢
  unfold maxAddr at Hlb Hcb Hpre
  iStructNamed Hl
  wp_auto
  rw [← Hb1.2.2.2]
  by_cases hnil : bb1 = slice.nil
  · have Hall1 : all1 = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hlen1.1, hnil]; rfl
    have Hoff1 : off1 = W64 0 := by
      have := Hb1.2.1; rw [Hall1] at this; simp at this; word
    rw [decide_eq_true hnil]
    try simp only [_root_.decide_true, ↓reduceIte]
    try wp_auto
    wp_if_destruct
    · -- `b.buf = make([]byte, n, smallBufferSize)`, `return 0`
      wp_apply wp_slice_make3 (V := w8) n (W64 64) ⟨Hpre.1, by word⟩ as %nb ⟨Hbuf', Hcap', -⟩
      iapply HΦ
      unfold bufferGrown
      iexists ⟨nb, W64 0, lr1⟩, _
      iframe Hbuf' Hcap'
      isplitl
      · rw [← Hoff1]
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      subst Hall1 Hoff1
      simp
    · -- (`n > smallBufferSize`)
      try wp_auto
      wp_if_destruct
      · -- slide the unread bytes down: `copy(b.buf, b.buf[b.off:])`
        have hcopy := wp_slice_copy_within (GF := GF) (st := go.GoType.SliceType go.byte) (t :=
            go.byte)
          (V := w8) bb1 all1 (W64 0) bb1.len off1 bb1.len ⟨by decide, by word, by word⟩
          ⟨Hb1.1, by word, by word⟩ (s := .NotStuck) (E := ⊤)
        rw [← slice_slice_trivial] at hcopy
        have Hbs : 0 ≤ sint.Z off1 ∧ sint.Z off1 ≤ sint.Z bb1.len ∧ sint.Z bb1.len ≤ sint.Z
            bb1.cap :=
          ⟨Hb1.1, by word, Hwf1.2⟩
        simp only [Hbs, _root_.and_self, ↓reduceIte]
        wp_apply hcopy $$ [$Hbuf] as %k ⟨-, Hbuf⟩
        try rw [show sint.nat (W64 0) = 0 from rfl]
        obtain ⟨Hnm, Hm⟩ := slide_contents all1 0 (sint.nat off1) (sint.nat bb1.len)
          (sint.nat (bb1.len - off1)) rfl Hlen1.1 (by word) (by word)
        have Hcapm : sint.Z (bb1.len - off1) + sint.Z n ≤ sint.Z bb1.cap := by word
        try wp_auto
        have h00 : sint.Z (W64 0) = 0 := rfl
        have HM : sint.Z (bb1.len - off1) = sint.Z bb1.len - sint.Z off1 := by word
        have Hmn' : sint.Z ((bb1.len - off1) + n) = sint.Z (bb1.len - off1) + sint.Z n := by word
        have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ((bb1.len - off1) + n) ∧
            sint.Z ((bb1.len - off1) + n) ≤ sint.Z (bb1).cap := ⟨by decide, by omega, by omega⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        icases ownSlice_reslice (bb1) _ ((bb1.len - off1) + n) ⟨by omega, by omega⟩ $$ [$Hbuf $Hcap]
          with ⟨%nall', Hbuf, Hcap, %Htk⟩
        ihave %Hlen' := ownSlice_len $$ Hbuf
        try wp_auto
        iapply HΦ
        unfold bufferGrown
        iexists ⟨slice.slice (bb1) w8 (W64 0) ((bb1.len - off1) + n), W64 0, lr1⟩, nall'
        iframe Hbuf Hcap
        isplitl
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        ipureintro
        simp only [slice.slice] at Hlen' ⊢
        refine ⟨by decide, by word, ?_, ?_⟩
        · rw [Hlen'.1]; word
        · have hmn : sint.nat (bb1.len - off1) ≤ sint.nat ((bb1.len - off1) + n) := by word
          have e := congrArg (List.take (sint.nat (bb1.len - off1))) Htk
          rw [List.take_take, List.take_take, Nat.min_eq_left Hnm, Nat.min_eq_left hmn] at e
          rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, e, Hm]

      · wp_if_destruct
        · exfalso; unfold bytes.maxInt at *; word
        -- `b.buf = growSlice(b.buf[b.off:], b.off+n)`
        have Hb : 0 ≤ sint.Z off1 ∧ sint.Z off1 ≤ sint.Z bb1.len ∧ sint.Z bb1.len ≤ sint.Z
            bb1.cap :=
          ⟨Hb1.1, by word, Hwf1.2⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        icases (ownSlice_split_all off1 bb1 _ _ ⟨Hb1.1, by word⟩).1 $$ Hbuf with ⟨-, Hbuf2⟩
        try wp_auto
        wp_apply wp_growSlice $$ [$Hbuf2] as %nb ⟨-, Hbuf, Hcap', %Hnb⟩
        · ipureintro; simp only [slice.slice]; unfold maxAddr; refine ⟨by word, by word, by word⟩
        iclear Hcap
        irename Hcap' => Hcap
        have Hnm : sint.nat (bb1.len - off1) ≤ (all1.drop (sint.nat off1)).length := by
          rw [List.length_drop, Hlen1.1]; word
        have Hm : (all1.drop (sint.nat off1)).take (sint.nat (bb1.len - off1)) = all1.drop
            (sint.nat off1) := by
          apply List.take_of_length_le; rw [List.length_drop, Hlen1.1]; word
        have Hcapm : sint.Z (bb1.len - off1) + sint.Z n ≤ sint.Z nb.cap := by
          simp only [slice.slice] at Hnb; word
        try wp_auto
        have h00 : sint.Z (W64 0) = 0 := rfl
        have HM : sint.Z (bb1.len - off1) = sint.Z bb1.len - sint.Z off1 := by word
        have Hmn' : sint.Z ((bb1.len - off1) + n) = sint.Z (bb1.len - off1) + sint.Z n := by word
        have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ((bb1.len - off1) + n) ∧
            sint.Z ((bb1.len - off1) + n) ≤ sint.Z (nb).cap := ⟨by decide, by omega, by omega⟩
        simp only [Hb, _root_.and_self, ↓reduceIte]
        icases ownSlice_reslice (nb) _ ((bb1.len - off1) + n) ⟨by omega, by omega⟩ $$ [$Hbuf $Hcap]
          with ⟨%nall', Hbuf, Hcap, %Htk⟩
        ihave %Hlen' := ownSlice_len $$ Hbuf
        try wp_auto
        iapply HΦ
        unfold bufferGrown
        iexists ⟨slice.slice (nb) w8 (W64 0) ((bb1.len - off1) + n), W64 0, lr1⟩, nall'
        iframe Hbuf Hcap
        isplitl
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        ipureintro
        simp only [slice.slice] at Hlen' ⊢
        refine ⟨by decide, by word, ?_, ?_⟩
        · rw [Hlen'.1]; word
        · have hmn : sint.nat (bb1.len - off1) ≤ sint.nat ((bb1.len - off1) + n) := by word
          have e := congrArg (List.take (sint.nat (bb1.len - off1))) Htk
          rw [List.take_take, List.take_take, Nat.min_eq_left Hnm, Nat.min_eq_left hmn] at e
          rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, e, Hm]


  · rw [decide_eq_false hnil]
    try simp only [Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_if_destruct
    · -- slide the unread bytes down: `copy(b.buf, b.buf[b.off:])`
      have hcopy := wp_slice_copy_within (GF := GF) (st := go.GoType.SliceType go.byte) (t :=
          go.byte)
        (V := w8) bb1 all1 (W64 0) bb1.len off1 bb1.len ⟨by decide, by word, by word⟩
        ⟨Hb1.1, by word, by word⟩ (s := .NotStuck) (E := ⊤)
      rw [← slice_slice_trivial] at hcopy
      have Hbs : 0 ≤ sint.Z off1 ∧ sint.Z off1 ≤ sint.Z bb1.len ∧ sint.Z bb1.len ≤ sint.Z bb1.cap :=
        ⟨Hb1.1, by word, Hwf1.2⟩
      simp only [Hbs, _root_.and_self, ↓reduceIte]
      wp_apply hcopy $$ [$Hbuf] as %k ⟨-, Hbuf⟩
      try rw [show sint.nat (W64 0) = 0 from rfl]
      obtain ⟨Hnm, Hm⟩ := slide_contents all1 0 (sint.nat off1) (sint.nat bb1.len)
        (sint.nat (bb1.len - off1)) rfl Hlen1.1 (by word) (by word)
      have Hcapm : sint.Z (bb1.len - off1) + sint.Z n ≤ sint.Z bb1.cap := by word
      try wp_auto
      have h00 : sint.Z (W64 0) = 0 := rfl
      have HM : sint.Z (bb1.len - off1) = sint.Z bb1.len - sint.Z off1 := by word
      have Hmn' : sint.Z ((bb1.len - off1) + n) = sint.Z (bb1.len - off1) + sint.Z n := by word
      have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ((bb1.len - off1) + n) ∧
          sint.Z ((bb1.len - off1) + n) ≤ sint.Z (bb1).cap := ⟨by decide, by omega, by omega⟩
      simp only [Hb, _root_.and_self, ↓reduceIte]
      icases ownSlice_reslice (bb1) _ ((bb1.len - off1) + n) ⟨by omega, by omega⟩ $$ [$Hbuf $Hcap]
        with ⟨%nall', Hbuf, Hcap, %Htk⟩
      ihave %Hlen' := ownSlice_len $$ Hbuf
      try wp_auto
      iapply HΦ
      unfold bufferGrown
      iexists ⟨slice.slice (bb1) w8 (W64 0) ((bb1.len - off1) + n), W64 0, lr1⟩, nall'
      iframe Hbuf Hcap
      isplitl
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      simp only [slice.slice] at Hlen' ⊢
      refine ⟨by decide, by word, ?_, ?_⟩
      · rw [Hlen'.1]; word
      · have hmn : sint.nat (bb1.len - off1) ≤ sint.nat ((bb1.len - off1) + n) := by word
        have e := congrArg (List.take (sint.nat (bb1.len - off1))) Htk
        rw [List.take_take, List.take_take, Nat.min_eq_left Hnm, Nat.min_eq_left hmn] at e
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, e, Hm]

    · wp_if_destruct
      · exfalso; unfold bytes.maxInt at *; word
      -- `b.buf = growSlice(b.buf[b.off:], b.off+n)`
      have Hb : 0 ≤ sint.Z off1 ∧ sint.Z off1 ≤ sint.Z bb1.len ∧ sint.Z bb1.len ≤ sint.Z bb1.cap :=
        ⟨Hb1.1, by word, Hwf1.2⟩
      simp only [Hb, _root_.and_self, ↓reduceIte]
      icases (ownSlice_split_all off1 bb1 _ _ ⟨Hb1.1, by word⟩).1 $$ Hbuf with ⟨-, Hbuf2⟩
      try wp_auto
      wp_apply wp_growSlice $$ [$Hbuf2] as %nb ⟨-, Hbuf, Hcap', %Hnb⟩
      · ipureintro; simp only [slice.slice]; unfold maxAddr; refine ⟨by word, by word, by word⟩
      iclear Hcap
      irename Hcap' => Hcap
      have Hnm : sint.nat (bb1.len - off1) ≤ (all1.drop (sint.nat off1)).length := by
          rw [List.length_drop, Hlen1.1]; word
      have Hm : (all1.drop (sint.nat off1)).take (sint.nat (bb1.len - off1)) = all1.drop (sint.nat
          off1) := by
        apply List.take_of_length_le; rw [List.length_drop, Hlen1.1]; word
      have Hcapm : sint.Z (bb1.len - off1) + sint.Z n ≤ sint.Z nb.cap := by
        simp only [slice.slice] at Hnb; word
      try wp_auto
      have h00 : sint.Z (W64 0) = 0 := rfl
      have HM : sint.Z (bb1.len - off1) = sint.Z bb1.len - sint.Z off1 := by word
      have Hmn' : sint.Z ((bb1.len - off1) + n) = sint.Z (bb1.len - off1) + sint.Z n := by word
      have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ((bb1.len - off1) + n) ∧
          sint.Z ((bb1.len - off1) + n) ≤ sint.Z (nb).cap := ⟨by decide, by omega, by omega⟩
      simp only [Hb, _root_.and_self, ↓reduceIte]
      icases ownSlice_reslice (nb) _ ((bb1.len - off1) + n) ⟨by omega, by omega⟩ $$ [$Hbuf $Hcap]
        with ⟨%nall', Hbuf, Hcap, %Htk⟩
      ihave %Hlen' := ownSlice_len $$ Hbuf
      try wp_auto
      iapply HΦ
      unfold bufferGrown
      iexists ⟨slice.slice (nb) w8 (W64 0) ((bb1.len - off1) + n), W64 0, lr1⟩, nall'
      iframe Hbuf Hcap
      isplitl
      · iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ipureintro
      simp only [slice.slice] at Hlen' ⊢
      refine ⟨by decide, by word, ?_, ?_⟩
      · rw [Hlen'.1]; word
      · have hmn : sint.nat (bb1.len - off1) ≤ sint.nat ((bb1.len - off1) + n) := by word
        have e := congrArg (List.take (sint.nat (bb1.len - off1))) Htk
        rw [List.take_take, List.take_take, Nat.min_eq_left Hnm, Nat.min_eq_left hmn] at e
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, e, Hm]

/-- `BufferGrowSpec` holds, given the body of `growSlice`. -/
theorem wpBufferGrow [FuncUnfold bytes.growSlice [] bytes.growSlice.impl] :
    BufferGrowSpec (GF := GF) :=
  wpBufferGrow_of wpBufferLen wpBufferTryGrowByReslice wpGrowSlice

end specs
end TxscriptSighash
end Perennial
