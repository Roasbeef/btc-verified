import Txscript.Crypto.Hash.Sha256Block
import Txscript.Crypto.Hash.GoStd

/-!
  # Go's SHA-256 digest object

  The methods of `crypto/internal/fips140/sha256.Digest` (Go 1.26.11,
  `sha256.go`, translated in `Sha256Goose.lean`) and the two functions of
  `crypto/sha256` built on them:

  * `Reset` sets the chaining words to FIPS 180-4's initial ones and the
    counts to zero; `New` allocates a `Digest` and resets it.
  * `Write(p)` fills the buffer `x` up to a block (compressing it when
    full), compresses `p`'s whole blocks in place, at most `maxAsmSize`
    (64 KiB) bytes per call of `block`, and copies the rest into `x`.
  * `checkSum` pads (`0x80`, zeros to 56 bytes mod 64, the 64-bit big-endian
    bit length, from a 72-byte scratch array), checks the buffer is empty
    and writes the eight chaining words big-endian into a 32-byte array.
  * `Sum(in)` records the FIPS service indicator (`RecordApproved`), copies
    the digest, runs `checkSum` on the copy and returns `append(in,
    hash[:]...)`. `wpSum` states this for any `in`: the result is what
    `append` returns; `wpSumNil` (`in = nil`, a fresh slice) and `wpSumInto`
    (`in = out[:0]` of a 32-byte array `out`, which receives the digest) are
    its two uses.
  * `crypto/sha256.New` converts `fips140/sha256.New()` to a `hash.Hash`;
    `crypto/sha256.Sum256(data)` is `New`, `Write(data)` and
    `Sum(sum[:0])` through that interface value, returning `sum`. In both
    the BoringCrypto branch is not taken: Goose evaluates the constant
    `boring.Enabled`, `false` in a build without `boringcrypto`.

  The digest state is `absorbed v m`: the chaining words are the compression
  of `m`'s full blocks, the buffer holds the rest of `m`, `len` is `m`'s
  length and `is224` is false (a SHA-256, not a SHA-224, digest).

  `RecordApprovedSpec` is the one function without a body here
  (`crypto/internal/fips140`, which Goose rejects): it sets a per-goroutine
  service indicator through the runtime and touches no memory a proof
  owns, which the specification states as returning with no resources.

  Checked claims:
  * `absorbedHX_fill`, `absorbedHX_fill_block`, `absorbedHX_blocks`,
    `absorbedHX_tail`: each buffer update of `Write` keeps the invariant.
  * `wpReset`, `wpNew`, `wpWrite`, `wpCheckSum`, `wpSum`, `wpSumNil`,
    `wpSumInto`: the digest methods.
  * `wpHashNew`, `wpSum256`: `crypto/sha256.New` and `Sum256`.
-/

set_option maxHeartbeats 3200000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace S256Go

open crypto.internal.fips140.sha256
open S256 (St compress compressAll stArr sched)
open crypto.sha1 (bytes32)

/-- **A digest's chaining words `h`, buffer `x` and count `nx` after absorbing `m`**: the words
are the compression of `m`'s full blocks, and the buffer holds the rest of `m` (fewer than 64
bytes) in its first `nx` bytes. -/
def absorbedHX [GooseExts] (h : GoArray w32 8) (x : List w8) (nx : w64) (m : List w8) : Prop :=
  h = stArr (compressAll S256.init m) ∧
  sint.Z nx = (m.length % 64 : Nat) ∧
  x.take (m.length % 64) = m.drop (64 * (m.length / 64))

/-- **The SHA-256 digest `d` has absorbed the message `m`** (`absorbedHX`): its `len` is `m`'s
length (mod 2^64, as Go's `uint64` counts it), and it is a SHA-256, not a SHA-224, digest. -/
def absorbed [GooseExts] (d : Digest) (m : List w8) : Prop :=
  absorbedHX d.h' d.x'.arr d.nx' m ∧ d.len' = W64 m.length ∧ d.is224' = false

/-- Appending fewer bytes than the buffer has room for. -/
theorem absorbedHX_fill [GooseExts] (h : GoArray w32 8) (x : List w8) (nx : w64) (m c : List w8)
    (H : absorbedHX h x nx m) (hx : x.length = 64) (hc : m.length % 64 + c.length < 64) :
    absorbedHX h (x.take (m.length % 64) ++ (c ++ (x.drop (m.length % 64)).drop c.length))
      (nx + W64 (c.length : Int)) (m ++ c) := by
  obtain ⟨Hh, Hnx, Hx⟩ := H
  refine ⟨by rw [S256.compressAll_append_short _ _ _ hc]; exact Hh, ?_, ?_⟩
  · have : (m ++ c).length % 64 = m.length % 64 + c.length := by
      simp only [List.length_append]; omega
    rw [this]; word
  · have e1 : (m ++ c).length % 64 = m.length % 64 + c.length := by
      simp only [List.length_append]; omega
    have e2 : (m ++ c).length / 64 = m.length / 64 := by simp only [List.length_append]; omega
    have hr : (x.take (m.length % 64)).length = m.length % 64 := by simp; omega
    rw [e1, e2, List.take_append, hr, List.take_of_length_le (by omega),
      show m.length % 64 + c.length - m.length % 64 = c.length by omega,
      List.take_append, List.take_of_length_le (Nat.le_refl _), Nat.sub_self,
      List.take_zero, List.append_nil, List.drop_append_of_le_length (by omega), Hx]

/-- With `nx = 0`, `m` is a whole number of blocks. -/
theorem absorbedHX_mod0 [GooseExts] (h : GoArray w32 8) (x : List w8) (m : List w8)
    (H : absorbedHX h x (W64 0) m) : m.length % 64 = 0 := by
  have := H.2.1; simp only [show sint.Z (W64 0) = 0 from rfl] at this; omega

/-- Filling the buffer up to a block, which `block` then compresses. -/
theorem absorbedHX_fill_block [GooseExts] (hs : St) (x : List w8) (nx : w64) (m c : List w8)
    (H : absorbedHX (stArr hs) x nx m) (hc : c.length = 64 - m.length % 64)
    (x'' : List w8) :
    absorbedHX (stArr (compressAll hs (x.take (m.length % 64) ++ c))) x'' (W64 0) (m ++ c) := by
  obtain ⟨Hh, Hnx, Hx⟩ := H
  have hs' : hs = compressAll S256.init m := S256.stArr_inj _ _ Hh
  have hm : m ++ c = m.take (64 * (m.length / 64)) ++ (x.take (m.length % 64) ++ c) := by
    rw [Hx, ← List.append_assoc, List.take_append_drop]
  have hlen : (m ++ c).length % 64 = 0 := by simp only [List.length_append, hc]; omega
  have hca : compressAll S256.init (m ++ c) = compressAll hs (x.take (m.length % 64) ++ c) := by
    rw [hm, S256.compressAll_append _ _ _ (by simp; omega), ← S256.compressAll_take, ← hs']
  refine ⟨by rw [hca], ?_, ?_⟩
  · rw [hlen]; rfl
  · rw [hlen, List.take_zero]
    symm; apply List.drop_eq_nil_of_le; omega

/-- Compressing whole blocks into a digest with an empty buffer. -/
theorem absorbedHX_blocks [GooseExts] (hs : St) (x : List w8) (m c : List w8)
    (H : absorbedHX (stArr hs) x (W64 0) m) (hc : c.length % 64 = 0) :
    absorbedHX (stArr (compressAll hs c)) x (W64 0) (m ++ c) := by
  have hm0 := absorbedHX_mod0 _ _ _ H
  obtain ⟨Hh, Hnx, Hx⟩ := H
  have hs' : hs = compressAll S256.init m := S256.stArr_inj _ _ Hh
  have hlen : (m ++ c).length % 64 = 0 := by simp only [List.length_append]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [S256.compressAll_append _ _ _ hm0, hs']
  · rw [hlen]; rfl
  · rw [hlen, List.take_zero]
    symm; apply List.drop_eq_nil_of_le; omega

/-- Copying the last bytes (fewer than a block) into an empty buffer. -/
theorem absorbedHX_tail [GooseExts] (h : GoArray w32 8) (x : List w8) (m c : List w8) (n : w64)
    (H : absorbedHX h x (W64 0) m) (hc : c.length < 64) (hn : sint.Z n = (c.length : Int)) :
    absorbedHX h (c ++ x.drop c.length) n (m ++ c) := by
  have hm0 := absorbedHX_mod0 _ _ _ H
  obtain ⟨Hh, Hnx, Hx⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · rw [S256.compressAll_append_short _ _ _ (by omega)]; exact Hh
  · rw [hn]; simp only [List.length_append]; omega
  · have e1 : (m ++ c).length % 64 = c.length := by simp only [List.length_append]; omega
    have e2 : 64 * ((m ++ c).length / 64) = m.length := by simp only [List.length_append]; omega
    rw [e1, e2, List.take_left' rfl, List.drop_left]

/-- Go's `sha256` of the padded message's compression: the padded message is whole blocks. -/
theorem pad_length (m : List w8) : (crypto.sha1.pad m).length % 64 = 0 := by
  simp [crypto.sha1.pad, crypto.sha1.bytes64]; omega

/-- A store of a word after the words `P` (of length `k`) into a 32-byte digest array whose
rest is zeros. -/
theorem put32_step (P : List w8) (g : w32) (n k : Nat) (hk : P.length = k) :
    (P ++ List.replicate n (W8 0)).take k ++
      (bytes32 g ++ (P ++ List.replicate n (W8 0)).drop (k + 4)) =
    P ++ bytes32 g ++ List.replicate (n - 4) (W8 0) := by
  subst hk
  have h2 : (P ++ List.replicate n (W8 0)).drop (P.length + 4) = List.replicate (n - 4) (W8 0) := by
    rw [← List.drop_drop, List.drop_left' rfl, List.drop_replicate]
  rw [List.take_left' rfl, h2, List.append_assoc]

/-- The first store of a word into the zeroed 32-byte digest array. -/
theorem put32_first (g : w32) :
    (List.replicate 32 (W8 0)).take 0 ++
      (bytes32 g ++ (List.replicate 32 (W8 0)).drop (0 + 4)) =
    bytes32 g ++ List.replicate 28 (W8 0) := by
  simp

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `crypto/internal/fips140.RecordApproved()` returns, with no resources. -/
abbrev RecordApprovedSpec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! crypto.internal.fips140.RecordApproved)) (Val #()))
  {{ RET #(); True }}

/-- `d.Write(p)` of a digest that has absorbed `m` absorbs `p`, and returns `len(p)` and
`nil`. -/
abbrev WriteSpec : Prop :=
  ∀ (d : Loc) (v : Digest) (m : List w8) (p : GoSlice) (dq : DFrac) (bs : List w8),
    absorbed v m →
    {{ (sha256K ∗ d ↦ v ∗ p ↦*{dq} bs : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"Write")) (Val #p))
    {{ RET (PairV #(W64 (bs.length : Int)) #interface.nil);
        ∃ v' : Digest, d ↦ v' ∗ ⌜absorbed v' (m ++ bs)⌝ ∗ p ↦*{dq} bs }}

/-- `d.checkSum()` of a digest that has absorbed `m` returns the SHA-256 digest of `m`, and
leaves a SHA-256 digest. -/
abbrev CheckSumSpec : Prop :=
  ∀ (d : Loc) (v : Digest) (m : List w8),
    absorbed v m →
    {{ (sha256K ∗ d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"checkSum")) (Val #()))
    {{ RET #(array.mk 32 (S256.sha256 m) : GoArray w8 32);
        ∃ v' : Digest, d ↦ v' ∗ ⌜v'.is224' = false⌝ }}

end specs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `BEPutUint32` of `crypto/internal/fips140deps/byteorder` is `internal/byteorder`'s. -/
theorem wpBEPutUint32F [crypto.internal.fips140deps.byteorder.Assumptions]
    (b : GoSlice) (space rem : List w8) (v : w32) (hs : space.length = 4) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (@! crypto.internal.fips140deps.byteorder.BEPutUint32)) (Val #b)) (Val #v))
    {{ RET #(); b ↦* ((u32Le v).reverse ++ rem) }} := by
  wp_start as Hb
  wp_auto
  wp_apply (wpBEPutUint32 b space rem v hs) $$ [Hb] as Hb
  · iexact Hb
  wp_end

/-- `BEPutUint64` of `crypto/internal/fips140deps/byteorder` is `internal/byteorder`'s. -/
theorem wpBEPutUint64F [crypto.internal.fips140deps.byteorder.Assumptions]
    (b : GoSlice) (space rem : List w8) (v : w64) (hs : space.length = 8) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val (@! crypto.internal.fips140deps.byteorder.BEPutUint64)) (Val #b)) (Val #v))
    {{ RET #(); b ↦* ((u64Le v).reverse ++ rem) }} := by
  wp_start as Hb
  wp_auto
  wp_apply (wpBEPutUint64 b space rem v hs) $$ [Hb] as Hb
  · iexact Hb
  wp_end

/-- `d.Reset()` of a SHA-256 digest sets the chaining words to the initial ones and the counts
to `0`: `d` has absorbed nothing. -/
theorem wpReset [Digest.TypeAssumptions] (d : Loc) (v : Digest) (h224 : v.is224' = false) :
    {{ (d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"Reset")) (Val #()))
    {{ RET #(); ∃ v' : Digest, d ↦ v' ∗ ⌜absorbed v' []⌝ }} := by
  wp_start as Hd
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  obtain ⟨⟨harr⟩, x, nx, len, is224⟩ := v
  simp only at h224
  subst h224
  ihave %Hhl := array_len _ _ _ _ $$ [Hd]
  · iStructNamed Hd
    iexact h
  iStructNamed Hd
  wp_auto
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, harr = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match harr, Hhl with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  icases array_acc (V := w32) _ (sint.Z (W64 0)) _ _ _ a0 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 1 _ _ _ a1 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 2 _ _ _ a2 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 3 _ _ _ a3 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 4 _ _ _ a4 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 5 _ _ _ a5 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 6 _ _ _ a6 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 7 _ _ _ a7 (by decide) (by simp) $$ h with ⟨He, h⟩
  wp_auto
  ihave h := h $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  iapply HΦ
  iexists ⟨stArr S256.init, x, W64 0, W64 0, false⟩
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro
  refine ⟨⟨?_, rfl, by simp⟩, rfl, rfl⟩
  rw [S256.compressAll_short _ _ (by simp)]

/-- `fips140/sha256.New()` returns a fresh `*Digest` that has absorbed nothing. -/
theorem wpNew [FuncUnfold New [] New.impl] [Digest.TypeAssumptions] :
    {{ (True : IProp GF) }}
      (App (Val (@! New)) (Val #()))
    {{ (p : Loc), RET #p; ∃ v : Digest, p ↦ v ∗ ⌜absorbed v []⌝ }} := by
  wp_start
  wp_auto
  wp_apply wpReset _ (_root_.Perennial.zero_val Digest) rfl $$ [«$r0»] as ⟨%v', Hd, %Hv'⟩
  · iexact «$r0»
  iapply HΦ
  iexists v'
  iframe
  ipureintro; exact Hv'

/-- With `_K` initialised, `d.Write(p)` of a digest that has absorbed `m` absorbs `p` and
returns `len(p)` and nil (`WriteSpec`). -/
theorem wpWrite [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions] : WriteSpec (GF := GF) (hG := hG) := by
  intro d v m p dq bs Habs
  have wp_block := wpBlock (GF := GF) (hG := hG)
  simp only [sha256K]
  wp_start as ⟨#HK, Hd, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  ihave %Hplen := ownSlice_len _ _ _ $$ Hp
  obtain ⟨⟨harr⟩, ⟨xl⟩, nx, len, is224⟩ := v
  obtain ⟨⟨Hh, Hnx, Hx⟩, Hlen, H224⟩ := Habs
  simp only at Hh Hnx Hx Hlen H224
  subst H224
  iStructNamed Hd
  ihave %Hxl := array_len _ _ _ _ $$ x
  wp_auto
  rw [Hh]
  wp_join iprop(∃ (m1 rest : List w8) (p1 : GoSlice) (hs : St) (xl1 : List w8) (nx1 : w64),
      "%HR" ∷ ⌜m1 ++ rest = m ++ bs ∧ absorbedHX (stArr hs) xl1 nx1 m1 ∧
        xl1.length = 64 ∧ (rest = [] ∨ nx1 = W64 0)⌝ ∗
      "h" ∷ d.[Digest, go!"h"] ↦ stArr hs ∗
      "x" ∷ d.[Digest, go!"x"] ↦ (array.mk 64 xl1 : GoArray w8 64) ∗
      "nx" ∷ d.[Digest, go!"nx"] ↦ nx1 ∗
      "p" ∷ p_ptr ↦ p1 ∗ "Hp" ∷ p1 ↦*{dq} rest ∗ "Hrest" ∷ (p1 ↦*{dq} rest -∗ p ↦*{dq} bs) ∗
      "d" ∷ d_ptr ↦ d)
    with [h x nx p Hp d] as ⟨%m1, %rest, %p1, %hs, %xl1, %nx1, %HR, h, x, nx, p, Hp, Hrest, d⟩
  · -- `nx > 0`: fill the buffer from `p`
    have h0 : sint.Z (W64 0) = 0 := rfl
    have hr0 : 0 < m.length % 64 := by omega
    have hnxZ : sint.Z nx = ((m.length % 64 : Nat) : Int) := Hnx
    have h64 : sint.Z (W64 64) = 64 := rfl
    rw [if_pos ⟨by omega, by omega, by omega⟩]
    -- the buffer's free part `d.x[nx:]`, as a slice
    have hsplit := array_split (V := w8) (GF := GF) nx (d.[Digest, go!"x"]) (DFrac.own 1)
      64 (array.mk 64 xl) ⟨by omega, by omega⟩
    icases hsplit.1 $$ x with ⟨x1, x2⟩
    have hk : 64 - sint.Z nx = (((64 - m.length % 64 : Nat)) : Int) := by omega
    have hk' : W64 64 - nx = W64 (((64 - m.length % 64 : Nat)) : Int) := by word
    have hnxn : sint.nat nx = m.length % 64 := by word
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ x2
    ihave Hdst : (slice.mk (arrayIndexRef w8 (sint.Z nx) d.[Digest, go!"x"])
        (W64 64 - nx) (W64 64 - nx) ↦* xl.drop (m.length % 64)) $$ [x2]
    · rw [hk', hk, hnxn]
      iapply crypto.sha1.slice_of_array _ _ (by omega) _ _ _ (Int.le_refl _)
      iexact x2
    wp_auto
    wp_apply wp_slice_copy_int (V := w8) _ _ p bs dq $$ [Hdst Hp] as %n ⟨%Hn, Hdst, Hp⟩
    · iframe
    -- the buffer, joined back
    have hdl : (xl.drop (m.length % 64)).length = 64 - m.length % 64 := by simp; omega
    rw [hdl] at Hn ⊢
    have hn0 : 0 ≤ sint.Z n := by omega
    ihave x2 : arrayIndexRef w8 (sint.Z nx) d.[Digest, go!"x"] ↦
        (array.mk (64 - sint.Z nx) (bs.take (64 - m.length % 64) ++
          (xl.drop (m.length % 64)).drop bs.length) : GoArray w8 (64 - sint.Z nx)) $$ [Hdst]
    · rw [hk', hk]
      iapply crypto.sha1.array_of_slice _ _ (by omega) _ _ _ Hnn2
      iexact Hdst
    ihave x := crypto.sha1.array_join _ nx 64 ((array.mk 64 xl : GoArray w8 64).arr.take
        (sint.nat nx))
      _ _ ⟨by omega, by omega⟩ (by simp only [List.length_take]; omega) $$ [x1 x2]
    · iframe
    simp only [hnxn]
    ihave %Hnnx := typedPointsto_not_null _ _ _ $$ x
    have hpc := Hplen
    ihave %Hpwf := ownSlice_wf _ _ _ $$ Hp
    wp_if_destruct
    · -- the buffer is full: compress it
      have hnZ : sint.Z n = ((64 - m.length % 64 : Nat) : Int) := by word
      have hn : sint.nat n = 64 - m.length % 64 := by word
      have hbs : 64 - m.length % 64 ≤ bs.length := by omega
      ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[Digest, go!"x"])
          (W64 64 - W64 0) (W64 64 - W64 0) ↦*
          (xl.take (m.length % 64) ++ (bs.take (64 - m.length % 64) ++
            (xl.drop (m.length % 64)).drop bs.length))) $$ [x]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
        iapply crypto.sha1.slice_of_array _ 64 (by omega) _ _ _ (Int.le_refl _)
        iexact x
      wp_apply wp_block $$ [$h $Hxs] as ⟨h, Hxs⟩
      · simp only [sha256K]; iexact HK
      have hdd : (xl.drop (m.length % 64)).drop bs.length = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdd, List.append_nil] at *
      ihave x := crypto.sha1.array_of_slice _ 64 (by omega) _ _ _ Hnnx $$ [Hxs]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
        iexact Hxs
      have hpZ : sint.Z p.len = (bs.length : Int) := by have := hpc; word
      rw [if_pos ⟨by omega, by omega, Hpwf.2⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) n p dq bs ⟨by omega, by omega⟩
      icases hps.1 $$ Hp with ⟨Hp1, Hp2⟩
      wp_auto
      isplitl []
      · ipureintro; rfl
      iexists m ++ bs.take (64 - m.length % 64), bs.drop (64 - m.length % 64), _,
        compressAll (compressAll S256.init m)
          (xl.take (m.length % 64) ++ bs.take (64 - m.length % 64)), _, W64 0
      rw [hn]
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, absorbedHX_fill_block _ xl nx m _ ⟨rfl, Hnx, Hx⟩
          (by simp; omega) _, by simp; omega, Or.inr rfl⟩
      iintro Hp2
      iapply hps.2
      rw [hn]
      iframe
    · -- the buffer is not full: all of `p` was copied
      have hbs : bs.length < 64 - m.length % 64 := by
        rcases Nat.lt_or_ge bs.length (64 - m.length % 64) with h | h
        · exact h
        · exfalso; apply Hif
          have : sint.Z n = ((64 - m.length % 64 : Nat) : Int) := by rw [Hn]; omega
          word
      have hn : n = W64 (bs.length : Int) := by word
      have hnZ : sint.Z n = (bs.length : Int) := by word
      have hpZ : sint.Z p.len = (bs.length : Int) := by have := hpc; word
      rw [if_pos ⟨by omega, by omega, Hpwf.2⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) n p dq bs ⟨by omega, by omega⟩
      icases hps.1 $$ Hp with ⟨Hp1, Hp2⟩
      have htk : bs.take (64 - m.length % 64) = bs := List.take_of_length_le (by omega)
      have hsn : sint.nat n = bs.length := by word
      simp only [htk, hsn, List.take_length, List.drop_length] at hps ⊢
      wp_auto
      isplitl []
      · ipureintro; rfl
      iexists m ++ bs, [], _, compressAll S256.init m, _, nx + n
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, ?_, by simp; omega, Or.inl rfl⟩
        rw [hn]
        exact absorbedHX_fill _ xl nx m bs ⟨rfl, Hnx, Hx⟩ (by omega) (by omega)
      iintro Hp2
      iapply hps.2
      iframe
  · -- `nx == 0`: nothing buffered
    have hnx0 : nx = W64 0 := by word
    subst hnx0
    iexists m, bs, p, compressAll S256.init m, xl, W64 0
    iframe
    isplitr
    · ipureintro
      exact ⟨by simp, ⟨rfl, Hnx, Hx⟩, by omega, Or.inr rfl⟩
    iintro H; iexact H
  -- whole blocks of `p`, straight from `p`, at most `maxAsmSize` bytes per `block`
  obtain ⟨HR1, HR2, HR3, HR4⟩ := HR
  ihave %Hp1len := ownSlice_len _ _ _ $$ Hp
  ihave %Hp1wf := ownSlice_wf _ _ _ $$ Hp
  have hp1Z : sint.Z p1.len = (rest.length : Int) := by have := Hp1len; word
  have hrest63 : rest.length < 2 ^ 63 := by have := Hp1len; word
  have h64' : sint.Z (W64 64) = 64 := rfl
  have h0' : sint.Z (W64 0) = 0 := rfl
  wp_join iprop(∃ (m2 rest2 : List w8) (p2 : GoSlice) (hs2 : St),
      "%HR'" ∷ ⌜m2 ++ rest2 = m ++ bs ∧ absorbedHX (stArr hs2) xl1 nx1 m2 ∧
        (rest2 = [] ∨ (nx1 = W64 0 ∧ rest2.length < 64))⌝ ∗
      "h" ∷ d.[Digest, go!"h"] ↦ stArr hs2 ∗
      "p" ∷ p_ptr ↦ p2 ∗ "Hp" ∷ p2 ↦*{dq} rest2 ∗ "Hrest" ∷ (p2 ↦*{dq} rest2 -∗ p ↦*{dq} bs) ∗
      "d" ∷ d_ptr ↦ d)
    with [h p Hp Hrest d] as ⟨%m2, %rest2, %p2, %hs2, %HR', h, p, Hp, Hrest, d⟩
  · -- `len(p) >= chunk`
    have hrl : 64 ≤ rest.length := by omega
    have hnx1 : nx1 = W64 0 := by
      rcases HR4 with h | h
      · subst h; simp at hrl
      · exact h
    subst hnx1
    have hn2 : p1.len &&& ~~~(W64 63) = W64 ((64 * (rest.length / 64) : Nat) : Int) := by
      apply BitVec.eq_of_toNat_eq
      refine (crypto.sha1.bitclear63_toNat p1.len).trans ?_
      have hpn : p1.len.toNat = rest.length := by have := Hp1len; word
      rw [hpn]
      simp only [W64, BitVec.toNat_ofInt]
      omega
    rw [hn2]
    -- the loop over 64 KiB pieces
    ihave HL : (∃ (m3 rest3 : List w8) (p3 : GoSlice) (hs3 : St),
        "%HL" ∷ ⌜m3 ++ rest3 = m ++ bs ∧ absorbedHX (stArr hs3) xl1 (W64 0) m3 ∧
          64 ≤ rest3.length⌝ ∗
        "n" ∷ n_ptr ↦ W64 ((64 * (rest3.length / 64) : Nat) : Int) ∗
        "h" ∷ d.[Digest, go!"h"] ↦ stArr hs3 ∗
        "p" ∷ p_ptr ↦ p3 ∗ "Hp" ∷ p3 ↦*{dq} rest3 ∗
        "Hrest" ∷ (p3 ↦*{dq} rest3 -∗ p ↦*{dq} bs) ∗ "d" ∷ d_ptr ↦ d)
      $$ [n h p Hp Hrest d]
    · iexists m1, rest, p1, hs
      iframe
      ipureintro
      exact ⟨HR1, HR2, hrl⟩
    wp_for HL
    ihave %Hp3len := ownSlice_len _ _ _ $$ Hp
    ihave %Hp3wf := ownSlice_wf _ _ _ $$ Hp
    obtain ⟨HL1, HL2, HL3⟩ := HL
    have hp3Z : sint.Z p3.len = (rest3.length : Int) := by have := Hp3len; word
    have hr3 : rest3.length < 2 ^ 63 := by have := Hp3len; word
    have hNZ : sint.Z (W64 ((64 * (rest3.length / 64) : Nat) : Int)) =
        ((64 * (rest3.length / 64) : Nat) : Int) := by word
    have hM : sint.Z (W64 65536) = 65536 := rfl
    wp_if_destruct
    · -- `n > maxAsmSize`: one 64 KiB piece
      have hbig : 65536 < 64 * (rest3.length / 64) := by
        have := Hif; rw [hNZ, hM] at this; omega
      rw [if_pos ⟨by decide, by rw [hM]; omega, by rw [hM]; omega⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) (W64 65536) p3 dq rest3
        ⟨by decide, by rw [hM]; omega⟩
      icases hps.1 $$ Hp with ⟨Hpa, Hpb⟩
      have hMn : sint.nat (W64 65536) = 65536 := rfl
      rw [hMn] at hps ⊢
      wp_apply wp_block $$ [$h $Hpa] as ⟨h, Hpa⟩
      · simp only [sha256K]; iexact HK
      rw [if_pos ⟨by rw [hM]; omega, by rw [hM]; omega, Hp3wf.2⟩]
      wp_auto
      wp_for_post
      iframe
      iexists m3 ++ rest3.take 65536, rest3.drop 65536, _,
        compressAll hs3 (rest3.take 65536)
      have hnn : W64 ((64 * (rest3.length / 64) : Nat) : Int) - W64 65536 =
          W64 ((64 * ((rest3.drop 65536).length / 64) : Nat) : Int) := by
        simp only [List.length_drop]
        have : 64 * ((rest3.length - 65536) / 64) = 64 * (rest3.length / 64) - 65536 := by omega
        rw [this]; word
      rw [hnn]
      iframe
      isplitr
      · ipureintro
        refine ⟨by rw [List.append_assoc, List.take_append_drop]; exact HL1,
          absorbedHX_blocks _ _ _ _ HL2 (by simp; omega), by simp; omega⟩
      iintro Hpb
      iapply Hrest
      iapply hps.2
      iframe
    -- `block(d, p[:n])`, `p = p[n:]`
    have hsmall : 64 * (rest3.length / 64) ≤ 65536 := by
      have := Hif; rw [hNZ, hM] at this; omega
    have hk : 64 * (rest3.length / 64) ≤ rest3.length := Nat.mul_div_le _ _
    rw [if_pos ⟨by decide, by rw [hNZ]; omega, by rw [hNZ]; omega⟩]
    have hps := ownSlice_split_all (V := w8) (GF := GF)
      (W64 ((64 * (rest3.length / 64) : Nat) : Int)) p3 dq rest3 ⟨by omega, by omega⟩
    icases hps.1 $$ Hp with ⟨Hpa, Hpb⟩
    have hNn : sint.nat (W64 ((64 * (rest3.length / 64) : Nat) : Int)) =
        64 * (rest3.length / 64) := by word
    rw [hNn] at hps ⊢
    wp_apply wp_block $$ [$h $Hpa] as ⟨h, Hpa⟩
    · simp only [sha256K]; iexact HK
    rw [if_pos ⟨by omega, by omega, Hp3wf.2⟩]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iexists m3 ++ rest3.take (64 * (rest3.length / 64)), rest3.drop (64 * (rest3.length / 64)), _,
      compressAll hs3 (rest3.take (64 * (rest3.length / 64)))
    iframe
    isplitr
    · ipureintro
      refine ⟨by rw [List.append_assoc, List.take_append_drop]; exact HL1,
        absorbedHX_blocks _ _ _ _ HL2 (by simp; omega),
        Or.inr ⟨by first | rfl | trivial, by simp; omega⟩⟩
    iintro Hpb
    iapply Hrest
    iapply hps.2
    iframe
  · iexists m1, rest, p1, hs
    iframe
    ipureintro
    refine ⟨HR1, HR2, ?_⟩
    rcases HR4 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩
  -- the last bytes of `p`, into the buffer
  obtain ⟨HS1, HS2, HS3⟩ := HR'
  ihave %Hp2len := ownSlice_len _ _ _ $$ Hp
  have hp2Z : sint.Z p2.len = (rest2.length : Int) := by have := Hp2len; word
  have hplenW : p.len = W64 (bs.length : Int) := by have := Hplen; word
  have hlenZ : len + p.len = W64 ((m ++ bs).length : Int) := by
    rw [Hlen, hplenW]; simp only [List.length_append]; word
  ihave %Hxl1 := array_len _ _ _ _ $$ x
  wp_if_destruct
  · have hr2 : rest2 ≠ [] := by intro h; subst h; simp at hp2Z; omega
    obtain ⟨hnx0, hr64⟩ : nx1 = W64 0 ∧ rest2.length < 64 := by
      rcases HS3 with h | h
      · exact absurd h hr2
      · exact h
    subst hnx0
    ihave %Hnnx := typedPointsto_not_null _ _ _ $$ x
    ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[Digest, go!"x"])
        (W64 64 - W64 0) (W64 64 - W64 0) ↦* xl1) $$ [x]
    · rw [h0', go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
      iapply crypto.sha1.slice_of_array _ 64 (by omega) _ _ _ (Int.le_refl _)
      iexact x
    wp_apply wp_slice_copy_int (V := w8) _ _ p2 rest2 dq $$ [Hxs Hp] as %n ⟨%Hn, Hxs, Hp⟩
    · iframe
    have hx64 : xl1.length = 64 := by omega
    have htk : rest2.take xl1.length = rest2 := List.take_of_length_le (by omega)
    rw [htk] at *
    ihave x := crypto.sha1.array_of_slice _ 64 (by omega) _ _ _ Hnnx $$ [Hxs]
    · rw [h0', go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
      iexact Hxs
    wp_auto
    rw [hplenW]
    iapply HΦ
    iexists ⟨stArr hs2, array.mk 64 (rest2 ++ xl1.drop rest2.length), n,
      len + W64 (bs.length : Int), false⟩
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [h x nx len is224]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨?_, by rw [← hplenW]; exact hlenZ, rfl⟩
    rw [← HS1]
    exact absorbedHX_tail _ _ _ _ _ HS2 hr64 (by rw [Hn]; omega)
  · have hr2 : rest2 = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    subst hr2
    simp only [List.append_nil] at HS1
    subst HS1
    rw [hplenW]
    iapply HΦ
    iexists ⟨stArr hs2, array.mk 64 xl1, nx1, len + W64 (bs.length : Int), false⟩
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [h x nx len is224]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    exact ⟨HS2, by rw [← hplenW]; exact hlenZ, rfl⟩

/-- `BEPutUint32(a[k:], v)` on a `[32]byte` array `a`. -/
theorem put32_at [crypto.internal.fips140deps.byteorder.Assumptions]
    (a : Loc) (k : Nat) (hk : k + 4 ≤ 32) (vs : List w8) (hvs : vs.length = 32) (v : w32) :
    {{ (a ↦ (array.mk 32 vs : GoArray w8 32) : IProp GF) }}
      (App (App (Val (@! crypto.internal.fips140deps.byteorder.BEPutUint32))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (k : Int))) a) (W64 32 - W64 (k : Int))
          (W64 32 - W64 (k : Int))))) (Val #v))
    {{ RET #(); a ↦ (array.mk 32 (vs.take k ++ (bytes32 v ++ vs.drop (k + 4))) :
        GoArray w8 32) }} := by
  iintro %Φ Ha HΦ
  have hkZ : sint.Z (W64 (k : Int)) = (k : Int) := by word
  have hsplit := array_split (V := w8) (GF := GF) (W64 (k : Int)) a (DFrac.own 1) 32
    (array.mk 32 vs) ⟨by omega, by omega⟩
  icases hsplit.1 $$ Ha with ⟨Ha1, Ha2⟩
  ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Ha2
  have hkn : sint.nat (W64 (k : Int)) = k := by word
  have e32 : W64 32 - W64 (k : Int) = W64 (32 - sint.Z (W64 (k : Int))) := by word
  ihave Hs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 (k : Int))) a) (W64 32 - W64 (k : Int))
      (W64 32 - W64 (k : Int)) ↦* ((vs.drop k).take 4 ++ (vs.drop k).drop 4)) $$ [Ha2]
  · rw [e32, List.take_append_drop]
    iapply crypto.sha1.slice_of_array_int _ _ ⟨by omega, by omega⟩ _ _ _ (by rw [← e32]; word)
    rw [hkn]
    iexact Ha2
  wp_apply (wpBEPutUint32F _ ((vs.drop k).take 4) ((vs.drop k).drop 4) v (by simp; omega)) $$ [Hs]
    as Hs
  · iexact Hs
  rw [crypto.sha1.u32Le_rev] at *
  ihave Ha2 := crypto.sha1.array_of_slice_int _ (32 - sint.Z (W64 (k : Int))) ⟨by omega, by omega⟩
    _ _ _ Hnn2 $$ [Hs]
  · rw [← e32]; iexact Hs
  iapply HΦ
  have := crypto.sha1.array_join (GF := GF) a (W64 (k : Int)) 32
    ((array.mk 32 vs : GoArray w8 32).arr.take (sint.nat (W64 (k : Int))))
    (bytes32 v ++ (vs.drop k).drop 4) (DFrac.own 1) ⟨by omega, by omega⟩
    (by simp only [List.length_take]; omega)
  simp only [hkn, List.drop_drop] at this
  iapply this
  rw [hkn, List.drop_drop, show k + 4 = 4 + k by omega]
  dsimp only
  iframe

/-- With `_K` initialised, `d.checkSum()` of a digest that has absorbed `m` returns
`S256.sha256 m` (`CheckSumSpec`). -/
theorem wpCheckSum [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions]
    [crypto.internal.fips140deps.byteorder.Assumptions] :
    CheckSumSpec (GF := GF) (hG := hG) := by
  intro d v m Habs
  have wp_Write := wpWrite (GF := GF) (hG := hG)
  simp only [sha256K]
  wp_start as ⟨#HK, Hd⟩
  wp_auto
  obtain ⟨Habs1, Hlen, H224⟩ := Habs
  rw [Hlen]
  have hz72 : (_root_.Perennial.zero_val (GoArray w8 72)) = array.mk 72 (List.replicate 72 (W8 0))
      := rfl
  rw [hz72]
  wp_apply crypto.sha1.wp_store_array_elem_int _ 72 (List.replicate 72 (W8 0)) (sint.Z (W64 0))
    ⟨by decide, by decide⟩ $$ [tmp]
    as tmp
  · iexact tmp
  have hmod := crypto.sha1.w64_mod64 m.length
  have hr64 : m.length % 64 < 64 := Nat.mod_lt _ (by decide)
  wp_join iprop(∃ tv : w64, "t" ∷ t_ptr ↦ tv ∗
      "%Ht" ∷ ⌜tv.toNat = (119 - m.length % 64) % 64 + 1⌝ ∗ "len" ∷ len_ptr ↦ W64 (m.length : Int))
    with [t len] as ⟨%tv, t, %Ht, len⟩
  · iexists _; iframe; ipureintro
    have : m.length % 64 < 56 := by simp only [uint.Z] at Hif; rw [hmod] at Hif; simp at Hif; omega
    rw [BitVec.toNat_sub, hmod]; simp; omega
  · iexists _; iframe; ipureintro
    have : 56 ≤ m.length % 64 := by simp only [uint.Z] at Hif; rw [hmod] at Hif; simp at Hif; omega
    rw [BitVec.toNat_sub, hmod]; simp; omega
  -- `padlen := tmp[:t+8]`
  have h0 : sint.Z (W64 0) = 0 := rfl
  have htN1 : 1 ≤ (119 - m.length % 64) % 64 + 1 := by omega
  have htN64 : (119 - m.length % 64) % 64 + 1 ≤ 64 := by omega
  generalize htN : (119 - m.length % 64) % 64 + 1 = tN at Ht htN1 htN64
  have htv8 : sint.Z (tv + W64 8) = ((tN + 8 : Nat) : Int) := by word
  have htvn : sint.nat (tv + W64 8) = tN + 8 := by word
  rw [if_pos ⟨by decide, by omega, by omega⟩]
  have hsplit := array_split (V := w8) (GF := GF) (tv + W64 8) tmp_ptr (DFrac.own 1) 72
    (array.mk 72 ((List.replicate 72 (W8 0)).set 0 (W8 128))) ⟨by omega, by omega⟩
  icases hsplit.1 $$ tmp with ⟨tmp1, -⟩
  ihave Hpad : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) tmp_ptr) (tv + W64 8 - W64 0) (W64 72 -
      W64 0) ↦*
      (W8 128 :: List.replicate (tN + 7) (W8 0))) $$ [tmp1]
  · rw [h0, go.arrayIndexRef_0, show tv + W64 8 - W64 0 = W64 (sint.Z (tv + W64 8)) by word]
    iapply crypto.sha1.slice_of_array_int _ _ ⟨by omega, by omega⟩ _ _ _
      (by rw [htv8, show sint.Z (W64 72 - W64 0) = 72 from rfl]; omega)
    rw [htvn]
    dsimp only
    rw [crypto.sha1.tmp_take tN (by omega)]
    iexact tmp1
  wp_auto
  -- `BEPutUint64(padlen[t+0:], len)`
  generalize hP : slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) tmp_ptr) (tv + W64 8 - W64 0)
    (W64 72 - W64 0) = P
  have hPlen : P.len = tv + W64 8 - W64 0 := by rw [← hP]
  have htvZ : sint.Z tv = (tN : Int) := by word
  have hPZ : sint.Z P.len = ((tN + 8 : Nat) : Int) := by rw [hPlen]; word
  rw [show tv + W64 0 = tv by word]
  rw [← hPlen, if_pos ⟨by omega, by omega,
    by rw [hPZ, show sint.Z (W64 72 - W64 0) = 72 from rfl]; omega⟩]
  have hps := ownSlice_split_all (V := w8) (GF := GF) tv P (DFrac.own 1)
    (W8 128 :: List.replicate (tN + 7) (W8 0)) ⟨by omega, by omega⟩
  icases hps.1 $$ Hpad with ⟨Hpa, Hpb⟩
  have htvn : sint.nat tv = tN := by word
  obtain ⟨hsp1, hsp2⟩ := crypto.sha1.tmp_split tN htN1
  rw [htvn, hsp1, hsp2] at hps ⊢
  wp_auto
  wp_apply (wpBEPutUint64F _ (List.replicate 8 (W8 0)) [] _ (by simp)) $$ [Hpb] as Hpb
  · rw [List.append_nil]; iexact Hpb
  rw [List.append_nil, crypto.sha1.u64Le_rev, crypto.sha1.w64_shl3]
  -- `d.Write(padlen)`
  have hfirst : (W8 128 :: List.replicate (tN - 1) (W8 0)).length = tN := by simp; omega
  have hcomb := ownSlice_split_all (V := w8) (GF := GF) tv P (DFrac.own 1)
    ((W8 128 :: List.replicate (tN - 1) (W8 0)) ++ crypto.sha1.bytes64 (BitVec.ofNat 64 (m.length *
        8)))
    ⟨by omega, by omega⟩
  rw [htvn, List.take_left' hfirst, List.drop_left' hfirst] at hcomb
  ihave Hpad := hcomb.2 $$ [Hpa Hpb]
  · iframe
  try wp_auto
  wp_apply (wp_Write d v m P (DFrac.own 1) _ ⟨Habs1, Hlen, H224⟩) $$ [Hd Hpad]
    as ⟨%v', Hd, %Hv', Hpad⟩
  · iframe; simp only [sha256K]; iexact HK
  -- the padded message is whole blocks: `nx == 0`
  have htN' : tN - 1 = (119 - m.length % 64) % 64 := by omega
  have hpg := crypto.sha1.pad_go m
  rw [List.cons_append] at hpg
  rw [htN'] at Hv'
  simp only [List.cons_append] at Hv'
  rw [hpg] at Hv'
  obtain ⟨⟨Hh', Hnx', -⟩, -, H224'⟩ := Hv'
  have hnx0 : v'.nx' = W64 0 := by rw [pad_length] at Hnx'; word
  rw [hnx0]
  wp_auto
  -- the digest: the eight chaining words, big-endian
  obtain ⟨hv', xv', nxv', lenv', is224v'⟩ := v'
  simp only at Hh' hnx0 H224'
  subst Hh' H224'
  generalize hg : compressAll S256.init (crypto.sha1.pad m) = g
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := g
  ihave %Hdnn := typedPointsto_not_null _ _ _ $$ Hd
  iStructNamed Hd
  simp only [stArr]
  rw [show (_root_.Perennial.zero_val (GoArray w8 32)) = array.mk 32 (List.replicate 32 (W8 0))
      from rfl]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 0)) g0 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 0 (by decide) (List.replicate 32 (W8 0)) (by simp) g0)
    $$ [digest] as digest
  · iexact digest
  rw [put32_first g0]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 1)) g1 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 4 (by decide)
    (bytes32 g0 ++
      List.replicate 28 (W8 0))
    (by simp [bytes32]) g1) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0)
    g1 28 4 (by simp [bytes32])]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 2)) g2 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 8 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++
      List.replicate 24 (W8 0))
    (by simp [bytes32]) g2) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1)
    g2 24 8 (by simp [bytes32])]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 3)) g3 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 12 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++
      List.replicate 20 (W8 0))
    (by simp [bytes32]) g3) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2)
    g3 20 12 (by simp [bytes32])]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 4)) g4 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 16 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++
      List.replicate 16 (W8 0))
    (by simp [bytes32]) g4) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3)
    g4 16 16 (by simp [bytes32])]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 5)) g5 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 20 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4 ++
      List.replicate 12 (W8 0))
    (by simp [bytes32]) g5) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4)
    g5 12 20 (by simp [bytes32])]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 6)) g6 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 24 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4 ++ bytes32 g5 ++
      List.replicate 8 (W8 0))
    (by simp [bytes32]) g6) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4 ++ bytes32 g5)
    g6 8 24 (by simp [bytes32])]
  -- `!d.is224`: the last word
  try wp_auto
  wp_apply crypto.sha1.wp_load_array_elem_int _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 7)) g7 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (put32_at digest_ptr 28 (by decide)
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4 ++ bytes32 g5 ++
      bytes32 g6 ++
      List.replicate 4 (W8 0))
    (by simp [bytes32]) g7) $$ [digest] as digest
  · iexact digest
  rw [put32_step
    (bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++ bytes32 g3 ++ bytes32 g4 ++ bytes32 g5 ++
      bytes32 g6)
    g7 4 28 (by simp [bytes32])]
  have e : bytes32 g0 ++ bytes32 g1 ++ bytes32 g2 ++
      bytes32 g3 ++ bytes32 g4 ++ bytes32 g5 ++
      bytes32 g6 ++ bytes32 g7 ++ List.replicate (4 - 4) (W8 0) =
      S256.sha256 m := by
    simp only [S256.sha256, hg, S256.digestBytes]
    simp
  rw [e]
  try wp_auto
  iapply HΦ
  iexists ⟨array.mk 8 [g0, g1, g2, g3, g4, g5, g6, g7], xv', nxv', lenv', false⟩
  isplitl
  · iapply typedPointsto_combine _ _ _ Hdnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro; rfl

end proof

section sum
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`d.Sum(in)` is `append(in, SHA-256(m)...)`**: for a digest that has absorbed `m`, `Sum`
leaves `d` as it was and returns what `append` returns when given `in` and a slice `hs` holding
the 32 digest bytes (the copy's `checkSum`, in a local array). The two uses are `wpSumNil` and
`wpSumInto`. -/
theorem wpSum [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions]
    [crypto.internal.fips140deps.byteorder.Assumptions]
    (wp_RecordApproved : RecordApprovedSpec (GF := GF) (hG := hG))
    (d : Loc) (v : Digest) (m : List w8) (inp : GoSlice) (Φ : val → IProp GF)
    (Habs : absorbed v m) :
    (sha256K ∗ d ↦ v ∗ (d ↦ v -∗ ∀ hs : GoSlice, hs ↦* S256.sha256 m -∗
        WP (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #inp)) (Val #hs))
          {{ r, ∃ s : GoSlice, ⌜r = #s⌝ ∗ Φ #s }}) : IProp GF) ⊢
      WP (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"Sum")) (Val #inp)) {{ Φ }} := by
  have wp_checkSum := wpCheckSum (GF := GF) (hG := hG)
  iintro ⟨#HK, Hd, HΦ⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_RecordApproved
  try wp_auto
  wp_apply (wp_checkSum d0_ptr v m Habs) $$ [d0] as ⟨%v', Hd0, %H224⟩
  · iframe; iexact HK
  rw [H224]
  wp_auto
  ihave %Hhnn := typedPointsto_not_null _ _ _ $$ hash
  have hlen : (S256.sha256 m).length = 32 := by
    simp [S256.sha256, S256.digestBytes, bytes32]
  ihave Hhs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 32 - W64 0)
      (W64 32 - W64 0) ↦* S256.sha256 m) $$ [hash]
  · rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
      show W64 32 - W64 0 = W64 ((32 : Nat) : Int) by rfl]
    iapply crypto.sha1.slice_of_array _ 32 (by omega) _ _ _ (Int.le_refl _)
    iexact hash
  ihave HΦ := HΦ $$ Hd
  wp_bind (App (App (Val #(functions go.append [go.byte.SliceType])) (Val #inp))
    (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr) (W64 32 - W64 0)
      (W64 32 - W64 0))))
  iapply wp_wand $$ [HΦ Hhs]
  · iapply HΦ; iexact Hhs
  iintro %r Hr
  icases Hr with ⟨%s, %Hs, Hr⟩
  subst Hs
  wp_auto
  iexact Hr

/-- `d.Sum(nil)` returns a fresh slice holding `S256.sha256 m` and leaves `d` unchanged. -/
theorem wpSumNil [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions]
    [crypto.internal.fips140deps.byteorder.Assumptions]
    (wp_RecordApproved : RecordApprovedSpec (GF := GF) (hG := hG))
    (d : Loc) (v : Digest) (m : List w8) (Habs : absorbed v m) :
    {{ (sha256K ∗ d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"Sum")) (Val #slice.nil))
    {{ (r : GoSlice), RET #r; r ↦* S256.sha256 m ∗ d ↦ v }} := by
  iintro %Φ ⟨#HK, Hd⟩ HΦ
  iapply wpSum wp_RecordApproved d v m slice.nil Φ Habs
  iframe Hd
  isplitl []
  · iexact HK
  iintro Hd %hs Hhs
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply wp_slice_append (V := w8) (t := go.byte) slice.nil [] hs (S256.sha256 m) (DFrac.own 1)
    $$ [Hnil Hcap Hhs] as %r ⟨Hr, -, -⟩
  · iframe Hhs
    isplitl []
    · iexact Hnil
    · iexact Hcap
  iexists r
  isplitr
  · ipureintro; rfl
  iapply HΦ
  iframe

/-- `d.Sum(out[:0])` for a 32-byte array `out` stores `S256.sha256 m` in `out` (through `append`,
within the slice's capacity) and leaves `d` unchanged. -/
theorem wpSumInto [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions]
    [crypto.internal.fips140deps.byteorder.Assumptions]
    (wp_RecordApproved : RecordApprovedSpec (GF := GF) (hG := hG))
    (d : Loc) (v : Digest) (m : List w8) (out : Loc) (xs : List w8) (Habs : absorbed v m)
    (Hxs : xs.length = 32) :
    {{ (sha256K ∗ d ↦ v ∗ out ↦ (array.mk 32 xs : GoArray w8 32) : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Digest.ty @!! go!"Sum"))
        (Val #(slice.mk out (W64 0) (W64 32))))
    {{ (r : GoSlice), RET #r;
        d ↦ v ∗ out ↦ (array.mk 32 (S256.sha256 m) : GoArray w8 32) }} := by
  iintro %Φ ⟨#HK, Hd, Hout⟩ HΦ
  iapply wpSum wp_RecordApproved d v m (slice.mk out (W64 0) (W64 32)) Φ Habs
  iframe Hd
  isplitl []
  · iexact HK
  iintro Hd %hs Hhs
  ihave %Houtnn := typedPointsto_not_null _ _ _ $$ Hout
  ihave %Hhslen := ownSlice_len _ _ _ $$ Hhs
  have hR : (S256.sha256 m).length = 32 := by
    simp [S256.sha256, S256.digestBytes, bytes32]
  have hhsZ : sint.Z hs.len = 32 := by have := Hhslen.1; rw [hR] at this; word
  ihave Hdst : (slice.mk out (W64 32) (W64 32) ↦* xs) $$ [Hout]
  · iapply crypto.sha1.slice_of_array _ 32 (by omega) _ _ _ (Int.le_refl _)
    iexact Hout
  have h0 : sint.Z (W64 0) = 0 := rfl
  iapply wp_slice_append_fits (V := w8) (t := go.byte) _ _ _
    ⟨by simp only; rw [h0]; try omega, by omega⟩
    (by simp only; rw [h0, hhsZ]; try decide)
  have hdst : slice.slice (slice.mk out (W64 0) (W64 32)) w8 (W64 0)
      (W64 0 + hs.len) = slice.mk out (W64 32) (W64 32) := by
    have : hs.len = W64 32 := by word
    simp only [slice.slice, sliceIndexRef, h0, go.arrayIndexRef_0, this]
    try rfl
  simp only [hdst]
  wp_apply wp_slice_copy (V := w8) _ xs _ (S256.sha256 m) (DFrac.own 1) $$ [Hdst Hhs]
    as %n ⟨%Hn, Hdst, Hhs⟩
  · iframe
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  imodintro
  rw [show xs.length = 32 by omega, List.take_of_length_le (by omega),
    List.drop_of_length_le (l := xs) (i := (S256.sha256 m).length) (by omega), List.append_nil]
  iexists _
  isplitr
  · ipureintro; rfl
  iapply HΦ
  iframe
  iapply crypto.sha1.array_of_slice _ 32 (by omega) _ _ _ Houtnn
  iexact Hdst

end sum

end S256Go
end TxscriptHash
end Perennial
