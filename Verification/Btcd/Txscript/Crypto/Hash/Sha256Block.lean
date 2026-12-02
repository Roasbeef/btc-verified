import Txscript.Crypto.Hash.Sha256GooseProof
import Txscript.Crypto.Hash.Sha256Pure
import Txscript.Crypto.Hash.Sha1Base

/-!
  # Go's generic SHA-256 block function

  `blockGeneric(dig, p)` (`crypto/internal/fips140/sha256/sha256block.go`,
  Go 1.26.11, translated in `Sha256Goose.lean`) loops over `p`'s 64-byte
  blocks: for each it runs one loop of 64 rounds that computes the message
  schedule into the 64-word array `w` as it goes (the block's big-endian
  words for the first 16, then `σ1(w[i-2]) + w[i-7] + σ0(w[i-15]) +
  w[i-16]`), reading the round constants from the package variable `_K` and
  calling `math/bits.RotateLeft32`, then adds the working variables into
  the chaining words, which it stores back into `dig.h` after the last
  block. `block` (`sha256block_noasm.go`, selected by the `purego` build
  tag) calls `blockGeneric`.

  `sha256K` is the package variable `_K` holding its initialiser's values
  (`S256.goK`), read-only. The translation drops the package's Goose
  `initialize'` (it names `crypto/internal/fips140`, which has no model), so,
  as for the RIPEMD-160 tables, this is an assumption about package
  initialisation, stated as a persistent points-to.

  Checked claims:
  * `wpBlockGeneric`: `BlockGenericSpec` holds: given `_K` and
    `RotateLeft32`, `blockGeneric(dig, p)` leaves `S256.compressAll h p` in
    `dig.h`.
  * `wpBlock`: `BlockSpec` holds: `block` does the same.
  * `round_go`, `wsched_go`: Go's expressions are the schedule and the
    round of `Sha256Pure.lean`.
-/

set_option maxHeartbeats 3200000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash

namespace S256

/-- The chaining words as `Digest.h` holds them. -/
def stArr (s : St) : GoArray w32 8 := array.mk 8 [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

theorem stArr_inj (a b : St) (h : stArr a = stArr b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  simp only [stArr] at h
  injection h with h
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
  rfl

end S256

namespace S256Go

open crypto.internal.fips140.sha256
open S256 (St compress compressAll stArr sched)

/-- Go's round: the stored values are those of `S256.round`. -/
theorem round_go (blk : List w8) (s : St) (i : Nat) (k w : w32) (hk : S256.goK[i]! = k)
    (hw : sched blk i = w) :
    S256.round blk s i =
      ⟨s.h + (s.e.rotateLeft 26 ^^^ s.e.rotateLeft 21 ^^^ s.e.rotateLeft 7) +
          ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + k + w +
        ((s.a.rotateLeft 30 ^^^ s.a.rotateLeft 19 ^^^ s.a.rotateLeft 10) +
          ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))),
        s.a, s.b, s.c,
        s.d + (s.h + (s.e.rotateLeft 26 ^^^ s.e.rotateLeft 21 ^^^ s.e.rotateLeft 7) +
          ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + k + w),
        s.e, s.f, s.g⟩ := by
  subst hk hw
  rfl

/-- Go's schedule word `i ≥ 16`: `t1 + w[i-7] + t2 + w[i-16]`. -/
theorem wsched_go (blk : List w8) (i : Nat) (hi : 16 ≤ i) :
    ((sched blk (i - 2)).rotateLeft 15 ^^^ (sched blk (i - 2)).rotateLeft 13 ^^^
        sched blk (i - 2) >>> 10) + sched blk (i - 7) +
      ((sched blk (i - 15)).rotateLeft 25 ^^^ (sched blk (i - 15)).rotateLeft 14 ^^^
        sched blk (i - 15) >>> 3) + sched blk (i - 16) = sched blk i := by
  rw [S256.sched_ge _ _ hi]
  rfl

/-- Setting index `i` of a 64-word window that holds the schedule below `i` to the
schedule's word `i`. -/
theorem wset (blk : List w8) (wl : List w32) (i : Nat) (hi : i < 64) (hlen : wl.length = 64)
    (Hwl : ∀ t, t < i → wl[t]! = sched blk t) :
    (wl.set i (sched blk i)).length = 64 ∧
    ∀ t, t < i + 1 → (wl.set i (sched blk i))[t]! = sched blk t := by
  refine ⟨by simp [hlen], fun t ht => ?_⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases hti : i = t
  · subst hti
    simp [show i < wl.length by omega]
  · simp only [hti, ↓reduceIte]
    rw [← List.getElem!_eq_getElem?_getD]; exact Hwl t (by omega)

/-- A word of the window below `i`. -/
theorem wget (blk : List w8) (wl : List w32) (i t : Nat) (hlen : wl.length = 64) (ht : t < i)
    (hi : i ≤ 64) (Hwl : ∀ t, t < i → wl[t]! = sched blk t) :
    wl[t]? = some (sched blk t) := by
  rw [← Hwl t ht, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- `goK[i]!` as an element. -/
theorem goK_get (i : Nat) (hi : i < 64) : S256.goK[i]? = some S256.goK[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [S256.goK]; omega)]
  rfl

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The package variable `_K` holds its initialiser's values, read-only. -/
noncomputable def sha256K : IProp GF :=
  iprop(globalAddr _K ↦□ (array.mk 64 S256.goK : GoArray w32 64))

/-- `sha256K` is persistent. -/
instance sha256K_persistent : Persistent (sha256K (GF := GF)) := by
  unfold sha256K; infer_instance

/-- `blockGeneric(dig, p)` compresses `p`'s full 64-byte blocks into `dig.h`; it reads `p`,
`_K` and only `dig`'s field `h`. -/
abbrev BlockGenericSpec : Prop :=
  ∀ (dig : Loc) (p : GoSlice) (dq : DFrac) (bs : List w8) (h : St),
    {{ (sha256K ∗
       typedPointsto (structFieldRef Digest go!"h" dig) (stArr h) (DFrac.own 1) ∗
       p ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! blockGeneric)) (Val #dig)) (Val #p))
    {{ RET #(); typedPointsto (structFieldRef Digest go!"h" dig) (stArr (compressAll h bs))
         (DFrac.own 1) ∗
       p ↦*{dq} bs }}

/-- `block(dig, p)`: the same as `blockGeneric`. -/
abbrev BlockSpec : Prop :=
  ∀ (dig : Loc) (p : GoSlice) (dq : DFrac) (bs : List w8) (h : St),
    {{ (sha256K ∗
       typedPointsto (structFieldRef Digest go!"h" dig) (stArr h) (DFrac.own 1) ∗
       p ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! block)) (Val #dig)) (Val #p))
    {{ RET #(); typedPointsto (structFieldRef Digest go!"h" dig) (stArr (compressAll h bs))
         (DFrac.own 1) ∗
       p ↦*{dq} bs }}

end specs

set_option hygiene false in
/-- Load word `k` of `dig.h`, the value `v`. -/
local macro "h_load" k:num v:term : tactic => `(tactic| (
  first
    | icases array_acc (V := w32) _ (sint.Z (W64 $k)) _ _ _ $v (by decide)
        (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hh with ⟨He, Hh⟩
      wp_auto
    | icases array_acc (V := w32) _ ($k : Int) _ _ _ $v (by decide) (by simp) $$ Hh with ⟨He, Hh⟩
      wp_auto
  ihave Hh := Hh $$ %$v He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]))

set_option hygiene false in
/-- Store `v` into word `k` of `dig.h`, which holds `old`. -/
local macro "h_store" k:num old:term:max v:term:max : tactic => `(tactic| (
  first
    | icases array_acc (V := w32) _ (sint.Z (W64 $k)) _ _ _ $old (by decide)
        (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hh with ⟨He, Hh⟩
      wp_auto
    | icases array_acc (V := w32) _ ($k : Int) _ _ _ $old (by decide) (by simp) $$ Hh with ⟨He, Hh⟩
      wp_auto
  ihave Hh := Hh $$ %$v He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- With `_K` initialised, `blockGeneric(dig, p)` compresses `p`'s full blocks into `dig.h`
(`BlockGenericSpec`). -/
theorem wpBlockGeneric [FuncUnfold blockGeneric [] blockGeneric.impl] [math.bits.Assumptions]
    [Digest.TypeAssumptions] : BlockGenericSpec (GF := GF) (hG := hG) := fun dig p dq bs h => by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [sha256K]
  wp_start as ⟨#HK, Hh, Hp⟩
  wp_auto
  simp only [stArr]
  h_load 0 h0
  h_load 1 h1
  h_load 2 h2
  h_load 3 h3
  h_load 4 h4
  h_load 5 h5
  h_load 6 h6
  h_load 7 h7
  ihave Hrest : (p ↦*{dq} bs.drop (64 * 0) -∗ p ↦*{dq} bs) $$ []
  · iintro H; simp only [Nat.mul_zero, List.drop_zero]; iexact H
  ihave HI : (∃ (k : Nat) (p' : GoSlice) (wa : GoArray w32 64) (hs : St),
      "%Hk" ∷ ⌜64 * k ≤ bs.length ∧
        hs = compressAll ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (bs.take (64 * k))⌝ ∗
      "p" ∷ p_ptr ↦ p' ∗ "Hq" ∷ p' ↦*{dq} bs.drop (64 * k) ∗
      "Hrest" ∷ (p' ↦*{dq} bs.drop (64 * k) -∗ p ↦*{dq} bs) ∗
      "w" ∷ w_ptr ↦ wa ∗
      "h0" ∷ h0_ptr ↦ hs.a ∗ "h1" ∷ h1_ptr ↦ hs.b ∗ "h2" ∷ h2_ptr ↦ hs.c ∗
      "h3" ∷ h3_ptr ↦ hs.d ∗ "h4" ∷ h4_ptr ↦ hs.e ∗ "h5" ∷ h5_ptr ↦ hs.f ∗
      "h6" ∷ h6_ptr ↦ hs.g ∗ "h7" ∷ h7_ptr ↦ hs.h)
    $$ [p Hp Hrest w h0 h1 h2 h3 h4 h5 h6 h7]
  · iexists 0, p, _, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Nat.mul_zero, List.drop_zero, List.take_zero]
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, (S256.compressAll_short _ _ (by simp)).symm⟩
  wp_for HI
  ihave %Hlen := ownSlice_len _ _ _ $$ Hq
  obtain ⟨Hk, rfl⟩ := Hk
  wp_if_destruct
  · -- one block: `blk`, the next 64 bytes
    have hl64 : 64 ≤ (bs.drop (64 * k)).length := by have := Hlen.1; word
    have hpl : sint.Z p'.len = ((bs.drop (64 * k)).length : Int) := by have := Hlen.1; word
    obtain ⟨wl0⟩ := wa
    ihave %Hwl0 := array_len _ _ _ _ $$ w
    generalize hblk : (bs.drop (64 * k)).take 64 = blk
    generalize hhs : compressAll ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (List.take (64 * k) bs) = hs
    have hblkget : ∀ t, t < 64 → (bs.drop (64 * k))[t]? = blk[t]? := by
      intro t ht; rw [← hblk, List.getElem?_take]; simp [ht]
    -- the 64 rounds, with the schedule computed as they go
    ihave HR : (∃ (i : Nat) (wl : List w32) (st : St) (iv : w64),
        "%Hr" ∷ ⌜i ≤ 64 ∧ wl.length = 64 ∧ (∀ t, t < i → wl[t]! = sched blk t) ∧
          (List.range i).foldl (S256.round blk) hs = st⌝ ∗
        "ri" ∷ «$range_i_ptr» ↦ W64 (i : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
        "w" ∷ w_ptr ↦ array.mk 64 wl ∗
        "a" ∷ a_ptr ↦ st.a ∗ "b" ∷ b_ptr ↦ st.b ∗ "c" ∷ c_ptr ↦ st.c ∗ "d" ∷ d_ptr ↦ st.d ∗
        "e" ∷ e_ptr ↦ st.e ∗ "f" ∷ f_ptr ↦ st.f ∗ "g" ∷ g_ptr ↦ st.g ∗ "h" ∷ h_ptr ↦ st.h)
      $$ [«$range_i» i w a b c d e f g h]
    · iexists 0, wl0, hs, _
      iframe
      ipureintro
      exact ⟨by omega, by omega, by intro t ht; omega, rfl⟩
    wp_for HR
    wp_if_destruct
    · obtain ⟨Hile, Hwlen, Hwl, Hst⟩ := Hr
      have hi64 : i < 64 := by word
      have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
      try wp_auto
      -- the schedule's word `i`
      wp_join iprop("w" ∷ w_ptr ↦ (array.mk 64 (wl.set i (sched blk i)) : GoArray w32 64) ∗
          "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "p" ∷ p_ptr ↦ p' ∗ "Hq" ∷ p' ↦*{dq} bs.drop (64 * k))
        with [w i p Hq] as ⟨w, i, p, Hq⟩
      · -- `w[i]` is the block's big-endian word `i`
        have hi16 : i < 16 := by word
        have hj0 : sint.Z (W64 ↑i * W64 4) = ((4 * i + 0 : Nat) : Int) := by word
        obtain ⟨b0, hb0⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 0]? = some b :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        try wp_auto
        rw [if_pos (by rw [hj0, hpl]; omega)]
        wp_apply wp_load_slice_index p' _ _ dq b0 (by rw [hj0]; omega) $$ [Hq] with Hq
        · iframe Hq; ipureintro; rw [hj0, Int.toNat_natCast]; exact hb0
        have hj1 : sint.Z (W64 ↑i * W64 4 + W64 1) = ((4 * i + 1 : Nat) : Int) := by word
        obtain ⟨b1, hb1⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 1]? = some b :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [if_pos (by rw [hj1, hpl]; omega)]
        wp_apply wp_load_slice_index p' _ _ dq b1 (by rw [hj1]; omega) $$ [Hq] with Hq
        · iframe Hq; ipureintro; rw [hj1, Int.toNat_natCast]; exact hb1
        have hj2 : sint.Z (W64 ↑i * W64 4 + W64 2) = ((4 * i + 2 : Nat) : Int) := by word
        obtain ⟨b2, hb2⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 2]? = some b :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [if_pos (by rw [hj2, hpl]; omega)]
        wp_apply wp_load_slice_index p' _ _ dq b2 (by rw [hj2]; omega) $$ [Hq] with Hq
        · iframe Hq; ipureintro; rw [hj2, Int.toNat_natCast]; exact hb2
        have hj3 : sint.Z (W64 ↑i * W64 4 + W64 3) = ((4 * i + 3 : Nat) : Int) := by word
        obtain ⟨b3, hb3⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 3]? = some b :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        wp_auto
        rw [if_pos (by rw [hj3, hpl]; omega)]
        wp_apply wp_load_slice_index p' _ _ dq b3 (by rw [hj3]; omega) $$ [Hq] with Hq
        · iframe Hq; ipureintro; rw [hj3, Int.toNat_natCast]; exact hb3
        rw [if_pos (by rw [hiZ]; omega)]
        wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) w_ptr 64 wl
          (sint.Z (W64 (i : Int))) ⟨by omega, by rw [hiZ]; simp; omega⟩ _ $$ [w] as w
        · iexact w
        have hw : (W32 (uint.Z b0) <<< W64 24 ||| W32 (uint.Z b1) <<< W64 16 |||
            W32 (uint.Z b2) <<< W64 8 ||| W32 (uint.Z b3)) = sched blk i := by
          rw [crypto.sha1.be32_go, S256.sched_lt _ _ hi16, ← crypto.sha1.be32At_eq blk (4 * i)
            b0 b1 b2 b3 (by rw [← hblkget _ (by omega)]; exact hb0)
            (by rw [← hblkget _ (by omega)]; exact hb1)
            (by rw [← hblkget _ (by omega)]; exact hb2)
            (by rw [← hblkget _ (by omega)]; exact hb3)]
        rw [hw, hiZ, Int.toNat_natCast]
        try wp_auto
        iframe
        try (ipureintro; rfl)
      · -- `w[i]` from the four earlier words
        have hi16 : 16 ≤ i := by word
        have hZ : ∀ n : Nat, n ≤ 16 →
            sint.Z (W64 (i : Int) - W64 (n : Int)) = ((i - n : Nat) : Int) :=
          fun n hn => by word
        have hg2 := wget blk wl i (i - 2) Hwlen (by omega) (by omega) Hwl
        have hg15 := wget blk wl i (i - 15) Hwlen (by omega) (by omega) Hwl
        have hg7 := wget blk wl i (i - 7) Hwlen (by omega) (by omega) Hwl
        have hg16 := wget blk wl i (i - 16) Hwlen (by omega) (by omega) Hwl
        try wp_auto
        rw [show (W64 2 : w64) = W64 ((2 : Nat) : Int) from rfl,
          if_pos (by rw [hZ 2 (by omega)]; omega)]
        wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) w_ptr 64 wl _ _
          (by rw [hZ 2 (by omega)]; omega)
          (by rw [hZ 2 (by omega), Int.toNat_natCast]; exact hg2) $$ [w] as w
        · iexact w
        wp_apply wpRotateLeft32
        wp_apply wpRotateLeft32
        rw [show (W64 15 : w64) = W64 ((15 : Nat) : Int) from rfl,
          if_pos (by rw [hZ 15 (by omega)]; omega)]
        wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) w_ptr 64 wl _ _
          (by rw [hZ 15 (by omega)]; omega)
          (by rw [hZ 15 (by omega), Int.toNat_natCast]; exact hg15) $$ [w] as w
        · iexact w
        wp_apply wpRotateLeft32
        wp_apply wpRotateLeft32
        rw [show (W64 7 : w64) = W64 ((7 : Nat) : Int) from rfl,
          if_pos (by rw [hZ 7 (by omega)]; omega)]
        wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) w_ptr 64 wl _ _
          (by rw [hZ 7 (by omega)]; omega)
          (by rw [hZ 7 (by omega), Int.toNat_natCast]; exact hg7) $$ [w] as w
        · iexact w
        rw [show (W64 16 : w64) = W64 ((16 : Nat) : Int) from rfl,
          if_pos (by rw [hZ 16 (by omega)]; omega)]
        wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) w_ptr 64 wl _ _
          (by rw [hZ 16 (by omega)]; omega)
          (by rw [hZ 16 (by omega), Int.toNat_natCast]; exact hg16) $$ [w] as w
        · iexact w
        rw [if_pos (by rw [hiZ]; omega)]
        wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) w_ptr 64 wl
          (sint.Z (W64 (i : Int))) ⟨by omega, by rw [hiZ]; simp; omega⟩ _ $$ [w] as w
        · iexact w
        simp only [Nat.reduceMod]
        rw [hiZ, Int.toNat_natCast, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
          show (W64 10).toNat = 10 from rfl, show (W64 3).toNat = 3 from rfl]
        rw [wsched_go blk i hi16]
        try wp_auto
        iframe
      -- the round: `t1`, `t2`, then the shift
      have hwl' := wset blk wl i hi64 Hwlen Hwl
      try wp_auto
      wp_apply wpRotateLeft32
      wp_apply wpRotateLeft32
      wp_apply wpRotateLeft32
      rw [if_pos (by rw [hiZ]; omega)]
      icases array_acc (V := w32) _ (sint.Z (W64 (i : Int))) _ _ _ S256.goK[i]!
        (by rw [hiZ]; omega) (by rw [hiZ, Int.toNat_natCast]; exact goK_get i hi64)
        $$ HK with ⟨He, -⟩
      wp_auto
      have hgi := wget blk _ (i + 1) i hwl'.1 (by omega) (by omega) hwl'.2
      rw [if_pos (by rw [hiZ]; omega)]
      wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) w_ptr 64 _
        (sint.Z (W64 (i : Int))) (sched blk i) (by omega)
        (by rw [hiZ, Int.toNat_natCast]; exact hgi) $$ [w] as w
      · iexact w
      wp_apply wpRotateLeft32
      wp_apply wpRotateLeft32
      wp_apply wpRotateLeft32
      simp only [Nat.reduceMod]
      wp_for_post
      iframe
      iexists (i + 1), _, S256.round blk st i, _
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word,
        round_go blk st i _ _ rfl rfl]
      iframe
      ipureintro
      refine ⟨by omega, hwl'.1, hwl'.2, ?_⟩
      rw [List.range_succ, List.foldl_append, Hst, List.foldl_cons, List.foldl_nil]
      exact round_go blk st i _ _ rfl rfl
    -- after the 64 rounds: `h0 += a, ...`, then `p = p[chunk:]`
    obtain ⟨Hile, Hwlen, Hwl, Hst⟩ := Hr
    have hi : i = 64 := by word
    subst hi
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hq
    rw [if_pos ⟨by decide, by omega, Hwf.2⟩]
    wp_auto
    wp_for_post
    iframe
    have hsplit := ownSlice_split_all (V := w8) (GF := GF) (W64 64) p' dq (bs.drop (64 * k))
      ⟨by decide, by omega⟩
    icases hsplit.1 $$ Hq with ⟨Hq1, Hq2⟩
    iexists k + 1, slice.slice p' w8 (W64 64) p'.len, _, compress hs blk
    have hd : (bs.drop (64 * k)).drop (sint.nat (W64 64)) = bs.drop (64 * (k + 1)) := by
      rw [List.drop_drop]; congr 1
    have hkk : 64 * (k + 1) ≤ bs.length := by
      have := hl64; simp only [List.length_drop] at this; omega
    rw [hd, S256.compress_eq hs blk st Hst]
    iframe
    isplitr
    · ipureintro
      refine ⟨hkk, ?_⟩
      rw [S256.compressAll_take_succ _ _ _ hkk, hhs, hblk, S256.compress_eq hs blk st Hst]
    iintro Hq2
    iapply Hrest
    iapply hsplit.2
    rw [hd]
    iframe
  -- the loop ends: fewer than 64 bytes are left
  have hk : bs.length / 64 = k := by
    have := Hlen.1; simp only [List.length_drop] at this; word
  ihave Hp := Hrest $$ Hq
  have hc : compressAll ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ (List.take (64 * k) bs) =
      compressAll ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ bs := by
    rw [S256.compressAll_take _ bs, hk]
  rw [hc]
  generalize compressAll ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ bs = hs
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hs
  simp only
  h_store 0 h0 g0
  h_store 1 h1 g1
  h_store 2 h2 g2
  h_store 3 h3 g3
  h_store 4 h4 g4
  h_store 5 h5 g5
  h_store 6 h6 g6
  h_store 7 h7 g7
  wp_end

/-- `block(dig, p)` is `blockGeneric(dig, p)` (`BlockSpec`). -/
theorem wpBlock [FuncUnfold block [] block.impl] [FuncUnfold blockGeneric [] blockGeneric.impl]
    [math.bits.Assumptions] [Digest.TypeAssumptions] : BlockSpec (GF := GF) (hG := hG) := by
  intro dig p dq bs h
  wp_start as ⟨#HK, Hh, Hp⟩
  wp_auto
  wp_apply wpBlockGeneric $$ [$Hh $Hp] as ⟨Hh, Hp⟩
  · iexact HK
  iapply HΦ
  iframe

end proof

end S256Go
end TxscriptHash
end Perennial
