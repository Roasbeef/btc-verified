import Txscript.Crypto.Hash.Ripemd160Base

/-!
  # `x/crypto/ripemd160._Block` compresses the full blocks

  `_Block(md, p)` (`ripemd160block.go`) loops over `p`'s 64-byte blocks: it
  reads the block's 16 little-endian words into `x`, runs the two lines'
  80 steps in five loops of 16 (reading the package tables `_n`, `_r`, `n_`,
  `r_` and calling `math/bits.RotateLeft32`), combines the lines into
  `md.s`, and returns the number of bytes compressed. The five step loops
  differ only in the round function and constants, which Goose's
  translation evaluates; `ripe_step` is the proof of one iteration, the same
  for all five, ending in `Ripe.step_go` with the round's function and
  constants decided by `omega`.

  Checked claims:
  * `wpBlock`: `BlockSpec` holds: `_Block(md, p)` leaves `Ripe.compressAll h p`
    in `md.s` and returns `64 * (len(p) / 64)`, given the tables.
-/

set_option maxHeartbeats 1600000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace RipeGo

open golang_org.x.crypto.ripemd160
open Ripe (St compress compressAll)

set_option hygiene false in
/-- One iteration of a step loop of `_Block`: both lines' step, from the invariant `Hst`. -/
local macro "ripe_step" : tactic => `(tactic| (
  have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
  have hNi := Ripe.goN_lt i (by omega)
  rw [if_pos (by rw [hiZ]; omega)]
  icases array_acc (V := w64) _ (sint.Z (W64 (i : Int))) _ _ _ (W64 (Ripe.goN[i]! : Int))
    (by rw [hiZ]; omega)
    (by rw [hiZ, Int.toNat_natCast]; exact Ripe.goTable_getElem? _ i (by simp [Ripe.goN]; omega))
    $$ Htn with ⟨He, -⟩
  wp_auto
  have hwlen : (Ripe.words blk).length = 16 := by simp [Ripe.words]
  have hNZ : sint.Z (W64 (Ripe.goN[i]! : Int)) = (Ripe.goN[i]! : Int) := by word
  rw [if_pos (by rw [hNZ]; omega)]
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) x_ptr 16 (Ripe.words blk) _
    ((Ripe.words blk)[Ripe.goN[i]!]!) (by rw [hNZ]; omega)
    (by
      rw [hNZ, Int.toNat_natCast,
        getElem!_pos (Ripe.words blk) (Ripe.goN[i]!) (by rw [hwlen]; omega)]
      exact List.getElem?_eq_getElem _) $$ [x] as x
  · iexact x
  have hRi := Ripe.goR_lt i (by omega)
  rw [if_pos (by rw [hiZ]; omega)]
  icases array_acc (V := w64) _ (sint.Z (W64 (i : Int))) _ _ _ (W64 (Ripe.goR[i]! : Int))
    (by rw [hiZ]; omega)
    (by rw [hiZ, Int.toNat_natCast]; exact Ripe.goTable_getElem? _ i (by simp [Ripe.goR]; omega))
    $$ Htr with ⟨He, -⟩
  wp_auto
  wp_apply wpRotateLeft32
  wp_apply wpRotateLeft32
  have hNpi := Ripe.goNp_lt i (by omega)
  rw [if_pos (by rw [hiZ]; omega)]
  icases array_acc (V := w64) _ (sint.Z (W64 (i : Int))) _ _ _ (W64 (Ripe.goNp[i]! : Int))
    (by rw [hiZ]; omega)
    (by
      rw [hiZ, Int.toNat_natCast]
      exact Ripe.goTable_getElem? _ i (by simp [Ripe.goNp]; omega))
    $$ Htnp with ⟨He, -⟩
  wp_auto
  have hNpZ : sint.Z (W64 (Ripe.goNp[i]! : Int)) = (Ripe.goNp[i]! : Int) := by word
  rw [if_pos (by rw [hNpZ]; omega)]
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) x_ptr 16 (Ripe.words blk) _
    ((Ripe.words blk)[Ripe.goNp[i]!]!) (by rw [hNpZ]; omega) (by
      rw [hNpZ, Int.toNat_natCast,
        getElem!_pos (Ripe.words blk) (Ripe.goNp[i]!) (by rw [hwlen]; omega)]
      exact List.getElem?_eq_getElem _) $$ [x] as x
  · iexact x
  have hRpi := Ripe.goRp_lt i (by omega)
  rw [if_pos (by rw [hiZ]; omega)]
  icases array_acc (V := w64) _ (sint.Z (W64 (i : Int))) _ _ _ (W64 (Ripe.goRp[i]! : Int))
    (by rw [hiZ]; omega)
    (by
      rw [hiZ, Int.toNat_natCast]
      exact Ripe.goTable_getElem? _ i (by simp [Ripe.goRp]; omega))
    $$ Htrp with ⟨He, -⟩
  wp_auto
  wp_apply wpRotateLeft32
  wp_apply wpRotateLeft32
  wp_for_post
  iframe
  iexists (i + 1), _, _, _, _, _, _, _, _, _, _, _, _
  rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
  iframe
  ipureintro
  refine ⟨by omega, by omega, ?_⟩
  rw [List.range_succ, List.foldl_append, Hst, List.foldl_cons, List.foldl_nil, Ripe.step_go,
    Ripe.w64_toNat_mod _ hRi, Ripe.w64_toNat_mod _ hRpi]
  simp (disch := omega) only [Ripe.f, Ripe.kL_go, Ripe.kR_go, if_pos, if_neg, Nat.reduceMod]
  try rw [show ∀ x : w32, x + 0 = x from fun x => BitVec.add_zero x]))

set_option hygiene false in
/-- The next step loop of `_Block`, for steps `lo` to `hi`, from the previous loop's exit. -/
local macro "ripe_round" lo:num hi:num : tactic => `(tactic| (
  obtain ⟨Hlo, Hhi, Hst⟩ := Hr
  have hi' : i = $lo := by word
  subst hi'
  ihave HR : (∃ (i : Nat) (a b c d e aa bb cc dd ee al be : w32),
      "%Hr" ∷ ⌜$lo ≤ i ∧ i ≤ $hi ∧ (List.range i).foldl (Ripe.step (Ripe.words blk))
        ((g0, g1, g2, g3, g4), (g0, g1, g2, g3, g4)) = ((a, b, c, d, e), (aa, bb, cc, dd, ee))⌝ ∗
      "i" ∷ i_ptr ↦ W64 (i : Int) ∗
      "a" ∷ a_ptr ↦ a ∗ "b" ∷ b_ptr ↦ b ∗ "c" ∷ c_ptr ↦ c ∗ "d" ∷ d_ptr ↦ d ∗ "e" ∷ e_ptr ↦ e ∗
      "aa" ∷ aa_ptr ↦ aa ∗ "bb" ∷ bb_ptr ↦ bb ∗ "cc" ∷ cc_ptr ↦ cc ∗ "dd" ∷ dd_ptr ↦ dd ∗
      "ee" ∷ ee_ptr ↦ ee ∗ "alpha" ∷ alpha_ptr ↦ al ∗ "beta" ∷ beta_ptr ↦ be)
    $$ [i a b c d e aa bb cc dd ee alpha beta]
  · iexists $lo, _, _, _, _, _, _, _, _, _, _, _, _
    iframe
    ipureintro
    exact ⟨Nat.le_refl _, by omega, Hst⟩
  wp_for HR
  wp_if_destruct
  · obtain ⟨Hlo, Hhi, Hst⟩ := Hr
    have hi : i < $hi := by word
    ripe_step))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- With the tables initialised, `_Block(md, p)` compresses `p`'s full blocks into `md.s` and
returns their total length (`BlockSpec`). -/
theorem wpBlock [FuncUnfold _Block [] _Block.impl] [math.bits.Assumptions]
    [digest.TypeAssumptions] : BlockSpec (GF := GF) (hG := hG) := fun md p dq bs h => by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp only [ripemdTables]
  wp_start as ⟨⟨#Htn, #Htr, #Htnp, #Htrp⟩, Hs, Hp⟩
  wp_auto
  ihave Hrest : (p ↦*{dq} bs.drop (64 * 0) -∗ p ↦*{dq} bs) $$ []
  · iintro H; simp only [Nat.mul_zero, List.drop_zero]; iexact H
  ihave HI : (∃ (k : Nat) (p' : GoSlice) (xa : GoArray w32 16) (al be : w32) (hs : St),
      "%Hk" ∷ ⌜64 * k ≤ bs.length ∧
        hs = compressAll (h0, h1, h2, h3, h4) (bs.take (64 * k))⌝ ∗
      "p" ∷ p_ptr ↦ p' ∗ "Hq" ∷ p' ↦*{dq} bs.drop (64 * k) ∗
      "Hrest" ∷ (p' ↦*{dq} bs.drop (64 * k) -∗ p ↦*{dq} bs) ∗
      "x" ∷ x_ptr ↦ xa ∗ "n" ∷ n_ptr ↦ W64 ((64 * k : Nat) : Int) ∗
      "alpha" ∷ alpha_ptr ↦ al ∗ "beta" ∷ beta_ptr ↦ be ∗
      "Hs" ∷ md.[digest, go!"s"] ↦ crypto.sha1.stArr hs) $$ [p Hp Hrest x n alpha beta Hs]
  · iexists 0, p, _, _, _, (h0, h1, h2, h3, h4)
    simp only [Nat.mul_zero, List.drop_zero, List.take_zero]
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, (Ripe.compressAll_short _ _ (by simp)).symm⟩
  wp_for HI
  ihave %Hlen := ownSlice_len _ _ _ $$ Hq
  obtain ⟨Hk, rfl⟩ := Hk
  wp_if_destruct
  · -- one block: the next 64 bytes
    have hl64 : 64 ≤ (bs.drop (64 * k)).length := by have := Hlen.1; word
    generalize hhs : compressAll (h0, h1, h2, h3, h4) (List.take (64 * k) bs) = hs
    obtain ⟨g0, g1, g2, g3, g4⟩ := hs
    simp only [crypto.sha1.stArr]
    icases array_acc (V := w32) _ (sint.Z (W64 0)) _ _ _ g0 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g0 He
    icases array_acc (V := w32) _ (sint.Z (W64 1)) _ _ _ g1 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g1 He
    icases array_acc (V := w32) _ (sint.Z (W64 2)) _ _ _ g2 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g2 He
    icases array_acc (V := w32) _ (sint.Z (W64 3)) _ _ _ g3 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g3 He
    icases array_acc (V := w32) _ (sint.Z (W64 4)) _ _ _ g4 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g4 He
    simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
      List.set_cons_succ]
    obtain ⟨wl0⟩ := xa
    ihave %Hwl0 := array_len _ _ _ _ $$ x
    generalize hblk : (bs.drop (64 * k)).take 64 = blk
    -- the block's 16 little-endian words
    ihave HJ : (∃ (i : Nat) (wl : List w32),
        "%Hi" ∷ ⌜i ≤ 16 ∧ wl.length = 16 ∧ ∀ t, t < i → wl[t]! = Ripe.le32At blk (4 * t)⌝ ∗
        "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "j" ∷ j_ptr ↦ W64 ((4 * i : Nat) : Int) ∗
        "x" ∷ x_ptr ↦ array.mk 16 wl) $$ [i j x]
    · iexists 0, wl0; iframe; ipureintro; exact ⟨by omega, by omega, by omega⟩
    wp_for HJ
    wp_if_destruct
    · have hi16 : i < 16 := by word
      obtain ⟨Hile, Hwlen, Hwl⟩ := Hi
      have hpl : sint.Z p'.len = ((bs.drop (64 * k)).length : Int) := by have := Hlen.1; word
      have hj0 : sint.Z (W64 ((4 * i : Nat) : Int)) = ((4 * i + 0 : Nat) : Int) := by word
      obtain ⟨b0, hb0⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 0]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [if_pos (by rw [hj0, hpl]; omega)]
      wp_apply wp_load_slice_index p' _ _ dq b0 (by rw [hj0]; omega) $$ [Hq] with Hq
      · iframe Hq; ipureintro; rw [hj0, Int.toNat_natCast]; exact hb0
      have hj1 : sint.Z (W64 ((4 * i : Nat) : Int) + W64 1) = ((4 * i + 1 : Nat) : Int) := by
        word
      obtain ⟨b1, hb1⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 1]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [if_pos (by rw [hj1, hpl]; omega)]
      wp_apply wp_load_slice_index p' _ _ dq b1 (by rw [hj1]; omega) $$ [Hq] with Hq
      · iframe Hq; ipureintro; rw [hj1, Int.toNat_natCast]; exact hb1
      have hj2 : sint.Z (W64 ((4 * i : Nat) : Int) + W64 2) = ((4 * i + 2 : Nat) : Int) := by
        word
      obtain ⟨b2, hb2⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 2]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [if_pos (by rw [hj2, hpl]; omega)]
      wp_apply wp_load_slice_index p' _ _ dq b2 (by rw [hj2]; omega) $$ [Hq] with Hq
      · iframe Hq; ipureintro; rw [hj2, Int.toNat_natCast]; exact hb2
      have hj3 : sint.Z (W64 ((4 * i : Nat) : Int) + W64 3) = ((4 * i + 3 : Nat) : Int) := by
        word
      obtain ⟨b3, hb3⟩ : ∃ b, (bs.drop (64 * k))[4 * i + 3]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [if_pos (by rw [hj3, hpl]; omega)]
      wp_apply wp_load_slice_index p' _ _ dq b3 (by rw [hj3]; omega) $$ [Hq] with Hq
      · iframe Hq; ipureintro; rw [hj3, Int.toNat_natCast]; exact hb3
      have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
      rw [if_pos (by rw [hiZ]; omega)]
      obtain ⟨xv, hx⟩ : ∃ x, wl[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      icases array_acc (V := w32) _ (sint.Z (W64 (i : Int))) _ _ _ xv (by rw [hiZ]; omega)
        (by rw [hiZ, Int.toNat_natCast]; exact hx) $$ x with ⟨He, Hx⟩
      wp_auto
      ihave x := Hx $$ %_ He
      wp_for_post
      iframe
      iexists (i + 1), _
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word,
        show W64 ((4 * i : Nat) : Int) + W64 4 = W64 ((4 * (i + 1) : Nat) : Int) by word,
        hiZ, Int.toNat_natCast]
      iframe
      ipureintro
      refine ⟨by omega, by simp [Hwlen], fun t ht => ?_⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
      split
      · rename_i h; subst h
        simp only [show i < wl.length by omega, ite_true, Option.getD_some]
        have e : ∀ q, q < 4 → blk[4 * i + q]? = (bs.drop (64 * k))[4 * i + q]? := by
          intro q hq
          rw [← hblk, List.getElem?_take]
          simp only [show 4 * i + q < 64 by omega, ite_true]
        rw [← TxscriptHash.leToU32_4]
        exact (Ripe.le32At_eq blk (4 * i) b0 b1 b2 b3 (by simpa using (e 0 (by omega)).trans hb0)
          ((e 1 (by omega)).trans hb1) ((e 2 (by omega)).trans hb2)
          ((e 3 (by omega)).trans hb3)).symm
      · rw [← List.getElem!_eq_getElem?_getD]; exact Hwl t (by omega)
    -- the 80 steps, in five loops of 16
    obtain ⟨Hile, Hwlen, Hwl⟩ := Hi
    have hi16 : i = 16 := by word
    subst hi16
    have hwl : wl = Ripe.words blk := by
      apply List.ext_getElem (by simp [Ripe.words, Hwlen])
      intro t h1 h2
      have := Hwl t (by omega)
      rw [getElem!_pos wl t h1] at this
      rw [this]; simp [Ripe.words]
    subst hwl
    ihave HR : (∃ (i : Nat) (a b c d e aa bb cc dd ee al be : w32),
        "%Hr" ∷ ⌜0 ≤ i ∧ i ≤ 16 ∧ (List.range i).foldl (Ripe.step (Ripe.words blk))
          ((g0, g1, g2, g3, g4), (g0, g1, g2, g3, g4)) = ((a, b, c, d, e), (aa, bb, cc, dd, ee))⌝ ∗
        "i" ∷ i_ptr ↦ W64 (i : Int) ∗
        "a" ∷ a_ptr ↦ a ∗ "b" ∷ b_ptr ↦ b ∗ "c" ∷ c_ptr ↦ c ∗ "d" ∷ d_ptr ↦ d ∗ "e" ∷ e_ptr ↦ e ∗
        "aa" ∷ aa_ptr ↦ aa ∗ "bb" ∷ bb_ptr ↦ bb ∗ "cc" ∷ cc_ptr ↦ cc ∗ "dd" ∷ dd_ptr ↦ dd ∗
        "ee" ∷ ee_ptr ↦ ee ∗ "alpha" ∷ alpha_ptr ↦ al ∗ "beta" ∷ beta_ptr ↦ be)
      $$ [i a b c d e aa bb cc dd ee alpha beta]
    · iexists 0, g0, g1, g2, g3, g4, g0, g1, g2, g3, g4, al, be
      iframe
      ipureintro
      exact ⟨Nat.le_refl _, by omega, rfl⟩
    wp_for HR
    wp_if_destruct
    · obtain ⟨Hlo, Hhi, Hst⟩ := Hr
      have hi : i < 16 := by word
      ripe_step
    ripe_round 16 32
    ripe_round 32 48
    ripe_round 48 64
    ripe_round 64 80
    -- the combination into `md.s`, then `p = p[BlockSize:]` and `n += BlockSize`
    obtain ⟨Hlo, Hhi, Hst⟩ := Hr
    have hi : i = 80 := by word
    subst hi
    icases array_acc (V := w32) _ (sint.Z (W64 1)) _ _ _ g1 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g1 He
    icases array_acc (V := w32) _ (sint.Z (W64 2)) _ _ _ g2 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g2 He
    icases array_acc (V := w32) _ (sint.Z (W64 1)) _ _ _ g1 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %(g2 + d + ee) He
    icases array_acc (V := w32) _ (sint.Z (W64 3)) _ _ _ g3 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g3 He
    icases array_acc (V := w32) _ (sint.Z (W64 2)) _ _ _ g2 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %(g3 + e + aa) He
    icases array_acc (V := w32) _ (sint.Z (W64 4)) _ _ _ g4 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g4 He
    icases array_acc (V := w32) _ (sint.Z (W64 3)) _ _ _ g3 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %(g4 + a + bb) He
    icases array_acc (V := w32) _ (sint.Z (W64 0)) _ _ _ g0 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %g0 He
    icases array_acc (V := w32) _ (sint.Z (W64 4)) _ _ _ g4 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %(g0 + b + cc) He
    icases array_acc (V := w32) _ (sint.Z (W64 0)) _ _ _ g0 (by decide)
      (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ Hs with ⟨He, Hs⟩
    wp_auto
    ihave Hs := Hs $$ %(dd + (c + g1)) He
    simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
      List.set_cons_succ]
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hq
    have h64 : sint.Z (W64 64) = 64 := by decide
    rw [if_pos ⟨by decide, by omega, Hwf.2⟩]
    wp_auto
    wp_for_post
    iframe
    have hsplit := ownSlice_split_all (V := w8) (GF := GF) (W64 64) p' dq (bs.drop (64 * k))
      ⟨by decide, by omega⟩
    icases hsplit.1 $$ Hq with ⟨Hq1, Hq2⟩
    iexists k + 1, slice.slice p' w8 (W64 64) p'.len, _, _, _,
      (dd + (c + g1), g2 + d + ee, g3 + e + aa, g4 + a + bb, g0 + b + cc)
    have hd : (bs.drop (64 * k)).drop (sint.nat (W64 64)) = bs.drop (64 * (k + 1)) := by
      rw [List.drop_drop]; congr 1
    have hkk : 64 * (k + 1) ≤ bs.length := by
      have := hl64; simp only [List.length_drop] at this; omega
    rw [hd, show W64 ((64 * k : Nat) : Int) + W64 64 = W64 ((64 * (k + 1) : Nat) : Int) by word]
    iframe
    isplitr
    · ipureintro
      refine ⟨hkk, ?_⟩
      rw [Ripe.compressAll_take_succ _ _ _ hkk, hhs, hblk]
      simp only [Ripe.compress, Hst, Ripe.combine]
    iintro Hq2
    iapply Hrest
    iapply hsplit.2
    rw [hd]
    iframe
  · -- the loop ends: fewer than 64 bytes are left
    have hk : bs.length / 64 = k := by
      have := Hlen.1; simp only [List.length_drop] at this; word
    ihave Hp := Hrest $$ Hq
    have hc : compressAll (h0, h1, h2, h3, h4) (List.take (64 * k) bs) =
        compressAll (h0, h1, h2, h3, h4) bs := by
      rw [Ripe.compressAll_take _ bs, hk]
    rw [hc, hk]
    iapply HΦ
    iframe

end proof
end RipeGo
end TxscriptHash
end Perennial
