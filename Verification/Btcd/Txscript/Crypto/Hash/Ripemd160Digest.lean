import Txscript.Crypto.Hash.Ripemd160Block

/-!
  # The `x/crypto/ripemd160` digest methods

  `Reset` and `New` start a digest that has absorbed nothing; `Write(p)`
  fills the buffer byte by byte up to a block (compressing it when full),
  compresses `p`'s whole blocks in place (`_Block`) and copies the rest into
  the buffer; `Sum(in)` copies the digest, writes the padding (`0x80` and
  zeros to 56 bytes mod 64, from a 64-byte scratch array), writes the 64-bit
  little-endian bit length byte by byte, checks the buffer is empty, writes
  the five state words little-endian into a 20-byte array with a range loop,
  and appends it to `in`. `SumSpec` states `Sum` for the one way the
  wrapper calls it, `out[:0]` of a 20-byte array `out`, so that `append`
  stays within the slice's capacity and writes into `out`.

  Checked claims:
  * `buf_set`, `tmp_take`, `byte_shift`, `le64_set`, `set4`, `byte32_shift`,
    `le32_go`: the byte-level list updates are the padding and the digest.
  * `wpWrite`: `WriteSpec` holds.
  * `wp_write_tmp`: writing a prefix of a scratch array.
  * `wpSum`: `SumSpec` holds: `out` receives `Ripe.ripemd160 m`.
  * `wpReset`, `wpNew`: a new digest has absorbed nothing.
-/

set_option maxHeartbeats 1600000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptHash
namespace RipeGo

open golang_org.x.crypto.ripemd160
open Ripe (St compress compressAll)

/-- Writing the byte `b` at `r + i` of a buffer whose bytes `r` to `r + i` already hold the
first `i` bytes of `bs`. -/
theorem buf_set (xl bs : List w8) (r i : Nat) (b : w8) (hxl : xl.length = 64) (hri : r + i < 64)
    (hb : bs[i]? = some b) :
    (xl.take r ++ (bs.take i ++ (xl.drop r).drop i)).set (r + i) b =
      xl.take r ++ (bs.take (i + 1) ++ (xl.drop r).drop (i + 1)) := by
  have hbi : i < bs.length := by
    rcases Nat.lt_or_ge i bs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hb; cases hb
  have hr : (xl.take r).length = r := by simp; omega
  have hti : (bs.take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hr, Nat.add_sub_cancel_left,
    List.set_append_right _ _ (by omega), hti, Nat.sub_self]
  have hb' : bs[i] = b := by
    rw [List.getElem?_eq_getElem hbi] at hb; exact Option.some.inj hb
  have hd : (xl.drop r).drop i = xl[r + i] :: (xl.drop r).drop (i + 1) := by
    rw [List.drop_drop, List.drop_drop, List.drop_eq_getElem_cons (by omega)]
    simp only [Nat.add_comm i r, Nat.add_assoc]
  rw [List.take_add_one, List.getElem?_eq_getElem hbi, hd, List.set_cons_zero,
    Option.toList_some, hb', List.append_assoc, List.singleton_append]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- With the tables initialised, `d.Write(p)` of a digest that has absorbed `m` absorbs `p`
and returns `len(p)` and nil (`WriteSpec`). -/
theorem wpWrite [FuncUnfold _Block [] _Block.impl] [math.bits.Assumptions]
    [digest.TypeAssumptions] : WriteSpec (GF := GF) (hG := hG) := by
  intro d v m p dq bs Habs
  simp only [ripemdTables]
  wp_start as ⟨#Ht, Hd, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  ihave %Hplen := ownSlice_len _ _ _ $$ Hp
  obtain ⟨⟨sarr⟩, ⟨xl⟩, nx, tc⟩ := v
  obtain ⟨⟨Hh, Hnx, Hx⟩, Htc⟩ := Habs
  simp only at Hh Hnx Hx Htc
  iStructNamed Hd
  ihave %Hxl := array_len _ _ _ _ $$ x
  wp_auto
  rw [Hh]
  wp_join iprop(∃ (m1 rest : List w8) (p1 : GoSlice) (hs : St) (xl1 : List w8) (nx1 : w64),
      "%HR" ∷ ⌜m1 ++ rest = m ++ bs ∧ absorbedHX (crypto.sha1.stArr hs) xl1 nx1 m1 ∧
        xl1.length = 64 ∧ (rest = [] ∨ nx1 = W64 0)⌝ ∗
      "s" ∷ d.[digest, go!"s"] ↦ crypto.sha1.stArr hs ∗
      "x" ∷ d.[digest, go!"x"] ↦ (array.mk 64 xl1 : GoArray w8 64) ∗
      "nx" ∷ d.[digest, go!"nx"] ↦ nx1 ∗
      "p" ∷ p_ptr ↦ p1 ∗ "Hp" ∷ p1 ↦*{dq} rest ∗ "Hrest" ∷ (p1 ↦*{dq} rest -∗ p ↦*{dq} bs) ∗
      "d" ∷ d_ptr ↦ d)
    with [s x nx p Hp d] as ⟨%m1, %rest, %p1, %hs, %xl1, %nx1, %HR, s, x, nx, p, Hp, Hrest, d⟩
  · -- `nx > 0`: fill the buffer from `p`, byte by byte
    have h0 : sint.Z (W64 0) = 0 := rfl
    have hr0 : 0 < m.length % 64 := by omega
    have hnxZ : sint.Z nx = ((m.length % 64 : Nat) : Int) := Hnx
    have h64 : sint.Z (W64 64) = 64 := rfl
    have hpZ : sint.Z p.len = (bs.length : Int) := by have := Hplen; word
    wp_join iprop("n" ∷ n_ptr ↦ W64 ((min bs.length (64 - m.length % 64) : Nat) : Int) ∗
        "nx" ∷ d.[digest, go!"nx"] ↦ nx ∗ "d" ∷ d_ptr ↦ d)
      with [n nx d] as ⟨n, nx, d⟩
    · iframe
      have : (64 - m.length % 64 : Nat) < bs.length := by
        have := Hif; rw [hpZ] at this
        have : sint.Z (W64 64 - nx) = ((64 - m.length % 64 : Nat) : Int) := by word
        omega
      rw [Nat.min_eq_right (by omega),
        show W64 64 - nx = W64 ((64 - m.length % 64 : Nat) : Int) by word]
      iexact n
    · iframe
      have : bs.length ≤ (64 - m.length % 64 : Nat) := by
        have := Hif; rw [hpZ] at this
        have : sint.Z (W64 64 - nx) = ((64 - m.length % 64 : Nat) : Int) := by word
        omega
      rw [Nat.min_eq_left this, show p.len = W64 (bs.length : Int) by have := Hplen; word]
      iexact n
    generalize hc : min bs.length (64 - m.length % 64) = c
    have hcb : c ≤ bs.length := by omega
    have hcr : m.length % 64 + c ≤ 64 := by omega
    have hxl64 : xl.length = 64 := by omega
    ihave HJ : (∃ (i : Nat), "%Hi" ∷ ⌜i ≤ c⌝ ∗ "i" ∷ i_ptr ↦ W64 (i : Int) ∗
        "x" ∷ d.[digest, go!"x"] ↦ (array.mk 64 (xl.take (m.length % 64) ++
          (bs.take i ++ (xl.drop (m.length % 64)).drop i)) : GoArray w8 64)) $$ [i x]
    · iexists 0
      simp only [List.take_zero, List.drop_zero, List.nil_append, List.take_append_drop]
      iframe
      ipureintro; omega
    wp_for HJ
    wp_if_destruct
    · have hic : i < c := by
        have : sint.Z (W64 (i : Int)) < sint.Z (W64 (c : Int)) := Hif
        have h1 : sint.Z (W64 (i : Int)) = (i : Int) := by word
        have h2 : sint.Z (W64 (c : Int)) = (c : Int) := by word
        omega
      have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
      obtain ⟨b, hb⟩ : ∃ b, bs[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [if_pos (by rw [hiZ, hpZ]; omega)]
      wp_apply wp_load_slice_index p _ _ dq b (by rw [hiZ]; omega) $$ [Hp] with Hp
      · iframe Hp; ipureintro; rw [hiZ, Int.toNat_natCast]; exact hb
      have hriZ : sint.Z (nx + W64 (i : Int)) = ((m.length % 64 + i : Nat) : Int) := by word
      rw [if_pos (by rw [hriZ]; omega)]
      have hlen' : (xl.take (m.length % 64) ++ (bs.take i ++ (xl.drop (m.length % 64)).drop
          i)).length
          = 64 := by simp; omega
      obtain ⟨xo, hxo⟩ : ∃ v, (xl.take (m.length % 64) ++
          (bs.take i ++ (xl.drop (m.length % 64)).drop i))[m.length % 64 + i]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      icases array_acc (V := w8) _ (sint.Z (nx + W64 (i : Int))) _ _ _ xo (by rw [hriZ]; omega)
        (by rw [hriZ, Int.toNat_natCast]; exact hxo) $$ x with ⟨He, Hx⟩
      wp_auto
      ihave x := Hx $$ %b He
      wp_for_post
      iframe
      iexists (i + 1)
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word, hriZ, Int.toNat_natCast,
        buf_set xl bs _ i b hxl64 (by omega) hb]
      iframe
      ipureintro; omega
    have hic : i = c := by
      have : ¬ sint.Z (W64 (i : Int)) < sint.Z (W64 (c : Int)) := Hif
      have h1 : sint.Z (W64 (i : Int)) = (i : Int) := by word
      have h2 : sint.Z (W64 (c : Int)) = (c : Int) := by word
      omega
    subst hic
    ihave %Hnnx := typedPointsto_not_null _ _ _ $$ x
    ihave %Hpwf := ownSlice_wf _ _ _ $$ Hp
    have hriZ' : sint.Z (nx + W64 (i : Int)) = ((m.length % 64 + i : Nat) : Int) := by word
    wp_if_destruct
    · -- the buffer is full: compress it
      have hi64 : i = 64 - m.length % 64 := by
        have : sint.Z (nx + W64 (i : Int)) = 64 := by rw [Hif]; rfl
        have h2 : sint.Z (nx + W64 (i : Int)) = ((m.length % 64 + i : Nat) : Int) := by word
        omega
      have hdd : (xl.drop (m.length % 64)).drop i = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdd, List.append_nil]
      ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[digest, go!"x"])
          (W64 64 - W64 0) (W64 64 - W64 0) ↦*
          (xl.take (m.length % 64) ++ bs.take i)) $$ [x]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
        iapply crypto.sha1.slice_of_array _ 64 (by omega) _ _ _ (Int.le_refl _)
        iexact x
      wp_apply (wpBlock d _ (DFrac.own 1) _ (compressAll Ripe.init m)) $$ [s Hxs] as ⟨s, Hxs⟩
      · simp only [ripemdTables]; iframe; iexact Ht
      ihave x := crypto.sha1.array_of_slice _ 64 (by omega) _ _ _ Hnnx $$ [Hxs]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
        iexact Hxs
      have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
      rw [if_pos ⟨by omega, by rw [hiZ, hpZ]; omega, Hpwf.2⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) (W64 (i : Int)) p dq bs
        ⟨by omega, by omega⟩
      icases hps.1 $$ Hp with ⟨Hp1, Hp2⟩
      have hin : sint.nat (W64 (i : Int)) = i := by word
      rw [hin] at hps ⊢
      wp_auto
      isplitl []
      · ipureintro; rfl
      iexists m ++ bs.take i, bs.drop i, _,
        compressAll (compressAll Ripe.init m) (xl.take (m.length % 64) ++ bs.take i), _, W64 0
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, absorbedHX_fill_block _ xl nx m _ ⟨rfl, Hnx, Hx⟩
          (by simp; omega) _, by simp; omega, Or.inr rfl⟩
      iintro Hp2
      iapply hps.2
      iframe
    · -- the buffer is not full: all of `p` was copied
      have hlt : i < 64 - m.length % 64 := by
        rcases Nat.lt_or_ge i (64 - m.length % 64) with h | h
        · exact h
        · exfalso; apply Hif
          have hi' : i = 64 - m.length % 64 := by omega
          apply BitVec.eq_of_toNat_eq
          have h1 : (nx + W64 (i : Int)).toNat = m.length % 64 + i := by
            have := hriZ'; word
          rw [h1]; simp; omega
      have hib : i = bs.length := by omega
      have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
      rw [if_pos ⟨by omega, by rw [hiZ, hpZ]; omega, Hpwf.2⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) (W64 (i : Int)) p dq bs
        ⟨by omega, by omega⟩
      icases hps.1 $$ Hp with ⟨Hp1, Hp2⟩
      have hin : sint.nat (W64 (i : Int)) = i := by word
      rw [hin] at hps ⊢
      wp_auto
      isplitl []
      · ipureintro; rfl
      subst hib
      iexists m ++ bs, [], _, compressAll Ripe.init m, _, nx + W64 (bs.length : Int)
      simp only [List.take_length, List.drop_length] at hps ⊢
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, ?_, by simp; omega, Or.inl (by simp)⟩
        exact absorbedHX_fill _ xl nx m bs ⟨rfl, Hnx, Hx⟩ (by omega) (by omega)
      iintro Hp2
      iapply hps.2
      iframe
  · -- `nx == 0`: nothing buffered
    have hnx0 : nx = W64 0 := by word
    subst hnx0
    iexists m, bs, p, compressAll Ripe.init m, xl, W64 0
    iframe
    isplitr
    · ipureintro
      exact ⟨by simp, ⟨rfl, Hnx, Hx⟩, by omega, Or.inr rfl⟩
    iintro H; iexact H
  -- whole blocks of `p`, straight from `p`
  obtain ⟨HR1, HR2, HR3, HR4⟩ := HR
  ihave %Hp1len := ownSlice_len _ _ _ $$ Hp
  ihave %Hp1wf := ownSlice_wf _ _ _ $$ Hp
  have hp1Z : sint.Z p1.len = (rest.length : Int) := by have := Hp1len; word
  have hrest63 : rest.length < 2 ^ 63 := by have := Hp1len; word
  wp_apply (wpBlock d p1 dq rest hs) $$ [s Hp] as ⟨s, Hp⟩
  · simp only [ripemdTables]; iframe; iexact Ht
  have hk : 64 * (rest.length / 64) ≤ rest.length := Nat.mul_div_le _ _
  have hnZ : sint.Z (W64 ((64 * (rest.length / 64) : Nat) : Int)) =
      ((64 * (rest.length / 64) : Nat) : Int) := by word
  rw [if_pos ⟨by omega, by rw [hnZ, hp1Z]; omega, Hp1wf.2⟩]
  have hps := ownSlice_split_all (V := w8) (GF := GF) (W64 ((64 * (rest.length / 64) : Nat) : Int))
    p1 dq rest ⟨by omega, by omega⟩
  icases hps.1 $$ Hp with ⟨Hpa, Hpb⟩
  have hNn : sint.nat (W64 ((64 * (rest.length / 64) : Nat) : Int)) = 64 * (rest.length / 64) := by
    word
  rw [hNn] at hps ⊢
  wp_auto
  have Habs2 : absorbedHX (crypto.sha1.stArr (compressAll hs rest)) xl1 nx1
      (m1 ++ rest.take (64 * (rest.length / 64))) := by
    rcases HR4 with h | h
    · subst h
      simpa [Ripe.compressAll_short] using HR2
    · subst h
      rw [Ripe.compressAll_take]
      exact absorbedHX_blocks _ _ _ _ HR2 (by simp; omega)
  have hlenZ : tc + W64 (bs.length : Int) = W64 ((m ++ bs).length : Int) := by
    rw [Htc]; simp only [List.length_append]; word
  have hplenW : p.len = W64 (bs.length : Int) := by have := Hplen; word
  ihave %Hxl1 := array_len _ _ _ _ $$ x
  generalize hr2 : rest.drop (64 * (rest.length / 64)) = rest2 at hps
  have hr2len : rest2.length < 64 := by rw [← hr2]; simp; omega
  have hm2 : m1 ++ rest.take (64 * (rest.length / 64)) ++ rest2 = m ++ bs := by
    rw [← hr2, List.append_assoc, List.take_append_drop]; exact HR1
  ihave %Hp2len := ownSlice_len _ _ _ $$ Hpb
  have hsl : (slice.slice p1 w8 (W64 ((64 * (rest.length / 64) : Nat) : Int)) p1.len).len =
      p1.len - W64 ((64 * (rest.length / 64) : Nat) : Int) := rfl
  rw [hsl] at Hp2len
  wp_if_destruct
  · -- the last bytes of `p`, into the buffer
    have hr2ne : rest2 ≠ [] := by
      intro h; subst h
      obtain ⟨h1, h2⟩ := Hp2len
      have h0' : sint.Z (W64 0) = 0 := rfl
      simp only [List.length_nil, sint.nat, sint.Z] at h1 h2 Hif h0'
      omega
    have hnx0 : nx1 = W64 0 := by
      rcases HR4 with h | h
      · exfalso; apply hr2ne; rw [← hr2, h]; rfl
      · exact h
    subst hnx0
    have h0' : sint.Z (W64 0) = 0 := rfl
    ihave %Hnnx := typedPointsto_not_null _ _ _ $$ x
    ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[digest, go!"x"])
        (W64 64 - W64 0) (W64 64 - W64 0) ↦* xl1) $$ [x]
    · rw [h0', go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
      iapply crypto.sha1.slice_of_array _ 64 (by omega) _ _ _ (Int.le_refl _)
      iexact x
    wp_apply wp_slice_copy_int (V := w8) _ _ _ rest2 dq $$ [Hxs Hpb] as %n ⟨%Hn, Hxs, Hpb⟩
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
    iexists ⟨crypto.sha1.stArr (compressAll hs rest), array.mk 64 (rest2 ++ xl1.drop rest2.length),
      n, tc + W64 (bs.length : Int)⟩
    ihave Hp := hps.2 $$ [Hpa Hpb]
    · iframe
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [s x nx tc]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨?_, by rw [hlenZ]⟩
    rw [← hm2]
    exact absorbedHX_tail _ _ _ _ _ Habs2 hr2len (by rw [Hn]; omega)
  · have hr2e : rest2 = [] := by
      apply List.eq_nil_of_length_eq_zero
      obtain ⟨h1, h2⟩ := Hp2len
      have h0' : sint.Z (W64 0) = 0 := rfl
      rw [h1]; simp only [sint.nat, sint.Z] at h2 Hif h0' ⊢
      omega
    subst hr2e
    simp only [List.append_nil] at hm2
    rw [hplenW]
    iapply HΦ
    iexists ⟨crypto.sha1.stArr (compressAll hs rest), array.mk 64 xl1, nx1,
      tc + W64 (bs.length : Int)⟩
    ihave Hp := hps.2 $$ [Hpa Hpb]
    · iframe
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [s x nx tc]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨?_, by rw [hlenZ]⟩
    rw [← hm2]
    exact Habs2

/-- Go's `byte(x >> (8*i))` is `le64`'s byte `i`. -/
theorem byte_shift (x : w64) (i : Nat) (hi : i < 8) :
    W8 (uint.Z (x >>> (W64 8 * W64 (i : Int)))) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * i)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (W64 8 * W64 (i : Int)).toNat = 8 * i := by
    rw [BitVec.toNat_mul]; simp; omega
  rw [BitVec.ushiftRight_eq']
  simp only [W8, uint.Z, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, h8,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Storing byte `i` of `le64 x` after its first `i` bytes. -/
theorem le64_set (x : w64) (T : List w8) (i : Nat) (hi : i < 8) (hT : 8 ≤ T.length) :
    ((Ripe.le64 x).take i ++ T.drop i).set i (W8 (uint.Z (x >>> (W64 8 * W64 (i : Int))))) =
      (Ripe.le64 x).take (i + 1) ++ T.drop (i + 1) := by
  have hl : ((Ripe.le64 x).take i).length = i := by simp [Ripe.le64]; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.drop_eq_getElem_cons (by omega), List.set_cons_zero, List.take_add_one,
    byte_shift x i hi]
  simp [Ripe.le64, hi]

/-- Four stores after a prefix `P`, into zeros. -/
theorem set4 (P : List w8) (n : Nat) (a b c d : w8) (hn : 4 ≤ n) :
    ((((P ++ List.replicate n (W8 0)).set P.length a).set (P.length + 1) b).set
      (P.length + 2) c).set (P.length + 3) d =
      P ++ [a, b, c, d] ++ List.replicate (n - 4) (W8 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [List.replicate_succ, Nat.add_sub_cancel]
  rw [List.set_append_right _ _ (by omega), Nat.sub_self, List.set_cons_zero,
    List.set_append_right _ _ (by omega), show P.length + 1 - P.length = 1 by omega,
    List.set_append_right _ _ (by omega), show P.length + 2 - P.length = 2 by omega,
    List.set_append_right _ _ (by omega), show P.length + 3 - P.length = 3 by omega]
  simp

/-- Go's `byte(x >> k)` of a `uint32`. -/
theorem byte32_shift (x : w32) (k : Nat) (hk : k < 32) :
    W8 (uint.Z (x >>> W64 (k : Int))) = BitVec.ofNat 8 (x.toNat / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq']
  have h : (W64 (k : Int)).toNat = k := by simp [W64]; omega
  simp only [W8, uint.Z, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, h,
    Nat.shiftRight_eq_div_pow]
  omega

/-- `le32` is Go's four byte conversions. -/
theorem le32_go (x : w32) : Ripe.le32 x = [W8 (uint.Z x), W8 (uint.Z (x >>> W64 8)),
    W8 (uint.Z (x >>> W64 16)), W8 (uint.Z (x >>> W64 24))] := by
  rw [show (W64 8 : w64) = W64 ((8 : Nat) : Int) from rfl,
    show (W64 16 : w64) = W64 ((16 : Nat) : Int) from rfl,
    show (W64 24 : w64) = W64 ((24 : Nat) : Int) from rfl, byte32_shift x 8 (by omega),
        byte32_shift x 16 (by omega), byte32_shift x 24 (by omega)]
  simp only [Ripe.le32, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq
  simp [W8, uint.Z]

/-- The padding buffer `tmp[:L]` with `tmp[0] = 0x80`. -/
theorem tmp_take (L : Nat) (h1 : 1 ≤ L) (h2 : L ≤ 64) :
    ((List.replicate 64 (W8 0)).set 0 (W8 128)).take L =
      W8 128 :: List.replicate (L - 1) (W8 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [show (64 : Nat) = 63 + 1 from rfl, List.replicate_succ, List.set_cons_zero,
    List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
  congr 2; omega

/-- `d.Write(tmp[0:L])` on a 64-byte array `tmp` absorbs its first `L` bytes and leaves
`tmp` as it was. -/
theorem wp_write_tmp [FuncUnfold _Block [] _Block.impl] [math.bits.Assumptions]
    [digest.TypeAssumptions] (d tmp : Loc) (v : digest) (m T : List w8) (Lw : w64) (L : Nat)
    (hL : sint.Z Lw = (L : Int)) (hL64 : L ≤ 64) (hT : T.length = 64) (Habs : absorbed v m) :
    {{ (ripemdTables ∗ d ↦ v ∗ tmp ↦ (array.mk 64 T : GoArray w8 64) : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType digest.ty @!! go!"Write"))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) tmp) (Lw - W64 0) (W64 64 - W64 0))))
    {{ RET (PairV #(W64 ((T.take L).length : Int)) #interface.nil);
        ∃ v' : digest, d ↦ v' ∗ ⌜absorbed v' (m ++ T.take L)⌝ ∗
          tmp ↦ (array.mk 64 T : GoArray w8 64) }} := by
  iintro %Φ ⟨#Ht, Hd, Htmp⟩ HΦ
  have h0 : sint.Z (W64 0) = 0 := rfl
  have hsplit := array_split (V := w8) (GF := GF) Lw tmp (DFrac.own 1) 64
    (array.mk 64 T) ⟨by omega, by omega⟩
  icases hsplit.1 $$ Htmp with ⟨Ht1, Ht2⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht1
  have hLn : sint.nat Lw = L := by simp only [sint.nat, hL]; omega
  have e : Lw - W64 0 = W64 (sint.Z Lw) := by word
  ihave Hs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) tmp) (Lw - W64 0)
      (W64 64 - W64 0) ↦* T.take L) $$ [Ht1]
  · rw [h0, go.arrayIndexRef_0, e]
    iapply crypto.sha1.slice_of_array_int _ _ ⟨by omega, by omega⟩ _ _ _ (by
      have : sint.Z (W64 64 - W64 0) = 64 := rfl
      omega)
    rw [← hLn]
    iexact Ht1
  wp_apply (wpWrite d v m _ (DFrac.own 1) (T.take L) Habs) $$ [Hd Hs] as ⟨%v', Hd, %Hv', Hs⟩
  · simp only [ripemdTables]; iframe; iexact Ht
  ihave Ht1 := crypto.sha1.array_of_slice_int _ (sint.Z Lw) ⟨by omega, by omega⟩ _ _ _ Hnn $$ [Hs]
  · rw [h0, go.arrayIndexRef_0, e]
    iexact Hs
  iapply HΦ
  iexists v'
  iframe
  isplitr
  · ipureintro; exact Hv'
  have hj := crypto.sha1.array_join (GF := GF) tmp Lw 64 (T.take L) (T.drop L)
    (DFrac.own 1) ⟨by omega, by omega⟩ (by simp [hLn]; omega)
  rw [List.take_append_drop] at hj
  iapply hj
  rw [← hLn]
  iframe

/-- With the tables initialised, `d0.Sum(out[:0])` stores `Ripe.ripemd160 m` in the 20-byte
array `out` and leaves `d0` unchanged (`SumSpec`). -/
theorem wpSum [FuncUnfold _Block [] _Block.impl] [math.bits.Assumptions]
    [digest.TypeAssumptions] : SumSpec (GF := GF) (hG := hG) := by
  intro d0 v m out xs Habs Hxs
  have hW := wpWrite (GF := GF) (hG := hG)
  simp only [ripemdTables]
  wp_start as ⟨#Ht, Hd0, Hout⟩
  wp_auto
  obtain ⟨Habs1, Htc⟩ := Habs
  rw [Htc]
  have hz64 : (_root_.Perennial.zero_val (GoArray w8 64)) =
      array.mk 64 (List.replicate 64 (W8 0)) := rfl
  rw [hz64]
  wp_apply crypto.sha1.wp_store_array_elem_int _ 64 (List.replicate 64 (W8 0)) (sint.Z (W64 0))
    ⟨by decide, by decide⟩ $$ [tmp] as tmp
  · iexact tmp
  have hmod : (W64 (m.length : Int) % W64 64).toNat = m.length % 64 := crypto.sha1.w64_mod64 _
  have hr64 : m.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have h0 : sint.Z (W64 0) = 0 := rfl
  -- the padding: `0x80` and zeros, `L` bytes in all
  wp_join iprop(∃ v1 : digest, "d" ∷ d_ptr ↦ v1 ∗
      "%Hv1" ∷ ⌜absorbed v1 (m ++ (W8 128 :: List.replicate ((119 - m.length % 64) % 64) (W8 0)))⌝ ∗
      "tmp" ∷ tmp_ptr ↦ (array.mk 64 ((List.replicate 64 (W8 0)).set 0 (W8 128)) : GoArray w8 64) ∗
      "tc" ∷ tc_ptr ↦ W64 (m.length : Int))
    with [d tmp tc] as ⟨%v1, d, %Hv1, tmp, tc⟩
  · have hr : m.length % 64 < 56 := by
      simp only [uint.Z] at Hif; rw [hmod] at Hif; simp at Hif; omega
    have hLZ : sint.Z (W64 56 - W64 (m.length : Int) % W64 64) = ((56 - m.length % 64 : Nat) : Int)
        := by
      have : (W64 56 - W64 (m.length : Int) % W64 64).toNat = 56 - m.length % 64 := by
        rw [BitVec.toNat_sub, hmod]; simp; omega
      simp only [sint.Z]
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [this]; omega), this]
    rw [if_pos ⟨by decide, by rw [h0, hLZ]; omega, by rw [hLZ]; omega⟩]
    wp_apply (wp_write_tmp d_ptr tmp_ptr v m ((List.replicate 64 (W8 0)).set 0 (W8 128))
      (W64 56 - W64 (m.length : Int) % W64 64) (56 - m.length % 64) hLZ (by omega) (by simp)
      ⟨Habs1, Htc⟩) $$ [Ht d tmp] as ⟨%v1, d, %Hv1, tmp⟩
    · simp only [ripemdTables]; iframe; iexact Ht
    isplitl []
    · ipureintro; rfl
    iexists v1
    iframe
    ipureintro
    rw [tmp_take _ (by omega) (by omega)] at Hv1
    rwa [show 56 - m.length % 64 - 1 = (119 - m.length % 64) % 64 by omega] at Hv1
  · have hr : 56 ≤ m.length % 64 := by
      simp only [uint.Z] at Hif; rw [hmod] at Hif; simp at Hif; omega
    have hLZ : sint.Z (W64 120 - W64 (m.length : Int) % W64 64) =
        ((120 - m.length % 64 : Nat) : Int) := by
      have : (W64 120 - W64 (m.length : Int) % W64 64).toNat = 120 - m.length % 64 := by
        rw [BitVec.toNat_sub, hmod]; simp; omega
      simp only [sint.Z]
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [this]; omega), this]
    rw [if_pos ⟨by decide, by rw [h0, hLZ]; omega, by rw [hLZ]; omega⟩]
    wp_apply (wp_write_tmp d_ptr tmp_ptr v m ((List.replicate 64 (W8 0)).set 0 (W8 128))
      (W64 120 - W64 (m.length : Int) % W64 64) (120 - m.length % 64) hLZ (by omega) (by simp)
      ⟨Habs1, Htc⟩) $$ [Ht d tmp] as ⟨%v1, d, %Hv1, tmp⟩
    · simp only [ripemdTables]; iframe; iexact Ht
    isplitl []
    · ipureintro; rfl
    iexists v1
    iframe
    ipureintro
    rw [tmp_take _ (by omega) (by omega)] at Hv1
    rwa [show 120 - m.length % 64 - 1 = (119 - m.length % 64) % 64 by omega] at Hv1
  -- the 64-bit little-endian bit length into `tmp[0:8]`
  rw [crypto.sha1.w64_shl3]
  ihave HJ : (∃ (i : Nat), "%Hi" ∷ ⌜i ≤ 8⌝ ∗ "i" ∷ i_ptr ↦ W64 (i : Int) ∗
      "tmp" ∷ tmp_ptr ↦ (array.mk 64 ((Ripe.le64 (BitVec.ofNat 64 (m.length * 8))).take i ++
        ((List.replicate 64 (W8 0)).set 0 (W8 128)).drop i) : GoArray w8 64)) $$ [i tmp]
  · iexists 0
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    iframe; ipureintro; omega
  irename «in» => Hin
  wp_for HJ
  wp_if_destruct
  · have hi8 : i < 8 := by word
    have hiZ : sint.Z (W64 (i : Int)) = (i : Int) := by word
    rw [if_pos (by rw [hiZ]; omega)]
    wp_apply crypto.sha1.wp_store_array_elem_int _ 64
      ((Ripe.le64 (BitVec.ofNat 64 (m.length * 8))).take i ++
        ((List.replicate 64 (W8 0)).set 0 (W8 128)).drop i) (sint.Z (W64 (i : Int)))
      ⟨by omega, by rw [hiZ]; simp [Ripe.le64]; omega⟩ _ $$ [tmp] as tmp
    · iexact tmp
    wp_for_post
    iframe
    iexists (i + 1)
    rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word, hiZ, Int.toNat_natCast,
      le64_set _ _ i hi8 (by simp)]
    iframe
    ipureintro; omega
  have hi8 : i = 8 := by
    have h1 : sint.Z (W64 (i : Int)) = (i : Int) := by word
    have : ¬ (W64 (i : Int)).toNat < 8 := by simpa using Hif
    simp at this; omega
  subst hi8
  have hT8 : (((Ripe.le64 (BitVec.ofNat 64 (m.length * 8))).take 8 ++
      ((List.replicate 64 (W8 0)).set 0 (W8 128)).drop 8)).take 8 =
      Ripe.le64 (BitVec.ofNat 64 (m.length * 8)) := by
    rw [List.take_append_of_le_length (by simp [Ripe.le64])]
    exact List.take_of_length_le (by simp [Ripe.le64])
  wp_apply (wp_write_tmp d_ptr tmp_ptr v1 _
    ((Ripe.le64 (BitVec.ofNat 64 (m.length * 8))).take 8 ++
      ((List.replicate 64 (W8 0)).set 0 (W8 128)).drop 8) (W64 8) 8 (by decide) (by omega)
    (by simp [Ripe.le64]) Hv1) $$ [Ht d tmp] as ⟨%v2, d, %Hv2, tmp⟩
  · simp only [ripemdTables]; iframe; iexact Ht
  rw [hT8] at Hv2
  have hpad : (m ++ W8 128 :: List.replicate ((119 - m.length % 64) % 64) (W8 0)) ++
      Ripe.le64 (BitVec.ofNat 64 (m.length * 8)) = Ripe.pad m := by
    simp only [Ripe.pad, List.append_assoc, List.cons_append, List.singleton_append]; rfl
  rw [hpad] at Hv2
  obtain ⟨⟨Hs2, Hnx2, -⟩, -⟩ := Hv2
  have hpl : (Ripe.pad m).length % 64 = 0 := by
    simp [Ripe.pad, Ripe.le64]; omega
  have hnx0 : v2.nx' = W64 0 := by rw [hpl] at Hnx2; word
  rw [hnx0]
  wp_auto
  generalize hg : compressAll Ripe.init (Ripe.pad m) = g at Hs2
  obtain ⟨g0, g1, g2, g3, g4⟩ := g
  rename_i gi_ptr
  irename: (gi_ptr ↦ zero_val w64) => Hgi
  rw [Hs2]
  simp only [crypto.sha1.stArr]
  ihave HJ : (∃ (j : Nat) (sv : w32) (iv : w64), "%Hj" ∷ ⌜j ≤ 5⌝ ∗ "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "digest" ∷ digest_ptr ↦ (array.mk 20 (([g0, g1, g2, g3, g4].take j).flatMap Ripe.le32 ++
        List.replicate (20 - 4 * j) (W8 0)) : GoArray w8 20) ∗
      "s" ∷ s_ptr ↦ sv ∗ "gi" ∷ gi_ptr ↦ iv) $$ [i digest s Hgi]
  · iexists 0, _, _
    rw [show (_root_.Perennial.zero_val (GoArray w8 20)) = array.mk 20 (List.replicate 20 (W8 0))
      from rfl]
    iframe
    ipureintro; omega
  wp_for HJ
  wp_if_destruct
  · have hj5 : j < 5 := by word
    have hjZ : sint.Z (W64 (j : Int)) = (j : Int) := by word
    obtain ⟨gj, hgj⟩ : ∃ g, [g0, g1, g2, g3, g4][j]? = some g :=
      ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    rw [if_pos (by rw [hjZ]; omega), show sint.nat (W64 (j : Int)) = j by word, hgj]
    generalize hL : (([g0, g1, g2, g3, g4].take j).flatMap Ripe.le32 ++
      List.replicate (20 - 4 * j) (W8 0)) = L
    have hLlen : L.length = 20 := by
      rw [← hL]
      have : (([g0, g1, g2, g3, g4].take j).flatMap Ripe.le32).length = 4 * j := by
        rcases j with _ | _ | _ | _ | _ | j <;> simp [Ripe.le32] <;> omega
      simp [this]; omega
    wp_auto
    have hk0 : sint.Z (W64 (j : Int) * W64 4) = ((4 * j + 0 : Nat) : Int) := by word
    rw [if_pos (by rw [hk0]; omega)]
    wp_apply crypto.sha1.wp_store_array_elem_int _ 20 L (sint.Z (W64 (j : Int) * W64 4))
      ⟨by rw [hk0]; omega, by rw [hk0]; simp [hLlen]; omega⟩ _ $$ [digest] as digest
    · iexact digest
    rw [hk0, Int.toNat_natCast]
    have hk1 : sint.Z (W64 (j : Int) * W64 4 + W64 1) = ((4 * j + 1 : Nat) : Int) := by word
    rw [if_pos (by rw [hk1]; omega)]
    wp_apply crypto.sha1.wp_store_array_elem_int _ 20 (L.set (4 * j + 0) (W8 (uint.Z gj)))
      (sint.Z (W64 (j : Int) * W64 4 + W64 1))
      ⟨by rw [hk1]; omega, by rw [hk1]; simp [hLlen]; omega⟩ _ $$ [digest] as digest
    · iexact digest
    rw [hk1, Int.toNat_natCast]
    have hk2 : sint.Z (W64 (j : Int) * W64 4 + W64 2) = ((4 * j + 2 : Nat) : Int) := by word
    rw [if_pos (by rw [hk2]; omega)]
    wp_apply crypto.sha1.wp_store_array_elem_int _ 20 ((L.set (4 * j + 0) (W8 (uint.Z gj))).set (4
        * j + 1) (W8 (uint.Z (gj >>> W64 8))))
      (sint.Z (W64 (j : Int) * W64 4 + W64 2))
      ⟨by rw [hk2]; omega, by rw [hk2]; simp [hLlen]; omega⟩ _ $$ [digest] as digest
    · iexact digest
    rw [hk2, Int.toNat_natCast]
    have hk3 : sint.Z (W64 (j : Int) * W64 4 + W64 3) = ((4 * j + 3 : Nat) : Int) := by word
    rw [if_pos (by rw [hk3]; omega)]
    wp_apply crypto.sha1.wp_store_array_elem_int _ 20 (((L.set (4 * j + 0) (W8 (uint.Z gj))).set (4
        * j + 1) (W8 (uint.Z (gj >>> W64 8)))).set (4 * j + 2) (W8 (uint.Z (gj >>> W64 16))))
      (sint.Z (W64 (j : Int) * W64 4 + W64 3))
      ⟨by rw [hk3]; omega, by rw [hk3]; simp [hLlen]; omega⟩ _ $$ [digest] as digest
    · iexact digest
    rw [hk3, Int.toNat_natCast]
    have hP : (([g0, g1, g2, g3, g4].take j).flatMap Ripe.le32).length = 4 * j := by
      rcases j with _ | _ | _ | _ | _ | j <;> simp [Ripe.le32] <;> omega
    have hfin : ((((L.set (4 * j + 0) (W8 (uint.Z gj))).set (4 * j + 1) (W8 (uint.Z (gj >>> W64
        8)))).set (4 * j + 2) (W8 (uint.Z (gj >>> W64 16)))).set (4 * j + 3) (W8 (uint.Z (gj >>>
            W64 24)))) =
        ([g0, g1, g2, g3, g4].take (j + 1)).flatMap Ripe.le32 ++
          List.replicate (20 - 4 * (j + 1)) (W8 0) := by
      rw [← hL, ← hP, Nat.add_zero, set4 _ _ _ _ _ _ (by omega), hP, List.take_add_one, hgj,
        Option.toList_some, List.flatMap_append, List.flatMap_singleton, le32_go,
        List.append_assoc]
      rw [show 20 - 4 * j - 4 = 20 - 4 * (j + 1) by omega, List.append_assoc]
    rw [hfin]
    wp_for_post
    iframe
    iexists (j + 1), _, _
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  have hj5 : j = 5 := by
    have h1 : sint.Z (W64 (j : Int)) = (j : Int) := by word
    have : ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 5) := Hif
    have h2 : sint.Z (W64 5) = 5 := rfl
    omega
  subst hj5
  have hD : ([g0, g1, g2, g3, g4].take 5).flatMap Ripe.le32 ++ List.replicate (20 - 4 * 5) (W8 0)
      = Ripe.ripemd160 m := by
    simp only [Ripe.ripemd160, hg, Ripe.digestBytes]
    simp
  rw [hD]
  ihave %Houtnn := typedPointsto_not_null _ _ _ $$ Hout
  ihave %Hxs20 := array_len _ _ _ _ $$ Hout
  ihave %Hdnn := typedPointsto_not_null _ _ _ $$ digest
  have hR : (Ripe.ripemd160 m).length = 20 := by simp [Ripe.ripemd160, Ripe.digestBytes, Ripe.le32]
  ihave Hsrc : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) digest_ptr) (W64 20 - W64 0)
      (W64 20 - W64 0) ↦* Ripe.ripemd160 m) $$ [digest]
  · rw [h0, go.arrayIndexRef_0, show W64 20 - W64 0 = W64 ((20 : Nat) : Int) by rfl]
    iapply crypto.sha1.slice_of_array _ 20 (by omega) _ _ _ (Int.le_refl _)
    iexact digest
  ihave Hdst : (slice.mk out (W64 20) (W64 20) ↦* xs) $$ [Hout]
  · iapply crypto.sha1.slice_of_array _ 20 (by omega) _ _ _ (Int.le_refl _)
    iexact Hout
  wp_bind (App (App (Val #(functions go.append [go.byte.SliceType]))
    (Val #(slice.mk out (W64 0) (W64 20))))
    (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) digest_ptr) (W64 20 - W64 0)
      (W64 20 - W64 0))))
  have e1 : sint.Z (W64 20 - W64 0) = 20 := rfl
  iapply wp_slice_append_fits (V := w8) (t := go.byte) _ _ _
    ⟨by simp only; rw [h0]; omega, by simp only; rw [e1]; omega⟩
    (by simp only; rw [h0, e1]; decide)
  have hdst : slice.slice (slice.mk out (W64 0) (W64 20)) w8 (W64 0)
      (W64 0 + (W64 20 - W64 0)) = slice.mk out (W64 20) (W64 20) := by
    simp only [slice.slice, sliceIndexRef, h0, go.arrayIndexRef_0]; rfl
  simp only [hdst]
  wp_apply wp_slice_copy (V := w8) _ xs _ (Ripe.ripemd160 m) (DFrac.own 1) $$ [Hdst Hsrc]
    as %n ⟨%Hn, Hdst, Hsrc⟩
  · iframe
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  imodintro
  rw [show xs.length = 20 by omega, List.take_of_length_le (by omega),
    List.drop_of_length_le (l := xs) (i := (Ripe.ripemd160 m).length) (by omega), List.append_nil]
  wp_auto
  iapply HΦ
  iframe
  iapply crypto.sha1.array_of_slice _ 20 (by omega) _ _ _ Houtnn
  iexact Hdst

/-- `d.Reset()` sets the chaining words to the initial ones and the counts to `0`: `d` has
absorbed nothing. -/
theorem wpReset [digest.TypeAssumptions] (d : Loc) (v : digest) :
    {{ (d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType digest.ty @!! go!"Reset")) (Val #()))
    {{ RET #(); ∃ v' : digest, d ↦ v' ∗ ⌜absorbed v' []⌝ }} := by
  wp_start as Hd
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  obtain ⟨⟨harr⟩, x, nx, tc⟩ := v
  ihave %Hhl := array_len _ _ _ _ $$ [Hd]
  · iStructNamed Hd
    iexact s
  iStructNamed Hd
  wp_auto
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ : ∃ a0 a1 a2 a3 a4, harr = [a0, a1, a2, a3, a4] := by
    match harr, Hhl with
    | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩
  icases array_acc (V := w32) _ (sint.Z (W64 0)) _ _ _ a0 (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ s with ⟨He, s⟩
  wp_auto
  ihave s := s $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 1 _ _ _ a1 (by decide)
    (by simp) $$ s with ⟨He, s⟩
  wp_auto
  ihave s := s $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 2 _ _ _ a2 (by decide)
    (by simp) $$ s with ⟨He, s⟩
  wp_auto
  ihave s := s $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 3 _ _ _ a3 (by decide)
    (by simp) $$ s with ⟨He, s⟩
  wp_auto
  ihave s := s $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  icases array_acc (V := w32) _ 4 _ _ _ a4 (by decide)
    (by simp) $$ s with ⟨He, s⟩
  wp_auto
  ihave s := s $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  iapply HΦ
  iexists ⟨array.mk 5 [W32 1732584193, W32 4023233417, W32 2562383102, W32 271733878,
      W32 3285377520], x, W64 0, W64 0⟩
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro
  refine ⟨⟨?_, rfl, by simp⟩, rfl⟩
  rw [Ripe.compressAll_short _ _ (by simp)]
  rfl

/-- `New()` returns a `hash.Hash` holding a fresh `*digest` that has absorbed nothing. -/
theorem wpNew [FuncUnfold New [] New.impl] [digest.TypeAssumptions] [hash.Hash.TypeAssumptions] :
    {{ (True : IProp GF) }}
      (App (Val (@! New)) (Val #()))
    {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType digest.ty) #p);
        ∃ v : digest, p ↦ v ∗ ⌜absorbed v []⌝ }} := by
  wp_start
  wp_auto
  wp_apply wpReset $$ [«$r0»] as ⟨%v', Hd, %Hv'⟩
  · iexact «$r0»
  iapply HΦ
  iexists v'
  iframe
  ipureintro; exact Hv'

end proof
end RipeGo
end TxscriptHash
end Perennial
