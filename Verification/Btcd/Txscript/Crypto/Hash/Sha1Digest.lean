import Txscript.Crypto.Hash.Sha1Block

/-!
  # `crypto/sha1.Sum` and the digest methods

  Perennial's specifications and proofs of `(*digest).Reset`, `Write`,
  `checkSum` and of `Sum` (`Perennial/Spec/crypto/sha1/`,
  `Perennial/Proof/crypto/sha1/`; modules not built in the shared package
  directory), copied, with the specifications restated without `isPkgInit`
  and without the premise `GodebugFips140Off`: the one place either is used
  is the call to `crypto/internal/fips140only.Enforced()`, whose
  specification here (`TxscriptHash.EnforcedSpec`) returns `false`. The
  bodies are those of Perennial's translation (`Perennial.Code.crypto.sha1`,
  `purego` build tag), reached through `crypto.sha1.Assumptions`.

  Checked claims:
  * `crypto.sha1.digest.Reset.wp_proof`: `Reset` leaves a digest that has
    absorbed nothing.
  * `crypto.sha1.digest.Write.wp_proof`: `Write(p)` absorbs `p` and returns
    `len(p)` and nil.
  * `crypto.sha1.digest.checkSum.wp_proof`: `checkSum` returns `sha1` of the
    absorbed message.
  * `crypto.sha1.Sum.wp_proof`: `Sum(data)` returns `crypto.sha1.sha1 data`.
-/

set_option maxHeartbeats 1600000

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
noncomputable section

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- `d.Reset()` sets the state words to FIPS 180-4's initial ones and the counts to `0`: `d` has
absorbed nothing. -/
abbrev crypto.sha1.digest.Reset.spec : Prop :=
  ∀ (d : Loc) (v : crypto.sha1.digest),
    {{ (d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"Reset")) (Val #()))
    {{ RET #(); ∃ v' : crypto.sha1.digest, d ↦ v' ∗ ⌜crypto.sha1.absorbed v' [] ∧ v'.x' = v.x'⌝ }}

end spec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- `d.Write(p)` of a digest that has absorbed `m` absorbs `p`, and returns `len(p)` and `nil`. -/
abbrev crypto.sha1.digest.Write.spec : Prop :=
  ∀ (d : Loc) (v : crypto.sha1.digest) (m : List w8) (p : GoSlice) (dq : DFrac) (bs : List w8),
    crypto.sha1.absorbed v m →
    {{ (d ↦ v ∗ p ↦*{dq} bs : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"Write")) (Val #p))
    {{ RET (PairV #(W64 (bs.length : Int)) #interface.nil);
        ∃ v' : crypto.sha1.digest, d ↦ v' ∗ ⌜crypto.sha1.absorbed v' (m ++ bs)⌝ ∗ p ↦*{dq} bs }}

end spec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- `d.checkSum()` of a digest that has absorbed `m` pads `m` (FIPS 180-4 §5.1.1) and returns its
SHA-1 digest. -/
abbrev crypto.sha1.digest.checkSum.spec : Prop :=
  ∀ (d : Loc) (v : crypto.sha1.digest) (m : List w8),
    crypto.sha1.absorbed v m →
    {{ (d ↦ v : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"checkSum")) (Val #()))
    {{ RET #(array.mk 20 (crypto.sha1.sha1 m) : GoArray w8 20); ∃ v' : crypto.sha1.digest, d ↦ v' }}

end spec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- **`Sum(data)` is the SHA-1 digest of `data`** (FIPS 180-4, `crypto.sha1.sha1`), when the run's
`fips140` GODEBUG setting is unset or `off` (`GodebugFips140Off`; in mode `only`, `Sum` panics). -/
abbrev crypto.sha1.Sum.spec : Prop :=
  ∀ (s : GoSlice) (dq : DFrac) (data : List w8),
    {{ (s ↦*{dq} data : IProp GF) }}
      (App (Val (@! crypto.sha1.Sum)) (Val #s))
    {{ RET #(array.mk 20 (crypto.sha1.sha1 data) : GoArray w8 20); s ↦*{dq} data }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

theorem crypto.sha1.digest.Reset.wp_proof :
    crypto.sha1.digest.Reset.spec (GF := GF) (hG := hG) := by
  intro d v
  wp_start as Hd
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  obtain ⟨⟨harr⟩, x, nx, len⟩ := v
  ihave %Hhl := array_len _ _ _ _ $$ [Hd]
  · iStructNamed Hd
    iexact h
  iStructNamed Hd
  wp_auto
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ : ∃ a0 a1 a2 a3 a4, harr = [a0, a1, a2, a3, a4] := by
    match harr, Hhl with
    | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩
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
  iapply HΦ
  iexists ⟨array.mk 5 [W32 1732584193, W32 4023233417, W32 2562383102, W32 271733878, W32
      3285377520],
    x, W64 0, W64 0⟩
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro
  refine ⟨⟨⟨?_, rfl, by simp⟩, rfl⟩, rfl⟩
  rw [crypto.sha1.compressAll_short _ _ (by simp)]
  rfl

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

theorem crypto.sha1.digest.Write.wp_proof
    (wp_Enforced : TxscriptHash.EnforcedSpec (GF := GF) (hG := hG))
    (wp_Unreachable : TxscriptHash.UnreachableSpec (GF := GF) (hG := hG))
    (wp_block : crypto.sha1.block.spec (GF := GF) (hG := hG)) :
    crypto.sha1.digest.Write.spec (GF := GF) (hG := hG) := by
  intro d v m p dq bs Habs
  wp_start as ⟨Hd, Hp⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hd
  ihave %Hplen := ownSlice_len _ _ _ $$ Hp
  obtain ⟨⟨harr⟩, ⟨xl⟩, nx, len⟩ := v
  obtain ⟨⟨Hh, Hnx, Hx⟩, Hlen⟩ := Habs
  simp only at Hh Hnx Hx Hlen
  iStructNamed Hd
  ihave %Hxl := array_len _ _ _ _ $$ x
  wp_auto
  wp_apply wp_Enforced as %b %Hb
  subst Hb
  wp_auto
  wp_apply wp_Unreachable
  rw [Hh]
  wp_join iprop(∃ (m1 rest : List w8) (p1 : GoSlice) (hs : crypto.sha1.St) (xl1 : List w8) (nx1 :
      w64),
      "%HR" ∷ ⌜m1 ++ rest = m ++ bs ∧ crypto.sha1.absorbedHX (crypto.sha1.stArr hs) xl1 nx1 m1 ∧
        xl1.length = 64 ∧ (rest = [] ∨ nx1 = W64 0)⌝ ∗
      "h" ∷ d.[crypto.sha1.digest, go!"h"] ↦ crypto.sha1.stArr hs ∗
      "x" ∷ d.[crypto.sha1.digest, go!"x"] ↦ (array.mk 64 xl1 : GoArray w8 64) ∗
      "nx" ∷ d.[crypto.sha1.digest, go!"nx"] ↦ nx1 ∗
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
    have hsplit := array_split (V := w8) (GF := GF) nx (d.[crypto.sha1.digest, go!"x"]) (DFrac.own
        1)
      64 (array.mk 64 xl) ⟨by omega, by omega⟩
    icases hsplit.1 $$ x with ⟨x1, x2⟩
    have hk : 64 - sint.Z nx = (((64 - m.length % 64 : Nat)) : Int) := by omega
    have hk' : W64 64 - nx = W64 (((64 - m.length % 64 : Nat)) : Int) := by word
    have hnxn : sint.nat nx = m.length % 64 := by word
    ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ x2
    ihave Hdst : (slice.mk (arrayIndexRef w8 (sint.Z nx) d.[crypto.sha1.digest, go!"x"])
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
    ihave x2 : arrayIndexRef w8 (sint.Z nx) d.[crypto.sha1.digest, go!"x"] ↦
        (array.mk (64 - sint.Z nx) (bs.take (64 - m.length % 64) ++
          (xl.drop (m.length % 64)).drop bs.length) : GoArray w8 (64 - sint.Z nx)) $$ [Hdst]
    · rw [hk', hk]
      iapply crypto.sha1.array_of_slice _ _ (by omega) _ _ _ Hnn2
      iexact Hdst
    ihave x := crypto.sha1.array_join _ nx 64 ((array.mk 64 xl : GoArray w8 64).arr.take (sint.nat
        nx))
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
      ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[crypto.sha1.digest, go!"x"])
          (W64 64 - W64 0) (W64 64 - W64 0) ↦*
          (xl.take (m.length % 64) ++ (bs.take (64 - m.length % 64) ++
            (xl.drop (m.length % 64)).drop bs.length))) $$ [x]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]
        iapply crypto.sha1.slice_of_array _ 64 (by omega) _ _ _ (Int.le_refl _)
        iexact x
      wp_apply wp_block $$ [$h $Hxs] as ⟨h, Hxs⟩
      have hdd : (xl.drop (m.length % 64)).drop bs.length = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hdd, List.append_nil] at *
      ihave x := crypto.sha1.array_of_slice _ 64 (by omega) _ _ _ Hnnx $$ [Hxs]
      · rw [h0, go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]; iexact Hxs
      have hpZ : sint.Z p.len = (bs.length : Int) := by have := hpc; word
      rw [if_pos ⟨by omega, by omega, Hpwf.2⟩]
      have hps := ownSlice_split_all (V := w8) (GF := GF) n p dq bs ⟨by omega, by omega⟩
      icases hps.1 $$ Hp with ⟨Hp1, Hp2⟩
      wp_auto
      isplitl []
      · ipureintro; rfl
      iexists m ++ bs.take (64 - m.length % 64), bs.drop (64 - m.length % 64), _,
        crypto.sha1.compressAll (crypto.sha1.compressAll crypto.sha1.init m)
          (xl.take (m.length % 64) ++ bs.take (64 - m.length % 64)), _, W64 0
      rw [hn]
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, crypto.sha1.absorbedHX_fill_block _ xl nx m _ ⟨rfl, Hnx, Hx⟩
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
      iexists m ++ bs, [], _, crypto.sha1.compressAll crypto.sha1.init m, _, nx + n
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp, ?_, by simp; omega, Or.inl rfl⟩
        rw [hn]
        exact crypto.sha1.absorbedHX_fill _ xl nx m bs ⟨rfl, Hnx, Hx⟩ (by omega) (by omega)
      iintro Hp2
      iapply hps.2
      iframe
    done
  · -- `nx == 0`: nothing buffered
    have hnx0 : nx = W64 0 := by word
    subst hnx0
    iexists m, bs, p, crypto.sha1.compressAll crypto.sha1.init m, xl, W64 0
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
  have h64' : sint.Z (W64 64) = 64 := rfl
  have h0' : sint.Z (W64 0) = 0 := rfl
  wp_join iprop(∃ (m2 rest2 : List w8) (p2 : GoSlice) (hs2 : crypto.sha1.St),
      "%HR'" ∷ ⌜m2 ++ rest2 = m ++ bs ∧ crypto.sha1.absorbedHX (crypto.sha1.stArr hs2) xl1 nx1 m2 ∧
        (rest2 = [] ∨ (nx1 = W64 0 ∧ rest2.length < 64))⌝ ∗
      "h" ∷ d.[crypto.sha1.digest, go!"h"] ↦ crypto.sha1.stArr hs2 ∗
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
    have hn2 : sint.Z (p1.len &&& ~~~(W64 63)) = ((64 * (rest.length / 64) : Nat) : Int) := by
      have e : (p1.len &&& ~~~(W64 63)).toNat = 64 * (p1.len.toNat / 64) :=
        crypto.sha1.bitclear63_toNat p1.len
      have hpn : p1.len.toNat = rest.length := by have := Hp1len; word
      rw [hpn] at e
      have : sint.Z (p1.len &&& ~~~(W64 63)) = ((p1.len &&& ~~~(W64 63)).toNat : Int) := by
        simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega)]
      rw [this, e]
    generalize hN : p1.len &&& ~~~(W64 63) = N at hn2
    have hk : 64 * (rest.length / 64) ≤ rest.length := Nat.mul_div_le _ _
    rw [if_pos ⟨by decide, by omega, by omega⟩]
    have hps := ownSlice_split_all (V := w8) (GF := GF) N p1 dq rest ⟨by omega, by omega⟩
    icases hps.1 $$ Hp with ⟨Hpa, Hpb⟩
    have hNn : sint.nat N = 64 * (rest.length / 64) := by word
    rw [hNn] at hps ⊢
    wp_apply wp_block $$ [$h $Hpa] as ⟨h, Hpa⟩
    rw [if_pos ⟨by omega, by omega, Hp1wf.2⟩]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iexists m1 ++ rest.take (64 * (rest.length / 64)), rest.drop (64 * (rest.length / 64)), _,
      crypto.sha1.compressAll hs (rest.take (64 * (rest.length / 64)))
    iframe
    isplitr
    · ipureintro
      refine ⟨by rw [List.append_assoc, List.take_append_drop]; exact HR1,
        crypto.sha1.absorbedHX_blocks _ _ _ _ HR2 (by simp; omega), Or.inr ⟨rfl, by simp; omega⟩⟩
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
    ihave Hxs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d.[crypto.sha1.digest, go!"x"])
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
    · rw [h0', go.arrayIndexRef_0, show W64 64 - W64 0 = W64 ((64 : Nat) : Int) by rfl]; iexact Hxs
    wp_auto
    rw [hplenW]
    iapply HΦ
    iexists ⟨crypto.sha1.stArr hs2, array.mk 64 (rest2 ++ xl1.drop rest2.length), n, len + W64
        (bs.length : Int)⟩
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [h x nx len]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨?_, by rw [← hplenW]; exact hlenZ⟩
    rw [← HS1]
    exact crypto.sha1.absorbedHX_tail _ _ _ _ _ HS2 hr64 (by rw [Hn]; omega)
  · have hr2 : rest2 = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    subst hr2
    simp only [List.append_nil] at HS1
    subst HS1
    rw [hplenW]
    iapply HΦ
    iexists ⟨crypto.sha1.stArr hs2, array.mk 64 xl1, nx1, len + W64 (bs.length : Int)⟩
    ihave Hp := Hrest $$ Hp
    iframe Hp
    isplitl [h x nx len]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    exact ⟨HS2, by rw [← hplenW]; exact hlenZ⟩

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- `BEPutUint32(a[k:], v)` on a `[20]byte` array `a`. -/
theorem crypto.sha1.put32_at
    (wp_BEPutUint32 : TxscriptHash.BEPutUint32Spec (GF := GF) (hG := hG))
    (a : Loc) (k : Nat) (hk : k + 4 ≤ 20) (vs : List w8) (hvs : vs.length = 20) (v : w32) :
    {{ (a ↦ (array.mk 20 vs : GoArray w8 20) : IProp GF) }}
      (App (App (Val (@! internal.byteorder.BEPutUint32))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (k : Int))) a) (W64 20 - W64 (k : Int))
          (W64 20 - W64 (k : Int))))) (Val #v))
    {{ RET #(); a ↦ (array.mk 20 (vs.take k ++ (crypto.sha1.bytes32 v ++ vs.drop (k + 4))) :
        GoArray w8 20) }} := by
  iintro %Φ Ha HΦ
  have hkZ : sint.Z (W64 (k : Int)) = (k : Int) := by word
  have hsplit := array_split (V := w8) (GF := GF) (W64 (k : Int)) a (DFrac.own 1) 20
    (array.mk 20 vs) ⟨by omega, by omega⟩
  icases hsplit.1 $$ Ha with ⟨Ha1, Ha2⟩
  ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Ha2
  have hkn : sint.nat (W64 (k : Int)) = k := by word
  have e20 : W64 20 - W64 (k : Int) = W64 (20 - sint.Z (W64 (k : Int))) := by word
  ihave Hs : (slice.mk (arrayIndexRef w8 (sint.Z (W64 (k : Int))) a) (W64 20 - W64 (k : Int))
      (W64 20 - W64 (k : Int)) ↦* ((vs.drop k).take 4 ++ (vs.drop k).drop 4)) $$ [Ha2]
  · rw [e20, List.take_append_drop]
    iapply crypto.sha1.slice_of_array_int _ _ ⟨by omega, by omega⟩ _ _ _ (by rw [← e20]; word)
    rw [hkn]
    iexact Ha2
  wp_apply (wp_BEPutUint32 _ ((vs.drop k).take 4) ((vs.drop k).drop 4) v (by simp; omega)) $$ [Hs]
    as Hs
  · iexact Hs
  rw [crypto.sha1.u32Le_rev] at *
  ihave Ha2 := crypto.sha1.array_of_slice_int _ (20 - sint.Z (W64 (k : Int))) ⟨by omega, by omega⟩
    _ _ _ Hnn2 $$ [Hs]
  · rw [← e20]; iexact Hs
  iapply HΦ
  have := crypto.sha1.array_join (GF := GF) a (W64 (k : Int)) 20
    ((array.mk 20 vs : GoArray w8 20).arr.take (sint.nat (W64 (k : Int))))
    (crypto.sha1.bytes32 v ++ (vs.drop k).drop 4) (DFrac.own 1) ⟨by omega, by omega⟩
    (by simp only [List.length_take]; omega)
  simp only [hkn, List.drop_drop] at this
  iapply this
  rw [hkn, List.drop_drop, show k + 4 = 4 + k by omega]
  dsimp only
  iframe

/-- `put32_at` at an integer offset. -/
theorem crypto.sha1.put32_at_int
    (wp_BEPutUint32 : TxscriptHash.BEPutUint32Spec (GF := GF) (hG := hG))
    (a : Loc) (k : Int) (hk0 : 0 ≤ k) (hk : k + 4 ≤ 20) (vs : List w8) (hvs : vs.length = 20) (v :
        w32) :
    {{ (a ↦ (array.mk 20 vs : GoArray w8 20) : IProp GF) }}
      (App (App (Val (@! internal.byteorder.BEPutUint32))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 k)) a) (W64 20 - W64 k)
          (W64 20 - W64 k)))) (Val #v))
    {{ RET #(); a ↦ (array.mk 20 (vs.take k.toNat ++ (crypto.sha1.bytes32 v ++ vs.drop (k.toNat +
        4))) :
        GoArray w8 20) }} := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  simp only [Int.toNat_natCast]
  exact crypto.sha1.put32_at wp_BEPutUint32 a n (by omega) vs hvs v

theorem crypto.sha1.digest.checkSum.wp_proof
    (wp_Enforced : TxscriptHash.EnforcedSpec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_BEPutUint32 : TxscriptHash.BEPutUint32Spec (GF := GF) (hG := hG))
    (wp_BEPutUint64 : TxscriptHash.BEPutUint64Spec (GF := GF) (hG := hG)) :
    crypto.sha1.digest.checkSum.spec (GF := GF) (hG := hG) := by
  intro d v m Habs
  wp_start as Hd
  wp_auto
  wp_apply wp_Enforced as %b %Hb
  subst Hb
  wp_auto
  obtain ⟨Habs1, Hlen⟩ := Habs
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
  -- `BEPutUint64(padlen[t:], len)`
  generalize hP : slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) tmp_ptr) (tv + W64 8 - W64 0)
    (W64 72 - W64 0) = P
  have hPlen : P.len = tv + W64 8 - W64 0 := by rw [← hP]
  have htvZ : sint.Z tv = (tN : Int) := by word
  have hPZ : sint.Z P.len = ((tN + 8 : Nat) : Int) := by rw [hPlen]; word
  rw [← hPlen, if_pos ⟨by omega, by omega,
    by rw [hPZ, show sint.Z (W64 72 - W64 0) = 72 from rfl]; omega⟩]
  have hps := ownSlice_split_all (V := w8) (GF := GF) tv P (DFrac.own 1)
    (W8 128 :: List.replicate (tN + 7) (W8 0)) ⟨by omega, by omega⟩
  icases hps.1 $$ Hpad with ⟨Hpa, Hpb⟩
  have htvn : sint.nat tv = tN := by word
  obtain ⟨hsp1, hsp2⟩ := crypto.sha1.tmp_split tN htN1
  rw [htvn, hsp1, hsp2] at hps ⊢
  wp_auto
  wp_apply (wp_BEPutUint64 _ (List.replicate 8 (W8 0)) [] _ (by simp)) $$ [Hpb] as Hpb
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
  wp_apply (wp_Write d v m P (DFrac.own 1) _ ⟨Habs1, Hlen⟩) $$ [Hd Hpad] as ⟨%v', Hd, %Hv', Hpad⟩
  · iframe
  -- the padded message is whole blocks: `nx == 0`
  have htN' : tN - 1 = (119 - m.length % 64) % 64 := by omega
  have hpg := crypto.sha1.pad_go m
  rw [List.cons_append] at hpg
  rw [htN'] at Hv'
  simp only [List.cons_append] at Hv'
  rw [hpg] at Hv'
  obtain ⟨⟨Hh', Hnx', -⟩, -⟩ := Hv'
  have hpl : (crypto.sha1.pad m).length % 64 = 0 := by
    simp [crypto.sha1.pad, crypto.sha1.bytes64]; omega
  have hnx0 : v'.nx' = W64 0 := by rw [hpl] at Hnx'; word
  rw [hnx0]
  wp_auto
  -- the digest: the five state words, big-endian
  obtain ⟨hv', xv', nxv', lenv'⟩ := v'
  simp only at Hh' hnx0
  subst Hh'
  generalize hg : crypto.sha1.compressAll crypto.sha1.init (crypto.sha1.pad m) = g
  obtain ⟨g0, g1, g2, g3, g4⟩ := g
  ihave %Hdnn := typedPointsto_not_null _ _ _ $$ Hd
  iStructNamed Hd
  simp only [crypto.sha1.stArr]
  rw [show (_root_.Perennial.zero_val (GoArray w8 20)) = array.mk 20 (List.replicate 20 (W8 0))
      from rfl]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 5 [g0, g1, g2, g3, g4] (sint.Z (W64 0)) g0
    (by decide) (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (crypto.sha1.put32_at_int wp_BEPutUint32 digest_ptr 0 (by decide) (by decide)
    (List.replicate 20 (W8 0)) (by simp [crypto.sha1.bytes32]) g0) $$ [digest] as digest
  · iexact digest
  rw [show (List.replicate 20 (W8 0)).take ((0 : Int).toNat) ++ (crypto.sha1.bytes32 g0 ++
      (List.replicate 20 (W8 0)).drop ((0 : Int).toNat + 4)) = crypto.sha1.bytes32 g0 ++
          (List.replicate 16 (W8 0)) by
    simp [crypto.sha1.bytes32]]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 5 [g0, g1, g2, g3, g4] (sint.Z (W64 1)) g1
    (by decide) (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (crypto.sha1.put32_at_int wp_BEPutUint32 digest_ptr 4 (by decide) (by decide)
    (crypto.sha1.bytes32 g0 ++ (List.replicate 16 (W8 0))) (by simp [crypto.sha1.bytes32]) g1)
        $$ [digest] as digest
  · iexact digest
  rw [show (crypto.sha1.bytes32 g0 ++ (List.replicate 16 (W8 0))).take ((4 : Int).toNat) ++
      (crypto.sha1.bytes32 g1 ++
      (crypto.sha1.bytes32 g0 ++ (List.replicate 16 (W8 0))).drop ((4 : Int).toNat + 4)) =
          crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (List.replicate 12 (W8 0))) by
    simp [crypto.sha1.bytes32]]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 5 [g0, g1, g2, g3, g4] (sint.Z (W64 2)) g2
    (by decide) (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (crypto.sha1.put32_at_int wp_BEPutUint32 digest_ptr 8 (by decide) (by decide)
    (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (List.replicate 12 (W8 0)))) (by simp
        [crypto.sha1.bytes32]) g2) $$ [digest] as digest
  · iexact digest
  rw [show (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (List.replicate 12 (W8 0)))).take
      ((8 : Int).toNat) ++ (crypto.sha1.bytes32 g2 ++
      (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (List.replicate 12 (W8 0)))).drop ((8 :
          Int).toNat + 4)) = crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++
              (crypto.sha1.bytes32 g2 ++ (List.replicate 8 (W8 0)))) by
    simp [crypto.sha1.bytes32]]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 5 [g0, g1, g2, g3, g4] (sint.Z (W64 3)) g3
    (by decide) (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (crypto.sha1.put32_at_int wp_BEPutUint32 digest_ptr 12 (by decide) (by decide)
    (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32 g2 ++
        (List.replicate 8 (W8 0))))) (by simp [crypto.sha1.bytes32]) g3) $$ [digest] as digest
  · iexact digest
  rw [show (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32 g2 ++
      (List.replicate 8 (W8 0))))).take ((12 : Int).toNat) ++ (crypto.sha1.bytes32 g3 ++
      (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32 g2 ++
          (List.replicate 8 (W8 0))))).drop ((12 : Int).toNat + 4)) = crypto.sha1.bytes32 g0 ++
              (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32 g2 ++ (crypto.sha1.bytes32 g3 ++
                  (List.replicate 4 (W8 0))))) by
    simp [crypto.sha1.bytes32]]
  wp_apply crypto.sha1.wp_load_array_elem_int _ 5 [g0, g1, g2, g3, g4] (sint.Z (W64 4)) g4
    (by decide) (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; simp) $$ [h] as h
  · iexact h
  wp_apply (crypto.sha1.put32_at_int wp_BEPutUint32 digest_ptr 16 (by decide) (by decide)
    (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32 g2 ++
        (crypto.sha1.bytes32 g3 ++ (List.replicate 4 (W8 0)))))) (by simp [crypto.sha1.bytes32])
            g4) $$ [digest] as digest
  · iexact digest
  have e : (List.take 16 (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32 g1 ++ (crypto.sha1.bytes32
      g2 ++
      (crypto.sha1.bytes32 g3 ++ List.replicate 4 (W8 0))))) ++
      (crypto.sha1.bytes32 g4 ++ List.drop (16 + 4) (crypto.sha1.bytes32 g0 ++ (crypto.sha1.bytes32
          g1 ++
        (crypto.sha1.bytes32 g2 ++ (crypto.sha1.bytes32 g3 ++ List.replicate 4 (W8 0))))))) =
      crypto.sha1.sha1 m := by
    rw [crypto.sha1.sha1_eq m, hg]
    simp [crypto.sha1.bytes32]
  rw [e]
  iapply HΦ
  iexists ⟨array.mk 5 [g0, g1, g2, g3, g4], xv', nxv', lenv'⟩
  iapply typedPointsto_combine _ _ _ Hdnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

theorem crypto.sha1.Sum.wp_proof
    (wp_Enforced : TxscriptHash.EnforcedSpec (GF := GF) (hG := hG))
    (wp_Reset : crypto.sha1.digest.Reset.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_checkSum : crypto.sha1.digest.checkSum.spec (GF := GF) (hG := hG)) :
    crypto.sha1.Sum.spec (GF := GF) (hG := hG) := by
  intro s dq data
  wp_start as Hs
  wp_auto
  wp_apply wp_Enforced as %b %Hb
  subst Hb
  wp_auto
  wp_apply wp_Reset $$ [d] as ⟨%v1, d, %Hv1⟩
  · iexact d
  try wp_auto
  wp_apply (wp_Write _ v1 [] s dq data Hv1.1) $$ [d Hs] as ⟨%v2, d, %Hv2, Hs⟩
  · iframe
  wp_apply (wp_checkSum _ v2 _ Hv2) $$ [d] as ⟨%v3, d⟩
  · iexact d
  simp only [List.nil_append]
  wp_end

end proof


end
end Perennial
