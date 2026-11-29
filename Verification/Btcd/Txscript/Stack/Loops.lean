import Txscript.Stack.Pop

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

theorem wpDropN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"DropN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       if sint.Z n < 1 then
         ⌜err = stackError go!"attempt to drop fewer than one item from stack"⌝ ∗
           ownStack s minimal items
       else if (sint.Z n).toNat ≤ items.length then
         ⌜err = interface.nil⌝ ∗ ownStack s minimal (items.drop (sint.Z n).toNat)
       else
         ⌜err = stackError go!"index is invalid for stack size"⌝ ∗ ownStack s minimal [] }} := by
  wp_start as Hstack
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hlt : sint.Z n < 1 := by simpa using Hif
    simp only [Hlt, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl
  have Hpos' : ¬ sint.Z n < 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    omega
  simp only [Hpos', ↓reduceIte]
  -- Loop invariant: `k` items are popped and the counter `m` is `n - k`. The
  -- termination measure is `m`, which each backedge decreases by one.
  ihave IH : iprop(∃ (m : w32) (k : Nat),
      "n" ∷ n_ptr ↦ m ∗
      "Hstack" ∷ ownStack s minimal (items.drop k) ∗
      "%Hm" ∷ ⌜0 ≤ sint.Z m ∧ sint.Z m + k = sint.Z n ∧ k ≤ items.length⌝) $$ [n Hstack]
  · iexists n, 0
    iframe
    ipureintro; omega
  wp_for IH
  wp_if_destruct
  · wp_apply wpPopByteArray s minimal (items.drop k) (by simp; omega) $$ [$Hstack]
      as %so %err Hpost
    cases Hdrop : items.drop k with
    | nil =>
      icases Hpost with ⟨%Herr, Hstack⟩
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      wp_for_post
      have Hk : k = items.length := by
        have := List.drop_eq_nil_iff.mp Hdrop; omega
      have Hgt : ¬ (sint.Z n).toNat ≤ items.length := by simp at Hif; omega
      simp only [Hgt, ↓reduceIte]
      iapply HΦ
      iframe
      ipureintro; rfl
    | cons x rest =>
      icases Hpost with ⟨%Herr, -, Hstack⟩
      subst Herr
      wp_auto
      wp_for_post
      iframe
      iexists m - W32 1, k + 1
      have Hrest : rest = items.drop (k + 1) := by
        rw [← List.drop_drop, Hdrop]; rfl
      rw [← Hrest]
      iframe
      ipureintro
      have Hlen : k < items.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (by omega)] at Hdrop
        cases Hdrop
      have h0 : sint.Z (W32 0) = 0 := rfl
      have : sint.Z (m - W32 1) = sint.Z m - 1 := by rw [h0] at Hif; word
      omega
  · have Hm0 : sint.Z m = 0 := by
      have : sint.Z (W32 0) = 0 := rfl
      omega
    simp only [show (sint.Z n).toNat = k by omega, Hm.2.2, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl

omit [SliceInt32Semantics] in
theorem wpDupN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : 2 * items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"DupN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       if sint.Z n < 1 then
         ⌜err = stackError go!"attempt to dup fewer than one stack item"⌝ ∗
           ownStack s minimal items
       else if (sint.Z n).toNat ≤ items.length then
         ⌜err = interface.nil⌝ ∗ ownStack s minimal (items.take (sint.Z n).toNat ++ items)
       else
         ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hlt : sint.Z n < 1 := by simpa using Hif
    simp only [Hlt, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl
  have Hpos : ¬ sint.Z n < 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    omega
  simp only [Hpos, ↓reduceIte]
  have Hn1 : sint.Z (n - W32 1) = sint.Z n - 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    word
  -- Loop invariant: after `k` iterations the counter `i` is `n - k` and the
  -- stack holds the top `k` of the `n` duplicates above the original items;
  -- an iteration can only have run if the stack has `n` items. The
  -- termination measure is `i`, which each backedge decreases by one.
  ihave IH : iprop(∃ (i : w32) (k : Nat),
      "i" ∷ i_ptr ↦ i ∗
      "Hstack" ∷ ownStack s minimal
        ((items.take (sint.Z n).toNat).drop ((sint.Z n).toNat - k) ++ items) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i + k = sint.Z n ∧
        (k = 0 ∨ (sint.Z n).toNat ≤ items.length)⌝) $$ [i Hstack]
  · iexists n, 0
    simp only [Nat.sub_zero, List.drop_take_self, List.nil_append]
    iframe
    ipureintro; exact ⟨by omega, by omega, Or.inl trivial⟩
  wp_for IH
  wp_if_destruct
  · have h0 : sint.Z (W32 0) = 0 := rfl
    rw [h0] at Hif
    have Hkn : k < (sint.Z n).toNat := by omega
    wp_apply wpPeekByteArray s minimal _ (n - W32 1) (by simp; omega) $$ [$Hstack]
      as %so %err ⟨Hstack, Hpost⟩
    by_cases Hn : (sint.Z n).toNat ≤ items.length
    · have Hitem : stackItem ((items.take (sint.Z n).toNat).drop ((sint.Z n).toNat - k) ++ items)
          (n - W32 1) = some (items[(sint.Z n).toNat - 1 - k]'(by omega)) := by
        simp only [stackItem, Hn1, show 0 ≤ sint.Z n - 1 by omega, ↓reduceIte,
          show (sint.Z n - 1).toNat = (sint.Z n).toNat - 1 by omega]
        exact List.getElem?_dupPrefix items _ k Hkn Hn
      rw [Hitem]
      dsimp only
      icases Hpost with ⟨%Herr, #Hso⟩
      subst Herr
      wp_auto
      wp_apply wpPushByteArray s minimal _ so _ $$ [$Hstack $Hso] as Hstack
      wp_for_post
      iframe
      iexists i - W32 1, k + 1
      rw [List.cons_dupPrefix items _ k Hkn Hn]
      iframe
      ipureintro
      have : sint.Z (i - W32 1) = sint.Z i - 1 := by word
      omega
    · have Hk0 : k = 0 := by omega
      subst Hk0
      have Hnone : stackItem ((items.take (sint.Z n).toNat).drop ((sint.Z n).toNat - 0) ++ items)
          (n - W32 1) = none := by
        simp only [stackItem, Hn1, Nat.sub_zero, List.drop_take_self, List.nil_append]
        split_ifs
        · exact List.getElem?_eq_none (by omega)
        · rfl
      rw [Hnone]
      dsimp only
      icases Hpost with %Herr
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      wp_for_post
      simp only [Hn, ↓reduceIte]
      iapply HΦ
      simp only [Nat.sub_zero, List.drop_take_self, List.nil_append]
      iframe
  · have Hk : k = (sint.Z n).toNat := by
      have : sint.Z (W32 0) = 0 := rfl
      omega
    have Hn : (sint.Z n).toNat ≤ items.length := by omega
    simp only [Hn, ↓reduceIte]
    iapply HΦ
    rw [← Hk, Nat.sub_self, List.drop_zero]
    iframe
    ipureintro; rfl

/-- `2 * n - 1` in `int32` arithmetic, for a positive `n`: exactly `2n - 1`
when `n ≤ 2 ^ 30`, and negative (wrapped) above. -/
theorem sint_two_mul_sub_one (n : w32) (h : 1 ≤ sint.Z n) :
    (sint.Z n ≤ 2 ^ 30 ∧ sint.Z (W32 2 * n - W32 1) = 2 * sint.Z n - 1) ∨
      (2 ^ 30 < sint.Z n ∧ sint.Z (W32 2 * n - W32 1) < 0) := by
  by_cases hs : sint.Z n ≤ 2 ^ 30
  · left; exact ⟨hs, by word⟩
  · right; exact ⟨by omega, by word⟩

omit [SliceInt32Semantics] in
theorem wpOverN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : 2 * items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"OverN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       if sint.Z n < 1 then
         ⌜err = stackError go!"attempt to perform over on fewer than one stack item"⌝ ∗
           ownStack s minimal items
       else if 2 * (sint.Z n).toNat ≤ items.length then
         ⌜err = interface.nil⌝ ∗ ownStack s minimal
           ((items.take (2 * (sint.Z n).toNat)).drop (sint.Z n).toNat ++ items)
       else
         ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hlt : sint.Z n < 1 := by simpa using Hif
    simp only [Hlt, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl
  have Hpos : ¬ sint.Z n < 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    omega
  simp only [Hpos, ↓reduceIte]
  have Hentry := sint_two_mul_sub_one n (by omega)
  -- Loop invariant: after `k` iterations the counter `m` is `n - k` and the
  -- stack holds copies of the original items `2n - k .. 2n - 1` above the
  -- original items; an iteration can only have run if the stack has `2n`
  -- items. The termination measure is `m`, which each backedge decreases by
  -- one.
  ihave IH : iprop(∃ (m : w32) (k : Nat),
      "n" ∷ n_ptr ↦ m ∗
      "Hstack" ∷ ownStack s minimal
        ((items.take (2 * (sint.Z n).toNat)).drop (2 * (sint.Z n).toNat - k) ++ items) ∗
      "%Hm" ∷ ⌜0 ≤ sint.Z m ∧ sint.Z m + k = sint.Z n ∧
        (k = 0 ∨ 2 * (sint.Z n).toNat ≤ items.length)⌝) $$ [n Hstack]
  · iexists n, 0
    simp only [Nat.sub_zero, List.drop_take_self, List.nil_append]
    iframe
    ipureintro; exact ⟨by omega, by omega, Or.inl trivial⟩
  wp_for IH
  wp_if_destruct
  · have h0 : sint.Z (W32 0) = 0 := rfl
    rw [h0] at Hif
    have Hkn : k < (sint.Z n).toNat := by omega
    wp_apply wpPeekByteArray s minimal _ (W32 2 * n - W32 1) (by simp; omega) $$ [$Hstack]
      as %so %err ⟨Hstack, Hpost⟩
    by_cases Hn : 2 * (sint.Z n).toNat ≤ items.length
    · have He : sint.Z (W32 2 * n - W32 1) = 2 * sint.Z n - 1 := by
        rcases Hentry with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have Hitem : stackItem ((items.take (2 * (sint.Z n).toNat)).drop
            (2 * (sint.Z n).toNat - k) ++ items) (W32 2 * n - W32 1) =
          some (items[2 * (sint.Z n).toNat - 1 - k]'(by omega)) := by
        simp only [stackItem, He, show 0 ≤ 2 * sint.Z n - 1 by omega, ↓reduceIte,
          show (2 * sint.Z n - 1).toNat = 2 * (sint.Z n).toNat - 1 by omega]
        exact List.getElem?_dupPrefix items _ k (by omega) Hn
      rw [Hitem]
      dsimp only
      icases Hpost with ⟨%Herr, #Hso⟩
      subst Herr
      wp_auto
      wp_apply wpPushByteArray s minimal _ so _ $$ [$Hstack $Hso] as Hstack
      wp_for_post
      iframe
      iexists m - W32 1, k + 1
      rw [List.cons_dupPrefix items _ k (by omega) Hn]
      iframe
      ipureintro
      have : sint.Z (m - W32 1) = sint.Z m - 1 := by word
      omega
    · have Hk0 : k = 0 := by omega
      subst Hk0
      have Hnone : stackItem ((items.take (2 * (sint.Z n).toNat)).drop
            (2 * (sint.Z n).toNat - 0) ++ items) (W32 2 * n - W32 1) = none := by
        simp only [stackItem, Nat.sub_zero, List.drop_take_self, List.nil_append]
        split_ifs with h
        · apply List.getElem?_eq_none
          rcases Hentry with ⟨-, he⟩ | ⟨-, he⟩ <;> omega
        · rfl
      rw [Hnone]
      dsimp only
      icases Hpost with %Herr
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      wp_for_post
      simp only [Hn, ↓reduceIte]
      iapply HΦ
      simp only [Nat.sub_zero, List.drop_take_self, List.nil_append]
      iframe
  · have Hk : k = (sint.Z n).toNat := by
      have : sint.Z (W32 0) = 0 := rfl
      omega
    have Hn : 2 * (sint.Z n).toNat ≤ items.length := by
      rcases Hm.2.2 with h | h
      · omega
      · exact h
    simp only [Hn, ↓reduceIte]
    iapply HΦ
    rw [← Hk, show 2 * k - k = k by omega]
    iframe
    ipureintro; rfl

theorem wpSwapN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"SwapN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       if sint.Z n < 1 then
         ⌜err = stackError go!"attempt to swap fewer than one stack item"⌝ ∗
           ownStack s minimal items
       else if 2 * (sint.Z n).toNat ≤ items.length then
         ⌜err = interface.nil⌝ ∗ ownStack s minimal
           ((items.take (2 * (sint.Z n).toNat)).drop ((sint.Z n).toNat) ++
             (items.take ((sint.Z n).toNat) ++ items.drop (2 * (sint.Z n).toNat)))
       else
         ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hlt : sint.Z n < 1 := by simpa using Hif
    simp only [Hlt, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl
  have Hpos : ¬ sint.Z n < 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    omega
  simp only [Hpos, ↓reduceIte]
  have Hentry := sint_two_mul_sub_one n (by omega)
  -- Loop invariant: after `k` iterations the counter `i` is `n - k` and the
  -- top `2 * n` items are rotated by `k` places: the original items
  -- `2 * n - k .. 2 * n - 1` are on top of the items `0 .. 2 * n - k - 1`. An
  -- iteration can only have run if the stack has `2 * n` items. Its length
  -- does not change. The termination measure is `i`, which each backedge
  -- decreases by one.
  ihave IH : iprop(∃ (i : w32) (k : Nat),
      "i" ∷ i_ptr ↦ i ∗
      "Hstack" ∷ ownStack s minimal
        ((items.take (2 * (sint.Z n).toNat)).drop (2 * (sint.Z n).toNat - k) ++
          (items.take (2 * (sint.Z n).toNat - k) ++ items.drop (2 * (sint.Z n).toNat))) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i + k = sint.Z n ∧
        (k = 0 ∨ 2 * (sint.Z n).toNat ≤ items.length)⌝) $$ [i Hstack]
  · iexists n, 0
    simp only [Nat.sub_zero, List.drop_take_self, List.nil_append, List.take_append_drop]
    iframe
    ipureintro; exact ⟨by omega, by omega, Or.inl trivial⟩
  wp_for IH
  wp_if_destruct
  · have h0 : sint.Z (W32 0) = 0 := rfl
    rw [h0] at Hif
    have Hkn : k < (sint.Z n).toNat := by omega
    by_cases Hn : 2 * (sint.Z n).toNat ≤ items.length
    · wp_apply wpInternalNipN s minimal _ (W32 2 * n - W32 1)
        (by rw [List.length_rotatePrefix _ _ _ (by omega) Hn]; omega) $$ [$Hstack]
        as %so %err Hpost
      have He : sint.Z (W32 2 * n - W32 1) = 2 * sint.Z n - 1 := by
        rcases Hentry with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · omega
      have Hitem : stackItem ((items.take (2 * (sint.Z n).toNat)).drop
            (2 * (sint.Z n).toNat - k) ++
            (items.take (2 * (sint.Z n).toNat - k) ++ items.drop (2 * (sint.Z n).toNat)))
            (W32 2 * n - W32 1) =
          some (items[2 * (sint.Z n).toNat - 1 - k]'(by omega)) := by
        simp only [stackItem, He, show 0 ≤ 2 * sint.Z n - 1 by omega, ↓reduceIte,
          show (2 * sint.Z n - 1).toNat = 2 * (sint.Z n).toNat - 1 by omega]
        exact List.getElem?_rotatePrefix items _ k (by omega) Hn
      rw [Hitem]
      dsimp only
      icases Hpost with ⟨%Herr, #Hso, Hstack⟩
      subst Herr
      wp_auto
      rw [He, show (2 * sint.Z n - 1).toNat = 2 * (sint.Z n).toNat - 1 by omega]
      wp_apply wpPushByteArray s minimal _ so _ $$ [$Hstack $Hso] as Hstack
      wp_for_post
      iframe
      iexists i - W32 1, k + 1
      rw [List.cons_eraseIdx_rotatePrefix items _ k (by omega) Hn]
      iframe
      ipureintro
      have : sint.Z (i - W32 1) = sint.Z i - 1 := by word
      omega
    · have Hk0 : k = 0 := by omega
      subst Hk0
      simp only [Nat.sub_zero, List.drop_take_self, List.nil_append, List.take_append_drop]
      wp_apply wpInternalNipN s minimal items (W32 2 * n - W32 1) fits $$ [$Hstack]
        as %so %err Hpost
      have Hnone : stackItem items (W32 2 * n - W32 1) = none := by
        simp only [stackItem]
        split_ifs with h
        · apply List.getElem?_eq_none
          rcases Hentry with ⟨-, he⟩ | ⟨-, he⟩ <;> omega
        · rfl
      rw [Hnone]
      dsimp only
      icases Hpost with ⟨%Herr, Hstack⟩
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      wp_for_post
      simp only [Hn, ↓reduceIte]
      iapply HΦ
      iframe
      ipureintro; rfl
  · have Hk : k = (sint.Z n).toNat := by
      have : sint.Z (W32 0) = 0 := rfl
      omega
    have Hn : 2 * (sint.Z n).toNat ≤ items.length := by
      rcases Hi.2.2 with h | h
      · omega
      · exact h
    simp only [Hn, ↓reduceIte]
    iapply HΦ
    rw [← Hk, show 2 * k - k = k by omega]
    iframe
    ipureintro; rfl

theorem wpRotN (s : Loc) (minimal : Bool) (items : List (List w8)) (n : w32)
    (fits : items.length < 2 ^ 31) (small : 3 * sint.Z n ≤ 2 ^ 31) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"RotN"))
        (Val #n))
    {{ (err : GoInterface), RET #err;
       if sint.Z n < 1 then
         ⌜err = stackError go!"attempt to rotate fewer than one stack item"⌝ ∗
           ownStack s minimal items
       else if 3 * (sint.Z n).toNat ≤ items.length then
         ⌜err = interface.nil⌝ ∗ ownStack s minimal
           ((items.take (3 * (sint.Z n).toNat)).drop (2 * (sint.Z n).toNat) ++
             (items.take (2 * (sint.Z n).toNat) ++ items.drop (3 * (sint.Z n).toNat)))
       else
         ⌜err = stackError go!"index is invalid for stack size"⌝ ∗
           ownStack s minimal items }} := by
  wp_start as Hstack
  wp_auto
  wp_if_destruct
  · simp only [txscript.v2.ErrInvalidStackOperation]
    wp_apply wpScriptError
    have Hlt : sint.Z n < 1 := by simpa using Hif
    simp only [Hlt, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; rfl
  have Hpos : ¬ sint.Z n < 1 := by
    have : sint.Z (W32 1) = 1 := rfl
    omega
  simp only [Hpos, ↓reduceIte]

  -- Loop invariant: after `k` iterations the counter `i` is `n - k` and the
  -- top `3 * n` items are rotated by `k` places: the original items
  -- `3 * n - k .. 3 * n - 1` are on top of the items `0 .. 3 * n - k - 1`. An
  -- iteration can only have run if the stack has `3 * n` items. Its length
  -- does not change. The termination measure is `i`, which each backedge
  -- decreases by one.
  ihave IH : iprop(∃ (i : w32) (k : Nat),
      "i" ∷ i_ptr ↦ i ∗
      "Hstack" ∷ ownStack s minimal
        ((items.take (3 * (sint.Z n).toNat)).drop (3 * (sint.Z n).toNat - k) ++
          (items.take (3 * (sint.Z n).toNat - k) ++ items.drop (3 * (sint.Z n).toNat))) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i + k = sint.Z n ∧
        (k = 0 ∨ 3 * (sint.Z n).toNat ≤ items.length)⌝) $$ [i Hstack]
  · iexists n, 0
    simp only [Nat.sub_zero, List.drop_take_self, List.nil_append, List.take_append_drop]
    iframe
    ipureintro; exact ⟨by omega, by omega, Or.inl trivial⟩
  wp_for IH
  wp_if_destruct
  · have h0 : sint.Z (W32 0) = 0 := rfl
    rw [h0] at Hif
    have Hkn : k < (sint.Z n).toNat := by omega
    by_cases Hn : 3 * (sint.Z n).toNat ≤ items.length
    · wp_apply wpInternalNipN s minimal _ (W32 3 * n - W32 1)
        (by rw [List.length_rotatePrefix _ _ _ (by omega) Hn]; omega) $$ [$Hstack]
        as %so %err Hpost
      have He : sint.Z (W32 3 * n - W32 1) = 3 * sint.Z n - 1 := by
        have : 1 ≤ sint.Z n := by omega
        word
      have Hitem : stackItem ((items.take (3 * (sint.Z n).toNat)).drop
            (3 * (sint.Z n).toNat - k) ++
            (items.take (3 * (sint.Z n).toNat - k) ++ items.drop (3 * (sint.Z n).toNat)))
            (W32 3 * n - W32 1) =
          some (items[3 * (sint.Z n).toNat - 1 - k]'(by omega)) := by
        simp only [stackItem, He, show 0 ≤ 3 * sint.Z n - 1 by omega, ↓reduceIte,
          show (3 * sint.Z n - 1).toNat = 3 * (sint.Z n).toNat - 1 by omega]
        exact List.getElem?_rotatePrefix items _ k (by omega) Hn
      rw [Hitem]
      dsimp only
      icases Hpost with ⟨%Herr, #Hso, Hstack⟩
      subst Herr
      wp_auto
      rw [He, show (3 * sint.Z n - 1).toNat = 3 * (sint.Z n).toNat - 1 by omega]
      wp_apply wpPushByteArray s minimal _ so _ $$ [$Hstack $Hso] as Hstack
      wp_for_post
      iframe
      iexists i - W32 1, k + 1
      rw [List.cons_eraseIdx_rotatePrefix items _ k (by omega) Hn]
      iframe
      ipureintro
      have : sint.Z (i - W32 1) = sint.Z i - 1 := by word
      omega
    · have Hk0 : k = 0 := by omega
      subst Hk0
      simp only [Nat.sub_zero, List.drop_take_self, List.nil_append, List.take_append_drop]
      wp_apply wpInternalNipN s minimal items (W32 3 * n - W32 1) fits $$ [$Hstack]
        as %so %err Hpost
      have Hnone : stackItem items (W32 3 * n - W32 1) = none := by
        simp only [stackItem]
        split_ifs with h
        · apply List.getElem?_eq_none
          have : sint.Z (W32 3 * n - W32 1) = 3 * sint.Z n - 1 := by
            have : 1 ≤ sint.Z n := by omega
            word
          omega
        · rfl
      rw [Hnone]
      dsimp only
      icases Hpost with ⟨%Herr, Hstack⟩
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      wp_for_post
      simp only [Hn, ↓reduceIte]
      iapply HΦ
      iframe
      ipureintro; rfl
  · have Hk : k = (sint.Z n).toNat := by
      have : sint.Z (W32 0) = 0 := rfl
      omega
    have Hn : 3 * (sint.Z n).toNat ≤ items.length := by
      rcases Hi.2.2 with h | h
      · omega
      · exact h
    simp only [Hn, ↓reduceIte]
    iapply HΦ
    rw [← Hk, show 3 * k - k = 2 * k by omega]
    iframe
    ipureintro; rfl

end
end Perennial
