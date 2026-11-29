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

end
end Perennial
