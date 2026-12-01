import BtcLean.Script.Interpreter.Signature
import Mathlib.Data.List.Forall2

/-!
  # What the `OP_CHECKMULTISIG` walk decides

  Bitcoin Core walks the keys and signatures of `OP_CHECKMULTISIG` greedily
  (`src/script/interpreter.cpp:1151-1180`, v28.0): the current key is tried
  against the current signature, a match moves to the next signature, a
  miss to the next key, and the walk stops early once more signatures than
  keys remain. `Interpreter.matchSignatures` is that walk. This module
  states what it decides: when no signature encoding check aborts it, the
  walk succeeds exactly when the signatures can be matched, in order, to a
  subsequence of the keys, each signature verifying under its key. The
  greedy walk loses nothing by taking the first key that verifies.

  Checked claims:
  * `matchSignatures_eq_ok_true_iff`: with every signature passing the
    encoding check, the walk returns `true` exactly when some subsequence of
    the keys verifies the signatures one for one, in order.
  * `matchSignatures_isOk`: with every signature passing the encoding
    check, the walk never fails.
  * `exists_sublist_forall₂_cons_cons`: the case split behind it: an in-order
    match of `s :: ss` into `k :: ks` uses `k` for `s`, or lies in `ks`.
-/

namespace BtcLean.Script

namespace Interpreter

/-- An in-order match of `s :: ss` into a subsequence of `k :: ks` either uses
`k` for `s` and matches `ss` into `ks`, or lies entirely in `ks`. -/
theorem exists_sublist_forall₂_cons_cons {α β : Type} (R : α → β → Prop) (s : α) (ss : List α)
    (k : β) (ks : List β) :
    (∃ l, List.Sublist l (k :: ks) ∧ List.Forall₂ R (s :: ss) l) ↔
      (R s k ∧ ∃ l, List.Sublist l ks ∧ List.Forall₂ R ss l) ∨
        ∃ l, List.Sublist l ks ∧ List.Forall₂ R (s :: ss) l := by
  constructor
  · rintro ⟨l, hsub, hall⟩
    rw [List.sublist_cons_iff] at hsub
    rcases hsub with hsub | ⟨l', rfl, hsub⟩
    · exact .inr ⟨l, hsub, hall⟩
    · rw [List.forall₂_cons] at hall
      exact .inl ⟨hall.1, l', hsub, hall.2⟩
  · rintro (⟨hr, l, hsub, hall⟩ | ⟨l, hsub, hall⟩)
    · exact ⟨k :: l, hsub.cons_cons k, List.Forall₂.cons hr hall⟩
    · exact ⟨l, hsub.cons k, hall⟩

/-- Signatures matched in order into a list are matched into it once its first
signature is dropped. -/
theorem exists_sublist_forall₂_of_cons {α β : Type} {R : α → β → Prop} {s : α} {ss : List α}
    {ks : List β} (h : ∃ l, List.Sublist l ks ∧ List.Forall₂ R (s :: ss) l) :
    ∃ l, List.Sublist l ks ∧ List.Forall₂ R ss l := by
  obtain ⟨l, hsub, hall⟩ := h
  cases hall with
  | cons _ hrest => exact ⟨_, (List.sublist_cons_self _ _).trans hsub, hrest⟩

/-- An in-order match needs at least as many keys as signatures. -/
theorem length_le_of_exists_sublist_forall₂ {α β : Type} {R : α → β → Prop} {ss : List α}
    {ks : List β} (h : ∃ l, List.Sublist l ks ∧ List.Forall₂ R ss l) : ss.length ≤ ks.length := by
  obtain ⟨l, hsub, hall⟩ := h
  rw [hall.length_eq]
  exact hsub.length_le

/-- With every signature passing the encoding check, the `OP_CHECKMULTISIG`
walk never fails. -/
theorem matchSignatures_isOk (ctx : Context) (code : List UInt8) (sigs keys : List (List UInt8))
    (henc : ∀ sig ∈ sigs, checkSignatureEncoding ctx.flags sig = .ok ()) :
    ∃ b, matchSignatures ctx code sigs keys = .ok b := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> exact ⟨_, rfl⟩
  | cons key keys ih =>
    cases sigs with
    | nil => exact ⟨_, rfl⟩
    | cons sig sigs =>
      have hsig := henc sig (by simp)
      simp only [matchSignatures, hsig, bind, Except.bind]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ih sigs fun s hs => henc s (by simp [hs])
      · exact ⟨_, rfl⟩
      · exact ih (sig :: sigs) henc

/-- With every signature passing the encoding check, the `OP_CHECKMULTISIG`
walk returns `true` exactly when some subsequence of the keys verifies the
signatures one for one, in order: signature `i` under key `i` of the
subsequence, against the given script code. -/
theorem matchSignatures_eq_ok_true_iff (ctx : Context) (code : List UInt8)
    (sigs keys : List (List UInt8))
    (henc : ∀ sig ∈ sigs, checkSignatureEncoding ctx.flags sig = .ok ()) :
    matchSignatures ctx code sigs keys = .ok true ↔
      ∃ l, List.Sublist l keys ∧
        List.Forall₂ (fun sig key => ctx.checker.checkEcdsa sig key code ctx.sigVersion = true)
          sigs l := by
  induction keys generalizing sigs with
  | nil =>
    cases sigs with
    | nil => simp [matchSignatures]
    | cons sig sigs =>
      simp only [matchSignatures, Except.ok.injEq, Bool.false_eq_true, false_iff,
        not_exists, not_and]
      intro l hl
      rw [List.sublist_nil.mp hl]
      simp
  | cons key keys ih =>
    cases sigs with
    | nil => exact ⟨fun _ => ⟨[], List.nil_sublist _, .nil⟩, fun _ => rfl⟩
    | cons sig sigs =>
      have hsig := henc sig (by simp)
      have hrest : ∀ s ∈ sigs, checkSignatureEncoding ctx.flags s = .ok () :=
        fun s hs => henc s (by simp [hs])
      rw [exists_sublist_forall₂_cons_cons]
      simp only [matchSignatures, hsig, bind, Except.bind]
      by_cases hk : ctx.checker.checkEcdsa sig key code ctx.sigVersion = true
      · simp only [hk, ite_true, true_and]
        by_cases hlen : keys.length < sigs.length
        · simp only [hlen, ite_true, Except.ok.injEq, Bool.false_eq_true,
            false_iff, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have := length_le_of_exists_sublist_forall₂ h; omega
          · have := length_le_of_exists_sublist_forall₂ h; simp at this; omega
        · simp only [hlen, ite_false, ih sigs hrest]
          exact ⟨.inl, fun h => h.elim id exists_sublist_forall₂_of_cons⟩
      · simp only [hk, Bool.false_eq_true, ite_false, false_and, false_or]
        by_cases hlen : keys.length < sigs.length + 1
        · simp only [hlen, ite_true, Except.ok.injEq, Bool.false_eq_true,
            false_iff]
          intro h
          have := length_le_of_exists_sublist_forall₂ h
          simp at this
          omega
        · simp only [hlen, ite_false]
          exact ih (sig :: sigs) henc

end Interpreter

end BtcLean.Script
