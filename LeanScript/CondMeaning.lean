import LeanScript.Cond

/-!
  # Conditions: meaning, satisfier and size

  The facts about conditions that do not involve the interpreter, proved
  once over any primitive family from its `Primitive` record.

  Checked claims:
  * `Cond.size_eq_length`: the computed size is the compiled length.
  * `Cond.eval_verify`: a `.verify` condition only ever yields true.
  * `Cond.eval_holds`: a condition yielding true on witness items holds for
    the offer of those items (soundness of the positional meaning against
    the stack-free one).
  * `Cond.eval_size`: the items a condition evaluates on fit the 520-byte
    element limit in tapscript when every accepted signature does.
  * `Cond.satisfy_sound`: the satisfier's items make the condition true.
  * `Cond.satisfy_complete`: the satisfier succeeds whenever the condition
    holds for the material's offer.
-/

namespace LeanScript

open BtcLean.Script

namespace Cond

variable {P : Out → Type} (L : Primitive P)

/-- The computed size of a condition is the length of its compiled bytes. -/
theorem size_eq_length (b : Backend) {o : Out} (c : Cond P o) :
    size L b c = (compile L b c).length := by
  induction c with
  | prim p => rfl
  | andThen a c iha ihc =>
    simp only [size, compile, tokens, encodeTokens_append, List.length_append] at *
    omega
  | orIf a c iha ihc =>
    simp only [size, compile, tokens, encodeTokens_append, encodeTokens_cons,
      List.length_append, List.length_cons] at *
    simp [opToken, encodeTokens, encodeToken] at *
    omega
  | cast a ih =>
    simp only [size, compile, tokens, encodeTokens_append, List.length_append] at *
    simp [opToken, encodeTokens, encodeToken, ih]
  | verify a ih =>
    simp only [size, compile, tokens, encodeTokens_append, List.length_append] at *
    simp [opToken, encodeTokens, encodeToken, ih]

private theorem eval_verify_aux (env : Env) {o : Out} (c : Cond P o) :
    o = .verify → ∀ {w v}, Eval L env c w v → v = true := by
  induction c with
  | prim p =>
    intro ho w v h
    subst ho
    exact L.eval_verify p h
  | andThen a c _ ihc =>
    intro ho w v h
    obtain ⟨_, _, _, _, hc⟩ := h
    exact ihc ho hc
  | orIf a c iha ihc =>
    intro ho w v h
    obtain ⟨_, _, _, ⟨_, ha⟩ | ⟨_, hc⟩⟩ := h
    · exact iha ho ha
    · exact ihc ho hc
  | cast a _ => intro ho; cases ho
  | verify a _ => intro _ w v h; exact h.2

/-- A `.verify` condition only ever yields true. -/
theorem eval_verify (env : Env) {c : Cond P .verify} {w : List (List UInt8)} {v : Bool}
    (h : Eval L env c w v) : v = true :=
  eval_verify_aux L env c rfl h

/-- The stack-free meaning is monotone in the offer. -/
theorem holds_mono {a b : Offer} (hle : a.Le b) {o : Out} (c : Cond P o) :
    Holds L a c → Holds L b c := by
  induction c with
  | prim p => exact L.holds_mono p hle
  | andThen _ _ iha ihc => exact fun h => ⟨iha h.1, ihc h.2⟩
  | orIf _ _ iha ihc => exact fun h => h.imp iha ihc
  | cast _ ih => exact ih
  | verify _ ih => exact ih

/-- A condition yielding true on witness items holds for the offer of those
items: every key it needs has a non-empty accepted signature among them,
every hash it needs has a preimage among them, and every lock time it needs
is satisfied. -/
theorem eval_holds (env : Env) {o : Out} (c : Cond P o) {w : List (List UInt8)}
    (h : Eval L env c w true) : Holds L (Offer.ofWitness env w) c := by
  induction c generalizing w with
  | prim p => exact L.eval_holds p h
  | andThen a c iha ihc =>
    obtain ⟨wa, wc, rfl, ha, hc⟩ := h
    exact ⟨holds_mono L (Offer.ofWitness_le_append_left env wa wc) a (iha ha),
      holds_mono L (Offer.ofWitness_le_append_right env wa wc) c (ihc hc)⟩
  | orIf a c iha ihc =>
    obtain ⟨sel, rest, rfl, ⟨_, ha⟩ | ⟨_, hc⟩⟩ := h
    · exact .inl (holds_mono L (Offer.ofWitness_le_cons env sel rest) a (iha ha))
    · exact .inr (holds_mono L (Offer.ofWitness_le_cons env sel rest) c (ihc hc))
  | cast a ih => exact ih h.1
  | verify a ih => exact ih h.1

/-- In tapscript, the items a condition evaluates on fit the 520-byte element
limit when every accepted signature does. -/
theorem eval_size (env : Env) (hb : env.backend = .tapscript) (henv : env.SignatureSize)
    {o : Out} (c : Cond P o) {w : List (List UInt8)} {v : Bool} (h : Eval L env c w v) :
    ∀ x ∈ w, x.length ≤ 520 := by
  induction c generalizing w v with
  | prim p => exact L.eval_size p hb henv h
  | andThen a c iha ihc =>
    obtain ⟨wa, wc, rfl, ha, hc⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact iha ha x hx
    · exact ihc hc x hx
  | orIf a c iha ihc =>
    obtain ⟨sel, rest, rfl, ⟨hs, ha⟩ | ⟨hs, hc⟩⟩ := h <;> intro x hx <;>
      rcases List.mem_cons.mp hx with rfl | hx
    · unfold Env.selects Env.minimalIf at hs; rw [hb] at hs
      split at hs <;> (try split at hs) <;> simp_all
    · exact iha ha x hx
    · unfold Env.selects Env.minimalIf at hs; rw [hb] at hs
      split at hs <;> (try split at hs) <;> simp_all
    · exact ihc hc x hx
  | cast a ih => exact ih h.1
  | verify a ih => exact ih h.1

/-- The selector `[0x01]` picks the first branch under every spend. -/
theorem selects_one (env : Env) : env.selects [1] = some true := by
  unfold Env.selects
  cases env.minimalIf <;> simp [castToBool]

/-- The empty selector picks the second branch under every spend. -/
theorem selects_nil (env : Env) : env.selects [] = some false := by
  unfold Env.selects
  cases env.minimalIf <;> simp [castToBool]

/-- The satisfier's items make the condition yield true. -/
theorem satisfy_sound (env : Env) (m : Material) {o : Out} (c : Cond P o)
    {w : List (List UInt8)} (h : satisfy L env m c = some w) : Eval L env c w true := by
  induction c generalizing w with
  | prim p => exact L.satisfy_sound p h
  | andThen a c iha ihc =>
    simp only [satisfy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨wa, ha, wc, hc, rfl⟩ := h
    exact ⟨wa, wc, rfl, iha ha, ihc hc⟩
  | orIf a c iha ihc =>
    simp only [satisfy] at h
    split at h
    · rename_i wa ha
      cases h
      exact ⟨[1], wa, rfl, .inl ⟨selects_one env, iha ha⟩⟩
    · obtain ⟨wc, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨[], wc, rfl, .inr ⟨selects_nil env, ihc hc⟩⟩
  | cast a ih => exact ⟨ih h, rfl⟩
  | verify a ih => exact ⟨ih h, rfl⟩

/-- The satisfier succeeds whenever the condition holds for the offer the
material makes under the spend. -/
theorem satisfy_complete (env : Env) (m : Material) {o : Out} (c : Cond P o)
    (h : Holds L (Offer.ofMaterial env m) c) : (satisfy L env m c).isSome = true := by
  induction c with
  | prim p => exact L.satisfy_complete p h
  | andThen a c iha ihc =>
    obtain ⟨wa, ha⟩ := Option.isSome_iff_exists.mp (iha h.1)
    obtain ⟨wc, hc⟩ := Option.isSome_iff_exists.mp (ihc h.2)
    simp [satisfy, ha, hc]
  | orIf a c iha ihc =>
    simp only [satisfy]
    split
    · rfl
    · rename_i hnone
      rcases h with ha | hc
      · have := iha ha
        rw [hnone] at this
        cases this
      · simpa using ihc hc
  | cast a ih => exact ih h
  | verify a ih => exact ih h

end Cond

end LeanScript
