import LeanScript.Std.PkRun
import LeanScript.Std.HashRun
import LeanScript.Std.LockRun
import LeanScript.Std.ThreshRun

/-!
  # The standard primitives as a `Primitive`

  Packages the standard primitives' definitions and their local facts into
  the record the combinators' proofs consume. Each run lemma dispatches to
  the primitive's own module.

  Checked claims:
  * `Prim.run_complete`, `Prim.run_sound`: the tapscript run lemmas of every
    standard primitive, in the form `Primitive` asks for.
  * `Prim.spec`: the standard primitives satisfy the primitive interface.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

namespace Prim

/-- Tapscript run, completeness, for every standard primitive. -/
theorem run_complete {o : Out} {ctx : Context} {s : ExecState} {w rest : List (List UInt8)}
    {v : Bool} (p : Prim o) (hctx : TapContext ctx) (hwf : wellFormed .tapscript p = true)
    (henv : (Env.tapscript ctx.checker).SignatureSize)
    (hev : eval (Env.tapscript ctx.checker) p w v) (hs : Ready s) (hstack : s.stack = w ++ rest)
    (hroom : s.stack.length + s.altStack.length + peak p ≤ 1000)
    (hweight : (weightOf w : Int) ≤ s.validationWeight) :
    ∃ s', runTokens ctx (tokens .tapscript p) s = .ok s' ∧ Frame s s' ∧
      s'.stack = o.push v ++ rest ∧ s.validationWeight ≤ s'.validationWeight + weightOf w := by
  cases p with
  | pk key =>
    simp only [wellFormed, beq_iff_eq] at hwf
    obtain ⟨sig, rfl, hallow, rfl⟩ := hev
    obtain ⟨s', h, f, st, wt⟩ := pk_run_complete hctx hwf henv hallow hs (by simpa using hstack)
      hroom (by simpa [weightOf] using hweight)
    exact ⟨s', h, f, by simpa [Out.push] using st, by simpa [weightOf] using wt⟩
  | hash fn digest =>
    simp only [wellFormed, beq_iff_eq] at hwf
    obtain ⟨x, rfl, hx, rfl⟩ := hev
    have hd : digest.length ≤ 75 := by rw [hwf]; cases fn <;> decide
    obtain ⟨s', h, f, st, wt⟩ := hash_run_complete hctx fn hd hs (by simpa using hstack) hx hroom
    refine ⟨s', h, f, by simpa [Out.push] using st, ?_⟩
    rw [wt]
    simp [weightOf]
  | after n =>
    simp only [wellFormed, decide_eq_true_eq] at hwf
    obtain ⟨rfl, hok, rfl⟩ := hev
    obtain ⟨s', h, f, st, wt⟩ := lock_run_complete hctx hwf false
      (by simpa [Env.tapscript] using hok) hs hroom
    exact ⟨s', h, f, by simpa [Out.push] using st.trans hstack, by rw [wt]; simp⟩
  | older n =>
    simp only [wellFormed, decide_eq_true_eq] at hwf
    obtain ⟨rfl, hok, rfl⟩ := hev
    obtain ⟨s', h, f, st, wt⟩ := lock_run_complete hctx hwf true
      (by simpa [Env.tapscript] using hok) hs hroom
    exact ⟨s', h, f, by simpa [Out.push] using st.trans hstack, by rw [wt]; simp⟩
  | thresh k keys =>
    simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hne, hlen⟩, hk⟩, hn⟩ := hwf
    cases keys with
    | nil => simp at hne
    | cons key keys =>
      obtain ⟨hl, hall, rfl⟩ := hev
      obtain ⟨s', h, f, st, wt⟩ := thresh_run_complete hctx henv hlen hk hn hl hall hs hstack
        hroom hweight
      exact ⟨s', h, f, by simpa [Out.push] using st, wt⟩

/-- Tapscript run, soundness, for every standard primitive. -/
theorem run_sound {o : Out} {ctx : Context} {s s' : ExecState} (p : Prim o)
    (hctx : TapContext ctx) (hwf : wellFormed .tapscript p = true) (hs : Ready s)
    (h : runTokens ctx (tokens .tapscript p) s = .ok s') :
    ∃ w rest v, s.stack = w ++ rest ∧ eval (Env.tapscript ctx.checker) p w v ∧
      s'.stack = o.push v ++ rest ∧ Frame s s' ∧
      s.validationWeight ≤ s'.validationWeight + 50 * sigChecks p := by
  cases p with
  | pk key =>
    simp only [wellFormed, beq_iff_eq] at hwf
    obtain ⟨sig, rest, st, hallow, st', f, wt⟩ := pk_run_sound hctx hwf hs h
    exact ⟨[sig], rest, _, by simpa using st, ⟨sig, rfl, hallow, rfl⟩,
      by simpa [Out.push] using st', f, by simpa [sigChecks] using wt⟩
  | hash fn digest =>
    simp only [wellFormed, beq_iff_eq] at hwf
    have hd : digest.length ≤ 75 := by rw [hwf]; cases fn <;> decide
    obtain ⟨x, rest, st, hx, st', f, wt⟩ := hash_run_sound hctx fn hd hs h
    exact ⟨[x], rest, _, by simpa using st, ⟨x, rfl, hx, rfl⟩,
      by simpa [Out.push] using st', f, by rw [wt]; simp⟩
  | after n =>
    simp only [wellFormed, decide_eq_true_eq] at hwf
    obtain ⟨hok, f, st, wt⟩ := lock_run_sound hctx hwf false hs h
    exact ⟨[], s.stack, true, rfl, ⟨rfl, by simpa [Env.tapscript] using hok, rfl⟩,
      by simpa [Out.push] using st, f, by rw [wt]; simp⟩
  | older n =>
    simp only [wellFormed, decide_eq_true_eq] at hwf
    obtain ⟨hok, f, st, wt⟩ := lock_run_sound hctx hwf true hs h
    exact ⟨[], s.stack, true, rfl, ⟨rfl, by simpa [Env.tapscript] using hok, rfl⟩,
      by simpa [Out.push] using st, f, by rw [wt]; simp⟩
  | thresh k keys =>
    simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hne, hlen⟩, hk⟩, hn⟩ := hwf
    cases keys with
    | nil => simp at hne
    | cons key keys =>
      obtain ⟨w, rest, st, hl, hall, st', f, wt⟩ := thresh_run_sound hctx hlen hk hn hs h
      exact ⟨w, rest, _, st, ⟨hl, hall, rfl⟩, by simpa [Out.push] using st', f,
        by simpa [sigChecks] using wt⟩

end Prim

/-- The standard primitives satisfy the primitive interface. -/
def Prim.spec : Primitive Prim where
  tokens := Prim.tokens
  wellFormed := Prim.wellFormed
  eval env p := Prim.eval env p
  holds offer p := Prim.holds offer p
  satisfy env m p := Prim.satisfy env m p
  peak := Prim.peak
  sigChecks := Prim.sigChecks
  tokens_plain := Prim.tokens_plain
  eval_verify := Prim.eval_verify
  eval_size := Prim.eval_size
  eval_holds := Prim.eval_holds
  holds_mono := Prim.holds_mono
  satisfy_sound := Prim.satisfy_sound
  satisfy_complete := Prim.satisfy_complete
  run_complete := Prim.run_complete
  run_sound := Prim.run_sound

end LeanScript
