import LeanScript.CondMeaning

/-!
  # Conditions: the tapscript run

  The combinators' run lemmas, proved once by induction over the condition
  from the primitives' `run_complete` and `run_sound` and the interpreter
  facts in `Run`: sequencing is `runTokens_append`; a choice runs `OP_IF`
  on the selector, the chosen branch, `OP_ELSE`, the skipped branch and
  `OP_ENDIF`; the casts add `OP_1` or `OP_VERIFY`.

  Checked claims:
  * `Cond.runTokens_skip`: in a skipped tapscript branch, a well-formed
    condition's tokens change nothing but the opcode position.
  * `Cond.run_complete`: from a ready state whose stack holds items the
    condition evaluates on above `rest`, with room for its peak and weight
    for its items, the compiled tokens run and leave the result on `rest`.
  * `Cond.run_sound`: every successful run of the compiled tokens from a
    ready state consumed items the condition evaluates on and left the
    result, spending at most 50 weight per possible signature check.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

namespace Cond

variable {P : Out → Type} (L : Primitive P)

/-- A state differs from another only in the opcode position. -/
def Skipped (s s' : ExecState) : Prop :=
  Frame s s' ∧ s'.stack = s.stack ∧ s'.validationWeight = s.validationWeight

/-- In a skipped tapscript branch with at most 1,000 stack elements, a
well-formed condition's tokens run and change nothing but the opcode
position. -/
theorem runTokens_skip {ctx : Context} (hv : ctx.sigVersion = .tapscript) {o : Out}
    (c : Cond P o) (hwf : wellFormed L .tapscript c = true) {s : ExecState}
    (hexec : s.conditions.all id = false)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    ∃ s', runTokens ctx (tokens L .tapscript c) s = .ok s' ∧ Skipped s s' := by
  induction c generalizing s with
  | prim p =>
    exact ⟨_, LeanScript.runTokens_skip hv (L.tokens_plain p hwf) hexec hroom,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | andThen a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := iha hwf.1 hexec hroom
    obtain ⟨s₂, h₂, f₂, st₂, w₂⟩ := ihc hwf.2 (s := s₁) (f₁.2.1 ▸ hexec)
      (by rw [st₁, f₁.1]; exact hroom)
    refine ⟨s₂, ?_, f₁.trans f₂, st₂.trans st₁, w₂.trans w₁⟩
    rw [tokens, runTokens_append, h₁]
    exact h₂
  | orIf a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    have hif := step_if_skip (n := 0) hv hexec hroom
    set s₁ : ExecState := { s with conditions := false :: s.conditions,
                                   opcodePosition := s.opcodePosition + 1 }
    obtain ⟨sa, ha, fa, sta, wa⟩ := iha hwf.1 (s := s₁) (by simp [s₁]) (by simpa [s₁])
    have hel := step_else (n := 0) (s := sa) hv (fa.2.1.trans rfl)
      (by rw [sta, fa.1]; simpa [s₁])
    set s₂ : ExecState := { sa with conditions := (!false) :: s.conditions,
                                    opcodePosition := sa.opcodePosition + 1 }
    obtain ⟨sc, hc, fc, stc, wc⟩ := ihc hwf.2 (s := s₂) (by simpa [s₂] using hexec)
      (by simp only [s₂]; rw [sta, fa.1]; simpa [s₁])
    have hend := step_endif (n := 0) (s := sc) hv fc.2.1
      (by rw [stc, fc.1]; simp only [s₂]; rw [sta, fa.1]; simpa [s₁])
    refine ⟨{ sc with conditions := s.conditions, opcodePosition := sc.opcodePosition + 1 },
      ?_, ⟨fc.1.trans fa.1, rfl, fc.2.2.1.trans fa.2.2.1, fc.2.2.2.trans fa.2.2.2⟩,
      stc.trans sta, wc.trans wa⟩
    rw [tokens, runTokens_cons, hif]
    simp only [bind, Except.bind]
    rw [runTokens_append, ha]
    simp only [bind, Except.bind]
    rw [runTokens_cons, hel]
    simp only [bind, Except.bind]
    rw [runTokens_append, hc]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, hend]
  | cast a ih =>
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := ih hwf hexec hroom
    have hsk := step_tapscript_skip (t := opToken 0x51) (n := 0) (s := s₁) hv
      (f₁.2.1 ▸ hexec) (by simp [opToken]) rfl rfl (by rw [st₁, f₁.1]; exact hroom)
    refine ⟨{ s₁ with opcodePosition := s₁.opcodePosition + 1 }, ?_, f₁, st₁, w₁⟩
    rw [tokens, runTokens_append, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, hsk]
  | verify a ih =>
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := ih hwf hexec hroom
    have hsk := step_tapscript_skip (t := opToken 0x69) (n := 0) (s := s₁) hv
      (f₁.2.1 ▸ hexec) (by simp [opToken]) rfl rfl (by rw [st₁, f₁.1]; exact hroom)
    refine ⟨{ s₁ with opcodePosition := s₁.opcodePosition + 1 }, ?_, f₁, st₁, w₁⟩
    rw [tokens, runTokens_append, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, hsk]

/-- From a ready tapscript state whose stack holds items `w` the condition
evaluates to `v` on, above `rest`, with room for the condition's peak and
validation weight at least the items' byte length, the compiled tokens run
and leave `v`'s encoding (nothing for `.verify`) on `rest`, the altstack,
conditions, code separator and opcode count unchanged, spending at most the
items' byte length in weight. -/
theorem run_complete {ctx : Context} (hctx : TapContext ctx)
    (henv : (Env.tapscript ctx.checker).SignatureSize) {o : Out} (c : Cond P o)
    (hwf : wellFormed L .tapscript c = true) {s : ExecState} {w rest : List (List UInt8)}
    {v : Bool} (hev : Eval L (Env.tapscript ctx.checker) c w v) (hs : Ready s)
    (hstack : s.stack = w ++ rest)
    (hroom : s.stack.length + s.altStack.length + peak L c ≤ 1000)
    (hweight : (weightOf w : Int) ≤ s.validationWeight) :
    ∃ s', runTokens ctx (tokens L .tapscript c) s = .ok s' ∧ Frame s s' ∧
      s'.stack = o.push v ++ rest ∧ s.validationWeight ≤ s'.validationWeight + weightOf w := by
  induction c generalizing s w rest v with
  | prim p => exact L.run_complete p hctx hwf henv hev hs hstack hroom hweight
  | andThen a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    obtain ⟨wa, wc, rfl, ha, hc⟩ := hev
    simp only [peak] at hroom
    have hlen := congrArg List.length hstack
    simp only [List.length_append] at hlen
    rw [weightOf_append] at hweight
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := iha hwf.1 ha hs (rest := wc ++ rest)
      (by rw [hstack, List.append_assoc]) (by omega) (by omega)
    simp only [Out.push, List.nil_append] at st₁
    obtain ⟨s₂, h₂, f₂, st₂, w₂⟩ := ihc hwf.2 hc (hs.of_frame f₁) st₁
      (by rw [st₁, f₁.1]; simp only [List.length_append]; omega) (by omega)
    refine ⟨s₂, by rw [tokens, runTokens_append, h₁]; exact h₂, f₁.trans f₂, st₂, ?_⟩
    rw [weightOf_append]
    push_cast
    omega
  | @orIf o' a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    simp only [peak] at hroom
    obtain ⟨sel, wr, rfl, hsel⟩ := hev
    have hlen := congrArg List.length hstack
    simp only [List.length_append, List.length_cons] at hlen
    rw [weightOf_cons] at hweight
    rcases hsel with ⟨hsel, ha⟩ | ⟨hsel, hc⟩
    · obtain rfl : sel = [1] := by
        rw [Env.selects_tapscript] at hsel; simpa using hsel
      have hif := step_if_exec (n := 0) (rest := wr ++ rest) hctx.1 hs.1 hstack (.inr rfl)
        (by simp only [List.length_append]; omega)
      set s₁ : ExecState := { s with stack := wr ++ rest,
                                     conditions := castToBool [1] :: s.conditions,
                                     opcodePosition := s.opcodePosition + 1 }
      have hr₁ : Ready s₁ := ⟨by simpa [s₁, castToBool] using hs.1, hs.2⟩
      obtain ⟨sa, ha', fa, sta, wa⟩ := iha hwf.1 ha hr₁ (rest := rest) rfl
        (by simp only [s₁, List.length_append]; omega) (by simp only [s₁]; omega)
      have hpush := Out.push_length_le o' v
      have hel := step_else (n := 0) (s := sa) hctx.1 fa.2.1
        (by rw [sta, fa.1]; simp only [s₁, List.length_append]; omega)
      set s₂ : ExecState := { sa with conditions := (!castToBool [1]) :: s.conditions,
                                      opcodePosition := sa.opcodePosition + 1 }
      obtain ⟨sc, hc', fc, stc, wc⟩ := runTokens_skip L hctx.1 c hwf.2 (s := s₂)
        (by simp [s₂, castToBool])
        (by simp only [s₂]; rw [sta, fa.1]; simp only [s₁, List.length_append]; omega)
      have hend := step_endif (n := 0) (s := sc) hctx.1 fc.2.1
        (by rw [stc, fc.1]; simp only [s₂]; rw [sta, fa.1]
            simp only [s₁, List.length_append]; omega)
      refine ⟨{ sc with conditions := s.conditions, opcodePosition := sc.opcodePosition + 1 },
        ?_, ⟨fc.1.trans fa.1, rfl, fc.2.2.1.trans fa.2.2.1,
          fc.2.2.2.trans fa.2.2.2⟩, stc.trans sta, ?_⟩
      · rw [tokens, runTokens_cons, hif]
        simp only [bind, Except.bind]
        rw [runTokens_append, ha']
        simp only [bind, Except.bind]
        rw [runTokens_cons, hel]
        simp only [bind, Except.bind]
        rw [runTokens_append, hc']
        simp only [bind, Except.bind]
        rw [runTokens_singleton, hend]
      · simp only [s₂] at wc
        simp only [wc, s₁] at wa ⊢
        rw [weightOf_cons]
        push_cast
        omega
    · obtain rfl : sel = [] := by
        rw [Env.selects_tapscript] at hsel; simpa using hsel
      have hif := step_if_exec (n := 0) (rest := wr ++ rest) hctx.1 hs.1 hstack (.inl rfl)
        (by simp only [List.length_append]; omega)
      set s₁ : ExecState := { s with stack := wr ++ rest,
                                     conditions := castToBool [] :: s.conditions,
                                     opcodePosition := s.opcodePosition + 1 }
      obtain ⟨sa, ha', fa, sta, wa⟩ := runTokens_skip L hctx.1 a hwf.1 (s := s₁)
        (by simp [s₁, castToBool]) (by simp only [s₁, List.length_append]; omega)
      have hel := step_else (n := 0) (s := sa) hctx.1 fa.2.1
        (by rw [sta, fa.1]; simp only [s₁, List.length_append]; omega)
      set s₂ : ExecState := { sa with conditions := (!castToBool []) :: s.conditions,
                                      opcodePosition := sa.opcodePosition + 1 }
      have hr₂ : Ready s₂ :=
        ⟨by simpa [s₂, castToBool] using hs.1, by simp only [s₂]; rw [fa.2.2.1]; exact hs.2⟩
      have hpush := Out.push_length_le o' v
      obtain ⟨sc, hc', fc, stc, wc⟩ := ihc hwf.2 hc hr₂ (rest := rest)
        (by simp only [s₂]; rw [sta])
        (by simp only [s₂]; rw [sta, fa.1]; simp only [s₁, List.length_append]; omega)
        (by simp only [s₂]; rw [wa]; simp only [s₁]; omega)
      have hend := step_endif (n := 0) (s := sc) hctx.1 fc.2.1
        (by rw [stc, fc.1]; simp only [s₂]; rw [fa.1]
            simp only [s₁, List.length_append] at *; omega)
      refine ⟨{ sc with conditions := s.conditions, opcodePosition := sc.opcodePosition + 1 },
        ?_, ⟨fc.1.trans fa.1, rfl, fc.2.2.1.trans fa.2.2.1,
          fc.2.2.2.trans fa.2.2.2⟩, stc, ?_⟩
      · rw [tokens, runTokens_cons, hif]
        simp only [bind, Except.bind]
        rw [runTokens_append, ha']
        simp only [bind, Except.bind]
        rw [runTokens_cons, hel]
        simp only [bind, Except.bind]
        rw [runTokens_append, hc']
        simp only [bind, Except.bind]
        rw [runTokens_singleton, hend]
      · simp only [s₂] at wc
        simp only [wa, s₁] at wc ⊢
        rw [weightOf_cons]
        push_cast
        omega
  | cast a ih =>
    obtain ⟨ha, rfl⟩ := hev
    simp only [peak] at hroom
    have hlen := congrArg List.length hstack
    simp only [List.length_append] at hlen
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := ih hwf ha hs hstack (by omega) hweight
    simp only [Out.push, List.nil_append] at st₁
    have hone := step_one (n := 0) (s := s₁) hctx.1 ((hs.of_frame f₁).1)
      (by rw [st₁, f₁.1]; omega)
    refine ⟨{ s₁ with stack := [1] :: s₁.stack, opcodePosition := s₁.opcodePosition + 1 },
      ?_, f₁, ?_, w₁⟩
    · rw [tokens, runTokens_append, h₁]
      simp only [bind, Except.bind]
      rw [runTokens_singleton, hone]
    · simp [st₁, Out.push, encodeBool]
  | verify a ih =>
    obtain ⟨ha, rfl⟩ := hev
    simp only [peak] at hroom
    have hlen := congrArg List.length hstack
    simp only [List.length_append] at hlen
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := ih hwf ha hs hstack (by omega) hweight
    simp only [Out.push, encodeBool, ite_true, List.singleton_append] at st₁
    have hv := step_verify (n := 0) (s := s₁) hctx.1 ((hs.of_frame f₁).1) st₁ (by decide)
      (by rw [f₁.1]; omega)
    refine ⟨{ s₁ with stack := rest, opcodePosition := s₁.opcodePosition + 1 },
      ?_, f₁, by simp [Out.push], w₁⟩
    rw [tokens, runTokens_append, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, hv]

/-- Every successful run of a well-formed condition's tapscript tokens from a
ready state with at most 1,000 stack elements consumed items `w` from the
top of the stack on which the condition evaluates to some `v`, left `v`'s
encoding (nothing for `.verify`) on the rest, kept the altstack, conditions,
code separator and opcode count, and spent at most 50 weight per possible
signature check. -/
theorem run_sound {ctx : Context} (hctx : TapContext ctx) {o : Out} (c : Cond P o)
    (hwf : wellFormed L .tapscript c = true) {s s' : ExecState} (hs : Ready s)
    (hroom : s.stack.length + s.altStack.length ≤ 1000)
    (h : runTokens ctx (tokens L .tapscript c) s = .ok s') :
    ∃ w rest v, s.stack = w ++ rest ∧ Eval L (Env.tapscript ctx.checker) c w v ∧
      s'.stack = o.push v ++ rest ∧ Frame s s' ∧
      s.validationWeight ≤ s'.validationWeight + 50 * sigChecks L c := by
  induction c generalizing s s' with
  | prim p => exact L.run_sound p hctx hwf hs h
  | andThen a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    rw [tokens, runTokens_append_eq_ok] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨wa, r₁, v₁, st, ha, st₁, f₁, w₁⟩ := iha hwf.1 hs hroom h₁
    obtain rfl := eval_verify L _ ha
    simp only [Out.push, List.nil_append] at st₁
    obtain ⟨wc, r₂, v₂, st', hc, st₂, f₂, w₂⟩ :=
      ihc hwf.2 (hs.of_frame f₁) (runTokens_room h₁ hroom) h₂
    refine ⟨wa ++ wc, r₂, v₂, ?_, ⟨wa, wc, rfl, ha, hc⟩, st₂, f₁.trans f₂, ?_⟩
    · rw [st, ← st₁, st', List.append_assoc]
    · simp only [sigChecks]; push_cast; omega
  | @orIf o' a c iha ihc =>
    simp only [wellFormed, Bool.and_eq_true] at hwf
    rw [tokens, runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, hif, h⟩ := h
    obtain ⟨sel, r, st, hsel, rfl⟩ := step_if_exec_inv hctx.1 hs.1 hif
    rw [runTokens_append_eq_ok] at h
    obtain ⟨sa, ha, h⟩ := h
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₂, hel, h⟩ := h
    rw [runTokens_append_eq_ok] at h
    obtain ⟨sc, hc, hend⟩ := h
    rw [runTokens_singleton] at hend
    have hlen := congrArg List.length st
    simp only [List.length_cons] at hlen
    have hpush := Out.push_length_le o' 
    rcases hsel with rfl | rfl
    · -- The empty selector: the first branch is skipped, the second runs.
      obtain ⟨sa', ha', fa, sta, wa⟩ := runTokens_skip L hctx.1 a hwf.1
        (s := { s with stack := r, conditions := castToBool [] :: s.conditions,
                       opcodePosition := s.opcodePosition + 1 })
        (by simp [castToBool]) (by simp only; omega)
      rw [ha'] at ha
      cases ha
      rw [step_else hctx.1 fa.2.1 (by rw [sta, fa.1]; simp only; omega)] at hel
      cases hel
      obtain ⟨wc, r₂, v, st', hcv, st₂, f₂, w₂⟩ := ihc hwf.2
        ⟨by simpa [castToBool] using hs.1, by simp only; rw [fa.2.2.1]; exact hs.2⟩
        (by simp only; rw [sta, fa.1]; simp only; omega) hc
      have hroomc := runTokens_room hc (by simp only; rw [sta, fa.1]; simp only; omega)
      rw [step_endif hctx.1 f₂.2.1 hroomc] at hend
      cases hend
      refine ⟨[] :: wc, r₂, v, ?_, ⟨[], wc, rfl, .inr ⟨Cond.selects_nil _, hcv⟩⟩, st₂,
        ⟨f₂.1.trans fa.1, rfl, f₂.2.2.1.trans fa.2.2.1, f₂.2.2.2.trans fa.2.2.2⟩, ?_⟩
      · simp only at st' sta
        rw [st, ← sta, st']
        rfl
      · simp only [sigChecks]
        simp only at w₂
        rw [wa] at w₂
        simp only at w₂
        omega
    · -- The selector `[0x01]`: the first branch runs, the second is skipped.
      obtain ⟨wa, r₁, v, st', hav, sta, fa, wa'⟩ := iha hwf.1
        (s := { s with stack := r, conditions := castToBool [1] :: s.conditions,
                       opcodePosition := s.opcodePosition + 1 })
        ⟨by simpa [castToBool] using hs.1, hs.2⟩ (by simp only; omega) ha
      have hrooma := runTokens_room ha (by simp only; omega)
      rw [step_else hctx.1 fa.2.1 hrooma] at hel
      cases hel
      obtain ⟨sc', hc', fc, stc, wc⟩ := runTokens_skip L hctx.1 c hwf.2
        (s := { sa with conditions := (!castToBool [1]) :: s.conditions,
                        opcodePosition := sa.opcodePosition + 1 })
        (by simp [castToBool]) (by simpa using hrooma)
      rw [hc'] at hc
      cases hc
      rw [step_endif hctx.1 fc.2.1 (by rw [stc, fc.1]; simpa using hrooma)] at hend
      cases hend
      refine ⟨[1] :: wa, r₁, v, ?_, ⟨[1], wa, rfl, .inl ⟨Cond.selects_one _, hav⟩⟩, ?_,
        ⟨fc.1.trans fa.1, rfl, fc.2.2.1.trans fa.2.2.1, fc.2.2.2.trans fa.2.2.2⟩, ?_⟩
      · rw [st]
        simp only at st'
        rw [st']
        rfl
      · simp only
        rw [stc]
        exact sta
      · simp only [sigChecks]
        simp only at wa'
        simp only [wc]
        omega
  | cast a ih =>
    rw [tokens, runTokens_append_eq_ok] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    rw [runTokens_singleton] at h₂
    obtain ⟨w, r, v, st, ha, st₁, f₁, w₁⟩ := ih hwf hs hroom h₁
    obtain rfl := eval_verify L _ ha
    obtain rfl := step_one_inv hctx.1 (hs.of_frame f₁).1 h₂
    exact ⟨w, r, true, st, ⟨ha, rfl⟩, by simp [st₁, Out.push, encodeBool], f₁, w₁⟩
  | verify a ih =>
    rw [tokens, runTokens_append_eq_ok] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    rw [runTokens_singleton] at h₂
    obtain ⟨w, r, v, st, ha, st₁, f₁, w₁⟩ := ih hwf hs hroom h₁
    obtain ⟨top, rest, hst, htrue, rfl⟩ := step_verify_inv hctx.1 (hs.of_frame f₁).1 h₂
    rw [st₁] at hst
    simp only [Out.push, List.singleton_append, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain rfl : v = true := by cases v <;> simp_all [encodeBool, castToBool]
    exact ⟨w, r, true, st, ⟨ha, rfl⟩, by simp [Out.push], f₁, w₁⟩

end Cond

end LeanScript
