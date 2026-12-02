import LeanScript.Std.PrimMeaning
import LeanScript.Std.Steps

/-!
  # Tapscript run of a signature check

  `<key> OP_CHECKSIG` on a 32-byte key, from a ready state whose top item is
  the signature.

  Checked claims:
  * `pk_run_complete`: with the signature empty or accepted, room for one
    more element and weight for the signature's bytes, the fragment replaces
    the signature by the hit (`[0x01]` or empty).
  * `pk_run_sound`: every successful run consumed one item, empty or
    accepted, replaced it by the hit, and spent at most 50 weight.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

private theorem checkSig_byte : Opcode.ofByte 0xac = .checkSig false := rfl

/-- `<key> OP_CHECKSIG` with a 32-byte key on a ready tapscript state whose
stack is `sig :: rest`, with `sig` empty or accepted, room for one more
element and weight at least `sig`'s length (when every accepted signature
has at least 50 bytes), leaves the hit on `rest`. -/
theorem pk_run_complete {ctx : Context} (hctx : TapContext ctx) {key : List UInt8}
    (hkey : key.length = 32) (henv : (Env.tapscript ctx.checker).SignatureSize)
    {s : ExecState} {sig : List UInt8} {rest : List (List UInt8)}
    (hallow : SigAllowed (Env.tapscript ctx.checker) sig key) (hs : Ready s)
    (hstack : s.stack = sig :: rest) (hroom : s.stack.length + s.altStack.length + 1 ≤ 1000)
    (hweight : (sig.length : Int) ≤ s.validationWeight) :
    ∃ s', runTokens ctx [pushToken key, opToken 0xac] s = .ok s' ∧ Frame s s' ∧
      s'.stack = encodeBool (sigHit (Env.tapscript ctx.checker) sig key) :: rest ∧
      s.validationWeight ≤ s'.validationWeight + sig.length := by
  have hv := hctx.1
  set s₁ : ExecState := { s with stack := key :: s.stack, opcodePosition := s.opcodePosition + 1 }
  have h₁ : step ctx (pushToken key) 0 s = .ok s₁ := by
    rw [step_of_execute hv hs.1 (by simp [pushToken]; omega) (pushToken_notDisabled (by omega))
      (execute_pushToken ctx 0 (by omega) s)]
    exact checkStackSize_of_le (by simp [push]; omega)
  have hlen := congrArg List.length hstack
  simp only [List.length_cons] at hlen
  rcases hallow with rfl | hok | hb
  · -- An empty signature is a miss.
    have h₂ : step ctx (opToken 0xac) 0 s₁ =
        .ok { s₁ with stack := [] :: rest, opcodePosition := s₁.opcodePosition + 1 } := by
      rw [step_of_execute (s := s₁) hv hs.1 (by simp) rfl
        (s₁ := { s₁ with stack := [] :: rest })]
      · exact checkStackSize_of_le (by simp [s₁]; omega)
      · have hst : s₁.stack = key :: [] :: rest := by simp [s₁, hstack]
        simp only [checkSig_byte, execute, checkSig, hst]
        rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey]
        simp [bind, Except.bind, encodeBool]
    refine ⟨{ s₁ with stack := [] :: rest, opcodePosition := s₁.opcodePosition + 1 }, ?_,
      ⟨rfl, rfl, rfl, rfl⟩, by simp [sigHit, encodeBool], by simp [s₁]⟩
    rw [runTokens_cons, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, h₂]
  · -- An accepted non-empty signature is a hit.
    have hne : sig ≠ [] := by
      rintro rfl; have := (henv _ _ hok).1; simp at this
    have h50 := (henv _ _ hok).1
    have hok' := Env.tapscript_sigOk_eq_true.mp hok
    have h₂ : step ctx (opToken 0xac) 0 s₁ =
        .ok { s₁ with stack := [1] :: rest, validationWeight := s.validationWeight - 50,
                      opcodePosition := s₁.opcodePosition + 1 } := by
      rw [step_of_execute (s := s₁) hv hs.1 (by simp) rfl
        (s₁ := { s₁ with stack := [1] :: rest, validationWeight := s.validationWeight - 50 })]
      · exact checkStackSize_of_le (by simp [s₁]; omega)
      · have hst : s₁.stack = key :: sig :: rest := by simp [s₁, hstack]
        simp only [checkSig_byte, execute, checkSig, hst]
        rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey]
        simp [s₁, hne, show ¬ s.validationWeight - 50 < 0 by omega, hok', bind, Except.bind,
          encodeBool]
    refine ⟨{ s₁ with stack := [1] :: rest, validationWeight := s.validationWeight - 50,
                      opcodePosition := s₁.opcodePosition + 1 }, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [runTokens_cons, h₁]
      simp only [bind, Except.bind]
      rw [runTokens_singleton, h₂]
    · simp [sigHit, hne, hok, encodeBool]
    · simp only; omega
  · simp [Env.tapscript] at hb

/-- Every successful run of `<key> OP_CHECKSIG` with a 32-byte key from a
ready tapscript state consumed a top item that is empty or accepted,
replaced it by the hit, kept the frame, and spent at most 50 weight. -/
theorem pk_run_sound {ctx : Context} (hctx : TapContext ctx) {key : List UInt8}
    (hkey : key.length = 32) {s s' : ExecState} (hs : Ready s)
    (h : runTokens ctx [pushToken key, opToken 0xac] s = .ok s') :
    ∃ sig rest, s.stack = sig :: rest ∧ SigAllowed (Env.tapscript ctx.checker) sig key ∧
      s'.stack = encodeBool (sigHit (Env.tapscript ctx.checker) sig key) :: rest ∧
      Frame s s' ∧ s.validationWeight ≤ s'.validationWeight + 50 := by
  have hv := hctx.1
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  rw [runTokens_singleton] at h₂
  obtain ⟨x₁, hx₁, rfl, -⟩ := step_eq_ok_tapscript hv hs.1 (by simp [pushToken]; omega)
    (pushToken_notDisabled (by omega)) h₁
  rw [execute_pushToken ctx 0 (by omega) s] at hx₁
  cases hx₁
  set s₁ : ExecState := { push key s with opcodePosition := (push key s).opcodePosition + 1 }
  obtain ⟨x₂, hx₂, rfl, -⟩ := step_eq_ok_tapscript (s := s₁) hv hs.1 (by simp) rfl h₂
  have hst₁ : s₁.stack = key :: s.stack := rfl
  have hw₁ : s₁.validationWeight = s.validationWeight := rfl
  simp only [checkSig_byte, execute, checkSig] at hx₂
  rw [hst₁] at hx₂
  split at hx₂
  · rename_i pk sig rest hst
    simp only [List.cons.injEq] at hst
    obtain ⟨rfl, hst⟩ := hst
    rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey] at hx₂
    by_cases hsig : sig = []
    · subst hsig
      simp only [ite_true, bind, Except.bind, Bool.false_eq_true, ite_false,
        Except.ok.injEq] at hx₂
      subst hx₂
      exact ⟨[], rest, hst, .inl rfl, by simp [sigHit], ⟨rfl, rfl, rfl, rfl⟩,
        by rw [hw₁]; omega⟩
    · by_cases hw : s.validationWeight - 50 < 0
      · simp [hsig, hw₁, hw, bind, Except.bind] at hx₂
      · rcases hok : ctx.checker.checkSchnorr sig key 0xFFFFFFFF with _ | ⟨⟩
        · simp [hsig, hw₁, hw, hok, bind, Except.bind] at hx₂
        · simp only [hsig, ite_false, hw₁, hw, hok, ite_true, bind, Except.bind,
            Bool.false_eq_true, Except.ok.injEq] at hx₂
          subst hx₂
          refine ⟨sig, rest, hst, .inr (.inl (Env.tapscript_sigOk_eq_true.mpr hok)), ?_,
            ⟨rfl, rfl, rfl, rfl⟩, by simp only; omega⟩
          have : sigHit (Env.tapscript ctx.checker) sig key = true :=
            sigHit_eq_true.mpr ⟨hsig, Env.tapscript_sigOk_eq_true.mpr hok⟩
          simp [this, encodeBool]
  · cases hx₂

end LeanScript
