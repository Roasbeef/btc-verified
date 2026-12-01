import LeanScript.Std.PkRun

/-!
  # Tapscript run of a threshold

  `<k₁> OP_CHECKSIG <k₂> OP_CHECKSIGADD … <kₙ> OP_CHECKSIGADD <k> OP_NUMEQUAL`
  on 32-byte keys, from a ready state whose top items are one signature
  position per key, the first key's on top. The running count stays below
  `2 ^ 31`, so `OP_CHECKSIGADD` and `OP_NUMEQUAL` read it back exactly.

  Checked claims:
  * `add_run_complete`, `add_run_sound`: one `<key> OP_CHECKSIGADD` adds the
    hit of the signature under the count.
  * `adds_run_complete`, `adds_run_sound`: the chain adds the hit count of
    the signature positions.
  * `thresh_run_complete`, `thresh_run_sound`: the whole threshold replaces
    its signature positions by whether the hit count is `k`.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

private theorem byte_checkSigAdd : Opcode.ofByte 0xba = .checkSigAdd := rfl
private theorem byte_numEqual : Opcode.ofByte 0x9c = .numEqual false := rfl

/-- A Boolean pushed by `OP_CHECKSIG` is the Script number one or zero. -/
theorem encodeBool_eq_encode (b : Bool) :
    encodeBool b = ScriptNum.encode ((if b then 1 else 0 : Nat) : Int) := by
  cases b
  · simp [encodeBool, ScriptNum.encode_zero]
  · simp only [encodeBool, ite_true, Nat.cast_one]
    decide +kernel

/-- The threshold's running count is read back exactly. -/
private theorem readNumber_nat {c : Nat} (hc : c < 2 ^ 31) :
    readNumber (ScriptNum.encode c) = .ok c :=
  readNumber_encode (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hc)

/-- `<key> OP_CHECKSIGADD` with a 32-byte key on a ready tapscript state
whose stack is the count `c` above `sig :: rest`, with `sig` empty or
accepted, room for one more element and weight for `sig`'s bytes, leaves
`c` plus the hit on `rest`. -/
theorem add_run_complete {ctx : Context} (hctx : TapContext ctx) {key : List UInt8}
    (hkey : key.length = 32) (henv : (Env.tapscript ctx.checker).SignatureSize)
    {s : ExecState} {c : Nat} {sig : List UInt8} {rest : List (List UInt8)}
    (hallow : SigAllowed (Env.tapscript ctx.checker) sig key) (hs : Ready s)
    (hstack : s.stack = ScriptNum.encode c :: sig :: rest) (hc : c + 1 < 2 ^ 31)
    (hroom : s.stack.length + s.altStack.length + 1 ≤ 1000)
    (hweight : (sig.length : Int) ≤ s.validationWeight) :
    ∃ s', runTokens ctx [pushToken key, opToken 0xba] s = .ok s' ∧ Frame s s' ∧
      s'.stack = ScriptNum.encode
        ((c + if sigHit (Env.tapscript ctx.checker) sig key then 1 else 0 : Nat) : Int) :: rest ∧
      s.validationWeight ≤ s'.validationWeight + sig.length := by
  have hv := hctx.1
  set s₁ : ExecState := { s with stack := key :: s.stack, opcodePosition := s.opcodePosition + 1 }
  have h₁ : step ctx (pushToken key) 0 s = .ok s₁ := by
    rw [step_of_execute hv hs.1 (by simp [pushToken]; omega) (pushToken_notDisabled (by omega))
      (execute_pushToken ctx 0 (by omega) s)]
    exact checkStackSize_of_le (by simp [push]; omega)
  have hlen := congrArg List.length hstack
  simp only [List.length_cons] at hlen
  have hst : s₁.stack = key :: ScriptNum.encode c :: sig :: rest := by simp [s₁, hstack]
  have hread := readNumber_nat (c := c) (by omega)
  rcases hallow with rfl | hok | hb
  · have h₂ : step ctx (opToken 0xba) 0 s₁ =
        .ok { s₁ with stack := ScriptNum.encode c :: rest,
                      opcodePosition := s₁.opcodePosition + 1 } := by
      rw [step_of_execute (s := s₁) (s₁ := { s₁ with stack := ScriptNum.encode c :: rest })
        hv hs.1 (by simp [opToken]) rfl]
      · exact checkStackSize_of_le (by simp [s₁]; omega)
      · simp only [opToken, byte_checkSigAdd, execute, checkSigAdd, hv, ne_eq, not_true_eq_false,
          ite_false, hst]
        rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey]
        simp [hread, bind, Except.bind]
    refine ⟨{ s₁ with stack := ScriptNum.encode c :: rest,
                      opcodePosition := s₁.opcodePosition + 1 }, ?_, ⟨rfl, rfl, rfl, rfl⟩,
      by simp [sigHit], by simp [s₁]⟩
    rw [runTokens_cons, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_singleton, h₂]
  · have h50 := (henv _ _ hok).1
    have hne : sig ≠ [] := by rintro rfl; simp at h50
    have hok' : ctx.checker.checkSchnorr sig key 0xFFFFFFFF = true := hok
    have h₂ : step ctx (opToken 0xba) 0 s₁ =
        .ok { s₁ with stack := ScriptNum.encode ((c + 1 : Nat) : Int) :: rest,
                      validationWeight := s.validationWeight - 50,
                      opcodePosition := s₁.opcodePosition + 1 } := by
      rw [step_of_execute (s := s₁) (s₁ := { s₁ with
          stack := ScriptNum.encode ((c + 1 : Nat) : Int) :: rest,
          validationWeight := s.validationWeight - 50 }) hv hs.1 (by simp [opToken]) rfl]
      · exact checkStackSize_of_le (by simp [s₁]; omega)
      · simp only [opToken, byte_checkSigAdd, execute, checkSigAdd, hv, ne_eq, not_true_eq_false,
          ite_false, hst]
        rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey]
        simp [hread, hne, show ¬ s.validationWeight - 50 < 0 by omega, hok', bind, Except.bind, s₁]
    refine ⟨{ s₁ with stack := ScriptNum.encode ((c + 1 : Nat) : Int) :: rest,
                      validationWeight := s.validationWeight - 50,
                      opcodePosition := s₁.opcodePosition + 1 }, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [runTokens_cons, h₁]
      simp only [bind, Except.bind]
      rw [runTokens_singleton, h₂]
    · have : sigHit (Env.tapscript ctx.checker) sig key = true := sigHit_eq_true.mpr ⟨hne, hok⟩
      simp [this]
    · simp only; omega
  · simp [Env.tapscript] at hb

/-- Every successful run of `<key> OP_CHECKSIGADD` with a 32-byte key from a
ready tapscript state whose top is the count `c < 2 ^ 31 - 1` consumed one
more item, empty or accepted, and left `c` plus its hit, spending at most 50
weight. -/
theorem add_run_sound {ctx : Context} (hctx : TapContext ctx) {key : List UInt8}
    (hkey : key.length = 32) {s s' : ExecState} {c : Nat} {tail : List (List UInt8)}
    (hs : Ready s) (hstack : s.stack = ScriptNum.encode c :: tail) (hc : c + 1 < 2 ^ 31)
    (h : runTokens ctx [pushToken key, opToken 0xba] s = .ok s') :
    ∃ sig rest, tail = sig :: rest ∧ SigAllowed (Env.tapscript ctx.checker) sig key ∧
      s'.stack = ScriptNum.encode
        ((c + if sigHit (Env.tapscript ctx.checker) sig key then 1 else 0 : Nat) : Int) :: rest ∧
      Frame s s' ∧ s.validationWeight ≤ s'.validationWeight + 50 := by
  have hv := hctx.1
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  rw [runTokens_singleton] at h₂
  obtain ⟨x₁, hx₁, rfl, -⟩ := step_ok_inv h₁ hv hs.1 (by simp [pushToken]; omega)
    (pushToken_notDisabled (by omega))
  rw [execute_pushToken ctx 0 (by omega) s] at hx₁
  cases hx₁
  set s₁ : ExecState := { push key s with opcodePosition := (push key s).opcodePosition + 1 }
  obtain ⟨x₂, hx₂, rfl, -⟩ := step_ok_inv (s := s₁) h₂ hv hs.1 (by simp [opToken]) rfl
  have hst₁ : s₁.stack = key :: ScriptNum.encode c :: tail := by simp [s₁, push, hstack]
  have hw₁ : s₁.validationWeight = s.validationWeight := rfl
  have hread := readNumber_nat (c := c) (by omega)
  simp only [opToken, byte_checkSigAdd, execute, checkSigAdd, hv, ne_eq, not_true_eq_false,
    ite_false] at hx₂
  rw [hst₁] at hx₂
  split at hx₂
  · rename_i pk num sig rest hsplit
    simp only [List.cons.injEq] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    rw [checkSignature_tapscript (s := s₁) hv hs.2 hkey] at hx₂
    simp only [hread, bind, Except.bind] at hx₂
    by_cases hsig : sig = []
    · subst hsig
      simp only [ite_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at hx₂
      subst hx₂
      exact ⟨[], rest, rfl, .inl rfl, by simp [sigHit], ⟨rfl, rfl, rfl, rfl⟩,
        by rw [hw₁]; omega⟩
    · by_cases hw : s.validationWeight - 50 < 0
      · simp [hsig, hw₁, hw] at hx₂
      · cases hok : ctx.checker.checkSchnorr sig key 0xFFFFFFFF
        · simp [hsig, hw₁, hw, hok] at hx₂
        · simp only [hsig, ite_false, hw₁, hw, hok, ite_true, Except.ok.injEq] at hx₂
          subst hx₂
          have : sigHit (Env.tapscript ctx.checker) sig key = true :=
            sigHit_eq_true.mpr ⟨hsig, hok⟩
          refine ⟨sig, rest, rfl, .inr (.inl hok), ?_, ⟨rfl, rfl, rfl, rfl⟩, by simp only; omega⟩
          simp [this]
  · cases hx₂

/-- The `<kᵢ> OP_CHECKSIGADD` chain over 32-byte keys on a ready tapscript
state whose stack is the count `c` above one signature position per key
(each empty or accepted) above `rest`, with room for one more element and
weight for the signatures' bytes, leaves `c` plus the hit count on `rest`. -/
theorem adds_run_complete {ctx : Context} (hctx : TapContext ctx)
    (henv : (Env.tapscript ctx.checker).SignatureSize) :
    ∀ (keys : List (List UInt8)), (∀ key ∈ keys, key.length = 32) →
    ∀ {s : ExecState} {c : Nat} {sigs rest : List (List UInt8)},
      sigs.length = keys.length →
      (∀ p ∈ sigs.zip keys, SigAllowed (Env.tapscript ctx.checker) p.1 p.2) → Ready s →
      s.stack = ScriptNum.encode c :: (sigs ++ rest) → c + keys.length < 2 ^ 31 →
      s.stack.length + s.altStack.length + 1 ≤ 1000 →
      (weightOf sigs : Int) ≤ s.validationWeight →
      ∃ s', runTokens ctx (keys.flatMap fun key => [pushToken key, opToken 0xba]) s = .ok s' ∧
        Frame s s' ∧
        s'.stack = ScriptNum.encode
          ((c + hitCount (Env.tapscript ctx.checker) sigs keys : Nat) : Int) :: rest ∧
        s.validationWeight ≤ s'.validationWeight + weightOf sigs
  | [], _, s, c, sigs, rest, hlen, _, _, hstack, _, _, _ => by
    obtain rfl : sigs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    exact ⟨s, rfl, Frame.refl s, by simpa [hitCount] using hstack, by simp [weightOf]⟩
  | key :: keys, hkeys, s, c, sigs, rest, hlen, hall, hs, hstack, hc, hroom, hweight => by
    obtain ⟨sig, sigs, rfl⟩ : ∃ sig sigs', sigs = sig :: sigs' := by
      cases sigs with
      | nil => simp at hlen
      | cons sig sigs' => exact ⟨sig, sigs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [weightOf_cons] at hweight
    obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := add_run_complete hctx (hkeys key (by simp)) henv
      (sig := sig) (hall (sig, key) (by simp)) hs (rest := sigs ++ rest) (by simpa using hstack)
      (by simp at hc; omega) hroom (by omega)
    have hlen₁ := congrArg List.length hstack
    simp only [List.length_cons, List.length_append] at hlen₁
    obtain ⟨s₂, h₂, f₂, st₂, w₂⟩ := adds_run_complete hctx henv keys
      (fun k hk => hkeys k (by simp [hk])) hlen
      (fun p hp => hall p (by simp [hp])) (hs.of_frame f₁) st₁
      (by split <;> simp at hc ⊢ <;> omega)
      (by rw [st₁, f₁.1]; simp only [List.length_cons, List.length_append]; omega)
      (by omega)
    refine ⟨s₂, ?_, f₁.trans f₂, ?_, ?_⟩
    · rw [List.flatMap_cons, runTokens_append, h₁]
      exact h₂
    · rw [st₂, hitCount_cons]
      congr 2
      omega
    · rw [weightOf_cons]
      push_cast
      omega

/-- Every successful run of the `<kᵢ> OP_CHECKSIGADD` chain over 32-byte
keys from a ready tapscript state whose top is a count `c` (with
`c + n < 2 ^ 31`) consumed one signature position per key, each empty or
accepted, and left `c` plus their hit count, spending at most 50 weight per
key. -/
theorem adds_run_sound {ctx : Context} (hctx : TapContext ctx) :
    ∀ (keys : List (List UInt8)), (∀ key ∈ keys, key.length = 32) →
    ∀ {s s' : ExecState} {c : Nat} {tail : List (List UInt8)}, Ready s →
      s.stack = ScriptNum.encode c :: tail → c + keys.length < 2 ^ 31 →
      runTokens ctx (keys.flatMap fun key => [pushToken key, opToken 0xba]) s = .ok s' →
      ∃ sigs rest, tail = sigs ++ rest ∧ sigs.length = keys.length ∧
        (∀ p ∈ sigs.zip keys, SigAllowed (Env.tapscript ctx.checker) p.1 p.2) ∧
        s'.stack = ScriptNum.encode
          ((c + hitCount (Env.tapscript ctx.checker) sigs keys : Nat) : Int) :: rest ∧
        Frame s s' ∧ s.validationWeight ≤ s'.validationWeight + 50 * keys.length
  | [], _, s, s', c, tail, _, hstack, _, h => by
    cases h
    exact ⟨[], tail, rfl, rfl, by simp, by simpa [hitCount] using hstack, Frame.refl _, by simp⟩
  | key :: keys, hkeys, s, s', c, tail, hs, hstack, hc, h => by
    rw [List.flatMap_cons, runTokens_append_eq_ok] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨sig, rest₁, rfl, hallow, st₁, f₁, w₁⟩ :=
      add_run_sound hctx (hkeys key (by simp)) hs hstack (by simp at hc; omega) h₁
    obtain ⟨sigs, rest, rfl, hlen, hall, st₂, f₂, w₂⟩ := adds_run_sound hctx keys
      (fun k hk => hkeys k (by simp [hk])) (hs.of_frame f₁) st₁
      (by split <;> simp at hc ⊢ <;> omega) h₂
    refine ⟨sig :: sigs, rest, rfl, by simp [hlen], ?_, ?_, f₁.trans f₂, ?_⟩
    · intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hallow
      · exact hall p hp
    · rw [st₂, hitCount_cons]
      congr 2
      omega
    · simp only [List.length_cons]
      omega

/-- `<k> OP_NUMEQUAL` on a ready tapscript state whose stack is a count
`c < 2 ^ 31` above `rest`, with room for one more element, leaves whether
`c = k` on `rest`. -/
theorem numEqual_run_complete {ctx : Context} (hctx : TapContext ctx) {k c : Nat}
    (hk : k < 2 ^ 31) (hc : c < 2 ^ 31) {s : ExecState} {rest : List (List UInt8)}
    (hs : Ready s) (hstack : s.stack = ScriptNum.encode c :: rest)
    (hroom : s.stack.length + s.altStack.length + 1 ≤ 1000) :
    runTokens ctx [pushNum k, opToken 0x9c] s =
      .ok { s with stack := encodeBool (decide (c = k)) :: rest,
                   opcodePosition := s.opcodePosition + 2 } := by
  have hv := hctx.1
  have hdis : (Opcode.ofByte (pushNum k).opcode).isDisabled = false := by
    have := pushNum_plain hk
    simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  set s₁ : ExecState := { push (ScriptNum.encode k) s with
    opcodePosition := (push (ScriptNum.encode k) s).opcodePosition + 1 }
  have h₁ : step ctx (pushNum k) 0 s = .ok s₁ := by
    rw [step_of_execute hv hs.1 (by have := pushNum_data_length hk; omega) hdis
      (execute_pushNum ctx 0 hk s)]
    exact checkStackSize_of_le (by simp [push]; omega)
  have hlen := congrArg List.length hstack
  simp only [List.length_cons] at hlen
  have hb : ScriptNum.encode (boolNumber ((c : Int) = k)) = encodeBool (decide (c = k)) := by
    by_cases h : c = k
    · subst h
      have h1 : ScriptNum.encode 1 = [1] := by decide +kernel
      simp only [boolNumber, ite_true, h1, encodeBool, decide_true]
    · have : ¬ (c : Int) = k := by exact_mod_cast h
      simp [boolNumber, encodeBool, this, h, ScriptNum.encode_zero]
  have h₂ : step ctx (opToken 0x9c) 0 s₁ =
      .ok { s with stack := encodeBool (decide (c = k)) :: rest,
                   opcodePosition := s.opcodePosition + 2 } := by
    rw [step_of_execute (s := s₁) (s₁ := { s₁ with stack := encodeBool (decide (c = k)) :: rest })
      hv hs.1 (by simp [opToken]) rfl]
    · rw [checkStackSize_of_le (by simp [s₁, push]; omega)]
      simp [s₁, push]
    · simp only [opToken, byte_numEqual, execute, binary, s₁, push, hstack,
        readNumber_nat hk, readNumber_nat hc, bind, Except.bind, Bool.false_eq_true, ite_false,
        hb]
  rw [runTokens_cons, h₁]
  simp only [bind, Except.bind]
  rw [runTokens_singleton, h₂]

/-- Every successful run of `<k> OP_NUMEQUAL` from a ready tapscript state
whose stack is a count `c < 2 ^ 31` above `rest` left whether `c = k` on
`rest`, with the frame and weight unchanged. -/
theorem numEqual_run_sound {ctx : Context} (hctx : TapContext ctx) {k c : Nat}
    (hk : k < 2 ^ 31) (hc : c < 2 ^ 31) {s s' : ExecState} {rest : List (List UInt8)}
    (hs : Ready s) (hstack : s.stack = ScriptNum.encode c :: rest)
    (h : runTokens ctx [pushNum k, opToken 0x9c] s = .ok s') :
    s'.stack = encodeBool (decide (c = k)) :: rest ∧ Frame s s' ∧
      s'.validationWeight = s.validationWeight := by
  by_cases hroom : s.stack.length + s.altStack.length + 1 ≤ 1000
  · rw [numEqual_run_complete hctx hk hc hs hstack hroom] at h
    cases h
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · exfalso
    have hdis : (Opcode.ofByte (pushNum k).opcode).isDisabled = false := by
      have := pushNum_plain hk
      simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.2
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, h₁, -⟩ := h
    rw [step_of_execute hctx.1 hs.1 (by have := pushNum_data_length hk; omega) hdis
      (execute_pushNum ctx 0 hk s)] at h₁
    obtain ⟨-, hr⟩ := checkStackSize_eq_ok h₁
    simp [push] at hr
    omega

/-- The threshold's tapscript tokens on a non-empty key list. -/
theorem thresh_tokens (k : Nat) (key : List UInt8) (keys : List (List UInt8)) :
    Prim.tokens .tapscript (.thresh k (key :: keys)) =
      [pushToken key, opToken 0xac] ++
        ((keys.flatMap fun key => [pushToken key, opToken 0xba]) ++ [pushNum k, opToken 0x9c]) := by
  simp [Prim.tokens]

/-- The whole threshold on 32-byte keys, from a ready tapscript state whose
stack is one signature position per key (each empty or accepted) above
`rest`, with `k ≤ n < 2 ^ 31`, room for one more element and weight for the
signatures' bytes, leaves whether the hit count is `k` on `rest`. -/
theorem thresh_run_complete {ctx : Context} (hctx : TapContext ctx)
    (henv : (Env.tapscript ctx.checker).SignatureSize) {k : Nat} {key : List UInt8}
    {keys : List (List UInt8)} (hkeys : ∀ x ∈ key :: keys, x.length = 32)
    (hk : k ≤ (key :: keys).length) (hn : (key :: keys).length < 2 ^ 31)
    {s : ExecState} {w rest : List (List UInt8)} (hlen : w.length = (key :: keys).length)
    (hall : ∀ p ∈ w.zip (key :: keys), SigAllowed (Env.tapscript ctx.checker) p.1 p.2)
    (hs : Ready s) (hstack : s.stack = w ++ rest)
    (hroom : s.stack.length + s.altStack.length + 1 ≤ 1000)
    (hweight : (weightOf w : Int) ≤ s.validationWeight) :
    ∃ s', runTokens ctx (Prim.tokens .tapscript (.thresh k (key :: keys))) s = .ok s' ∧
      Frame s s' ∧
      s'.stack = encodeBool (decide (hitCount (Env.tapscript ctx.checker) w (key :: keys) = k))
        :: rest ∧ s.validationWeight ≤ s'.validationWeight + weightOf w := by
  obtain ⟨sig, sigs, rfl⟩ : ∃ sig sigs, w = sig :: sigs := by
    cases w with
    | nil => simp at hlen
    | cons sig sigs => exact ⟨sig, sigs, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  rw [weightOf_cons] at hweight
  have hlen₀ := congrArg List.length hstack
  simp only [List.cons_append, List.length_cons, List.length_append] at hlen₀
  obtain ⟨s₁, h₁, f₁, st₁, w₁⟩ := pk_run_complete hctx (hkeys key (by simp)) henv
    (sig := sig) (hall (sig, key) (by simp)) hs (rest := sigs ++ rest) (by simpa using hstack)
    hroom (by omega)
  rw [encodeBool_eq_encode] at st₁
  obtain ⟨s₂, h₂, f₂, st₂, w₂⟩ := adds_run_complete hctx henv keys
    (fun x hx => hkeys x (by simp [hx])) hlen (fun p hp => hall p (by simp [hp]))
    (hs.of_frame f₁) st₁ (by simp at hn; split <;> omega)
    (by rw [st₁, f₁.1]; simp only [List.length_cons, List.length_append]; omega) (by omega)
  have hcount := hitCount_cons (Env.tapscript ctx.checker) sig key sigs keys
  have hbound : hitCount (Env.tapscript ctx.checker) sigs keys ≤ keys.length := by
    unfold hitCount
    exact (List.length_filter_le _ _).trans (by simp)
  have h₃ := numEqual_run_complete hctx (k := k) (by simp at hk hn; omega)
    (c := (if sigHit (Env.tapscript ctx.checker) sig key then 1 else 0) +
      hitCount (Env.tapscript ctx.checker) sigs keys)
    (by simp at hn; split <;> omega) (hs.of_frame (f₁.trans f₂)) st₂
    (by rw [st₂, f₂.1, f₁.1]; simp only [List.length_cons]; omega)
  set out : List UInt8 := encodeBool (decide ((if sigHit (Env.tapscript ctx.checker) sig key
      then 1 else 0) + hitCount (Env.tapscript ctx.checker) sigs keys = k))
  refine ⟨{ s₂ with stack := out :: rest, opcodePosition := s₂.opcodePosition + 2 }, ?_,
    ⟨f₂.1.trans f₁.1, f₂.2.1.trans f₁.2.1, f₂.2.2.1.trans f₁.2.2.1,
    f₂.2.2.2.trans f₁.2.2.2⟩, ?_, ?_⟩
  · rw [thresh_tokens, runTokens_append, h₁]
    simp only [bind, Except.bind]
    rw [runTokens_append, h₂]
    simp only [bind, Except.bind]
    exact h₃
  · simp only [out, hcount]
  · simp only [weightOf_cons]
    push_cast
    omega

/-- Every successful run of the threshold on 32-byte keys with `k ≤ n <
2 ^ 31` from a ready tapscript state consumed one signature position per
key, each empty or accepted, and left whether the hit count is `k`, spending
at most 50 weight per key. -/
theorem thresh_run_sound {ctx : Context} (hctx : TapContext ctx) {k : Nat} {key : List UInt8}
    {keys : List (List UInt8)} (hkeys : ∀ x ∈ key :: keys, x.length = 32)
    (hk : k ≤ (key :: keys).length) (hn : (key :: keys).length < 2 ^ 31)
    {s s' : ExecState} (hs : Ready s)
    (h : runTokens ctx (Prim.tokens .tapscript (.thresh k (key :: keys))) s = .ok s') :
    ∃ w rest, s.stack = w ++ rest ∧ w.length = (key :: keys).length ∧
      (∀ p ∈ w.zip (key :: keys), SigAllowed (Env.tapscript ctx.checker) p.1 p.2) ∧
      s'.stack = encodeBool (decide (hitCount (Env.tapscript ctx.checker) w (key :: keys) = k))
        :: rest ∧ Frame s s' ∧
      s.validationWeight ≤ s'.validationWeight + 50 * (key :: keys).length := by
  rw [thresh_tokens, runTokens_append_eq_ok] at h
  obtain ⟨s₁, h₁, h⟩ := h
  rw [runTokens_append_eq_ok] at h
  obtain ⟨s₂, h₂, h₃⟩ := h
  obtain ⟨sig, rest₁, st, hallow, st₁, f₁, w₁⟩ := pk_run_sound hctx (hkeys key (by simp)) hs h₁
  rw [encodeBool_eq_encode] at st₁
  obtain ⟨sigs, rest, rfl, hlen, hall, st₂, f₂, w₂⟩ := adds_run_sound hctx keys
    (fun x hx => hkeys x (by simp [hx])) (hs.of_frame f₁) st₁ (by simp at hn; split <;> omega) h₂
  have hbound : hitCount (Env.tapscript ctx.checker) sigs keys ≤ keys.length := by
    unfold hitCount
    exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨st₃, f₃, w₃⟩ := numEqual_run_sound hctx (k := k) (by simp at hk hn; omega)
    (by simp at hn; split <;> omega) (hs.of_frame (f₁.trans f₂)) st₂ h₃
  refine ⟨sig :: sigs, rest, by simp [st], by simp [hlen], ?_, ?_, f₁.trans (f₂.trans f₃), ?_⟩
  · intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hallow
    · exact hall p hp
  · rw [st₃, hitCount_cons]
  · simp only [List.length_cons]
    omega

end LeanScript
