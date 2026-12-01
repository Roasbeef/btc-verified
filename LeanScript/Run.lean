import BtcLean.Script.Interpreter.Skip
import LeanScript.Tokens

/-!
  # Running token lists

  The compiler's correctness is proved one token at a time. `runTokens`
  folds the interpreter's own `step` over a token list; `run_encodeTokens`
  shows that running the encoded bytes is running the tokens and then the
  rest of the script, for tokens in the forms the compiler emits and with no
  `OP_CODESEPARATOR` (whose effect is the only one that depends on the byte
  offset). Everything below is a lemma about `BtcLean`'s interpreter; these
  are the interpreter facts a new primitive's run lemma may use, and the
  facts an extended (for example covenant-aware) interpreter must re-supply
  for the combinators' proofs to carry over.

  Checked claims:
  * `step_nextByte`: a step on any token other than `OP_CODESEPARATOR` does
    not depend on the byte offset.
  * `run_encodeTokens`: running encoded direct tokens followed by more bytes
    is running the tokens, then the rest.
  * `runTokens_append`, `runTokens_append_eq_ok`: running a concatenation
    is running its parts in sequence.
  * `step_tapscript_exec`, `step_tapscript_skip`: one tapscript step in an
    executing branch is the opcode followed by the stack-size check; in a
    skipped branch an ordinary token only advances the opcode position.
  * `step_if_exec`, `step_if_exec_inv`, `step_if_skip`, `step_else`,
    `step_endif`, `step_one`, `step_verify`, `step_verify_inv`: the
    conditional, `OP_1` and `OP_VERIFY` steps the combinators use.
  * `runTokens_skip`: in a skipped tapscript branch, ordinary tokens leave
    everything but the opcode position unchanged.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- Run a list of tokens from a state with the interpreter's `step`, stopping
at the first failure. -/
def runTokens (ctx : Context) (ts : List Token) (s : ExecState) :
    Except ScriptError ExecState :=
  ts.foldlM (fun s t => step ctx t 0 s) s

/-- A token the compiler may place inside a primitive: a direct token whose
opcode is not `OP_SUCCESSx`, not conditional, not disabled and not
`OP_CODESEPARATOR`. A skipped branch passes over it. -/
def tokenIsPlain (t : Token) : Bool :=
  tokenIsDirect t && !isOpSuccess t.opcode && !(Opcode.ofByte t.opcode).isConditional &&
    !(Opcode.ofByte t.opcode).isDisabled && t.opcode != 0xab

/-- A bind of `Except` succeeds exactly when both parts do. -/
theorem bind_eq_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

/-- Running no tokens returns the state. -/
@[simp] theorem runTokens_nil (ctx : Context) (s : ExecState) : runTokens ctx [] s = .ok s :=
  rfl

/-- Running a token list steps its head, then runs the rest. -/
theorem runTokens_cons (ctx : Context) (t : Token) (ts : List Token) (s : ExecState) :
    runTokens ctx (t :: ts) s = step ctx t 0 s >>= runTokens ctx ts :=
  rfl

/-- Running a concatenation runs the first list, then the second. -/
theorem runTokens_append (ctx : Context) (ts us : List Token) (s : ExecState) :
    runTokens ctx (ts ++ us) s = runTokens ctx ts s >>= runTokens ctx us := by
  simp only [runTokens, List.foldlM_append]
  rfl

/-- A concatenation runs to a state exactly when the first list runs to some
state from which the second runs to it. -/
theorem runTokens_append_eq_ok {ctx : Context} {ts us : List Token} {s s' : ExecState} :
    runTokens ctx (ts ++ us) s = .ok s' ↔
      ∃ s₁, runTokens ctx ts s = .ok s₁ ∧ runTokens ctx us s₁ = .ok s' := by
  rw [runTokens_append, bind_eq_ok]

/-- Running a single token is one step. -/
theorem runTokens_singleton (ctx : Context) (t : Token) (s : ExecState) :
    runTokens ctx [t] s = step ctx t 0 s := by
  rw [runTokens_cons]
  cases step ctx t 0 s <;> rfl

private theorem ofByte_codeSeparator_table :
    ∀ n < 256, Opcode.ofByte (UInt8.ofNat n) = .codeSeparator → n = 0xab := by
  decide +kernel

/-- Only the byte `0xab` means `OP_CODESEPARATOR`. -/
theorem ofByte_eq_codeSeparator {b : UInt8} (h : Opcode.ofByte b = .codeSeparator) :
    b = 0xab := by
  have := ofByte_codeSeparator_table b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  have := this h
  exact UInt8.toNat_inj.mp (by simpa using this)

/-- Executing any opcode other than `OP_CODESEPARATOR` does not depend on the
byte offset after the token. -/
theorem execute_nextByte {ctx : Context} {data : List UInt8} (n m : Nat) {op : Opcode}
    (h : op ≠ .codeSeparator) (s : ExecState) :
    execute ctx data n op s = execute ctx data m op s := by
  cases op <;> first | rfl | exact absurd rfl h

/-- A step on a token other than `OP_CODESEPARATOR` does not depend on the
byte offset after the token. -/
theorem step_nextByte {ctx : Context} {t : Token} (n m : Nat) (h : t.opcode ≠ 0xab)
    (s : ExecState) : step ctx t n s = step ctx t m s := by
  have hop : Opcode.ofByte t.opcode ≠ .codeSeparator := fun e => h (ofByte_eq_codeSeparator e)
  have he := fun s' => execute_nextByte (ctx := ctx) (data := t.data) n m hop s'
  simp only [step, dispatch, he]

/-- Running encoded direct tokens without `OP_CODESEPARATOR`, followed by
more bytes, runs the tokens and then the remaining bytes. -/
theorem run_encodeTokens (ctx : Context) {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ t.opcode ≠ 0xab) (q : List UInt8)
    (s : ExecState) :
    run ctx (encodeTokens ts ++ q) s =
      match runTokens ctx ts s with
      | .ok s' => run ctx q s'
      | .error e => .error e := by
  induction ts generalizing s with
  | nil => simp [encodeTokens]
  | cons t ts ih =>
    obtain ⟨hd, hsep⟩ := h t (by simp)
    rw [encodeTokens_cons, List.cons_append, List.append_assoc,
      run_cons_of_read s (read_of_tokenIsDirect hd _), step_nextByte _ 0 hsep,
      runTokens_cons]
    cases step ctx t 0 s with
    | error e => rfl
    | ok s₁ => exact ih (fun u hu => h u (by simp [hu])) s₁

/-- In an executing tapscript branch, a step on a non-disabled token of at
most 520 bytes executes its opcode and then checks the stack size. -/
theorem step_tapscript_exec {ctx : Context} {t : Token} {n : Nat} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false) :
    step ctx t n s = execute ctx t.data n (Opcode.ofByte t.opcode) s >>= checkStackSize := by
  simp [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript,
    show ¬ 520 < t.data.length by omega, hdis, hexec, bind, Except.bind]

/-- In a skipped tapscript branch, a step on a token that is neither
conditional nor disabled and of at most 520 bytes only advances the opcode
position, given at most 1,000 stack elements. -/
theorem step_tapscript_skip {ctx : Context} {t : Token} {n : Nat} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = false)
    (hsize : t.data.length ≤ 520) (hcond : (Opcode.ofByte t.opcode).isConditional = false)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx t n s = .ok { s with opcodePosition := s.opcodePosition + 1 } := by
  simp [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript,
    show ¬ 520 < t.data.length by omega, hdis, hexec, hcond, bind, Except.bind,
    checkStackSize, show ¬ 1000 < s.stack.length + s.altStack.length by omega]

/-- The stack-size check passes on at most 1,000 elements and advances the
opcode position. -/
theorem checkStackSize_of_le {s : ExecState} (h : s.stack.length + s.altStack.length ≤ 1000) :
    checkStackSize s = .ok { s with opcodePosition := s.opcodePosition + 1 } := by
  simp [checkStackSize, show ¬ 1000 < s.stack.length + s.altStack.length by omega]

/-- A passed stack-size check only advances the opcode position, and the
checked state had at most 1,000 elements. -/
theorem checkStackSize_eq_ok {s s' : ExecState} (h : checkStackSize s = .ok s') :
    s' = { s with opcodePosition := s.opcodePosition + 1 } ∧
      s.stack.length + s.altStack.length ≤ 1000 := by
  unfold checkStackSize at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, by omega⟩

/-- A plain token is direct, so its payload is at most 75 bytes. -/
theorem tokenIsPlain_size {t : Token} (h : tokenIsPlain t = true) : t.data.length ≤ 75 := by
  simp only [tokenIsPlain, tokenIsDirect, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h
  rcases h.1.1.1.1 with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> simp_all

/-- In a skipped tapscript branch, a list of plain tokens leaves everything
but the opcode position unchanged, given at most 1,000 stack elements. -/
theorem runTokens_skip {ctx : Context} {ts : List Token} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hplain : ∀ t ∈ ts, tokenIsPlain t = true)
    (hexec : s.conditions.all id = false)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    runTokens ctx ts s = .ok { s with opcodePosition := s.opcodePosition + ts.length } := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have hp := hplain t (by simp)
    have hsize := tokenIsPlain_size hp
    simp only [tokenIsPlain, Bool.and_eq_true, Bool.not_eq_true'] at hp
    rw [runTokens_cons, step_tapscript_skip hv hexec (by omega) hp.1.1.2 hp.1.2 hroom]
    simp only [bind, Except.bind]
    rw [ih (s := { s with opcodePosition := s.opcodePosition + 1 })
      (fun u hu => hplain u (by simp [hu])) hexec hroom]
    simp only [List.length_cons]
    congr 2
    omega

/-- In an executing tapscript branch, `OP_IF` on a selector `[0x01]` or the
empty string pops it and opens a branch that executes exactly when the
selector is `[0x01]`. -/
theorem step_if_exec {ctx : Context} {n : Nat} {s : ExecState} {sel : List UInt8}
    {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hstack : s.stack = sel :: rest)
    (hsel : sel = [] ∨ sel = [1]) (hroom : rest.length + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x63) n s = .ok { s with stack := rest,
                                               conditions := castToBool sel :: s.conditions,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, hif]; rfl)]
  have hmin : ¬ (ctx.sigVersion = .tapscript ∧ sel ≠ [] ∧ sel ≠ [1]) := by
    rcases hsel with rfl | rfl <;> simp
  simp [opToken, hif, execute, conditional, hstack, hmin, bind, Except.bind, checkStackSize,
    show ¬ 1000 < rest.length + s.altStack.length by omega]

/-- In an executing tapscript branch, a successful `OP_IF` popped a selector
`[0x01]` or the empty string and opened a branch that executes exactly when
it was `[0x01]`. -/
theorem step_if_exec_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (opToken 0x63) n s = .ok s') :
    ∃ sel rest, s.stack = sel :: rest ∧ (sel = [] ∨ sel = [1]) ∧
      s' = { s with stack := rest, conditions := castToBool sel :: s.conditions,
                    opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, hif]; rfl)] at h
  rw [bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  simp only [opToken, hif, execute, conditional, Bool.false_eq_true, ite_true] at h₁
  split at h₁
  · cases h₁
  · rename_i top rest hs
    split at h₁
    · cases h₁
    · rename_i hmin
      cases h₁
      refine ⟨top, rest, hs, ?_, rfl⟩
      simp only [hv, true_and, not_and, not_not] at hmin
      by_cases h0 : top = []
      · exact .inl h0
      · exact .inr (hmin h0)

/-- In a skipped tapscript branch, `OP_IF` opens a skipped branch without
reading the stack. -/
theorem step_if_skip {ctx : Context} {n : Nat} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = false)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x63) n s = .ok { s with conditions := false :: s.conditions,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  simp [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript, opToken, hif,
    Opcode.isDisabled, Opcode.isConditional, hexec, conditional, bind, Except.bind,
    checkStackSize, show ¬ 1000 < s.stack.length + s.altStack.length by omega]

/-- In tapscript, `OP_ELSE` flips the innermost open branch, executing or
not. -/
theorem step_else {ctx : Context} {n : Nat} {s : ExecState} {c : Bool} {cs : List Bool}
    (hv : ctx.sigVersion = .tapscript) (hcond : s.conditions = c :: cs)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x67) n s = .ok { s with conditions := (!c) :: cs,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have he : Opcode.ofByte 0x67 = .opElse := rfl
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  unfold step dispatch
  simp only [countOpcode, hv, SigVersion.isPreTapscript, opToken, he, Opcode.isDisabled,
    Opcode.isConditional]
  cases hx : s.conditions.all id <;>
    simp [execute, conditional, hcond, bind, Except.bind, checkStackSize, hfit]

/-- In tapscript, `OP_ENDIF` closes the innermost open branch, executing or
not. -/
theorem step_endif {ctx : Context} {n : Nat} {s : ExecState} {c : Bool} {cs : List Bool}
    (hv : ctx.sigVersion = .tapscript) (hcond : s.conditions = c :: cs)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x68) n s = .ok { s with conditions := cs,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have he : Opcode.ofByte 0x68 = .endIf := rfl
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  unfold step dispatch
  simp only [countOpcode, hv, SigVersion.isPreTapscript, opToken, he, Opcode.isDisabled,
    Opcode.isConditional]
  cases hx : s.conditions.all id <;>
    simp [execute, conditional, hcond, bind, Except.bind, checkStackSize, hfit]

/-- In an executing tapscript branch, `OP_1` pushes `[0x01]`, given room for
one more element. -/
theorem step_one {ctx : Context} {n : Nat} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hroom : s.stack.length + 1 + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x51) n s = .ok { s with stack := [1] :: s.stack,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x51 = .pushNumber 1 := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, h1]; rfl)]
  have he : ScriptNum.encode 1 = [1] := by decide +kernel
  simp [opToken, h1, execute, push, he, bind, Except.bind, checkStackSize,
    show ¬ 1000 < s.stack.length + 1 + s.altStack.length by omega]

/-- In an executing tapscript branch, `OP_VERIFY` on a true top element pops
it. -/
theorem step_verify {ctx : Context} {n : Nat} {s : ExecState} {top : List UInt8}
    {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hstack : s.stack = top :: rest)
    (htrue : castToBool top = true) (hroom : rest.length + s.altStack.length ≤ 1000) :
    step ctx (opToken 0x69) n s = .ok { s with stack := rest,
                                               opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x69 = .verify := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, h1]; rfl)]
  simp [opToken, h1, execute, verifyTop, hstack, htrue, bind, Except.bind, checkStackSize,
    show ¬ 1000 < rest.length + s.altStack.length by omega]

/-- In an executing tapscript branch, a successful `OP_VERIFY` popped a true
top element. -/
theorem step_verify_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (opToken 0x69) n s = .ok s') :
    ∃ top rest, s.stack = top :: rest ∧ castToBool top = true ∧
      s' = { s with stack := rest, opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x69 = .verify := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, h1]; rfl),
    bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  simp only [opToken, h1, execute, verifyTop] at h₁
  split at h₁
  · cases h₁
  · rename_i top rest hs
    split at h₁
    · cases h₁; exact ⟨top, rest, hs, by assumption, rfl⟩
    · cases h₁

end LeanScript

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

/-- A tapscript execution context with BIP65 and BIP112 active: the setting
of every LeanScript run lemma. -/
def TapContext (ctx : Context) : Prop :=
  ctx.sigVersion = .tapscript ∧ ctx.flags.checkLockTimeVerify = true ∧
    ctx.flags.checkSequenceVerify = true

/-- A state from which a compiled fragment runs: in an executing branch, with
no `OP_CODESEPARATOR` executed. -/
def Ready (s : ExecState) : Prop := s.conditions.all id = true ∧ s.codeSeparator = none

/-- What a compiled fragment leaves untouched: the altstack, the open
conditionals, the code separator and the opcode count. -/
def Frame (s s' : ExecState) : Prop :=
  s'.altStack = s.altStack ∧ s'.conditions = s.conditions ∧
    s'.codeSeparator = s.codeSeparator ∧ s'.opCount = s.opCount

/-- The total byte length of witness items: what they contribute to the
initial tapscript validation weight, at least. -/
def weightOf (w : List (List UInt8)) : Nat := (w.map List.length).sum

/-- The weight of concatenated items is the sum of the weights. -/
theorem weightOf_append (w w' : List (List UInt8)) :
    weightOf (w ++ w') = weightOf w + weightOf w' := by
  simp [weightOf]

/-- The weight of a list with one more item adds its length. -/
theorem weightOf_cons (x : List UInt8) (w : List (List UInt8)) :
    weightOf (x :: w) = x.length + weightOf w := by
  simp [weightOf]

/-- `Frame` is reflexive. -/
theorem Frame.refl (s : ExecState) : Frame s s := ⟨rfl, rfl, rfl, rfl⟩

/-- `Frame` is transitive. -/
theorem Frame.trans {s₁ s₂ s₃ : ExecState} (h₁ : Frame s₁ s₂) (h₂ : Frame s₂ s₃) :
    Frame s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

/-- A state framed by a ready state is ready. -/
theorem Ready.of_frame {s s' : ExecState} (hs : Ready s) (h : Frame s s') : Ready s' :=
  ⟨h.2.1 ▸ hs.1, h.2.2.1 ▸ hs.2⟩

/-- A successful token run from at most 1,000 stack elements ends with at
most 1,000. -/
theorem runTokens_room {ctx : Context} {ts : List Token} {s s' : ExecState}
    (h : runTokens ctx ts s = .ok s') (hs : s.stack.length + s.altStack.length ≤ 1000) :
    s'.stack.length + s'.altStack.length ≤ 1000 := by
  induction ts generalizing s with
  | nil => cases h; exact hs
  | cons t ts ih =>
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    exact ih h₂ (step_stackCount_le h₁)

/-- In an executing tapscript branch, a successful `OP_1` pushed `[0x01]`. -/
theorem step_one_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (opToken 0x51) n s = .ok s') :
    s' = { s with stack := [1] :: s.stack, opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x51 = .pushNumber 1 := rfl
  rw [step_tapscript_exec hv hexec (by simp [opToken]) (by rw [opToken, h1]; rfl),
    bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  have he : ScriptNum.encode 1 = [1] := by decide +kernel
  simp only [opToken, h1, execute, push, he] at h₁
  cases h₁
  rfl

end LeanScript
