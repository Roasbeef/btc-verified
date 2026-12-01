import BtcLean.Script.Interpreter.Skip
import LeanScript.Tokens

/-!
  # Running token lists

  The compiler's correctness is proved one token at a time. `runTokens`
  folds the interpreter's own `step` over a token list; `run_encodeTokens`
  shows that running the encoded bytes is running the tokens and then the
  rest of the script, for tokens in the forms the compiler emits and with no
  `OP_CODESEPARATOR` (whose effect is the only one that depends on the byte
  offset). The single-step facts about the interpreter it builds on live
  with the interpreter, in `BtcLean.Script.Interpreter.Properties`
  (`step_tapscript_exec`, `step_tapscript_skip`, `step_if_exec`,
  `step_else`, `step_endif`, `step_one`, `step_verify` and their inverses):
  those, with `run_encodeTokens` and `runTokens_skip` here, are what an
  extended (for example covenant-aware) interpreter must re-supply for the
  combinators' proofs to carry over.

  Checked claims:
  * `run_encodeTokens`: running encoded direct tokens followed by more bytes
    is running the tokens, then the rest.
  * `runTokens_append`, `runTokens_append_eq_ok`: running a concatenation
    is running its parts in sequence.
  * `runTokens_skip`: in a skipped tapscript branch, ordinary tokens leave
    everything but the opcode position unchanged.
  * `runTokens_room`: a successful run keeps at most 1,000 elements.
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

end LeanScript
