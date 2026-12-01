import LeanScript.Run
import BtcLean.Script.Ext

/-!
  # Running token lists under the extended interpreter

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  The extended counterpart of `Run.lean`, for proving program leaves
  (whole scripts) against `BtcLean.Script.Ext`. `xrunTokens` folds the
  extended step `xstep` over a token list, stopping at the first failure or
  as soon as an opcode halts the script with success, exactly as the
  extended loop `xrun` does; `xrun_encodeTokens` shows that running the
  encoded bytes of direct tokens without `OP_CODESEPARATOR` is running the
  tokens, then the rest of the script. `xExecuteWitnessScript_eq_ok_iff`
  reads a successful leaf execution off the token run: the size limits, a
  successful run, and either a halt or a single true element with every
  conditional closed.

  `xstep_plain` is the step on a token the table leaves to the consensus
  interpreter, in an executing tapscript branch: the consensus `execute`
  of its opcode followed by the stack-size check. Program-leaf proofs
  evaluate it with the interpreter's definitions for the concrete opcode.

  Checked claims:
  * `xrunTokens_append`: running a concatenation runs its parts in
    sequence.
  * `xrun_encodeTokens`: running encoded direct tokens followed by more
    bytes is running the tokens, then the rest.
  * `xExecuteWitnessScript_eq_ok_iff`: a tapscript leaf of direct tokens
    whose bytes pass the extended pre-scan returns a log exactly when the
    initial stack fits the limits and the token run ends halted with that
    log, or with every conditional closed and one true element, with that
    log.
  * `xscan_encodeTokens`: direct tokens with no undefined `OP_SUCCESSx`
    opcode pass the extended pre-scan.
  * `xstep_plain`: an inactive, non-disabled token of at most 520 bytes in
    an executing tapscript branch executes its opcode, then checks the
    stack size.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext

/-- Run a list of tokens with the extended step, stopping at the first
failure or halt. -/
def xrunTokens (ops : ExtOpcodes) (v : TxView) (ctx : Context) :
    List Token → XState → Except ExtError XState
  | [], s => .ok s
  | t :: ts, s =>
    match xstep ops v ctx t 0 s with
    | .error e => .error e
    | .ok s' => if s'.halted then .ok s' else xrunTokens ops v ctx ts s'

variable {ops : ExtOpcodes} {v : TxView} {ctx : Context}

/-- Running no tokens returns the state. -/
@[simp] theorem xrunTokens_nil (s : XState) : xrunTokens ops v ctx [] s = .ok s := rfl

/-- Running a token list steps its head, then (unless it halted) runs the
rest. -/
theorem xrunTokens_cons (t : Token) (ts : List Token) (s : XState) :
    xrunTokens ops v ctx (t :: ts) s =
      match xstep ops v ctx t 0 s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else xrunTokens ops v ctx ts s' := rfl

/-- Running a concatenation from a state that has not halted runs the first
list, then (unless it halted) the second. -/
theorem xrunTokens_append (ts us : List Token) {s : XState} (hs : s.halted = false) :
    xrunTokens ops v ctx (ts ++ us) s =
      match xrunTokens ops v ctx ts s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else xrunTokens ops v ctx us s' := by
  induction ts generalizing s with
  | nil => simp [hs]
  | cons t ts ih =>
    simp only [List.cons_append, xrunTokens_cons]
    cases xstep ops v ctx t 0 s with
    | error e => rfl
    | ok s' =>
      dsimp only
      by_cases h : s'.halted = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ite_false]
        exact ih (by simpa using h)

private theorem xrun_cons_of_read {op : UInt8} {tail after : List UInt8} {token : Token}
    (s : XState) (h : Token.read op tail = some (token, after)) :
    xrun ops v ctx (op :: tail) s =
      match xstep ops v ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => if next.halted then .ok next else xrun ops v ctx after next := by
  rw [xrun]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- Running encoded direct tokens without `OP_CODESEPARATOR`, followed by
more bytes, from a state that has not halted, runs the tokens and then
(unless an opcode halted) the remaining bytes. -/
theorem xrun_encodeTokens {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ t.opcode ≠ 0xab) (q : List UInt8) {s : XState}
    (hs : s.halted = false) :
    xrun ops v ctx (encodeTokens ts ++ q) s =
      match xrunTokens ops v ctx ts s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else xrun ops v ctx q s' := by
  induction ts generalizing s with
  | nil => simp [encodeTokens, hs]
  | cons t ts ih =>
    obtain ⟨hd, hsep⟩ := h t (by simp)
    rw [encodeTokens_cons, List.cons_append, List.append_assoc,
      xrun_cons_of_read s (read_of_tokenIsDirect hd _), xstep_nextByte _ 0 hsep,
      xrunTokens_cons]
    cases xstep ops v ctx t 0 s with
    | error e => rfl
    | ok s₁ =>
      dsimp only
      by_cases hh : s₁.halted = true
      · simp [hh]
      · simp only [hh, Bool.false_eq_true, ite_false]
        exact ih (fun u hu => h u (by simp [hu])) (by simpa using hh)

/-- A tapscript leaf whose bytes are direct tokens without
`OP_CODESEPARATOR` and pass the extended pre-scan returns a log exactly when
the initial stack has at most 1,000 elements of at most 520 bytes each and
the token run from the initial state either halts with that log or ends
with every conditional closed and a single true element, with that log. -/
theorem xExecuteWitnessScript_eq_ok_iff {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ t.opcode ≠ 0xab)
    (hscan : xscan ops (encodeTokens ts) = .exhausted) (flags : Flags)
    (checker : SignatureChecker) (weight : Int) (stack : List (List UInt8))
    (log : List CcvEvent) :
    xExecuteWitnessScript ops v flags .tapscript checker weight (encodeTokens ts) stack =
        .ok log ↔
      stack.length ≤ 1000 ∧ (∀ e ∈ stack, e.length ≤ 520) ∧
      ∃ s, xrunTokens ops v ⟨flags, .tapscript, checker, encodeTokens ts⟩ ts
          (XState.initial stack weight v.amount) = .ok s ∧ s.log = log ∧
        (s.halted = true ∨
          (s.halted = false ∧ s.core.conditions = [] ∧
            ∃ top, s.core.stack = [top] ∧ castToBool top = true)) := by
  have hrun := xrun_encodeTokens (ops := ops) (v := v)
    (ctx := ⟨flags, .tapscript, checker, encodeTokens ts⟩) h []
    (s := XState.initial stack weight v.amount) rfl
  rw [List.append_nil] at hrun
  have hnil : ∀ s : XState, xrun ops v ⟨flags, .tapscript, checker, encodeTokens ts⟩ [] s =
      if s.core.conditions.isEmpty then .ok s else .error (scriptError .unbalancedConditional) :=
    fun s => by rw [xrun]
  unfold xExecuteWitnessScript xevalState
  simp only [hscan, reduceCtorEq, and_false, ite_false, SigVersion.isPreTapscript,
    Bool.false_and, true_and, hrun]
  generalize xrunTokens ops v ⟨flags, .tapscript, checker, encodeTokens ts⟩ ts
    (XState.initial stack weight v.amount) = r
  constructor
  · intro hok
    split_ifs at hok with hlen hbig
    refine ⟨by omega, fun e he => ?_, ?_⟩
    · by_contra hc
      exact hbig (List.any_eq_true.mpr ⟨e, he, by simp; omega⟩)
    · rcases r with e | s
      · cases hok
      · refine ⟨s, rfl, ?_⟩
        dsimp only at hok
        by_cases hh : s.halted = true
        · simp only [hh, ite_true, Except.ok.injEq] at hok
          exact ⟨hok, .inl hh⟩
        · have hh' : s.halted = false := by simpa using hh
          simp only [hh', Bool.false_eq_true, ite_false, hnil] at hok
          split_ifs at hok with hc
          · simp only [hh', Bool.false_eq_true, ite_false] at hok
            rcases hs : s.core.stack with _ | ⟨top, _ | ⟨y, ys⟩⟩ <;> rw [hs] at hok
            · cases hok
            · dsimp only at hok
              split_ifs at hok with ht
              exact ⟨(Except.ok.inj hok), .inr ⟨hh', List.isEmpty_iff.mp hc, top, rfl, ht⟩⟩
            · cases hok
  · rintro ⟨hlen, hall, s, rfl, rfl, hfin⟩
    have hbig : ¬ (stack.any fun element => decide (520 < element.length)) = true := by
      intro hb
      obtain ⟨e, he, hlt⟩ := List.any_eq_true.mp hb
      have := hall e he
      simp at hlt; omega
    simp only [show ¬ 1000 < stack.length by omega, hbig, ite_false]
    rcases hfin with hh | ⟨hh, hc, top, hs, ht⟩
    · simp [hh]
    · simp [hh, hnil, hc, hs, ht]

/-- In an executing tapscript branch, a step on a token the table leaves
inactive, not disabled and of at most 520 bytes executes its opcode with
the consensus `execute`, fails if more than 1,000 elements result, and
otherwise advances the opcode position, keeping the residual, log and halt
flag. -/
theorem xstep_plain {t : Token} {n : Nat} {s : XState}
    (hact : ops.active ctx.sigVersion t.opcode = Option.none) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hsize : t.data.length ≤ 520)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false) :
    xstep ops v ctx t n s =
      match execute ctx t.data n (Opcode.ofByte t.opcode) s.core with
      | .error e => .error (scriptError e)
      | .ok x =>
        if 1000 < x.stack.length + x.altStack.length then .error (scriptError .stackSize)
        else .ok { s with core := { x with opcodePosition := x.opcodePosition + 1 } } := by
  rw [xstep_core v n s hact, step_tapscript_exec hv hexec hsize hdis]
  cases execute ctx t.data n (Opcode.ofByte t.opcode) s.core with
  | error e => rfl
  | ok x =>
    simp only [bind, Except.bind, checkStackSize]
    split <;> rfl

/-- A list of direct tokens none of whose opcodes is an `OP_SUCCESSx` byte
the table leaves undefined passes the extended pre-scan. -/
theorem xscan_encodeTokens {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ stillOpSuccess ops t.opcode = false) :
    xscan ops (encodeTokens ts) = .exhausted := by
  induction ts with
  | nil => simp [encodeTokens, xscan, scanWith]
  | cons t ts ih =>
    obtain ⟨hd, hs⟩ := h t (by simp)
    rw [encodeTokens_cons, xscan, scanWith]
    simp only [hs, Bool.false_eq_true, ite_false]
    split
    · rename_i hr; rw [read_of_tokenIsDirect hd] at hr; cases hr
    · rename_i t' rest hr
      rw [read_of_tokenIsDirect hd] at hr
      cases hr
      exact ih fun u hu => h u (by simp [hu])

end LeanScript
