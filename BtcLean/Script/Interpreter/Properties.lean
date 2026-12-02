import BtcLean.Script.Interpreter.Eval

/-!
  # Basic properties of script evaluation

  Checked claims:
  * `eval_nil`: the empty script returns its input stack.
  * `eval_of_length_gt`: a legacy or witness v0 script longer than 10,000
    bytes fails with `scriptSize`.
  * `eval_congr_checker`: evaluation depends on the checker only through its
    answers.
  * `run_stackCount_le`, `eval_stackCount_le`: on success the final stack has
    at most 1,000 elements when the input stack does; every state reached
    after a step has at most 1,000 elements on its stack and altstack.
  * `step_push`: in an executing branch a push token of at most 520 bytes
    appends exactly its payload.
  * `eval_directPush`: a direct push script returns its payload on top of the
    input stack.
  * `eval_dup_drop`: `OP_DUP OP_DROP` returns a non-empty input stack
    unchanged.
  * `step_nextByte`: a step on any token other than `OP_CODESEPARATOR` does
    not depend on the byte offset after it.
  * `step_tapscript_exec`, `step_tapscript_skip`, `step_of_execute`,
    `step_ok_inv`: one tapscript step in an executing branch is the opcode
    followed by the stack-size check; in a skipped branch an ordinary token
    only advances the opcode position.
  * `step_if_exec`, `step_if_exec_inv`, `step_if_skip`, `step_else`,
    `step_endif`, `step_one`, `step_one_inv`, `step_verify`,
    `step_verify_inv`: the tapscript conditional, `OP_1` and `OP_VERIFY`
    steps, including MINIMALIF.
  * `checkSignature_tapscript`: a tapscript signature check with no executed
    `OP_CODESEPARATOR` on a 32-byte key: an empty signature is a miss; a
    non-empty one costs 50 weight, fails when the budget goes negative, and
    otherwise fails unless the Schnorr check passes.
  * `readNumber_encode`: a number below `2 ^ 31` reads back from its
    encoding.
-/

namespace BtcLean.Script

namespace Interpreter

open Serialize

/-- Reading a token from bytes with more bytes appended reads the same token
and leaves the appended bytes after the old remainder. -/
theorem Token.read_append {op : UInt8} {tail rest extra : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) :
    Token.read op (tail ++ extra) = some (t, rest ++ extra) := by
  unfold Token.read at h ⊢
  cases hf : decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨field, body⟩ := pair
    have input := decodeBitVecLE_canonical _ _ _ _ hf
    have hf' : decodeBitVecLE (Token.lengthFieldSize op) (tail ++ extra) =
        some (field, body ++ extra) := by
      rw [input, List.append_assoc, decodeBitVecLE_encodeBitVecLE]
    rw [hf] at h
    rw [hf']
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    generalize (Token.directPushLength op).getD field.toNat = n at h ⊢
    by_cases hn : n ≤ body.length
    · rw [ite_eq_left (by simp [hn])] at h
      rw [ite_eq_left (by simp; omega)]
      cases h
      rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
      rfl
    · rw [ite_eq_right (by simp; omega)] at h
      cases h

/-- Running out of script succeeds with the current state exactly when no
conditional is open. -/
theorem run_nil (ctx : Context) (s : ExecState) :
    run ctx [] s = if s.conditions.isEmpty then .ok s else .error .unbalancedConditional := by
  rw [run]

/-- When the next token reads successfully, running steps on it and
continues with the bytes after it. -/
theorem run_cons_of_read {ctx : Context} {op : UInt8} {tail after : List UInt8}
    {token : Token} (s : ExecState) (h : Token.read op tail = some (token, after)) :
    run ctx (op :: tail) s =
      match step ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => run ctx after next := by
  rw [run]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- A truncated token fails with `badOpcode`. -/
theorem run_cons_of_read_none {ctx : Context} {op : UInt8} {tail : List UInt8}
    (s : ExecState) (h : Token.read op tail = none) :
    run ctx (op :: tail) s = .error .badOpcode := by
  rw [run]
  split
  · rfl
  · simp_all

/-- A step that succeeds leaves at most 1,000 elements on the stack and
altstack together. -/
theorem step_stackCount_le {ctx : Context} {token : Token} {nextByte : Nat}
    {s s' : ExecState} (h : step ctx token nextByte s = .ok s') :
    s'.stack.length + s'.altStack.length ≤ 1000 := by
  unfold step at h
  cases hd : dispatch ctx token nextByte s with
  | error e => rw [hd] at h; cases h
  | ok s1 =>
    simp only [hd] at h
    change checkStackSize s1 = .ok s' at h
    unfold checkStackSize at h
    split at h
    · cases h
    · cases h
      simp only
      omega

/-- A successful run from a state with at most 1,000 elements on the stack
and altstack together ends in such a state. -/
theorem run_stackCount_le {ctx : Context} {rest : List UInt8} {s s' : ExecState}
    (hs : s.stack.length + s.altStack.length ≤ 1000) (h : run ctx rest s = .ok s') :
    s'.stack.length + s'.altStack.length ≤ 1000 := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil =>
      rw [run_nil] at h
      split at h
      · cases h; exact hs
      · cases h
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => rw [run_cons_of_read_none s hr] at h; cases h
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [run_cons_of_read s hr] at h
        cases hstep : step ctx token (ctx.script.length - after.length) s with
        | error e => rw [hstep] at h; cases h
        | ok next =>
          rw [hstep] at h
          exact ih after.length (hn ▸ Token.read_progress hr)
            (step_stackCount_le hstep) h rfl

/-- The empty script returns its input stack. -/
theorem eval_nil (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (stack : List (List UInt8)) :
    eval flags sigVersion checker validationWeight [] stack = .ok stack := by
  simp [eval, evalState, run_nil, ExecState.initial]
  rfl

/-- A legacy or witness v0 script longer than 10,000 bytes fails with
`scriptSize`, whatever the stack. -/
theorem eval_of_length_gt {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    (stack : List (List UInt8)) (hv : sigVersion.isPreTapscript = true)
    (hl : 10000 < script.length) :
    eval flags sigVersion checker validationWeight script stack = .error .scriptSize := by
  simp [eval, evalState, hv, hl]
  rfl

/-- On success, a script run on at most 1,000 stack elements leaves at most
1,000. -/
theorem eval_stackCount_le {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack final : List (List UInt8)} (hs : stack.length ≤ 1000)
    (h : eval flags sigVersion checker validationWeight script stack = .ok final) :
    final.length ≤ 1000 := by
  unfold eval at h
  cases he : evalState flags sigVersion checker validationWeight script stack with
  | error e => rw [he] at h; cases h
  | ok s' =>
    rw [he] at h
    cases h
    unfold evalState at he
    split at he
    · cases he
    · have := run_stackCount_le (s := ExecState.initial stack validationWeight)
        (by simpa [ExecState.initial] using hs) he
      change s'.stack.length ≤ 1000
      omega

/-- Two checkers that give the same answer to every query give the same
evaluation of every script on every stack. -/
theorem eval_congr_checker {c₁ c₂ : SignatureChecker}
    (hEcdsa : ∀ sig pubkey code sigVersion,
      c₁.checkEcdsa sig pubkey code sigVersion = c₂.checkEcdsa sig pubkey code sigVersion)
    (hSchnorr : ∀ sig pubkey position,
      c₁.checkSchnorr sig pubkey position = c₂.checkSchnorr sig pubkey position)
    (hLockTime : ∀ n, c₁.checkLockTime n = c₂.checkLockTime n)
    (hSequence : ∀ n, c₁.checkSequence n = c₂.checkSequence n)
    (flags : Flags) (sigVersion : SigVersion) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) :
    eval flags sigVersion c₁ validationWeight script stack =
      eval flags sigVersion c₂ validationWeight script stack := by
  have : c₁ = c₂ := by
    cases c₁; cases c₂
    simp only [SignatureChecker.mk.injEq]
    exact ⟨funext fun a => funext fun b => funext fun c => funext fun d => hEcdsa a b c d,
      funext fun a => funext fun b => funext fun c => hSchnorr a b c,
      funext hLockTime, funext hSequence⟩
  rw [this]

/-- A byte at most `0x4e` (`OP_PUSHDATA4`) is a data push. -/
theorem Opcode.ofByte_of_le {byte : UInt8} (h : byte.toNat ≤ 0x4e) :
    Opcode.ofByte byte = .pushData := by
  simp [Opcode.ofByte, h]

/-- In an executing branch, a push token of at most 520 bytes on a state with
fewer than 1,000 elements appends exactly its payload to the stack and moves
to the next opcode position. -/
theorem step_push {ctx : Context} {token : Token} {nextByte : Nat} {s : ExecState}
    (hop : token.opcode.toNat ≤ 0x4e) (hsize : token.data.length ≤ 520)
    (hexec : s.conditions.all id = true)
    (hroom : s.stack.length + s.altStack.length < 1000) :
    step ctx token nextByte s =
      .ok { s with stack := token.data :: s.stack, opcodePosition := s.opcodePosition + 1 } := by
  have hcount : countOpcode ctx token.opcode s = .ok s := by
    simp [countOpcode, show ¬ 0x60 < token.opcode.toNat by omega]
  have hfit : ¬ 1000 < s.stack.length + 1 + s.altStack.length := by omega
  simp [step, dispatch, show ¬ 520 < token.data.length by omega, hcount,
    Opcode.ofByte_of_le hop, Opcode.isDisabled, hexec, execute, push, bind, Except.bind,
    checkStackSize, hfit]

/-- A direct push script (`0x01..0x4b` followed by that many bytes, or
`OP_0`) on fewer than 1,000 elements returns the payload on top of the input
stack. -/
theorem eval_directPush {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {data : List UInt8}
    {stack : List (List UInt8)} (hdata : data.length ≤ 75) (hstack : stack.length < 1000) :
    eval flags sigVersion checker validationWeight (UInt8.ofNat data.length :: data) stack =
      .ok (data :: stack) := by
  have hop : (UInt8.ofNat data.length).toNat = data.length := by
    simp; omega
  have hread : Token.read (UInt8.ofNat data.length) data =
      some (⟨UInt8.ofNat data.length, data⟩, []) := by
    have hfield : Token.lengthFieldSize (UInt8.ofNat data.length) = 0 := by
      have ne (x : UInt8) (hx : 75 < x.toNat) : UInt8.ofNat data.length ≠ x := by
        intro h; rw [← h, hop] at hx; omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)]
    obtain ⟨v, hv⟩ := decodeBitVecLE_of_le_length
      (Token.lengthFieldSize (UInt8.ofNat data.length)) data (by rw [hfield]; omega)
    unfold Token.read
    rw [hv]
    simp [hfield, Token.directPushLength, hop, hdata]
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ hread,
    step_push (by simp only; omega) (by simp only; omega) rfl
      (by simp [ExecState.initial]; omega)]
  simp [run_nil, ExecState.initial, Except.map]

/-- `OP_DUP OP_DROP` returns a non-empty stack of fewer than 1,000 elements
unchanged, under every flag set, signature version and checker. -/
theorem eval_dup_drop (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (top : List UInt8) (stack : List (List UInt8))
    (hroom : stack.length + 1 < 1000) :
    eval flags sigVersion checker validationWeight [0x76, 0x75] (top :: stack) =
      .ok (top :: stack) := by
  have hdup : Token.read 0x76 [0x75] = some (⟨0x76, []⟩, [0x75]) := rfl
  have hdrop : Token.read 0x75 [] = some (⟨0x75, []⟩, []) := rfl
  have hfit : ¬ 1000 < stack.length + 1 + 1 := by omega
  have hfit' : ¬ 1000 < stack.length + 1 := by omega
  have hopDup : Opcode.ofByte 0x76 = .dup := rfl
  have hopDrop : Opcode.ofByte 0x75 = .drop := rfl
  cases sigVersion <;>
    simp [eval, evalState, run_cons_of_read _ hdup, run_cons_of_read _ hdrop, step, dispatch,
      countOpcode, SigVersion.isPreTapscript, hopDup, hopDrop, Opcode.isDisabled, execute,
      applyShuffle, shuffle, ExecState.initial, bind, Except.bind, checkStackSize, hfit, hfit',
      run_nil, Except.map]

/-! ## Tapscript steps

One equation per opcode for an executing (or skipped) tapscript branch,
the facts a compiler proved against this interpreter builds on. -/

/-- A successful bind: the first computation succeeded and the continuation
succeeded on its value. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} :
    x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [bind, Except.bind]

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

/-- In an executing tapscript branch, `OP_IF` on a selector `[0x01]` or the
empty string pops it and opens a branch that executes exactly when the
selector is `[0x01]`. -/
theorem step_if_exec {ctx : Context} {n : Nat} {s : ExecState} {sel : List UInt8}
    {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hstack : s.stack = sel :: rest)
    (hsel : sel = [] ∨ sel = [1]) (hroom : rest.length + s.altStack.length ≤ 1000) :
    step ctx ⟨0x63, []⟩ n s =
      .ok { s with stack := rest,
                   conditions := castToBool sel :: s.conditions,
                   opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [hif]; rfl)]
  have hmin : ¬ (ctx.sigVersion = .tapscript ∧ sel ≠ [] ∧ sel ≠ [1]) := by
    rcases hsel with rfl | rfl <;> simp
  simp [hif, execute, conditional, hstack, hmin, bind, Except.bind, checkStackSize,
    show ¬ 1000 < rest.length + s.altStack.length by omega]

/-- In an executing tapscript branch, a successful `OP_IF` popped a selector
`[0x01]` or the empty string and opened a branch that executes exactly when
it was `[0x01]`. -/
theorem step_if_exec_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (⟨0x63, []⟩ : Token) n s = .ok s') :
    ∃ sel rest, s.stack = sel :: rest ∧ (sel = [] ∨ sel = [1]) ∧
      s' = { s with stack := rest, conditions := castToBool sel :: s.conditions,
                    opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [hif]; rfl)] at h
  rw [bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  simp only [hif, execute, conditional, Bool.false_eq_true, ite_true] at h₁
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
    step ctx ⟨0x63, []⟩ n s =
      .ok { s with conditions := false :: s.conditions,
                   opcodePosition := s.opcodePosition + 1 } := by
  have hif : Opcode.ofByte 0x63 = .opIf false := rfl
  simp [step, dispatch, countOpcode, hv, SigVersion.isPreTapscript, hif,
    Opcode.isDisabled, Opcode.isConditional, hexec, conditional, bind, Except.bind,
    checkStackSize, show ¬ 1000 < s.stack.length + s.altStack.length by omega]

/-- In tapscript, `OP_ELSE` flips the innermost open branch, executing or
not. -/
theorem step_else {ctx : Context} {n : Nat} {s : ExecState} {c : Bool} {cs : List Bool}
    (hv : ctx.sigVersion = .tapscript) (hcond : s.conditions = c :: cs)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx ⟨0x67, []⟩ n s =
      .ok { s with conditions := (!c) :: cs,
                   opcodePosition := s.opcodePosition + 1 } := by
  have he : Opcode.ofByte 0x67 = .opElse := rfl
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  unfold step dispatch
  simp only [countOpcode, hv, SigVersion.isPreTapscript, he, Opcode.isDisabled,
    Opcode.isConditional]
  cases hx : s.conditions.all id <;>
    simp [execute, conditional, hcond, bind, Except.bind, checkStackSize, hfit]

/-- In tapscript, `OP_ENDIF` closes the innermost open branch, executing or
not. -/
theorem step_endif {ctx : Context} {n : Nat} {s : ExecState} {c : Bool} {cs : List Bool}
    (hv : ctx.sigVersion = .tapscript) (hcond : s.conditions = c :: cs)
    (hroom : s.stack.length + s.altStack.length ≤ 1000) :
    step ctx ⟨0x68, []⟩ n s =
      .ok { s with conditions := cs,
                   opcodePosition := s.opcodePosition + 1 } := by
  have he : Opcode.ofByte 0x68 = .endIf := rfl
  have hfit : ¬ 1000 < s.stack.length + s.altStack.length := by omega
  unfold step dispatch
  simp only [countOpcode, hv, SigVersion.isPreTapscript, he, Opcode.isDisabled,
    Opcode.isConditional]
  cases hx : s.conditions.all id <;>
    simp [execute, conditional, hcond, bind, Except.bind, checkStackSize, hfit]

/-- In an executing tapscript branch, `OP_1` pushes `[0x01]`, given room for
one more element. -/
theorem step_one {ctx : Context} {n : Nat} {s : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hroom : s.stack.length + 1 + s.altStack.length ≤ 1000) :
    step ctx ⟨0x51, []⟩ n s =
      .ok { s with stack := [1] :: s.stack,
                   opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x51 = .pushNumber 1 := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [h1]; rfl)]
  have he : ScriptNum.encode 1 = [1] := by decide +kernel
  simp [h1, execute, push, he, bind, Except.bind, checkStackSize,
    show ¬ 1000 < s.stack.length + 1 + s.altStack.length by omega]

/-- In an executing tapscript branch, `OP_VERIFY` on a true top element pops
it. -/
theorem step_verify {ctx : Context} {n : Nat} {s : ExecState} {top : List UInt8}
    {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hstack : s.stack = top :: rest)
    (htrue : castToBool top = true) (hroom : rest.length + s.altStack.length ≤ 1000) :
    step ctx ⟨0x69, []⟩ n s =
      .ok { s with stack := rest,
                   opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x69 = .verify := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [h1]; rfl)]
  simp [h1, execute, verifyTop, hstack, htrue, bind, Except.bind, checkStackSize,
    show ¬ 1000 < rest.length + s.altStack.length by omega]

/-- In an executing tapscript branch, a successful `OP_VERIFY` popped a true
top element. -/
theorem step_verify_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (⟨0x69, []⟩ : Token) n s = .ok s') :
    ∃ top rest, s.stack = top :: rest ∧ castToBool top = true ∧
      s' = { s with stack := rest, opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x69 = .verify := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [h1]; rfl),
    bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  simp only [h1, execute, verifyTop] at h₁
  split at h₁
  · cases h₁
  · rename_i top rest hs
    split at h₁
    · cases h₁; exact ⟨top, rest, hs, by assumption, rfl⟩
    · cases h₁

/-- In an executing tapscript branch, a successful `OP_1` pushed `[0x01]`. -/
theorem step_one_inv {ctx : Context} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (h : step ctx (⟨0x51, []⟩ : Token) n s = .ok s') :
    s' = { s with stack := [1] :: s.stack, opcodePosition := s.opcodePosition + 1 } := by
  have h1 : Opcode.ofByte 0x51 = .pushNumber 1 := rfl
  rw [step_tapscript_exec hv hexec (by simp) (by rw [h1]; rfl),
    bind_eq_ok] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  obtain ⟨rfl, -⟩ := checkStackSize_eq_ok h₂
  have he : ScriptNum.encode 1 = [1] := by decide +kernel
  simp only [h1, execute, push, he] at h₁
  cases h₁
  rfl

/-- In an executing tapscript branch, a step on a non-disabled token of at
most 520 bytes whose opcode executes to a state is the stack-size check on
that state. -/
theorem step_of_execute {ctx : Context} {t : Token} {n : Nat} {s s₁ : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok s₁) :
    step ctx t n s = checkStackSize s₁ := by
  rw [step_tapscript_exec hv hexec hsize hdis, hx]
  rfl

/-- In an executing tapscript branch, a step whose opcode fails fails. -/
theorem step_of_execute_error {ctx : Context} {t : Token} {n : Nat} {s : ExecState}
    {e : ScriptError} (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s = .error e) :
    step ctx t n s = .error e := by
  rw [step_tapscript_exec hv hexec hsize hdis, hx]
  rfl

/-- A number below `2 ^ 31` reads back from its minimal encoding as a
four-byte operand. -/
theorem readNumber_encode {n : Int} (h : |n| < 2 ^ 31) :
    readNumber (ScriptNum.encode n) = .ok n := by
  have hl : (ScriptNum.encode n).length ≤ 4 := ScriptNum.encode_length_le (by simpa using h)
  simp [readNumber, ScriptNum.read_encode false hl]

/-- A tapscript signature check with no executed `OP_CODESEPARATOR` on a
32-byte key: an empty signature is a miss; a non-empty one costs 50 weight,
fails when the budget goes negative, and otherwise fails with the error the
Schnorr check (at position `0xFFFFFFFF`) reports, or is a hit when that check
passes. -/
theorem checkSignature_tapscript {ctx : Context} {s : ExecState} {sig key : List UInt8}
    (hv : ctx.sigVersion = .tapscript) (hcs : s.codeSeparator = none) (hkey : key.length = 32) :
    checkSignature ctx s sig key =
      if sig = [] then .ok (false, s)
      else if s.validationWeight - 50 < 0 then .error .tapscriptValidationWeight
      else match ctx.checker.checkSchnorr sig key 0xFFFFFFFF with
        | .ok () => .ok (true, { s with validationWeight := s.validationWeight - 50 })
        | .error e => .error e := by
  have hkne : key.isEmpty = false := by
    cases key with
    | nil => simp at hkey
    | cons _ _ => rfl
  unfold checkSignature
  rw [hv]
  by_cases hs : sig = []
  · subst hs
    simp [hkne]
  · have hsne : sig.isEmpty = false := by
      cases sig with
      | nil => exact absurd rfl hs
      | cons _ _ => rfl
    by_cases hw : s.validationWeight - 50 < 0
    · simp [hs, hsne, hw]
    · simp only [hsne, Bool.not_false, ite_true, Bool.true_and, hw, decide_false,
        Bool.false_eq_true, ite_false, hkne, hkey, hs]
      simp only [codeSeparatorPosition, hcs, Option.bind_none, Option.getD_none]
      cases ctx.checker.checkSchnorr sig key 0xFFFFFFFF <;> rfl

/-- In an executing tapscript branch, a successful step on a non-disabled
token of at most 520 bytes executed its opcode to a state with at most 1,000
elements and advanced the opcode position. -/
theorem step_eq_ok_tapscript {ctx : Context} {t : Token} {n : Nat} {s s' : ExecState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (h : step ctx t n s = .ok s') :
    ∃ x, execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok x ∧
      s' = { x with opcodePosition := x.opcodePosition + 1 } ∧
      x.stack.length + x.altStack.length ≤ 1000 := by
  rw [step_tapscript_exec hv hexec hsize hdis, bind_eq_ok] at h
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨rfl, hroom⟩ := checkStackSize_eq_ok hc
  exact ⟨x, hx, rfl, hroom⟩

/-- `step_eq_ok_tapscript` with the successful step first, so that the state
is read off it. -/
theorem step_ok_inv {ctx : Context} {t : Token} {n : Nat} {s s' : ExecState}
    (h : step ctx t n s = .ok s') (hv : ctx.sigVersion = .tapscript)
    (hexec : s.conditions.all id = true) (hsize : t.data.length ≤ 520)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false) :
    ∃ x, execute ctx t.data n (Opcode.ofByte t.opcode) s = .ok x ∧
      s' = { x with opcodePosition := x.opcodePosition + 1 } ∧
      x.stack.length + x.altStack.length ≤ 1000 :=
  step_eq_ok_tapscript hv hexec hsize hdis h

end Interpreter

end BtcLean.Script
