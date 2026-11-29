import BtcVerified.Script.Interpreter.Eval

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
-/

namespace BtcVerified.Script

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

end Interpreter

end BtcVerified.Script
