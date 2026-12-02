import LeanScript.XRun

/-!
  # Step equations of the extended interpreter, opcode by opcode

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  For each opcode a program leaf of layer (c) uses, the extended step on
  its token in an executing tapscript branch, as an equation whose right
  side is a match on the stack: the same equation gives the post-state when
  the stack shape is known (completeness) and, by case analysis, the shape
  a successful step implies (soundness). `xfinish` is the stack-size check
  that ends every consensus step, applied to the opcode's result; `xok s
  stack alt` is a plain step's success with a new stack and altstack.

  Checked claims (each an equation for `xstep` on the opcode's token, in an
  executing tapscript branch):
  * `xstep_pushData`, `xstep_pushNumber`: pushes.
  * `xstep_shuffle`: the stack rearrangements (`OP_DUP`, `OP_DROP`,
    `OP_2DROP`, `OP_OVER`, `OP_SWAP`, `OP_ROT`, `OP_2SWAP`, `OP_TUCK`, …).
  * `xstep_toAltStack`, `xstep_fromAltStack`, `xstep_pick`, `xstep_roll`,
    `xstep_size`, `xstep_equal`, `xstep_equalVerify`, `xstep_unary`,
    `xstep_binary`, `xstep_numEqualVerify`, `xstep_sha256`,
    `xstep_checkSigVerify`, `xstep_checkLockTimeVerify`: the consensus
    opcodes.
  * `xstep_active`: an enabled proposed opcode runs `execOp` and, unless it
    halted, the stack-size check.
  * `checkSig_verify_eq`: `OP_CHECKSIGVERIFY`'s check on a 32-byte key.
  * `xok_eq_ok_iff`, `xfinish_ok_eq_ok_iff`, `xrunTokens_cons_eq_ok`: the
    success forms program-leaf proofs read facts off.
  * `natOfLE_le64`, `le64_injective`: `le64` is injective.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext

/-- The end of a consensus step on the extended state: the opcode's error,
or the stack-size check and the opcode position advanced. -/
def xfinish (s : XState) (r : Except ScriptError ExecState) : Except ExtError XState :=
  match r with
  | .error e => .error (scriptError e)
  | .ok x =>
    if 1000 < x.stack.length + x.altStack.length then .error (scriptError .stackSize)
    else .ok { s with core := { x with opcodePosition := x.opcodePosition + 1 } }

/-- A state with a new stack and altstack and the opcode position
advanced. -/
def xadv (s : XState) (stack alt : List (List UInt8)) : XState :=
  { s with
    core := { s.core with
      stack := stack
      altStack := alt
      opcodePosition := s.core.opcodePosition + 1 } }

/-- A plain step's success: the stack-size check on a new stack and
altstack. -/
def xok (s : XState) (stack alt : List (List UInt8)) : Except ExtError XState :=
  if 1000 < stack.length + alt.length then .error (scriptError .stackSize)
  else .ok (xadv s stack alt)

/-- The advanced state has the new stack. -/
@[simp] theorem xadv_stack (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).core.stack = stack := rfl
/-- The advanced state has the new altstack. -/
@[simp] theorem xadv_altStack (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).core.altStack = alt := rfl
/-- Advancing keeps the open conditionals. -/
@[simp] theorem xadv_conditions (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).core.conditions = s.core.conditions := rfl
/-- Advancing keeps the code separator. -/
@[simp] theorem xadv_codeSeparator (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).core.codeSeparator = s.core.codeSeparator := rfl
/-- Advancing keeps the validation weight. -/
@[simp] theorem xadv_validationWeight (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).core.validationWeight = s.core.validationWeight := rfl
/-- Advancing keeps the halt flag. -/
@[simp] theorem xadv_halted (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).halted = s.halted := rfl
/-- Advancing keeps the log. -/
@[simp] theorem xadv_log (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).log = s.log := rfl
/-- Advancing keeps the residual. -/
@[simp] theorem xadv_residual (s : XState) (stack alt : List (List UInt8)) :
    (xadv s stack alt).residual = s.residual := rfl

/-- `xfinish` of a state with only the stack and altstack changed is
`xok`. -/
theorem xfinish_ok (s : XState) (stack alt : List (List UInt8)) :
    xfinish s (.ok { s.core with stack, altStack := alt }) = xok s stack alt := rfl

variable {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}

/-- In an executing tapscript branch, the step on a payload-free token
whose byte is no `OP_SUCCESSx` and whose opcode is not disabled is the
consensus `execute` followed by `xfinish`. -/
theorem xstep_op (b : UInt8) {op : Opcode} (hb : Opcode.ofByte b = op)
    (hns : isOpSuccess b = false) (hdis : op.isDisabled = false)
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s = xfinish s (execute ctx [] n op s.core) := by
  rw [xstep_plain (ExtOpcodes.active_of_not_isOpSuccess ops _ hns) hv hexec (by simp)
    (by rw [hb]; exact hdis), hb]
  rfl

/-- A data push (opcode at most `OP_PUSHDATA4`) of at most 520 bytes pushes
its payload. -/
theorem xstep_pushData {t : Token} (hop : t.opcode.toNat ≤ 0x4e) (hsize : t.data.length ≤ 520)
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx t n s = xok s (t.data :: s.core.stack) s.core.altStack := by
  have hns : isOpSuccess t.opcode = false := by
    simp only [isOpSuccess, decide_eq_false_iff_not]; omega
  rw [xstep_plain (ExtOpcodes.active_of_not_isOpSuccess ops _ hns) hv hexec hsize
    (by rw [Opcode.ofByte_of_le hop]; rfl), Opcode.ofByte_of_le hop]
  rfl

/-- A number push (`OP_1NEGATE`, `OP_1` … `OP_16`) pushes the number's
encoding. -/
theorem xstep_pushNumber (b : UInt8) {m : Int} (hb : Opcode.ofByte b = .pushNumber m)
    (hns : isOpSuccess b = false) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s = xok s (ScriptNum.encode m :: s.core.stack) s.core.altStack := by
  rw [xstep_op b hb hns rfl hv hexec]
  rfl

/-- A stack rearrangement replaces the stack by its `shuffle`, failing on a
short stack. -/
theorem xstep_shuffle (b : UInt8) {op : Opcode} (hb : Opcode.ofByte b = op)
    (hns : isOpSuccess b = false)
    (hop : op ∈ [.twoDrop, .twoDup, .threeDup, .twoOver, .twoRot, .twoSwap, .ifDup, .drop, .dup,
      .nip, .over, .rot, .swap, .tuck]) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s =
      match shuffle op s.core.stack with
      | some stack => xok s stack s.core.altStack
      | none => .error (scriptError .invalidStackOperation) := by
  have hdis : op.isDisabled = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  rw [xstep_op b hb hns hdis hv hexec]
  have hx : execute ctx [] n op s.core = applyShuffle op s.core := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  rw [hx]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  unfold applyShuffle
  cases shuffle op stk <;> rfl

/-- `OP_TOALTSTACK` moves the top element to the altstack. -/
theorem xstep_toAltStack (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x6b, []⟩ n s =
      match s.core.stack with
      | x :: rest => xok s rest (x :: s.core.altStack)
      | [] => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x6b (op := .toAltStack) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, rest⟩ <;> rfl

/-- `OP_FROMALTSTACK` moves the top altstack element to the stack. -/
theorem xstep_fromAltStack (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x6c, []⟩ n s =
      match s.core.altStack with
      | x :: rest => xok s (x :: s.core.stack) rest
      | [] => .error (scriptError .invalidAltstackOperation) := by
  rw [xstep_op 0x6c (op := .fromAltStack) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases alt with _ | ⟨x, rest⟩ <;> rfl

/-- `OP_PICK` and `OP_ROLL` copy or move the element the top number
indexes. -/
theorem xstep_pickOrRoll (b : UInt8) (roll : Bool)
    (hb : Opcode.ofByte b = if roll then .roll else .pick) (hns : isOpSuccess b = false)
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s = xfinish s (pickOrRoll roll s.core) := by
  have hdis : (if roll then Opcode.roll else Opcode.pick).isDisabled = false := by
    cases roll <;> rfl
  rw [xstep_op b hb hns hdis hv hexec]
  cases roll <;> rfl

/-- `OP_PICK`. -/
theorem xstep_pick (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x79, []⟩ n s = xfinish s (pickOrRoll false s.core) :=
  xstep_pickOrRoll 0x79 false rfl rfl hv hexec

/-- `OP_ROLL`. -/
theorem xstep_roll (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x7a, []⟩ n s = xfinish s (pickOrRoll true s.core) :=
  xstep_pickOrRoll 0x7a true rfl rfl hv hexec

/-- `OP_SIZE` pushes the top element's length. -/
theorem xstep_size (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x82, []⟩ n s =
      match s.core.stack with
      | x :: rest => xok s (ScriptNum.encode x.length :: x :: rest) s.core.altStack
      | [] => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x82 (op := .size) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, rest⟩ <;> rfl

/-- `OP_EQUAL` replaces the top two elements by whether they are equal. -/
theorem xstep_equal (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x87, []⟩ n s =
      match s.core.stack with
      | b :: a :: rest => xok s (encodeBool (decide (a = b)) :: rest) s.core.altStack
      | _ => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x87 (op := .equal false) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rfl

/-- `OP_EQUALVERIFY` pops the top two elements if they are equal and fails
otherwise. -/
theorem xstep_equalVerify (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x88, []⟩ n s =
      match s.core.stack with
      | b :: a :: rest =>
        if a = b then xok s rest s.core.altStack else .error (scriptError .equalVerify)
      | _ => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x88 (op := .equal true) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  · simp only [execute, equal, ite_true]
    split <;> rfl

/-- A one-operand numeric opcode replaces the top number. -/
theorem xstep_unary (b : UInt8) {op : Opcode} (f : Int → Int) (hb : Opcode.ofByte b = op)
    (hns : isOpSuccess b = false) (hx : ∀ c n st, execute c [] n op st = unary f st)
    (hdis : op.isDisabled = false) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s =
      match s.core.stack with
      | x :: rest =>
        match readNumber x with
        | .ok m => xok s (ScriptNum.encode (f m) :: rest) s.core.altStack
        | .error e => .error (scriptError e)
      | [] => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op b hb hns hdis hv hexec, hx]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, rest⟩
  · rfl
  · simp only [unary, bind, Except.bind]
    cases readNumber x <;> rfl

/-- `OP_1ADD`. -/
theorem xstep_oneAdd (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x8b, []⟩ n s =
      match s.core.stack with
      | x :: rest =>
        match readNumber x with
        | .ok m => xok s (ScriptNum.encode (m + 1) :: rest) s.core.altStack
        | .error e => .error (scriptError e)
      | [] => .error (scriptError .invalidStackOperation) :=
  xstep_unary 0x8b (op := .oneAdd) (· + 1) rfl rfl (fun _ _ _ => rfl) rfl hv hexec

/-- `OP_ABS`. -/
theorem xstep_abs (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x90, []⟩ n s =
      match s.core.stack with
      | x :: rest =>
        match readNumber x with
        | .ok m => xok s (ScriptNum.encode |m| :: rest) s.core.altStack
        | .error e => .error (scriptError e)
      | [] => .error (scriptError .invalidStackOperation) :=
  xstep_unary 0x90 (op := .abs) (fun m => |m|) rfl rfl (fun _ _ _ => rfl) rfl hv hexec

/-- `OP_ADD` replaces the top two numbers by their sum. -/
theorem xstep_add (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x93, []⟩ n s =
      match s.core.stack with
      | x2 :: x1 :: rest =>
        match readNumber x1, readNumber x2 with
        | .ok a, .ok b => xok s (ScriptNum.encode (a + b) :: rest) s.core.altStack
        | .error e, _ => .error (scriptError e)
        | .ok _, .error e => .error (scriptError e)
      | _ => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x93 (op := .add) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  · simp only [execute, binary, bind, Except.bind]
    cases readNumber y <;> cases readNumber x <;> rfl

/-- `OP_NUMEQUALVERIFY` pops the top two numbers if they are equal. -/
theorem xstep_numEqualVerify (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x9d, []⟩ n s =
      match s.core.stack with
      | x2 :: x1 :: rest =>
        match readNumber x1, readNumber x2 with
        | .ok a, .ok b =>
          if a = b then xok s rest s.core.altStack else .error (scriptError .numEqualVerify)
        | .error e, _ => .error (scriptError e)
        | .ok _, .error e => .error (scriptError e)
      | _ => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0x9d (op := .numEqual true) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  · simp only [execute, binary, bind, Except.bind]
    cases readNumber y <;> cases readNumber x <;> try rfl
    rename_i a b
    by_cases h : a = b
    · subst h
      have h1 : castToBool (ScriptNum.encode 1) = true := by decide +kernel
      simp [verifyTop, boolNumber, xfinish, xok, xadv, h1]
    · have h0 : castToBool [] = false := by decide
      simp [verifyTop, boolNumber, h, xfinish, h0]

/-- `OP_SHA256` replaces the top element by its SHA-256. -/
theorem xstep_sha256 (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0xa8, []⟩ n s =
      match s.core.stack with
      | x :: rest => xok s (Sha256.sha256 x :: rest) s.core.altStack
      | [] => .error (scriptError .invalidStackOperation) := by
  rw [xstep_op 0xa8 (op := .sha256) rfl rfl rfl hv hexec]
  rcases s with ⟨⟨stk, alt, cond, opc, pos, cs, w⟩, res, log, hal⟩
  rcases stk with _ | ⟨x, rest⟩ <;> rfl

/-- `OP_CHECKSIGVERIFY` is the consensus signature check, popping both
operands on success. -/
theorem xstep_checkSigVerify (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0xad, []⟩ n s = xfinish s (checkSig ctx true s.core) := by
  rw [xstep_op 0xad (op := .checkSig true) rfl rfl rfl hv hexec]
  rfl

/-- `OP_CHECKSIGVERIFY` in tapscript with no executed `OP_CODESEPARATOR` on
a 32-byte key and a signature: an empty signature fails; a non-empty one
costs 50 weight, fails when the budget goes negative, and otherwise pops
both operands when the Schnorr check passes and fails with the error it
reports when it does not. -/
theorem checkSig_verify_eq {st : ExecState} {key sig : List UInt8} {rest : List (List UInt8)}
    (hv : ctx.sigVersion = .tapscript) (hcs : st.codeSeparator = Option.none)
    (hstack : st.stack = key :: sig :: rest) (hkey : key.length = 32) :
    checkSig ctx true st =
      if sig = [] then .error .checkSigVerify
      else if st.validationWeight - 50 < 0 then .error .tapscriptValidationWeight
      else match ctx.checker.checkSchnorr sig key 0xFFFFFFFF with
        | .ok () => .ok { st with stack := rest, validationWeight := st.validationWeight - 50 }
        | .error e => .error e := by
  unfold checkSig
  rw [hstack]
  simp only [checkSignature_tapscript hv hcs hkey, bind, Except.bind]
  by_cases h0 : sig = []
  · simp [h0]
  · by_cases hw : st.validationWeight - 50 < 0
    · simp [h0, hw]
    · cases hc : ctx.checker.checkSchnorr sig key 0xFFFFFFFF <;> simp [h0, hw]

/-- `OP_CHECKLOCKTIMEVERIFY` is the consensus lock-time check. -/
theorem xstep_checkLockTimeVerify (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0xb1, []⟩ n s = xfinish s (checkLockTimeVerify ctx s.core) := by
  rw [xstep_op 0xb1 (op := .checkLockTimeVerify) rfl rfl rfl hv hexec]
  rfl

/-- `OP_VERIFY` pops a true top element and fails on a false one. -/
theorem xstep_verifyOp (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x69, []⟩ n s = xfinish s (verifyTop .verify s.core) := by
  rw [xstep_op 0x69 (op := .verify) rfl rfl rfl hv hexec]
  rfl

/-- An enabled proposed opcode runs `execOp`; unless it halted, the
stack-size check follows. -/
theorem xstep_active (b : UInt8) {op : ExtOp} (hb : ops.active ctx.sigVersion b = some op)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨b, []⟩ n s =
      match execOp op v s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else xfinish s' (.ok s'.core) := by
  rw [xstep_ext_exec v n hb hexec]
  cases execOp op v s with
  | error e => rfl
  | ok s' =>
    dsimp only
    split
    · rfl
    · simp only [liftStep, checkStackSize, xfinish]
      by_cases hr : 1000 < s'.core.stack.length + s'.core.altStack.length <;> simp [hr]

/-! ## Success forms -/

/-- `xok` succeeds exactly with room, with the advanced state. -/
@[simp] theorem xok_eq_ok_iff (s s' : XState) (stack alt : List (List UInt8)) :
    xok s stack alt = .ok s' ↔ stack.length + alt.length ≤ 1000 ∧ s' = xadv s stack alt := by
  unfold xok
  split <;> simp_all [eq_comm]

/-- `xfinish` of an error is that error. -/
@[simp] theorem xfinish_error (s : XState) (e : ScriptError) :
    xfinish s (.error e) = .error (scriptError e) := rfl

/-- `xfinish` succeeds exactly with room. -/
@[simp] theorem xfinish_ok_eq_ok_iff (s s' : XState) (x : ExecState) :
    xfinish s (.ok x) = .ok s' ↔ x.stack.length + x.altStack.length ≤ 1000 ∧
      s' = { s with core := { x with opcodePosition := x.opcodePosition + 1 } } := by
  unfold xfinish
  by_cases hr : 1000 < x.stack.length + x.altStack.length
  · simp only [hr, ite_true, reduceCtorEq, false_iff, not_and]
    intro h; omega
  · simp only [hr, ite_false, Except.ok.injEq]
    constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · rintro ⟨-, h⟩; exact h.symm

/-- A run of tokens succeeds exactly when its first step does and the rest
(unless the step halted) succeeds from there. -/
theorem xrunTokens_cons_eq_ok (t : Token) (ts : List Token) (s s' : XState) :
    xrunTokens ops v ctx (t :: ts) s = .ok s' ↔
      ∃ s₁, xstep ops v ctx t 0 s = .ok s₁ ∧
        ((s₁.halted = true ∧ s' = s₁) ∨ (s₁.halted = false ∧ xrunTokens ops v ctx ts s₁ = .ok s'))
    := by
  rw [xrunTokens_cons]
  cases xstep ops v ctx t 0 s with
  | error e => simp
  | ok s₁ =>
    dsimp only
    constructor
    · intro hr
      refine ⟨s₁, rfl, ?_⟩
      cases h : s₁.halted
      · rw [h] at hr; exact .inr ⟨rfl, hr⟩
      · rw [h] at hr; exact .inl ⟨rfl, (Except.ok.inj hr).symm⟩
    · rintro ⟨s₂, h₂, hc⟩
      cases h₂
      rcases hc with ⟨h, rfl⟩ | ⟨h, hr⟩
      · simp [h]
      · simp [h, hr]

/-! ## Running through steps -/

/-- A run whose first step succeeds without halting continues from that
step's state. -/
theorem xrunTokens_cons_of_ok {t : Token} {ts : List Token} {s s₁ : XState}
    (h : xstep ops v ctx t 0 s = .ok s₁) (hh : s₁.halted = false) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts s₁ := by
  rw [xrunTokens_cons, h]
  simp [hh]

/-- A successful run whose first step is a plain step to `xok` had room for
that step and continues from the advanced state. -/
theorem xrunTokens_cons_xok {t : Token} {ts : List Token} {s sf : XState}
    {stack alt : List (List UInt8)} (hstep : xstep ops v ctx t 0 s = xok s stack alt)
    (hh : s.halted = false) (h : xrunTokens ops v ctx (t :: ts) s = .ok sf) :
    stack.length + alt.length ≤ 1000 ∧ xrunTokens ops v ctx ts (xadv s stack alt) = .ok sf := by
  obtain ⟨s₁, h₁, hr⟩ := (xrunTokens_cons_eq_ok t ts s sf).mp h
  rw [hstep, xok_eq_ok_iff] at h₁
  obtain ⟨hroom, rfl⟩ := h₁
  simp only [xadv_halted, hh, Bool.false_eq_true, false_and, true_and, false_or] at hr
  exact ⟨hroom, hr⟩

/-- `xrunTokens_cons_xok` with the run first. -/
theorem xrun_xok {t : Token} {ts : List Token} {s sf : XState}
    {stack alt : List (List UInt8)} (h : xrunTokens ops v ctx (t :: ts) s = .ok sf)
    (hstep : xstep ops v ctx t 0 s = xok s stack alt) (hh : s.halted = false) :
    stack.length + alt.length ≤ 1000 ∧ xrunTokens ops v ctx ts (xadv s stack alt) = .ok sf :=
  xrunTokens_cons_xok hstep hh h

/-- A plain step to `xok` with room continues the run from the advanced
state. -/
theorem xrunTokens_cons_xok_eq {t : Token} {ts : List Token} {s : XState}
    {stack alt : List (List UInt8)} (hstep : xstep ops v ctx t 0 s = xok s stack alt)
    (hh : s.halted = false) (hroom : stack.length + alt.length ≤ 1000) :
    xrunTokens ops v ctx (t :: ts) s = xrunTokens ops v ctx ts (xadv s stack alt) :=
  xrunTokens_cons_of_ok (by rw [hstep, xok_eq_ok_iff]; exact ⟨hroom, rfl⟩)
    (by simp [hh])

/-- A run whose first step succeeds without halting reaches what the rest
reaches. -/
theorem xrun_step_ok {t : Token} {ts : List Token} {s s₁ : XState} {P : XState → Prop}
    (h₁ : xstep ops v ctx t 0 s = .ok s₁) (hh : s₁.halted = false)
    (h : ∃ s', xrunTokens ops v ctx ts s₁ = .ok s' ∧ P s') :
    ∃ s', xrunTokens ops v ctx (t :: ts) s = .ok s' ∧ P s' := by
  rw [xrunTokens_cons_of_ok h₁ hh]; exact h

/-- A run whose first step is a plain step to `xok` with room reaches what
the rest reaches from the advanced state. -/
theorem xrun_xok_step {t : Token} {ts : List Token} {s : XState} {P : XState → Prop}
    {stack alt : List (List UInt8)} (hstep : xstep ops v ctx t 0 s = xok s stack alt)
    (hh : s.halted = false) (hroom : stack.length + alt.length ≤ 1000)
    (h : ∃ s', xrunTokens ops v ctx ts (xadv s stack alt) = .ok s' ∧ P s') :
    ∃ s', xrunTokens ops v ctx (t :: ts) s = .ok s' ∧ P s' := by
  rw [xrunTokens_cons_xok_eq hstep hh hroom]; exact h

/-- `OP_DUP` on a known stack. -/
theorem xstep_dup {x : List UInt8} {rest : List (List UInt8)}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hs : s.core.stack = x :: rest) :
    xstep ops v ctx ⟨0x76, []⟩ n s = xok s (x :: x :: rest) s.core.altStack := by
  rw [xstep_shuffle 0x76 (op := .dup) rfl rfl (by simp) hv hexec, hs]
  rfl

/-- `OP_DROP` on a known stack. -/
theorem xstep_drop {x : List UInt8} {rest : List (List UInt8)}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hs : s.core.stack = x :: rest) :
    xstep ops v ctx ⟨0x75, []⟩ n s = xok s rest s.core.altStack := by
  rw [xstep_shuffle 0x75 (op := .drop) rfl rfl (by simp) hv hexec, hs]
  rfl

/-- `OP_0` pushes the empty string. -/
theorem xstep_zero (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x00, []⟩ n s = xok s ([] :: s.core.stack) s.core.altStack :=
  xstep_pushData (t := ⟨0x00, []⟩) (by decide) (by decide) hv hexec

/-- `OP_1NEGATE` pushes `[0x81]`. -/
theorem xstep_oneNegate (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx ⟨0x4f, []⟩ n s = xok s ([0x81] :: s.core.stack) s.core.altStack := by
  rw [xstep_pushNumber 0x4f (m := -1) rfl rfl hv hexec]
  have : ScriptNum.encode (-1) = [0x81] := by decide +kernel
  rw [this]

/-- A successful run's first step succeeded, and if it did not halt the rest
ran from its state. -/
theorem xrunTokens_cons_inv {t : Token} {ts : List Token} {s sf : XState}
    (h : xrunTokens ops v ctx (t :: ts) s = .ok sf) :
    ∃ s₁, xstep ops v ctx t 0 s = .ok s₁ ∧
      (s₁.halted = false → xrunTokens ops v ctx ts s₁ = .ok sf) := by
  obtain ⟨s₁, h₁, hr⟩ := (xrunTokens_cons_eq_ok t ts s sf).mp h
  refine ⟨s₁, h₁, fun hh => ?_⟩
  rcases hr with ⟨hh', -⟩ | ⟨-, hr⟩
  · rw [hh] at hh'; cases hh'
  · exact hr

/-! ## Proposed opcodes on known stacks -/

/-- `OP_CHECKCONTRACTVERIFY` with an empty `<pk>` (NUMS) on a known stack,
a defined mode and an index naming `i`: the step succeeds exactly when the
target exists, its scriptPubKey is `ccvSpk data taptree`, and the mode's
amount rule succeeds on the popped state with room; the result is that
state with the opcode position advanced. -/
theorem xstep_ccv_nums_eq_ok {b : UInt8} (hb : ops.active ctx.sigVersion b = some .ccv)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {modeItem taptree index data : List UInt8} {rest : List (List UInt8)} {mode : CcvMode}
    (hs : s.core.stack = modeItem :: taptree :: [] :: index :: data :: rest)
    (hm : ScriptNum.read true 4 modeItem = some mode.toInt) {i : Nat}
    (hi : ccvIndex v index = some i) {s' : XState} :
    xstep ops v ctx ⟨b, []⟩ n s = .ok s' ↔
      ∃ target, ccvTarget v mode i = some target ∧
      ccvSpk data (ccvTaptree v taptree) = some target.scriptPubKey.code.val ∧
      ∃ s₁, ccvAmount mode i target (s.withStack rest) = .ok s₁ ∧
        s₁.core.stack.length + s₁.core.altStack.length ≤ 1000 ∧
        s' = { s₁ with core := { s₁.core with opcodePosition := s₁.core.opcodePosition + 1 } } := by
  have hop : opCcv v s = ccvCheck v mode taptree [] index data (s.withStack rest) := by
    simp [opCcv, hs, readMinimal, hm, bind, Except.bind]
  rw [xstep_active b hb hexec]
  simp only [execOp, hop]
  cases ht : ccvTarget v mode i with
  | none =>
    have hx : ccvCheck v mode taptree [] index data (s.withStack rest) = .error .ccvIndex := by
      simp [ccvCheck, hi, ht]
    simp [hx]
  | some target =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hx : ccvCheck v mode taptree [] index data (s.withStack rest) with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_and, not_exists]
      intro hspk s₁ hs₁
      have := (ccvCheck_nums_iff (s := s.withStack rest) (taptree := taptree) hi ht).mpr
        ⟨hspk, hs₁⟩
      rw [hx] at this; cases this
    | ok s₁ =>
      obtain ⟨hspk, ha⟩ := (ccvCheck_nums_iff hi ht).mp hx
      have hh₁ : s₁.halted = false := by
        unfold ccvAmount at ha
        split at ha
        · cases ha; exact hh
        · split at ha
          · cases ha
          · cases ha; exact hh
        · cases ha; exact hh
      simp only [hh₁, Bool.false_eq_true, ite_false, xfinish_ok_eq_ok_iff, hspk, true_and]
      constructor
      · rintro ⟨hroom, rfl⟩; exact ⟨s₁, ha, hroom, by rw [hh₁]⟩
      · rintro ⟨s₂, h₂, hroom, rfl⟩
        rw [ha] at h₂; cases h₂
        exact ⟨hroom, by rw [hh₁]⟩

/-- `OP_TX` with the selector `0x10800` on a known stack pushes the current
input's amount. -/
theorem xstep_txInputAmount {b : UInt8} (hb : ops.active ctx.sigVersion b = some .tx)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode selInputAmount :: rest) :
    xstep ops v ctx ⟨b, []⟩ n s = xok s (le64 v.amount :: rest) s.core.altStack := by
  rw [xstep_active b hb hexec]
  simp only [execOp, opTx_inputAmount hs, XState.withStack, hh, Bool.false_eq_true, ite_false,
    xfinish, xok, xadv]

/-- `OP_TX` with the selector `0x4300` on a known stack whose index reads as
`j`: if output `j` exists, it pushes its amount and then its scriptPubKey;
otherwise it fails. -/
theorem xstep_txOutput {b : UInt8} (hb : ops.active ctx.sigVersion b = some .tx)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {idxItem : List UInt8} {j : Nat} {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode selOutputSingle :: idxItem :: rest)
    (hidx : ScriptNum.read true 4 idxItem = some (j : Int)) :
    xstep ops v ctx ⟨b, []⟩ n s =
      match v.outputs[j]? with
      | some out =>
        xok s (out.scriptPubKey.code.val :: le64 out.value :: rest) s.core.altStack
      | none => .error .txIndex := by
  rw [xstep_active b hb hexec]
  cases hout : v.outputs[j]? with
  | some out =>
    simp only [execOp, opTx_outputSingle hs hidx hout, XState.withStack, hh, Bool.false_eq_true,
      ite_false, xfinish, xok, xadv]
  | none =>
    have hr : readMinimal (ScriptNum.encode selOutputSingle) = .ok selOutputSingle := by
      simp [readMinimal, ScriptNum.read_encode true (show (ScriptNum.encode selOutputSingle).length
        ≤ 4 by decide +kernel)]
    have hi : readMinimal idxItem = .ok (j : Int) := by simp [readMinimal, hidx]
    simp only [execOp, opTx, hs, hr, hi, bind, Except.bind]
    simp [selOutputSingle, selInputAmount, txDefinedBits, hout]

/-! ## Little-endian amounts -/

/-- The number a little-endian byte string denotes. -/
def natOfLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * natOfLE rest

/-- The first `k` little-endian base-256 digits of `x` denote `x` modulo
`256 ^ k`. -/
theorem natOfLE_digits (k x : Nat) :
    natOfLE ((List.range k).map fun i => UInt8.ofNat (x / 256 ^ i)) = x % 256 ^ k := by
  induction k generalizing x with
  | zero => simp [natOfLE, Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [natOfLE]
    have h1 : ((fun i => UInt8.ofNat (x / 256 ^ i)) ∘ Nat.succ) =
        fun i => UInt8.ofNat ((x / 256) / 256 ^ i) := by
      funext i; simp [Function.comp, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [h1, ih]
    simp only [pow_zero, Nat.div_one]
    rw [pow_succ, mul_comm (256 ^ k) 256, Nat.mod_mul]
    congr 1

/-- `le64 x` denotes `x`. -/
theorem natOfLE_le64 (x : UInt64) : natOfLE (le64 x) = x.toNat := by
  rw [le64, natOfLE_digits]
  exact Nat.mod_eq_of_lt (by have := x.toNat_lt; simpa using this)

/-- Amounts with equal `le64` encodings are equal. -/
theorem le64_injective {a b : UInt64} (h : le64 a = le64 b) : a = b := by
  have := congrArg natOfLE h
  rw [natOfLE_le64, natOfLE_le64] at this
  exact UInt64.toNat_inj.mp this

end LeanScript
