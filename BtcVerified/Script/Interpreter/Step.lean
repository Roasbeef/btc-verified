import BtcVerified.Crypto.Sha1
import BtcVerified.Crypto.Hash160
import BtcVerified.Script.Interpreter.Signature

/-!
  # One interpreter step

  What Bitcoin Core's `EvalScript` loop body does with one parsed token
  (`src/script/interpreter.cpp:438-1223`, v28.0), in Core's order:

  1. a push of more than 520 bytes fails, executed or not;
  2. in legacy and witness v0 scripts every opcode above `OP_16` counts
     towards the 201-opcode limit, executed or not;
  3. a disabled opcode fails, executed or not;
  4. in an executing branch the opcode runs; in a skipped branch only the
     conditional opcodes `OP_IF … OP_ENDIF` (byte range `0x63..0x68`, which
     includes `OP_VERIF` and `OP_VERNOTIF`) run, and everything else is
     skipped;
  5. more than 1,000 elements on the stack and altstack together fails.

  Policy-flag decisions, all with the policy flag off: MINIMALDATA
  (`interpreter.cpp:431, 478`) does not constrain pushes or numeric
  operands; DISCOURAGE_UPGRADABLE_NOPS (`:594-600`) leaves `OP_NOP1`,
  `OP_NOP4..10` as no-ops; witness v0 MINIMALIF (`:620-626`) is not
  applied. Tapscript MINIMALIF is consensus (`:612-619`) and is applied.
  CONST_SCRIPTCODE (`:473-475`) does not reject `OP_CODESEPARATOR`.
-/

namespace BtcVerified.Script

namespace Interpreter

/-- The conditional opcodes, which run in skipped branches too
(`interpreter.cpp:602-650`). In a skipped branch `OP_IF`/`OP_NOTIF` opens a
skipped branch without reading the stack. In an executing branch they pop
the condition; tapscript requires it to be empty or exactly `0x01`. -/
def conditional (ctx : Context) (op : Opcode) (executing : Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  match op with
  | .opIf negated =>
    if executing then
      match s.stack with
      | [] => .error .unbalancedConditional
      | top :: rest =>
        if ctx.sigVersion = .tapscript ∧ top ≠ [] ∧ top ≠ [1] then
          .error .tapscriptMinimalIf
        else
          let value := if negated then !castToBool top else castToBool top
          .ok { s with stack := rest, conditions := value :: s.conditions }
    else .ok { s with conditions := false :: s.conditions }
  | .opElse =>
    match s.conditions with
    | [] => .error .unbalancedConditional
    | c :: cs => .ok { s with conditions := (!c) :: cs }
  | .endIf =>
    match s.conditions with
    | [] => .error .unbalancedConditional
    | _ :: cs => .ok { s with conditions := cs }
  | .verIf => .error .badOpcode
  | _ => .ok s

/-- `OP_CHECKLOCKTIMEVERIFY` (`interpreter.cpp:521-558`): without BIP65 a
no-op; otherwise the top element, read as a number of at most five bytes,
must be non-negative and satisfied by the transaction. It is not popped. -/
def checkLockTimeVerify (ctx : Context) (s : ExecState) : Except ScriptError ExecState :=
  if !ctx.flags.checkLockTimeVerify then .ok s else
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: _ =>
    match ScriptNum.read false 5 top with
    | none => .error .invalidNumber
    | some n =>
      if n < 0 then .error .negativeLockTime
      else if ctx.checker.checkLockTime n then .ok s
      else .error .unsatisfiedLockTime

/-- `OP_CHECKSEQUENCEVERIFY` (`interpreter.cpp:560-592`): without BIP112 a
no-op; otherwise the top element, read as a number of at most five bytes,
must be non-negative; with its disable bit (`1 <<< 31`) set it is a no-op,
otherwise the transaction must satisfy it. It is not popped. -/
def checkSequenceVerify (ctx : Context) (s : ExecState) : Except ScriptError ExecState :=
  if !ctx.flags.checkSequenceVerify then .ok s else
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: _ =>
    match ScriptNum.read false 5 top with
    | none => .error .invalidNumber
    | some n =>
      if n < 0 then .error .negativeLockTime
      else if n.toNat.testBit 31 then .ok s
      else if ctx.checker.checkSequence n then .ok s
      else .error .unsatisfiedLockTime

/-- Run one opcode in an executing branch (`interpreter.cpp:477-1218`).
`data` is the token's payload and `nextByte` the offset just after the
token. -/
def execute (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) : Except ScriptError ExecState :=
  match op with
  | .pushData => .ok (push data s)
  | .pushNumber n => .ok (push (ScriptNum.encode n) s)
  | .invalid => .error .badOpcode
  | .nop | .upgradableNop => .ok s
  | .checkLockTimeVerify => checkLockTimeVerify ctx s
  | .checkSequenceVerify => checkSequenceVerify ctx s
  | .opIf _ | .verIf | .opElse | .endIf => conditional ctx op true s
  | .verify => verifyTop .verify s
  | .opReturn => .error .opReturn
  | .toAltStack =>
    match s.stack with
    | [] => .error .invalidStackOperation
    | x :: rest => .ok { s with stack := rest, altStack := x :: s.altStack }
  | .fromAltStack =>
    match s.altStack with
    | [] => .error .invalidAltstackOperation
    | x :: rest => .ok { s with stack := x :: s.stack, altStack := rest }
  | .twoDrop | .twoDup | .threeDup | .twoOver | .twoRot | .twoSwap | .ifDup
  | .drop | .dup | .nip | .over | .rot | .swap | .tuck => applyShuffle op s
  | .depth => .ok (push (ScriptNum.encode s.stack.length) s)
  | .pick => pickOrRoll false s
  | .roll => pickOrRoll true s
  | .disabled => .error .disabledOpcode
  | .size =>
    match s.stack with
    | [] => .error .invalidStackOperation
    | x :: _ => .ok (push (ScriptNum.encode x.length) s)
  | .equal verify => equal verify s
  | .oneAdd => unary (· + 1) s
  | .oneSub => unary (· - 1) s
  | .negate => unary (- ·) s
  | .abs => unary (fun n => |n|) s
  | .not => unary (fun n => boolNumber (n = 0)) s
  | .zeroNotEqual => unary (fun n => boolNumber (n ≠ 0)) s
  | .add => binary (· + ·) s
  | .sub => binary (· - ·) s
  | .boolAnd => binary (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)) s
  | .boolOr => binary (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)) s
  | .numEqual verify => do
    let s ← binary (fun a b => boolNumber (a = b)) s
    if verify then verifyTop .numEqualVerify s else .ok s
  | .numNotEqual => binary (fun a b => boolNumber (a ≠ b)) s
  | .lessThan => binary (fun a b => boolNumber (a < b)) s
  | .greaterThan => binary (fun a b => boolNumber (a > b)) s
  | .lessThanOrEqual => binary (fun a b => boolNumber (a ≤ b)) s
  | .greaterThanOrEqual => binary (fun a b => boolNumber (a ≥ b)) s
  | .min => binary (fun a b => if a < b then a else b) s
  | .max => binary (fun a b => if a > b then a else b) s
  | .within => within s
  | .ripemd160 => hashTop Ripemd160.ripemd160 s
  | .sha1 => hashTop Sha1.sha1 s
  | .sha256 => hashTop Sha256.sha256 s
  | .hash160 => hashTop Hash160.hash160 s
  | .hash256 => hashTop Sha256.sha256d s
  | .codeSeparator =>
    .ok { s with codeSeparator := some (CodeSeparator.executed nextByte
      (UInt32.ofNat s.opcodePosition) (ctx.sigVersion = .tapscript)) }
  | .checkSig verify => checkSig ctx verify s
  | .checkMultiSig verify => checkMultiSig ctx verify s
  | .checkSigAdd => checkSigAdd ctx s

/-- Count an opcode above `OP_16` towards the 201-opcode limit in legacy and
witness v0 scripts (`interpreter.cpp:449-454`). -/
def countOpcode (ctx : Context) (opcode : UInt8) (s : ExecState) :
    Except ScriptError ExecState :=
  if ctx.sigVersion.isPreTapscript && 0x60 < opcode.toNat then
    if 201 < s.opCount + 1 then .error .opCount
    else .ok { s with opCount := s.opCount + 1 }
  else .ok s

/-- Everything one loop iteration does before the stack-size check: the
push-size limit, the opcode count, the disabled-opcode rule, and running or
skipping the opcode. -/
def dispatch (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    Except ScriptError ExecState := do
  if 520 < token.data.length then .error .pushSize else
  let s ← countOpcode ctx token.opcode s
  let op := Opcode.ofByte token.opcode
  if op.isDisabled then .error .disabledOpcode else
  if s.conditions.all id then execute ctx token.data nextByte op s
  else if op.isConditional then conditional ctx op false s
  else .ok s

/-- The end of each loop iteration: more than 1,000 elements on the stack and
altstack together fail (`interpreter.cpp:1220-1222`); otherwise advance the
opcode position. -/
def checkStackSize (s : ExecState) : Except ScriptError ExecState :=
  if 1000 < s.stack.length + s.altStack.length then .error .stackSize
  else .ok { s with opcodePosition := s.opcodePosition + 1 }

/-- One iteration of the `EvalScript` loop on a parsed token, `nextByte`
being the script offset just after it (`interpreter.cpp:438-1223`). -/
def step (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    Except ScriptError ExecState :=
  dispatch ctx token nextByte s >>= checkStackSize

end Interpreter

end BtcVerified.Script
