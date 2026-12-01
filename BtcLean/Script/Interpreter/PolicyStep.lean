import BtcLean.Script.Interpreter.Step
import BtcLean.Script.Interpreter.PolicySignature

/-!
  # One interpreter step under the policy flags

  `stepWith` is `Interpreter.step` with the policy rules Bitcoin Core v28.0
  applies in the `EvalScript` loop body (`src/script/interpreter.cpp:438-1223`),
  each at Core's position:

  * CONST_SCRIPTCODE: `OP_CODESEPARATOR` in a legacy script fails, executed
    or not, after the disabled-opcode check (`:473-475`, `OP_CODESEPARATOR`);
  * MINIMALDATA: an executed push must be minimal (`:477-480`, `MINIMALDATA`),
    and every numeric operand must be minimally encoded (`:545, 573, 829, 928,
    961-962, 1006-1008, 1092, 1115, 1129`, reported as `UNKNOWN_ERROR`);
  * DISCOURAGE_UPGRADABLE_NOPS: an executed `OP_NOP1` or `OP_NOP4..10` fails
    (`:594-600`); `OP_NOP2` and `OP_NOP3` with their soft fork off are not
    affected (`:523-526, 562-565`);
  * MINIMALIF: in witness v0 an executed `OP_IF`/`OP_NOTIF` argument must be
    empty or `0x01` (`:620-626`), checked after the tapscript rule;
  * the signature-opcode rules of `PolicySignature`.

  With `PolicyFlags.none` each function is its consensus counterpart in
  `Step`; `PolicyProperties` proves it.
-/

namespace BtcLean.Script

namespace Interpreter

/-- The conditional opcodes under the policy flags (`interpreter.cpp:602-650`):
witness v0 MINIMALIF after the tapscript rule. -/
def conditionalWith (p : PolicyFlags) (ctx : Context) (op : Opcode) (executing : Bool)
    (s : ExecState) : Except ScriptError ExecState :=
  match op with
  | .opIf negated =>
    if executing then
      match s.stack with
      | [] => .error .unbalancedConditional
      | top :: rest =>
        if ctx.sigVersion = .tapscript ∧ top ≠ [] ∧ top ≠ [1] then
          .error .tapscriptMinimalIf
        else if p.minimalIf && decide (ctx.sigVersion = .witnessV0 ∧ top ≠ [] ∧ top ≠ [1]) then
          .error .minimalIf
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

/-- `OP_CHECKLOCKTIMEVERIFY` with its operand read under MINIMALDATA
(`interpreter.cpp:521-558`). -/
def checkLockTimeVerifyWith (p : PolicyFlags) (ctx : Context) (s : ExecState) :
    Except ScriptError ExecState :=
  if !ctx.flags.checkLockTimeVerify then .ok s else
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: _ =>
    match ScriptNum.read p.minimalData 5 top with
    | none => .error .invalidNumber
    | some n =>
      if n < 0 then .error .negativeLockTime
      else if ctx.checker.checkLockTime n then .ok s
      else .error .unsatisfiedLockTime

/-- `OP_CHECKSEQUENCEVERIFY` with its operand read under MINIMALDATA
(`interpreter.cpp:560-592`). -/
def checkSequenceVerifyWith (p : PolicyFlags) (ctx : Context) (s : ExecState) :
    Except ScriptError ExecState :=
  if !ctx.flags.checkSequenceVerify then .ok s else
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: _ =>
    match ScriptNum.read p.minimalData 5 top with
    | none => .error .invalidNumber
    | some n =>
      if n < 0 then .error .negativeLockTime
      else if n.toNat.testBit 31 then .ok s
      else if ctx.checker.checkSequence n then .ok s
      else .error .unsatisfiedLockTime

/-- Run one opcode in an executing branch under the policy flags
(`interpreter.cpp:477-1218`). -/
def executeWith (p : PolicyFlags) (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (op : Opcode) (s : ExecState) : Except ScriptError ExecState :=
  match op with
  | .pushData => .ok (push data s)
  | .pushNumber n => .ok (push (ScriptNum.encode n) s)
  | .invalid => .error .badOpcode
  | .nop => .ok s
  | .upgradableNop =>
    if p.discourageUpgradableNops then .error .discourageUpgradableNops else .ok s
  | .checkLockTimeVerify => checkLockTimeVerifyWith p ctx s
  | .checkSequenceVerify => checkSequenceVerifyWith p ctx s
  | .opIf _ | .verIf | .opElse | .endIf => conditionalWith p ctx op true s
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
  | .pick => pickOrRollWith p.minimalData false s
  | .roll => pickOrRollWith p.minimalData true s
  | .disabled => .error .disabledOpcode
  | .size =>
    match s.stack with
    | [] => .error .invalidStackOperation
    | x :: _ => .ok (push (ScriptNum.encode x.length) s)
  | .equal verify => equal verify s
  | .oneAdd => unaryWith p.minimalData (· + 1) s
  | .oneSub => unaryWith p.minimalData (· - 1) s
  | .negate => unaryWith p.minimalData (- ·) s
  | .abs => unaryWith p.minimalData (fun n => |n|) s
  | .not => unaryWith p.minimalData (fun n => boolNumber (n = 0)) s
  | .zeroNotEqual => unaryWith p.minimalData (fun n => boolNumber (n ≠ 0)) s
  | .add => binaryWith p.minimalData (· + ·) s
  | .sub => binaryWith p.minimalData (· - ·) s
  | .boolAnd => binaryWith p.minimalData (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)) s
  | .boolOr => binaryWith p.minimalData (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)) s
  | .numEqual verify => do
    let s ← binaryWith p.minimalData (fun a b => boolNumber (a = b)) s
    if verify then verifyTop .numEqualVerify s else .ok s
  | .numNotEqual => binaryWith p.minimalData (fun a b => boolNumber (a ≠ b)) s
  | .lessThan => binaryWith p.minimalData (fun a b => boolNumber (a < b)) s
  | .greaterThan => binaryWith p.minimalData (fun a b => boolNumber (a > b)) s
  | .lessThanOrEqual => binaryWith p.minimalData (fun a b => boolNumber (a ≤ b)) s
  | .greaterThanOrEqual => binaryWith p.minimalData (fun a b => boolNumber (a ≥ b)) s
  | .min => binaryWith p.minimalData (fun a b => if a < b then a else b) s
  | .max => binaryWith p.minimalData (fun a b => if a > b then a else b) s
  | .within => withinWith p.minimalData s
  | .ripemd160 => hashTop Ripemd160.ripemd160 s
  | .sha1 => hashTop Sha1.sha1 s
  | .sha256 => hashTop Sha256.sha256 s
  | .hash160 => hashTop Hash160.hash160 s
  | .hash256 => hashTop Sha256.sha256d s
  | .codeSeparator =>
    .ok { s with codeSeparator := some (CodeSeparator.executed nextByte
      (UInt32.ofNat s.opcodePosition) (ctx.sigVersion = .tapscript)) }
  | .checkSig verify => checkSigWith p ctx verify s
  | .checkMultiSig verify => checkMultiSigWith p ctx verify s
  | .checkSigAdd => checkSigAddWith p ctx s

/-- Everything one loop iteration does before the stack-size check, under
the policy flags (`interpreter.cpp:446-482`). -/
def dispatchWith (p : PolicyFlags) (ctx : Context) (token : Token) (nextByte : Nat)
    (s : ExecState) : Except ScriptError ExecState := do
  if 520 < token.data.length then .error .pushSize else
  let s ← countOpcode ctx token.opcode s
  let op := Opcode.ofByte token.opcode
  if op.isDisabled then .error .disabledOpcode else
  if p.constScriptcode && decide (op = .codeSeparator ∧ ctx.sigVersion = .base) then
    .error .opCodeSeparator else
  if s.conditions.all id then
    if p.minimalData && decide (op = .pushData) && !checkMinimalPush token.data token.opcode then
      .error .minimalData
    else executeWith p ctx token.data nextByte op s
  else if op.isConditional then conditionalWith p ctx op false s
  else .ok s

/-- One iteration of the `EvalScript` loop under the policy flags. -/
def stepWith (p : PolicyFlags) (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    Except ScriptError ExecState :=
  dispatchWith p ctx token nextByte s >>= checkStackSize

end Interpreter

end BtcLean.Script
