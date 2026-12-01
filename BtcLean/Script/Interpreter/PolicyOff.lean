import BtcLean.Script.Interpreter.PolicyEval
import BtcLean.Script.Interpreter.Properties

/-!
  # With every policy flag off, the policy-aware interpreter is `eval`

  Every policy-aware definition (`…With`) applied to `PolicyFlags.none` is
  the consensus definition it extends. The policy rules are written with
  the policy flag first in each guard, so with the flag off most of these
  hold by definition; the walk, the signature deletion and the loop go by
  induction.

  Checked claims:
  * `checkSignatureEncodingWith_none`, `checkSignatureWith_none`,
    `checkSigWith_none`, `checkSigAddWith_none`, `matchSignaturesWith_none`,
    `deleteSignatures_false`, `checkMultiSigWith_none`: the signature
    opcodes.
  * `conditionalWith_none`, `checkLockTimeVerifyWith_none`,
    `checkSequenceVerifyWith_none`, `executeWith_none`,
    `dispatchWith_none`, `stepWith_none`: one step.
  * `runWith_none`, `evalStateWith_none`, `evalWith_none`: a whole script.
  * `runWith_nil`, `runWith_cons_of_read`, `runWith_cons_of_read_none`: how
    `runWith` unfolds on the next token.
-/

namespace BtcLean.Script

namespace Interpreter

/-- With every policy flag off, the signature encoding test is the
consensus one. -/
theorem checkSignatureEncodingWith_none (flags : Flags) (sig : List UInt8) :
    checkSignatureEncodingWith .none flags sig = checkSignatureEncoding flags sig := rfl

/-- With every policy flag off, one signature check is the consensus one. -/
theorem checkSignatureWith_none (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    checkSignatureWith .none ctx s sig pubkey = checkSignature ctx s sig pubkey := by
  rcases ctx with ⟨flags, sigVersion, checker, script⟩
  cases sigVersion <;> rfl

/-- With every policy flag off, `OP_CHECKSIG` is the consensus one. -/
theorem checkSigWith_none (ctx : Context) (verify : Bool) (s : ExecState) :
    checkSigWith .none ctx verify s = checkSig ctx verify s := by
  unfold checkSigWith checkSig
  simp only [checkSignatureWith_none]
  rfl

/-- With every policy flag off, `OP_CHECKSIGADD` is the consensus one. -/
theorem checkSigAddWith_none (ctx : Context) (s : ExecState) :
    checkSigAddWith .none ctx s = checkSigAdd ctx s := by
  unfold checkSigAddWith checkSigAdd
  simp only [checkSignatureWith_none]
  rfl

/-- With every policy flag off, the `OP_CHECKMULTISIG` walk is the consensus
one. -/
theorem matchSignaturesWith_none (ctx : Context) (code : List UInt8)
    (sigs keys : List (List UInt8)) :
    matchSignaturesWith .none ctx code sigs keys = matchSignatures ctx code sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> rfl
  | cons key keys ih =>
    cases sigs with
    | nil => rfl
    | cons sig sigs =>
      simp only [matchSignaturesWith, matchSignatures, ih]
      rfl

/-- Without CONST_SCRIPTCODE, deleting the signatures never fails and folds
`findAndDelete` over them. -/
theorem deleteSignatures_false (code : List UInt8) (sigs : List (List UInt8)) :
    deleteSignatures false code sigs =
      .ok (sigs.foldl (fun code sig => findAndDelete code (pushEncoding sig)) code) := by
  induction sigs generalizing code with
  | nil => rfl
  | cons sig sigs ih =>
    simp only [deleteSignatures, Bool.false_and, Bool.false_eq_true, ite_false, ih,
      List.foldl_cons]

/-- With every policy flag off, `OP_CHECKMULTISIG` is the consensus one. -/
theorem checkMultiSigWith_none (ctx : Context) (verify : Bool) (s : ExecState) :
    checkMultiSigWith .none ctx verify s = checkMultiSig ctx verify s := by
  rcases ctx with ⟨flags, sigVersion, checker, script⟩
  cases sigVersion <;> simp only [checkMultiSigWith, checkMultiSig, matchSignaturesWith_none] <;>
    simp only [PolicyFlags.none, deleteSignatures_false, ↓reduceIte] <;> rfl

/-- With every policy flag off, the conditional opcodes are the consensus
ones. -/
theorem conditionalWith_none (ctx : Context) (op : Opcode) (executing : Bool) (s : ExecState) :
    conditionalWith .none ctx op executing s = conditional ctx op executing s := rfl

/-- With every policy flag off, `OP_CHECKLOCKTIMEVERIFY` is the consensus
one. -/
theorem checkLockTimeVerifyWith_none (ctx : Context) (s : ExecState) :
    checkLockTimeVerifyWith .none ctx s = checkLockTimeVerify ctx s := rfl

/-- With every policy flag off, `OP_CHECKSEQUENCEVERIFY` is the consensus
one. -/
theorem checkSequenceVerifyWith_none (ctx : Context) (s : ExecState) :
    checkSequenceVerifyWith .none ctx s = checkSequenceVerify ctx s := rfl

/-- With every policy flag off, running an opcode is the consensus
semantics. -/
theorem executeWith_none (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) :
    executeWith .none ctx data nextByte op s = execute ctx data nextByte op s := by
  cases op <;>
    first
    | rfl
    | exact checkSigWith_none .. | exact checkSigAddWith_none .. | exact checkMultiSigWith_none ..

/-- With every policy flag off, one loop iteration before the stack-size check
is the consensus one. -/
theorem dispatchWith_none (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    dispatchWith .none ctx token nextByte s = dispatch ctx token nextByte s := by
  simp only [dispatchWith, dispatch, executeWith_none]
  rfl

/-- With every policy flag off, one loop iteration is the consensus one. -/
theorem stepWith_none (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    stepWith .none ctx token nextByte s = step ctx token nextByte s := by
  unfold stepWith step
  rw [dispatchWith_none]

/-- Running out of script succeeds with the current state exactly when no
conditional is open. -/
theorem runWith_nil (p : PolicyFlags) (ctx : Context) (s : ExecState) :
    runWith p ctx [] s = if s.conditions.isEmpty then .ok s else .error .unbalancedConditional := by
  rw [runWith]

/-- When the next token reads successfully, `runWith` steps on it and
continues with the bytes after it. -/
theorem runWith_cons_of_read {p : PolicyFlags} {ctx : Context} {op : UInt8}
    {tail after : List UInt8} {token : Token} (s : ExecState)
    (h : Token.read op tail = some (token, after)) :
    runWith p ctx (op :: tail) s =
      match stepWith p ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => runWith p ctx after next := by
  rw [runWith]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- A truncated token fails `runWith` with `badOpcode`. -/
theorem runWith_cons_of_read_none {p : PolicyFlags} {ctx : Context} {op : UInt8}
    {tail : List UInt8} (s : ExecState) (h : Token.read op tail = none) :
    runWith p ctx (op :: tail) s = .error .badOpcode := by
  rw [runWith]
  split
  · rfl
  · simp_all

/-- With every policy flag off, running the rest of a script is the
consensus run. -/
theorem runWith_none (ctx : Context) (rest : List UInt8) (s : ExecState) :
    runWith .none ctx rest s = run ctx rest s := by
  induction h : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil => rw [runWith, run]
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => rw [runWith_cons_of_read_none s hr, run_cons_of_read_none s hr]
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [runWith_cons_of_read s hr, run_cons_of_read s hr, stepWith_none]
        cases step ctx token (ctx.script.length - after.length) s with
        | error e => rfl
        | ok next => exact ih _ (h ▸ Token.read_progress hr) _ _ rfl

end Interpreter

/-- With every policy flag off, evaluating a script to its final state is
`evalState`. -/
theorem evalStateWith_none (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    evalStateWith .none flags sigVersion checker validationWeight script stack =
      evalState flags sigVersion checker validationWeight script stack := by
  simp only [evalStateWith, evalState, Interpreter.runWith_none]

/-- With every policy flag off, `evalWith` is `eval`: the consensus
interpreter. -/
theorem evalWith_none (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    evalWith .none flags sigVersion checker validationWeight script stack =
      eval flags sigVersion checker validationWeight script stack := by
  simp only [evalWith, eval, evalStateWith_none]

end BtcLean.Script
