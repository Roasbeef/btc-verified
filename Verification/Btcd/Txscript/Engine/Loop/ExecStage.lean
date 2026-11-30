import Txscript.Engine.Loop.ExecModel

/-!
  # The script stages of a spend and their continuations

  The engine runs the scripts of one spend in stages (`ExecModel.lean`):
  the scriptSig (`Stage.sig`), the scriptPubKey on the scriptSig's stack
  `st0` (`Stage.pk st0`), under BIP16 the redeem script on the rest of
  `st0` (`Stage.redeem st0`), and a witness script (`Stage.witness`).
  `Stage.cont P stage r` is the engine-order verdict of the spend `P` once
  the running script has produced `r` (its whole-script `Interpreter.run`
  result): the remaining stages of `goVerify`, and for a witness script the
  implicit clean-stack check (`finishClean`).

  `SpendParams` fixes the spend: the flag word, the spend context, the two
  scripts, the witness, the P2SH bit and the recorded witness program.

  Checked claims:
  * `verdict_eq_sig`, `verdict_eq_pk`: the spend's engine-order verdict is the
    continuation of the first stage applied to the run of the first script.
  * `cont_sig_ok`: after the scriptSig, the verdict is the scriptPubKey
    stage's continuation of the scriptPubKey's run.
  * `cont_pk_bip16`, `cont_redeem_ok`: the BIP16 stage transition.
  * `finishClean_initial`: an empty witness script leaves the clean-stack check
    on its initial stack.
-/

namespace Perennial
namespace TxscriptEngine
namespace Exec

open _root_.BtcVerified.Script
open _root_.BtcVerified.Script.Interpreter

/-- The spend whose scripts the engine runs (module header). -/
structure SpendParams where
  /-- The flag word. -/
  word : BitVec 32
  /-- The spend: transaction, input index and spent outputs. -/
  sc : SpendContext
  /-- The scriptSig. -/
  sig : List UInt8
  /-- The scriptPubKey. -/
  pk : List UInt8
  /-- The input's witness, bottom element first. -/
  witness : List (List UInt8)
  /-- The P2SH bit. -/
  bip16 : Bool
  /-- The recorded witness program. -/
  wp : Option (Nat × List UInt8)

namespace SpendParams

/-- The consensus flags of the flag word. -/
def flags (P : SpendParams) : Flags := flagsOf P.word

/-- The checker of the legacy stages. -/
def chk (P : SpendParams) : SignatureChecker := P.sc.signatureChecker none none

/-- The spend's engine-order verdict. -/
def verdict (P : SpendParams) : Bool :=
  goVerify P.flags P.sc P.sig P.pk P.witness P.bip16 P.wp

/-- The rule's context of a legacy stage running `script`. -/
def legacyCtx (P : SpendParams) (script : List UInt8) : Context :=
  ⟨P.flags, .base, P.chk, script⟩

/-- What follows the scriptPubKey (module header): under BIP16 a true top and
the redeem stage, otherwise a true top and then the recorded witness program,
if any. -/
def afterPk (P : SpendParams) (st0 st1 : List (List UInt8)) : Bool :=
  if P.bip16 then topTrue st1 && goRedeem P.flags P.sc P.witness P.wp st0
  else
    match P.wp with
    | some (v, p) => topTrue st1 && okB (verifyWitnessProgram P.flags P.sc P.witness v p false)
    | none => topTrue st1

end SpendParams

/-- The stage the engine is in (module header). -/
inductive Stage where
  /-- Running the scriptSig. -/
  | sig
  /-- Running the scriptPubKey on the scriptSig's stack. -/
  | pk (st0 : List (List UInt8))
  /-- Running the redeem script, the top of `st0`, on the rest of `st0`. -/
  | redeem (st0 : List (List UInt8))
  /-- Running a witness script. -/
  | witness

/-- The implicit clean-stack check after a witness script: exactly one
element, which is true. -/
def finishClean : Except ScriptError ExecState → Bool
  | .ok s =>
    match s.stack with
    | [top] => castToBool top
    | _ => false
  | .error _ => false

/-- **The continuation of a stage** (module header): the engine-order verdict
once the running script has produced `r`. -/
def Stage.cont (P : SpendParams) : Stage → Except ScriptError ExecState → Bool
  | .sig, r =>
    match r with
    | .error _ => false
    | .ok s =>
      match runScript P.flags P.chk P.pk s.stack with
      | .error _ => false
      | .ok st1 => P.afterPk s.stack st1
  | .pk st0, r =>
    match r with
    | .error _ => false
    | .ok s => P.afterPk st0 s.stack
  | .redeem _, r =>
    match r with
    | .error _ => false
    | .ok s =>
      match P.wp with
      | some (v, p) =>
        topTrue s.stack && okB (verifyWitnessProgram P.flags P.sc P.witness v p true)
      | none => topTrue s.stack
  | .witness, r => finishClean r

/-- With a non-empty scriptSig, the verdict is the scriptSig stage's
continuation of the scriptSig's run. -/
theorem verdict_eq_sig (P : SpendParams) :
    P.verdict = Stage.sig.cont P
      (run (P.legacyCtx P.sig) P.sig (ExecState.initial [] 0)) := by
  simp only [SpendParams.verdict, goVerify, Stage.cont, runScript, SpendParams.legacyCtx,
    SpendParams.chk, SpendParams.afterPk]
  cases h1 : run ⟨P.flags, .base, P.sc.signatureChecker none none, P.sig⟩ P.sig
    (ExecState.initial [] 0) with
  | error e => rfl
  | ok s =>
    simp only [Except.map]
    cases run ⟨P.flags, .base, P.sc.signatureChecker none none, P.pk⟩ P.pk
      (ExecState.initial s.stack 0) <;> rfl

/-- With an empty scriptSig, the verdict is the scriptPubKey stage's
continuation (on the empty stack) of the scriptPubKey's run. -/
theorem verdict_eq_pk (P : SpendParams) (h : P.sig = []) :
    P.verdict = (Stage.pk []).cont P
      (run (P.legacyCtx P.pk) P.pk (ExecState.initial [] 0)) := by
  have h0 : runScript P.flags P.chk P.sig [] = .ok [] := by
    rw [h]; simp [runScript, run_nil, ExecState.initial, Except.map]
  simp only [SpendParams.chk] at h0
  simp only [SpendParams.verdict, goVerify, Stage.cont, SpendParams.legacyCtx, SpendParams.chk]
  rw [h0]
  simp only [runScript, SpendParams.afterPk]
  cases run ⟨P.flags, .base, P.sc.signatureChecker none none, P.pk⟩ P.pk
    (ExecState.initial [] 0) <;> rfl

/-- After the scriptSig ends in `s`, the verdict is the scriptPubKey stage's
continuation of the scriptPubKey's run on `s.stack`. -/
theorem cont_sig_ok (P : SpendParams) (s : ExecState) :
    Stage.sig.cont P (.ok s) = (Stage.pk s.stack).cont P
      (run (P.legacyCtx P.pk) P.pk (ExecState.initial s.stack 0)) := by
  simp only [Stage.cont, runScript, SpendParams.legacyCtx]
  cases run ⟨P.flags, .base, P.chk, P.pk⟩ P.pk (ExecState.initial s.stack 0) <;> rfl

/-- Under BIP16, after the scriptPubKey ends in `s` with a true top, the
verdict is the redeem stage's (for the saved stack `redeem :: rest`)
continuation of the redeem script's run on `rest`, provided it parses. -/
theorem cont_pk_bip16 (P : SpendParams) (hb : P.bip16 = true) (redeem : List UInt8)
    (rest : List (List UInt8)) (s : ExecState) (ht : topTrue s.stack = true)
    (htok : (Token.tokenize redeem).isSome = true) :
    (Stage.pk (redeem :: rest)).cont P (.ok s) = (Stage.redeem (redeem :: rest)).cont P
      (run (P.legacyCtx redeem) redeem (ExecState.initial rest 0)) := by
  simp only [Stage.cont, SpendParams.afterPk, hb, ↓reduceIte, ht, Bool.true_and, goRedeem,
    htok, runScript, SpendParams.legacyCtx, SpendParams.chk]
  cases run ⟨P.flags, .base, P.sc.signatureChecker none none, redeem⟩ redeem
    (ExecState.initial rest 0) <;> rfl

/-- The redeem stage's continuation of a success depends only on the final
stack and the recorded program. -/
theorem cont_redeem_ok (P : SpendParams) (st0 : List (List UInt8)) (s : ExecState) :
    (Stage.redeem st0).cont P (.ok s) = match P.wp with
      | some (v, p) =>
        topTrue s.stack && okB (verifyWitnessProgram P.flags P.sc P.witness v p true)
      | none => topTrue s.stack := rfl

/-- An empty witness script leaves the clean-stack check on its initial
stack. -/
theorem finishClean_initial (ctx : Context) (st : List (List UInt8)) (w : Int) :
    finishClean (run ctx [] (ExecState.initial st w)) = match st with
      | [top] => castToBool top
      | _ => false := by
  simp [run_nil, ExecState.initial, finishClean]

end Exec
end TxscriptEngine
end Perennial
