import Txscript.Engine.Setup.WitnessParse

/-!
  # The Lean rule fails every spend `NewEngine`'s script checks reject

  After its flag checks, `NewEngine` rejects a spend before running anything
  when: the P2SH flag is set, the scriptPubKey is P2SH and the scriptSig is
  not push-only; the scriptSig or the scriptPubKey is longer than 10,000
  bytes; either fails to parse; or, under the witness flag, the scriptPubKey
  is a witness program and the scriptSig is not empty. This module proves
  that the Lean rule `verifyScript` fails each of these spends, for every
  spend context and witness. Statements use the rule's own tests
  (`isPayToScriptHash`, `isPushOnly`, `witnessProgram?`, `Token.tokenize`);
  `WitnessParse.lean` relates them to the Go helpers.

  Checked claims:
  * `run_error_of_tokenize_none`, `eval_error_of_tokenize_none`: the
    interpreter fails on a script that does not tokenize.
  * `verifyScript_error_of_legacy`, `verifyLegacyStacks_error`:
    `verifyScript` fails whenever its scriptSig-then-scriptPubKey step does,
    which fails when either evaluation fails.
  * `verifyScript_scriptSig_tooBig`, `verifyScript_scriptPubKey_tooBig`: a
    scriptSig or scriptPubKey above 10,000 bytes fails the rule.
  * `verifyScript_scriptSig_unparsed`, `verifyScript_scriptPubKey_unparsed`:
    a scriptSig or scriptPubKey that does not tokenize fails the rule.
  * `verifyScript_p2sh_notPushOnly`: under P2SH, a P2SH scriptPubKey with a
    scriptSig that is not push-only fails the rule.
  * `verifyScript_witnessMalleated`: under WITNESS, a witness-program
    scriptPubKey with a non-empty scriptSig fails the rule.
-/

namespace Perennial
namespace TxscriptEngine
namespace Setup

open _root_.BtcVerified.Script

/-- Running a script suffix that does not tokenize fails, from every state. -/
theorem run_error_of_tokenize_none (ctx : Context) :
    ∀ (rest : List UInt8) (s : ExecState), Token.tokenize rest = none →
      ∃ e, Interpreter.run ctx rest s = .error e := by
  intro rest
  induction rest using Token.tokenize.induct with
  | case1 => intro s h; simp [Token.tokenize] at h
  | case2 op tail hread =>
    intro s _
    exact ⟨_, Interpreter.run_cons_of_read_none s hread⟩
  | case3 op tail t after hread ih =>
    intro s h
    rw [Token.tokenize_cons, hread] at h
    simp only [Option.map_eq_none_iff] at h
    rw [Interpreter.run_cons_of_read s hread]
    cases hs : Interpreter.step ctx t (ctx.script.length - after.length) s with
    | error e => exact ⟨e, rfl⟩
    | ok next => exact ih next h

/-- Evaluating a script that does not tokenize fails. -/
theorem eval_error_of_tokenize_none {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    (stack : List (List UInt8)) (h : Token.tokenize script = none) :
    ∃ e, eval flags sigVersion checker validationWeight script stack = .error e := by
  unfold eval evalState
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨e, he⟩ :=
      run_error_of_tokenize_none ⟨flags, sigVersion, checker, script⟩ script
      (ExecState.initial stack validationWeight) h
    exact ⟨e, by rw [he]; rfl⟩


/-- `verifyScript` fails whenever its scriptSig-then-scriptPubKey step
`verifyLegacyStacks` fails. -/
theorem verifyScript_error_of_legacy {flags : Flags} {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} (witness : List (List UInt8)) {e : SpendError}
    (h : verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig scriptPubKey =
      .error e) :
    verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  simp [verifyScript, h, bind, Except.bind]

/-- `verifyLegacyStacks` fails when evaluating the scriptSig fails, or
evaluating the scriptPubKey fails on every stack. -/
theorem verifyLegacyStacks_error {flags : Flags} {checker : SignatureChecker}
    {scriptSig scriptPubKey : List UInt8}
    (h : (∃ e, eval flags .base checker 0 scriptSig [] = .error e) ∨
      ∀ stack, ∃ e, eval flags .base checker 0 scriptPubKey stack = .error e) :
    ∃ e, verifyLegacyStacks flags checker scriptSig scriptPubKey = .error e := by
  unfold verifyLegacyStacks
  cases hs : eval flags .base checker 0 scriptSig [] with
  | error e => exact ⟨_, rfl⟩
  | ok stack =>
    rcases h with ⟨e, he⟩ | h
    · rw [he] at hs; cases hs
    · obtain ⟨e, he⟩ := h stack
      exact ⟨_, by simp only [he]; rfl⟩

/-- A scriptSig of more than 10,000 bytes fails `verifyScript` with
`scriptSize`. -/
theorem verifyScript_scriptSig_tooBig (flags : Flags) (ctx : SpendContext)
    {scriptSig : List UInt8} (scriptPubKey : List UInt8) (witness : List (List UInt8))
    (h : 10000 < scriptSig.length) :
    verifyScript flags ctx scriptSig scriptPubKey witness = .error (.script .scriptSize) := by
  apply verifyScript_error_of_legacy
  simp [verifyLegacyStacks, Interpreter.eval_of_length_gt [] (sigVersion := .base) rfl h]

/-- A scriptPubKey of more than 10,000 bytes fails `verifyScript`. -/
theorem verifyScript_scriptPubKey_tooBig (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) {scriptPubKey : List UInt8} (witness : List (List UInt8))
    (h : 10000 < scriptPubKey.length) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  obtain ⟨e, he⟩ := verifyLegacyStacks_error (flags := flags)
    (checker := ctx.signatureChecker none none) (scriptSig := scriptSig)
    (Or.inr fun stack => ⟨_, Interpreter.eval_of_length_gt stack (sigVersion := .base) rfl h⟩)
  exact ⟨e, verifyScript_error_of_legacy witness he⟩

/-- A scriptSig that does not tokenize fails `verifyScript`. -/
theorem verifyScript_scriptSig_unparsed (flags : Flags) (ctx : SpendContext)
    {scriptSig : List UInt8} (scriptPubKey : List UInt8) (witness : List (List UInt8))
    (h : Token.tokenize scriptSig = none) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  obtain ⟨e, he⟩ := verifyLegacyStacks_error (flags := flags)
    (checker := ctx.signatureChecker none none) (scriptPubKey := scriptPubKey)
    (Or.inl (eval_error_of_tokenize_none [] h))
  exact ⟨e, verifyScript_error_of_legacy witness he⟩

/-- A scriptPubKey that does not tokenize fails `verifyScript`. -/
theorem verifyScript_scriptPubKey_unparsed (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) {scriptPubKey : List UInt8} (witness : List (List UInt8))
    (h : Token.tokenize scriptPubKey = none) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  obtain ⟨e, he⟩ := verifyLegacyStacks_error (flags := flags)
    (checker := ctx.signatureChecker none none) (scriptSig := scriptSig)
    (Or.inr fun stack => eval_error_of_tokenize_none stack h)
  exact ⟨e, verifyScript_error_of_legacy witness he⟩

/-- Under P2SH, a P2SH scriptPubKey with a scriptSig that is not push-only
fails `verifyScript`. -/
theorem verifyScript_p2sh_notPushOnly {flags : Flags} (hp2sh : flags.p2sh = true)
    (ctx : SpendContext) {scriptSig scriptPubKey : List UInt8} (witness : List (List UInt8))
    (hpk : isPayToScriptHash scriptPubKey = true) (hsig : isPushOnly scriptSig = false) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  cases hl : verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig
      scriptPubKey with
  | error e => exact ⟨e, verifyScript_error_of_legacy witness hl⟩
  | ok stack =>
    have hp : verifyPayToScriptHash flags ctx scriptSig witness stack =
        .error .sigPushOnly := by
      simp [verifyPayToScriptHash, hsig]
    unfold verifyScript
    simp only [hl, bind, Except.bind, hp2sh, hpk, Bool.and_self, ite_true, hp]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- Under WITNESS, a scriptPubKey that is a witness program with a non-empty
scriptSig fails `verifyScript`. -/
theorem verifyScript_witnessMalleated {flags : Flags} (hwit : flags.witness = true)
    (ctx : SpendContext) {scriptSig scriptPubKey : List UInt8} (witness : List (List UInt8))
    {version : Nat} {program : List UInt8}
    (hpk : witnessProgram? scriptPubKey = some (version, program)) (hsig : scriptSig ≠ []) :
    ∃ e, verifyScript flags ctx scriptSig scriptPubKey witness = .error e := by
  cases hl : verifyLegacyStacks flags (ctx.signatureChecker none none) scriptSig
      scriptPubKey with
  | error e => exact ⟨e, verifyScript_error_of_legacy witness hl⟩
  | ok stack =>
    unfold verifyScript
    simp [hl, bind, Except.bind, hwit, hpk, hsig]

end Setup
end TxscriptEngine
end Perennial
