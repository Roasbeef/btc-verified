import BtcLean.Script.Spend.SpendQueries
import BtcLean.Script.Interpreter.EvalStrategy

/-!
  # The spend rule as a strategy over its checks

  `Interpreter.EvalStrategy` restates a script run as a `Strategy` whose
  only access to the checker is asking `Query` values, and proves it equal
  to `eval` and its questions equal to `evalQueries`. This module does the
  same for the spend rule.

  Two steps take a `SignatureChecker` and consult it only through `eval`:
  `verifyLegacyStacksStrategy` (with `verifyLegacyStrategy`) and
  `executeWitnessScriptStrategy` are their strategies over `Query`, built
  from `evalStrategy`.

  The rest of the rule takes a `SpendChecker`. Its strategies ask
  `SpendQuery` values. A script run inside it is the run's strategy with
  each question translated by `SpendQuery.answerStrategy`: an ECDSA,
  lock-time or sequence query becomes the same spend query; a Schnorr query
  becomes the spend query with the leaf's BIP342 extension, or, without a
  tapleaf hash, is answered with `schnorrSig` and asks nothing, exactly as
  `SpendChecker.signatureChecker` answers it. The answer comes back with
  its error renamed by `SpendContext.schnorrScriptError`, as that checker
  renames it. `SpendQuery.liftStrategy` is this translation, and
  `run_liftStrategy` and `path_liftStrategy` say it runs the original under
  `sc.signatureChecker annex leaf` and asks `SpendQuery.lift` of the
  original's questions. The Taproot key path asks its one Schnorr query
  directly.

  Each strategy follows the control flow of the `…By` definition of
  `Spend.VerifyScriptBy` (or of `verifyLegacyStacks` and
  `executeWitnessScript`) line for line, and no strategy takes a checker.
  The theorems prove, under the answers of any spend checker `sc`, that the
  strategy runs to the rule under `sc` and asks the hand-written query list
  under `sc`. The query lists of `Spend.Queries` and `Spend.SpendQueries`
  are therefore exactly the questions of a computation that reaches the
  spend checker only by asking them. As for scripts, this is not a minimality
  claim: an asked question's answer can be discarded.

  Checked claims:
  * `run_verifyLegacyStacksStrategy`, `path_verifyLegacyStacksStrategy`,
    `run_verifyLegacyStrategy`, `path_verifyLegacyStrategy`,
    `run_executeWitnessScriptStrategy`, `path_executeWitnessScriptStrategy`:
    under a checker's answers, the legacy rule and a witness script run to
    their results under that checker and ask `verifyLegacyQueries` and
    `executeWitnessScriptQueries`.
  * `SpendQuery.run_liftStrategy`, `SpendQuery.path_liftStrategy`: a
    translated script strategy runs as the original under the checker the
    spend checker builds, and asks the lifted questions.
  * `run_verifyTaprootStrategy`, `path_verifyTaprootStrategy`,
    `run_verifyWitnessProgramStrategy`, `path_verifyWitnessProgramStrategy`,
    `run_verifyPayToScriptHashStrategy`,
    `path_verifyPayToScriptHashStrategy`, `run_verifyScriptStrategy`,
    `path_verifyScriptStrategy`, `run_scriptCheckStrategy`,
    `path_scriptCheckStrategy`: under a spend checker's answers, each step
    runs to its `…By` form and asks its `…Queries` list.
  * `run_verifyScriptStrategy_spendChecker`,
    `run_scriptCheckStrategy_spendChecker`: under the transaction's own
    answers, the strategies run to `verifyScript` and `scriptCheck`.
-/

namespace BtcLean.Script

open Interpreter
open Strategy (run_bind path_bind run_pure path_pure run_query path_query)

/-- Binding a success runs the continuation on its value. -/
private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a :=
  rfl

/-! ## The checker-taking steps -/

/-- `verifyLegacyStacks` as a strategy over the checker. -/
def verifyLegacyStacksStrategy (flags : Flags) (scriptSig scriptPubKey : List UInt8) :
    QueryStrategy (Except SpendError (List (List UInt8))) := do
  let sigResult ← evalStrategy flags .base 0 scriptSig []
  match sigResult with
  | .error e => pure (.error (.script e))
  | .ok stack => do
    let pubKeyResult ← evalStrategy flags .base 0 scriptPubKey stack
    pure <| match pubKeyResult with
      | .error e => .error (.script e)
      | .ok [] => .error .evalFalse
      | .ok (top :: _) => if castToBool top then .ok stack else .error .evalFalse

/-- `verifyLegacy` as a strategy over the checker. -/
def verifyLegacyStrategy (flags : Flags) (scriptSig scriptPubKey : List UInt8) :
    QueryStrategy (Except SpendError Unit) := do
  let result ← verifyLegacyStacksStrategy flags scriptSig scriptPubKey
  pure (result.map fun _ => ())

/-- `executeWitnessScript` as a strategy over the checker. -/
def executeWitnessScriptStrategy (flags : Flags) (sigVersion : SigVersion)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    QueryStrategy (Except SpendError Unit) :=
  if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .found then pure (.ok ())
  else if sigVersion = .tapscript ∧ OpSuccessScan.scan script = .malformed then
    pure (.error (.script .badOpcode))
  else if sigVersion = .tapscript ∧ 1000 < stack.length then pure (.error (.script .stackSize))
  else if stack.any (fun element => 520 < element.length) then pure (.error (.script .pushSize))
  else do
    let result ← evalStrategy flags sigVersion validationWeight script stack
    pure <| match result with
      | .error e => .error (.script e)
      | .ok [top] => if castToBool top then .ok () else .error .evalFalse
      | .ok _ => .error .cleanStack

/-- Under a checker's answers, the legacy strategy runs to `verifyLegacyStacks`
under that checker. -/
theorem run_verifyLegacyStacksStrategy (flags : Flags) (c : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    (verifyLegacyStacksStrategy flags scriptSig scriptPubKey).run c.answer =
      verifyLegacyStacks flags c scriptSig scriptPubKey := by
  unfold verifyLegacyStacksStrategy verifyLegacyStacks
  simp only [run_bind, run_evalStrategy]
  cases eval flags .base c 0 scriptSig [] with
  | error e => rfl
  | ok stack =>
    simp only [run_bind, run_pure, run_evalStrategy]
    rfl

/-- Under a checker's answers, the legacy strategy asks `verifyLegacyQueries`
under that checker. -/
theorem path_verifyLegacyStacksStrategy (flags : Flags) (c : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    (verifyLegacyStacksStrategy flags scriptSig scriptPubKey).path c.answer =
      verifyLegacyQueries flags c scriptSig scriptPubKey := by
  unfold verifyLegacyStacksStrategy verifyLegacyQueries
  simp only [path_bind, run_evalStrategy, path_evalStrategy]
  cases eval flags .base c 0 scriptSig [] with
  | error e => rfl
  | ok stack => simp only [path_bind, path_pure, List.append_nil, path_evalStrategy]

/-- Under a checker's answers, the legacy verdict strategy runs to
`verifyLegacy` under that checker. -/
theorem run_verifyLegacyStrategy (flags : Flags) (c : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    (verifyLegacyStrategy flags scriptSig scriptPubKey).run c.answer =
      verifyLegacy flags c scriptSig scriptPubKey := by
  simp only [verifyLegacyStrategy, verifyLegacy, run_bind, run_pure,
    run_verifyLegacyStacksStrategy]

/-- Under a checker's answers, the legacy verdict strategy asks
`verifyLegacyQueries` under that checker. -/
theorem path_verifyLegacyStrategy (flags : Flags) (c : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    (verifyLegacyStrategy flags scriptSig scriptPubKey).path c.answer =
      verifyLegacyQueries flags c scriptSig scriptPubKey := by
  simp only [verifyLegacyStrategy, path_bind, path_pure, List.append_nil,
    path_verifyLegacyStacksStrategy]

/-- Under a checker's answers, the witness-script strategy runs to
`executeWitnessScript` under that checker. -/
theorem run_executeWitnessScriptStrategy (flags : Flags) (sigVersion : SigVersion)
    (c : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) :
    (executeWitnessScriptStrategy flags sigVersion validationWeight script stack).run c.answer =
      executeWitnessScript flags sigVersion c validationWeight script stack := by
  unfold executeWitnessScriptStrategy executeWitnessScript
  split_ifs
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [run_bind, run_pure, run_evalStrategy]
    rfl

/-- Under a checker's answers, the witness-script strategy asks
`executeWitnessScriptQueries` under that checker. -/
theorem path_executeWitnessScriptStrategy (flags : Flags) (sigVersion : SigVersion)
    (c : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) :
    (executeWitnessScriptStrategy flags sigVersion validationWeight script stack).path c.answer =
      executeWitnessScriptQueries flags sigVersion c validationWeight script stack := by
  unfold executeWitnessScriptStrategy executeWitnessScriptQueries
  split_ifs
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [path_bind, path_pure, List.append_nil, path_evalStrategy]

/-! ## Translating script questions to spend questions -/

/-- A strategy whose oracle is a spend checker: it asks `SpendQuery` values
and receives the spend checker's answers. -/
abbrev SpendStrategy (α : Type) : Type :=
  Strategy SpendQuery (Except SpendError Bool) α

namespace SpendQuery

/-- The spend-checker strategy that answers one query of a script run under
the checker built for an annex and tapleaf hash: ask the same ECDSA,
lock-time or sequence query; ask the Schnorr query with the leaf's
extension, or answer `schnorrSig` without a tapleaf hash; rename the
answer's error to the interpreter's code. -/
def answerStrategy (annex : Option (List UInt8)) (tapleafHash : Option Hash256) :
    Query → SpendStrategy (Except ScriptError Bool)
  | .ecdsa sig pubkey scriptCode sigVersion => do
    let answer ← Strategy.query (.ecdsa sig pubkey scriptCode sigVersion)
    pure (answer.mapError SpendContext.schnorrScriptError)
  | .schnorr sig pubkey codeSeparatorPosition =>
    match tapleafHash with
    | none => pure (.error .schnorrSig)
    | some leaf => do
      let answer ← Strategy.query (.schnorr annex
        (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition }) sig pubkey)
      pure (answer.mapError SpendContext.schnorrScriptError)
  | .lockTime n => do
    let answer ← Strategy.query (.lockTime n)
    pure (answer.mapError SpendContext.schnorrScriptError)
  | .sequence n => do
    let answer ← Strategy.query (.sequence n)
    pure (answer.mapError SpendContext.schnorrScriptError)

/-- A script strategy as a spend-checker strategy, for a run under the checker
built for an annex and tapleaf hash: every question translated by
`answerStrategy`. -/
def liftStrategy {α : Type} (annex : Option (List UInt8)) (tapleafHash : Option Hash256)
    (t : QueryStrategy α) : SpendStrategy α :=
  t.translate (answerStrategy annex tapleafHash)

/-- Under a spend checker's answers, the strategy for one script query runs to
the answer the checker built from the spend checker gives it. -/
theorem run_answerStrategy (sc : SpendChecker) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) (q : Query) :
    (answerStrategy annex tapleafHash q).run sc.answer =
      (sc.signatureChecker annex tapleafHash).answer q := by
  cases q with
  | ecdsa sig pubkey scriptCode sigVersion => rfl
  | schnorr sig pubkey codeSeparatorPosition =>
    cases tapleafHash with
    | none => rfl
    | some leaf =>
      simp only [answerStrategy, run_bind, run_query, run_pure, SpendChecker.answer,
        SignatureChecker.answer, SpendChecker.signatureChecker]
      cases sc.checkSchnorr _ _ _ _ <;> rfl
  | lockTime n => rfl
  | sequence n => rfl

/-- Under a spend checker's answers, the strategy for one script query asks
`ofQuery` of it. -/
theorem path_answerStrategy (sc : SpendChecker) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) (q : Query) :
    (answerStrategy annex tapleafHash q).path sc.answer = ofQuery annex tapleafHash q := by
  cases q with
  | ecdsa sig pubkey scriptCode sigVersion => rfl
  | schnorr sig pubkey codeSeparatorPosition => cases tapleafHash <;> rfl
  | lockTime n => rfl
  | sequence n => rfl

/-- Under a spend checker's answers, a lifted script strategy runs as the
original under the checker the spend checker builds for the annex and
tapleaf hash. -/
theorem run_liftStrategy {α : Type} (sc : SpendChecker) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) (t : QueryStrategy α) :
    (liftStrategy annex tapleafHash t).run sc.answer =
      t.run (sc.signatureChecker annex tapleafHash).answer := by
  rw [liftStrategy, Strategy.run_translate]
  congr 1
  funext q
  exact run_answerStrategy sc annex tapleafHash q

/-- Under a spend checker's answers, a lifted script strategy asks the lifted
questions the original asks under the checker the spend checker builds for
the annex and tapleaf hash. -/
theorem path_liftStrategy {α : Type} (sc : SpendChecker) (annex : Option (List UInt8))
    (tapleafHash : Option Hash256) (t : QueryStrategy α) :
    (liftStrategy annex tapleafHash t).path sc.answer =
      lift annex tapleafHash (t.path (sc.signatureChecker annex tapleafHash).answer) := by
  have h : (fun q => (answerStrategy annex tapleafHash q).run sc.answer) =
      (sc.signatureChecker annex tapleafHash).answer :=
    funext (run_answerStrategy sc annex tapleafHash)
  rw [liftStrategy, Strategy.path_translate, h, lift]
  congr 1
  funext q
  exact path_answerStrategy sc annex tapleafHash q

end SpendQuery

/-! ## The spend-checker steps -/

/-- `verifyTaprootBy` as a strategy over the spend checker. -/
def verifyTaprootStrategy (flags : Flags) (witness : List (List UInt8)) (program : List UInt8) :
    SpendStrategy (Except SpendError Unit) :=
  let annex := Taproot.annex? witness
  match (Taproot.stripAnnex witness).reverse with
  | [] => pure (.error .witnessProgramWitnessEmpty)
  | [sig] => do
    let verified ← Strategy.query (.schnorr annex none sig program)
    pure (verified.map fun _ => ())
  | control :: script :: inputs =>
    match Taproot.ControlBlock.parse control with
    | none => pure (.error .taprootWrongControlSize)
    | some cb =>
      if !Taproot.verifyScriptPath program control script then
        pure (.error .witnessProgramMismatch)
      else if cb.leafVersion = tapscriptLeafVersion then
        SpendQuery.liftStrategy annex (some (tapleafHash cb.leafVersion script))
          (executeWitnessScriptStrategy flags .tapscript (witnessSerializedSize witness + 50)
            script inputs)
      else pure (.ok ())

/-- `verifyWitnessProgramBy` as a strategy over the spend checker. -/
def verifyWitnessProgramStrategy (flags : Flags) (witness : List (List UInt8)) (version : Nat)
    (program : List UInt8) (isP2sh : Bool) : SpendStrategy (Except SpendError Unit) :=
  if version = 0 then
    if program.length = 32 then
      match witness.getLast? with
      | none => pure (.error .witnessProgramWitnessEmpty)
      | some script =>
        if Sha256.sha256 script = program then
          SpendQuery.liftStrategy none none
            (executeWitnessScriptStrategy flags .witnessV0 0 script witness.dropLast.reverse)
        else pure (.error .witnessProgramMismatch)
    else if program.length = 20 then
      if witness.length = 2 then
        SpendQuery.liftStrategy none none
          (executeWitnessScriptStrategy flags .witnessV0 0 (payToWitnessKeyHashScript program)
            witness.reverse)
      else pure (.error .witnessProgramMismatch)
    else pure (.error .witnessProgramWrongLength)
  else if version = 1 ∧ program.length = 32 ∧ isP2sh = false then
    if flags.taproot then verifyTaprootStrategy flags witness program else pure (.ok ())
  else pure (.ok ())

/-- `verifyPayToScriptHashBy` as a strategy over the spend checker. -/
def verifyPayToScriptHashStrategy (flags : Flags) (scriptSig : List UInt8)
    (witness : List (List UInt8)) (stack : List (List UInt8)) :
    SpendStrategy (Except SpendError Bool) :=
  if !isPushOnly scriptSig then pure (.error .sigPushOnly) else
  match stack with
  | [] => pure (.error .evalFalse)
  | redeemScript :: rest => do
    let result ← SpendQuery.liftStrategy none none (evalStrategy flags .base 0 redeemScript rest)
    match result with
    | .error e => pure (.error (.script e))
    | .ok [] => pure (.error .evalFalse)
    | .ok (top :: _) =>
      if !castToBool top then pure (.error .evalFalse) else
      match flags.witness, witnessProgram? redeemScript with
      | true, some (version, program) =>
        if scriptSig ≠ pushEncoding redeemScript then pure (.error .witnessMalleatedP2sh)
        else do
          let verified ← verifyWitnessProgramStrategy flags witness version program true
          pure (verified.map fun _ => true)
      | _, _ => pure (.ok false)

/-- `verifyScriptBy` as a strategy over the spend checker. -/
def verifyScriptStrategy (flags : Flags) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) : SpendStrategy (Except SpendError Unit) := do
  let legacy ← SpendQuery.liftStrategy none none
    (verifyLegacyStacksStrategy flags scriptSig scriptPubKey)
  match legacy with
  | .error e => pure (.error e)
  | .ok stack => do
    let bareWitness ← match flags.witness, witnessProgram? scriptPubKey with
      | true, some (version, program) =>
        if scriptSig ≠ [] then pure (.error .witnessMalleated)
        else do
          let verified ← verifyWitnessProgramStrategy flags witness version program false
          pure (verified.map fun _ => true)
      | _, _ => pure (.ok false)
    match bareWitness with
    | .error e => pure (.error e)
    | .ok bareWitness => do
      let p2shWitness ←
        if flags.p2sh && isPayToScriptHash scriptPubKey then
          verifyPayToScriptHashStrategy flags scriptSig witness stack
        else pure (.ok false)
      pure do
        let p2shWitness ← p2shWitness
        if flags.witness && !(bareWitness || p2shWitness) && !witness.isEmpty then
          .error .witnessUnexpected
        else .ok ()

/-- `scriptCheckBy` as a strategy over the spend checker. -/
def scriptCheckStrategy (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx) :
    SpendStrategy Bool :=
  if coins.length ≠ tx.body.inputs.val.length then pure false else
  match tx.body.inputs.val[i]?, coins[i]? with
  | some input, some coin => do
    let result ← verifyScriptStrategy flags input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i)
    pure (spendVerdict result)
  | _, _ => pure false

/-! ## The strategies are the rule -/

/-- Under a spend checker's answers, the Taproot strategy runs to
`verifyTaprootBy` under that spend checker. -/
theorem run_verifyTaprootStrategy (flags : Flags) (sc : SpendChecker)
    (witness : List (List UInt8)) (program : List UInt8) :
    (verifyTaprootStrategy flags witness program).run sc.answer =
      verifyTaprootBy flags sc witness program := by
  unfold verifyTaprootStrategy verifyTaprootBy
  simp only
  cases (Taproot.stripAnnex witness).reverse with
  | nil => rfl
  | cons first others =>
    cases others with
    | nil =>
      simp only [run_bind, run_query, run_pure, SpendChecker.answer]
      cases sc.checkSchnorr _ _ _ _ <;> rfl
    | cons script inputs =>
      simp only
      cases Taproot.ControlBlock.parse first with
      | none => rfl
      | some cb =>
        simp only
        split_ifs
        · rfl
        · simp only [SpendQuery.run_liftStrategy, run_executeWitnessScriptStrategy]
        · rfl

/-- Under a spend checker's answers, the Taproot strategy asks
`verifyTaprootQueries` under that spend checker. -/
theorem path_verifyTaprootStrategy (flags : Flags) (sc : SpendChecker)
    (witness : List (List UInt8)) (program : List UInt8) :
    (verifyTaprootStrategy flags witness program).path sc.answer =
      verifyTaprootQueries flags sc witness program := by
  unfold verifyTaprootStrategy verifyTaprootQueries
  simp only
  cases (Taproot.stripAnnex witness).reverse with
  | nil => rfl
  | cons first others =>
    cases others with
    | nil => rfl
    | cons script inputs =>
      simp only
      cases Taproot.ControlBlock.parse first with
      | none => rfl
      | some cb =>
        simp only
        split_ifs
        · rfl
        · simp only [SpendQuery.path_liftStrategy, path_executeWitnessScriptStrategy]
        · rfl

/-- Under a spend checker's answers, the witness-program strategy runs to
`verifyWitnessProgramBy` under that spend checker. -/
theorem run_verifyWitnessProgramStrategy (flags : Flags) (sc : SpendChecker)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    (verifyWitnessProgramStrategy flags witness version program isP2sh).run sc.answer =
      verifyWitnessProgramBy flags sc witness version program isP2sh := by
  unfold verifyWitnessProgramStrategy verifyWitnessProgramBy
  by_cases h0 : version = 0
  · simp only [ite_eq_left h0]
    by_cases h32 : program.length = 32
    · simp only [ite_eq_left h32]
      cases witness.getLast? with
      | none => rfl
      | some script =>
        simp only
        by_cases hs : Sha256.sha256 script = program
        · simp only [ite_eq_left hs, SpendQuery.run_liftStrategy, run_executeWitnessScriptStrategy]
        · simp only [ite_eq_right hs, run_pure]
    · simp only [ite_eq_right h32]
      by_cases h20 : program.length = 20
      · simp only [ite_eq_left h20]
        by_cases h2 : witness.length = 2
        · simp only [ite_eq_left h2, SpendQuery.run_liftStrategy, run_executeWitnessScriptStrategy]
        · simp only [ite_eq_right h2, run_pure]
      · simp only [ite_eq_right h20, run_pure]
  · simp only [ite_eq_right h0]
    by_cases h1 : version = 1 ∧ program.length = 32 ∧ isP2sh = false
    · simp only [ite_eq_left h1]
      by_cases ht : flags.taproot = true
      · simp only [ite_eq_left ht, run_verifyTaprootStrategy]
      · simp only [ite_eq_right ht, run_pure]
    · simp only [ite_eq_right h1, run_pure]

/-- Under a spend checker's answers, the witness-program strategy asks
`verifyWitnessProgramQueries` under that spend checker. -/
theorem path_verifyWitnessProgramStrategy (flags : Flags) (sc : SpendChecker)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    (verifyWitnessProgramStrategy flags witness version program isP2sh).path sc.answer =
      verifyWitnessProgramQueries flags sc witness version program isP2sh := by
  unfold verifyWitnessProgramStrategy verifyWitnessProgramQueries
  by_cases h0 : version = 0
  · simp only [ite_eq_left h0]
    by_cases h32 : program.length = 32
    · simp only [ite_eq_left h32]
      cases witness.getLast? with
      | none => rfl
      | some script =>
        simp only
        by_cases hs : Sha256.sha256 script = program
        · simp only [ite_eq_left hs, SpendQuery.path_liftStrategy,
            path_executeWitnessScriptStrategy]
        · simp only [ite_eq_right hs, path_pure]
    · simp only [ite_eq_right h32]
      by_cases h20 : program.length = 20
      · simp only [ite_eq_left h20]
        by_cases h2 : witness.length = 2
        · simp only [ite_eq_left h2, SpendQuery.path_liftStrategy,
            path_executeWitnessScriptStrategy]
        · simp only [ite_eq_right h2, path_pure]
      · simp only [ite_eq_right h20, path_pure]
  · simp only [ite_eq_right h0]
    by_cases h1 : version = 1 ∧ program.length = 32 ∧ isP2sh = false
    · simp only [ite_eq_left h1]
      by_cases ht : flags.taproot = true
      · simp only [ite_eq_left ht, path_verifyTaprootStrategy]
      · simp only [ite_eq_right ht, path_pure]
    · simp only [ite_eq_right h1, path_pure]

/-- Under a spend checker's answers, the P2SH strategy runs to
`verifyPayToScriptHashBy` under that spend checker. -/
theorem run_verifyPayToScriptHashStrategy (flags : Flags) (sc : SpendChecker)
    (scriptSig : List UInt8) (witness stack : List (List UInt8)) :
    (verifyPayToScriptHashStrategy flags scriptSig witness stack).run sc.answer =
      verifyPayToScriptHashBy flags sc scriptSig witness stack := by
  unfold verifyPayToScriptHashStrategy verifyPayToScriptHashBy
  by_cases hp : (!isPushOnly scriptSig) = true
  · simp only [ite_eq_left hp, run_pure]
  simp only [ite_eq_right hp]
  cases stack with
  | nil => rfl
  | cons redeemScript rest =>
    simp only [run_bind, SpendQuery.run_liftStrategy, run_evalStrategy]
    cases eval flags .base (sc.signatureChecker none none) 0 redeemScript rest with
    | error e => rfl
    | ok result =>
      cases result with
      | nil => rfl
      | cons top _ =>
        simp only
        by_cases hc : (!castToBool top) = true
        · simp only [ite_eq_left hc, run_pure]
        simp only [ite_eq_right hc]
        cases flags.witness <;> rcases witnessProgram? redeemScript with _ | ⟨version, program⟩
        · rfl
        · rfl
        · rfl
        · simp only
          by_cases hm : scriptSig ≠ pushEncoding redeemScript
          · simp only [ite_eq_left hm, run_pure]
          · simp only [ite_eq_right hm, run_bind, run_pure, run_verifyWitnessProgramStrategy]

/-- Under a spend checker's answers, the P2SH strategy asks
`verifyPayToScriptHashQueries` under that spend checker. -/
theorem path_verifyPayToScriptHashStrategy (flags : Flags) (sc : SpendChecker)
    (scriptSig : List UInt8) (witness stack : List (List UInt8)) :
    (verifyPayToScriptHashStrategy flags scriptSig witness stack).path sc.answer =
      verifyPayToScriptHashQueries flags sc scriptSig witness stack := by
  unfold verifyPayToScriptHashStrategy verifyPayToScriptHashQueries
  by_cases hp : (!isPushOnly scriptSig) = true
  · simp only [ite_eq_left hp, path_pure]
  simp only [ite_eq_right hp]
  cases stack with
  | nil => rfl
  | cons redeemScript rest =>
    simp only [path_bind, SpendQuery.path_liftStrategy, SpendQuery.run_liftStrategy,
      path_evalStrategy, run_evalStrategy]
    congr 1
    cases eval flags .base (sc.signatureChecker none none) 0 redeemScript rest with
    | error e => rfl
    | ok result =>
      cases result with
      | nil => rfl
      | cons top _ =>
        simp only
        by_cases hc : (!castToBool top) = true
        · simp only [ite_eq_left hc, path_pure]
        simp only [ite_eq_right hc]
        cases flags.witness <;> rcases witnessProgram? redeemScript with _ | ⟨version, program⟩
        · rfl
        · rfl
        · rfl
        · simp only
          by_cases hm : scriptSig ≠ pushEncoding redeemScript
          · simp only [ite_eq_left hm, path_pure]
          · simp only [ite_eq_right hm, path_bind, path_pure, List.append_nil,
              path_verifyWitnessProgramStrategy]

/-- Under a spend checker's answers, the `VerifyScript` strategy runs to
`verifyScriptBy` under that spend checker. -/
theorem run_verifyScriptStrategy (flags : Flags) (sc : SpendChecker)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    (verifyScriptStrategy flags scriptSig scriptPubKey witness).run sc.answer =
      verifyScriptBy flags sc scriptSig scriptPubKey witness := by
  unfold verifyScriptStrategy verifyScriptBy
  simp only [run_bind, SpendQuery.run_liftStrategy, run_verifyLegacyStacksStrategy]
  cases verifyLegacyStacks flags (sc.signatureChecker none none) scriptSig scriptPubKey with
  | error e => rfl
  | ok stack =>
    simp only [except_ok_bind]
    cases flags.witness <;> rcases witnessProgram? scriptPubKey with _ | ⟨version, program⟩
    rotate_left 3
    · simp only
      by_cases hm : scriptSig ≠ []
      · simp only [ite_eq_left hm, run_bind, run_pure]
        rfl
      · simp only [ite_eq_right hm, run_bind, run_pure, run_verifyWitnessProgramStrategy]
        cases verifyWitnessProgramBy flags sc witness version program false with
        | error e => rfl
        | ok u =>
          by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
          · simp only [Except.map, ite_eq_left hq, run_bind, run_pure, except_ok_bind,
              run_verifyPayToScriptHashStrategy]
          · simp only [Except.map, ite_eq_right hq, run_bind, run_pure, except_ok_bind]
    all_goals
      by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
      · simp only [ite_eq_left hq, run_bind, run_pure, run_verifyPayToScriptHashStrategy]
      · simp only [ite_eq_right hq, run_bind, run_pure, except_ok_bind]

/-- Under a spend checker's answers, the `VerifyScript` strategy asks
`verifyScriptQueries` under that spend checker. -/
theorem path_verifyScriptStrategy (flags : Flags) (sc : SpendChecker)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    (verifyScriptStrategy flags scriptSig scriptPubKey witness).path sc.answer =
      verifyScriptQueries flags sc scriptSig scriptPubKey witness := by
  unfold verifyScriptStrategy verifyScriptQueries
  simp only [path_bind, SpendQuery.path_liftStrategy, SpendQuery.run_liftStrategy,
    path_verifyLegacyStacksStrategy, run_verifyLegacyStacksStrategy]
  congr 1
  cases verifyLegacyStacks flags (sc.signatureChecker none none) scriptSig scriptPubKey with
  | error e => rfl
  | ok stack =>
    cases flags.witness <;> rcases witnessProgram? scriptPubKey with _ | ⟨version, program⟩
    rotate_left 3
    · simp only
      by_cases hm : scriptSig ≠ []
      · simp only [ite_eq_left hm, path_bind, path_pure, run_pure]
        rfl
      · simp only [ite_eq_right hm, path_bind, path_pure, run_pure,
          path_verifyWitnessProgramStrategy, run_verifyWitnessProgramStrategy]
        cases verifyWitnessProgramBy flags sc witness version program false with
        | error e => rfl
        | ok u =>
          by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
          · simp only [Except.map, ite_eq_left hq, path_bind, path_pure, List.nil_append,
              List.append_nil, path_verifyPayToScriptHashStrategy]
          · simp only [Except.map, ite_eq_right hq, path_bind, path_pure, List.append_nil]
    all_goals
      by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
      · simp only [ite_eq_left hq, path_bind, path_pure, run_pure, List.nil_append,
          List.append_nil, path_verifyPayToScriptHashStrategy]
      · simp only [ite_eq_right hq, path_bind, path_pure, run_pure, List.nil_append]

/-- Under a spend checker's answers, the script-judgment strategy for input
`i` spending a coin list runs to `scriptCheckBy` under that spend checker. -/
theorem run_scriptCheckStrategy (flags : Flags) (sc : SpendChecker) (coins : List Coin) (i : Nat)
    (tx : Tx) : (scriptCheckStrategy flags coins i tx).run sc.answer =
      scriptCheckBy flags sc coins i tx := by
  unfold scriptCheckStrategy scriptCheckBy
  split_ifs
  · rfl
  · cases tx.body.inputs.val[i]? <;> cases coins[i]?
    · rfl
    · rfl
    · rfl
    · simp only [run_bind, run_pure, run_verifyScriptStrategy]

/-- Under a spend checker's answers, the script-judgment strategy for input
`i` spending a coin list asks `scriptCheckQueries` under that spend
checker. -/
theorem path_scriptCheckStrategy (flags : Flags) (sc : SpendChecker) (coins : List Coin)
    (i : Nat) (tx : Tx) : (scriptCheckStrategy flags coins i tx).path sc.answer =
      scriptCheckQueries flags sc coins i tx := by
  unfold scriptCheckStrategy scriptCheckQueries
  split_ifs
  · rfl
  · cases tx.body.inputs.val[i]? <;> cases coins[i]?
    · rfl
    · rfl
    · rfl
    · simp only [path_bind, path_pure, List.append_nil, path_verifyScriptStrategy]

/-- Under the answers of a context's own checks, the `VerifyScript` strategy
runs to `verifyScript` under that context. -/
theorem run_verifyScriptStrategy_spendChecker (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    (verifyScriptStrategy flags scriptSig scriptPubKey witness).run ctx.spendChecker.answer =
      verifyScript flags ctx scriptSig scriptPubKey witness := by
  rw [verifyScript_eq_verifyScriptBy]
  exact run_verifyScriptStrategy flags ctx.spendChecker scriptSig scriptPubKey witness

/-- Under the answers of the checks of the context a coin list, an index and a
transaction make, the script-judgment strategy runs to `scriptCheck`. -/
theorem run_scriptCheckStrategy_spendChecker (flags : Flags) (coins : List Coin) (i : Nat)
    (tx : Tx) :
    (scriptCheckStrategy flags coins i tx).run
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx⟩).answer =
      scriptCheck flags coins i tx := by
  rw [scriptCheck_eq_scriptCheckBy]
  exact run_scriptCheckStrategy flags _ coins i tx

end BtcLean.Script
