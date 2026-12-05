import BtcLean.Script.Interpreter.Queries
import BtcLean.Script.Interpreter.Strategy

/-!
  # A script run as a strategy over its checker

  `evalQueries` lists the checker calls a script run makes, but `eval` is a
  function of the whole checker, so "the calls it makes" has no statement
  about `eval` alone. This module restates the run as a `Strategy` whose
  oracle is the checker: each function that reads the checker becomes a
  `…Strategy` function with the same control flow, in which every call
  `ctx.checker.checkX args` is replaced by asking the `Query` for that call
  and continuing with the answer. No strategy function takes a
  `SignatureChecker`; they take the flags, signature version and script of
  the `Context` instead, so the only way they can learn a checker's verdict
  is to ask for it.

  The theorems prove that these strategies are the rule: under the answers
  of a checker `c`, running `evalStrategy` gives `eval` under `c`, and the
  questions it asks are `evalQueries` under `c`. The same pair holds at
  every layer, from `checkSignatureStrategy` up to `runStrategy`.
  Together with `Strategy.run_congr` this says the query list is exactly
  the sequence of calls of a computation that can only reach the checker
  through those calls. It does not say each call matters to the result:
  in `OP_CHECKSIG OP_DROP` the signature query is asked and its answer is
  then discarded.

  Answers to ECDSA, lock-time and sequence queries arrive as
  `Except ScriptError Bool`. A checker always answers them with `.ok`; a
  strategy that receives an error for one of them ends with that error.
  This branch is never taken under `SignatureChecker.answer`.

  The opcodes that do not read the checker are not restated: for them
  `executeStrategy` ends at once with `execute` under the context with the
  same flags, signature version and script and the reject-all checker,
  `rejectAllContext`. `run_executeStrategy` proves this equals `execute`
  under every context whose fields agree, which is the statement that
  those opcodes do not depend on the checker (each case is `rfl`). The
  same context supplies the checker-free helpers `scriptCode`,
  `countOpcode` and `conditional`. This does not weaken the claim: the
  theorems quantify over every checker, and a strategy that read the
  reject-all checker where the rule reads the real one would fail them.

  Checked claims:
  * `run_checkSignatureStrategy`, `path_checkSignatureStrategy`,
    `run_matchSignaturesStrategy`, `path_matchSignaturesStrategy`,
    `run_checkMultiSigStrategy`, `path_checkMultiSigStrategy`,
    `run_executeStrategy`, `path_executeStrategy`, `run_stepStrategy`,
    `path_stepStrategy`, `run_runStrategy`, `path_runStrategy`: under the
    answers of a context's checker, each layer's strategy runs to the
    layer's result and asks the layer's query list.
  * `run_evalStateStrategy`, `path_evalStateStrategy`, `run_evalStrategy`,
    `path_evalStrategy`: the same for a whole script under any checker.
-/

namespace BtcLean.Script

namespace Interpreter

/-- A strategy whose oracle is a signature checker: it asks `Query` values
and receives the checker's answers. -/
abbrev QueryStrategy (α : Type) : Type :=
  Strategy Query (Except ScriptError Bool) α

/-- The context with the given flags, signature version and script and the
reject-all checker, for the helpers that do not read the checker. -/
def rejectAllContext (flags : Flags) (sigVersion : SigVersion) (script : List UInt8) : Context :=
  ⟨flags, sigVersion, .rejectAll, script⟩

/-! ## The strategies -/

/-- `checkSignature` as a strategy: the ECDSA or Schnorr verdict is asked
for instead of computed by the checker. -/
def checkSignatureStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (s : ExecState) (sig pubkey : List UInt8) :
    QueryStrategy (Except ScriptError (Bool × ExecState)) :=
  let ctx := rejectAllContext flags sigVersion script
  match sigVersion with
  | .base =>
    match checkSignatureEncoding flags sig with
    | .error e => pure (.error e)
    | .ok () => do
      let code := findAndDelete (scriptCode ctx s) (pushEncoding sig)
      let verified ← Strategy.query (.ecdsa sig pubkey code .base)
      pure (verified.map fun b => (b, s))
  | .witnessV0 =>
    match checkSignatureEncoding flags sig with
    | .error e => pure (.error e)
    | .ok () => do
      let verified ← Strategy.query (.ecdsa sig pubkey (scriptCode ctx s) .witnessV0)
      pure (verified.map fun b => (b, s))
  | .tapscript =>
    let success := !sig.isEmpty
    let weight := if success then s.validationWeight - 50 else s.validationWeight
    if success && decide (weight < 0) then pure (.error .tapscriptValidationWeight) else
    let s := { s with validationWeight := weight }
    if pubkey.isEmpty then pure (.error .pubkeyType) else
    if pubkey.length = 32 && success then do
      let verified ← Strategy.query (.schnorr sig pubkey (codeSeparatorPosition s))
      pure (verified.map fun _ => (success, s))
    else pure (.ok (success, s))

/-- `checkSig` as a strategy. -/
def checkSigStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (verify : Bool) (s : ExecState) : QueryStrategy (Except ScriptError ExecState) :=
  match s.stack with
  | pubkey :: sig :: rest => do
    let result ← checkSignatureStrategy flags sigVersion script s sig pubkey
    pure do
      let (success, s) ← result
      if verify then
        if success then .ok { s with stack := rest } else .error .checkSigVerify
      else .ok { s with stack := encodeBool success :: rest }
  | _ => pure (.error .invalidStackOperation)

/-- `checkSigAdd` as a strategy. -/
def checkSigAddStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (s : ExecState) : QueryStrategy (Except ScriptError ExecState) :=
  if sigVersion ≠ .tapscript then pure (.error .badOpcode) else
  match s.stack with
  | pubkey :: num :: sig :: rest =>
    match readNumber num with
    | .error e => pure (.error e)
    | .ok n => do
      let result ← checkSignatureStrategy flags sigVersion script s sig pubkey
      pure do
        let (success, s) ← result
        .ok { s with stack := ScriptNum.encode (n + if success then 1 else 0) :: rest }
  | _ => pure (.error .invalidStackOperation)

/-- `matchSignatures` as a strategy: each ECDSA verdict is asked for, and the
walk continues on the answer. -/
def matchSignaturesStrategy (flags : Flags) (sigVersion : SigVersion) (code : List UInt8) :
    (sigs keys : List (List UInt8)) → QueryStrategy (Except ScriptError Bool)
  | [], _ => pure (.ok true)
  | _ :: _, [] => pure (.ok false)
  | sig :: sigs, key :: keys =>
    match checkSignatureEncoding flags sig with
    | .error e => pure (.error e)
    | .ok () => do
      let verified ← Strategy.query (.ecdsa sig key code sigVersion)
      match verified with
      | .error e => pure (.error e)
      | .ok verified =>
        if verified then
          if keys.length < sigs.length then pure (.ok false)
          else matchSignaturesStrategy flags sigVersion code sigs keys
        else
          if keys.length < sigs.length + 1 then pure (.ok false)
          else matchSignaturesStrategy flags sigVersion code (sig :: sigs) keys

/-- `checkMultiSig` as a strategy. -/
def checkMultiSigStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (verify : Bool) (s : ExecState) : QueryStrategy (Except ScriptError ExecState) :=
  let ctx := rejectAllContext flags sigVersion script
  if sigVersion = .tapscript then pure (.error .tapscriptCheckMultiSig) else
  match s.stack with
  | [] => pure (.error .invalidStackOperation)
  | keyCountItem :: _ =>
    match readNumber keyCountItem with
    | .error e => pure (.error e)
    | .ok keyCount =>
      if keyCount < 0 ∨ 20 < keyCount then pure (.error .pubkeyCount) else
      let keys := keyCount.toNat
      if 201 < s.opCount + keys then pure (.error .opCount) else
      let s := { s with opCount := s.opCount + keys }
      match s.stack[keys + 1]? with
      | none => pure (.error .invalidStackOperation)
      | some sigCountItem =>
        match readNumber sigCountItem with
        | .error e => pure (.error e)
        | .ok sigCount =>
          if sigCount < 0 ∨ keyCount < sigCount then pure (.error .sigCount) else
          let sigs := sigCount.toNat
          match s.stack[keys + sigs + 2]? with
          | none => pure (.error .invalidStackOperation)
          | some dummy => do
            let pubkeys := (s.stack.drop 1).take keys
            let signatures := (s.stack.drop (keys + 2)).take sigs
            let code :=
              if sigVersion = .base then
                signatures.foldl (fun code sig => findAndDelete code (pushEncoding sig))
                  (scriptCode ctx s)
              else scriptCode ctx s
            let result ← matchSignaturesStrategy flags sigVersion code signatures pubkeys
            pure do
              let success ← result
              if flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy else
              let rest := s.stack.drop (keys + sigs + 3)
              if verify then
                if success then .ok { s with stack := rest } else .error .checkMultiSigVerify
              else .ok { s with stack := encodeBool success :: rest }

/-- `checkLockTimeVerify` as a strategy: the lock-time verdict is asked
for. -/
def checkLockTimeVerifyStrategy (flags : Flags) (s : ExecState) :
    QueryStrategy (Except ScriptError ExecState) :=
  if !flags.checkLockTimeVerify then pure (.ok s) else
  match s.stack with
  | [] => pure (.error .invalidStackOperation)
  | top :: _ =>
    match ScriptNum.read false 5 top with
    | none => pure (.error .invalidNumber)
    | some n =>
      if n < 0 then pure (.error .negativeLockTime) else do
      let satisfied ← Strategy.query (.lockTime n)
      pure do
        if ← satisfied then .ok s else .error .unsatisfiedLockTime

/-- `checkSequenceVerify` as a strategy: the sequence verdict is asked
for. -/
def checkSequenceVerifyStrategy (flags : Flags) (s : ExecState) :
    QueryStrategy (Except ScriptError ExecState) :=
  if !flags.checkSequenceVerify then pure (.ok s) else
  match s.stack with
  | [] => pure (.error .invalidStackOperation)
  | top :: _ =>
    match ScriptNum.read false 5 top with
    | none => pure (.error .invalidNumber)
    | some n =>
      if n < 0 then pure (.error .negativeLockTime)
      else if n.toNat.testBit 31 then pure (.ok s) else do
      let satisfied ← Strategy.query (.sequence n)
      pure do
        if ← satisfied then .ok s else .error .unsatisfiedLockTime

/-- `execute` as a strategy: the five checker-reading opcodes by their
strategies, every other opcode by `execute` under `rejectAllContext`, which
it does not consult. -/
def executeStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (data : List UInt8) (nextByte : Nat) (op : Opcode) (s : ExecState) :
    QueryStrategy (Except ScriptError ExecState) :=
  match op with
  | .checkLockTimeVerify => checkLockTimeVerifyStrategy flags s
  | .checkSequenceVerify => checkSequenceVerifyStrategy flags s
  | .checkSig verify => checkSigStrategy flags sigVersion script verify s
  | .checkMultiSig verify => checkMultiSigStrategy flags sigVersion script verify s
  | .checkSigAdd => checkSigAddStrategy flags sigVersion script s
  | _ => pure (execute (rejectAllContext flags sigVersion script) data nextByte op s)

/-- `dispatch` as a strategy. -/
def dispatchStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (token : Token) (nextByte : Nat) (s : ExecState) :
    QueryStrategy (Except ScriptError ExecState) :=
  let ctx := rejectAllContext flags sigVersion script
  if 520 < token.data.length then pure (.error .pushSize) else
  match countOpcode ctx token.opcode s with
  | .error e => pure (.error e)
  | .ok s =>
    let op := Opcode.ofByte token.opcode
    if op.isDisabled then pure (.error .disabledOpcode) else
    if s.conditions.all id then executeStrategy flags sigVersion script token.data nextByte op s
    else if op.isConditional then pure (conditional ctx op false s)
    else pure (.ok s)

/-- `step` as a strategy. -/
def stepStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (token : Token) (nextByte : Nat) (s : ExecState) :
    QueryStrategy (Except ScriptError ExecState) := do
  let result ← dispatchStrategy flags sigVersion script token nextByte s
  pure (result >>= checkStackSize)

/-- `run` as a strategy: `script` is the whole script, of which `rest` is a
suffix. -/
def runStrategy (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (rest : List UInt8) (s : ExecState) : QueryStrategy (Except ScriptError ExecState) :=
  match rest with
  | [] => pure (if s.conditions.isEmpty then .ok s else .error .unbalancedConditional)
  | op :: tail =>
    match _h : Token.read op tail with
    | none => pure (.error .badOpcode)
    | some (token, after) => do
      let result ← stepStrategy flags sigVersion script token (script.length - after.length) s
      match result with
      | .error e => pure (.error e)
      | .ok next => runStrategy flags sigVersion script after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

end Interpreter

/-- `evalState` as a strategy over the checker. -/
def evalStateStrategy (flags : Flags) (sigVersion : SigVersion) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) :
    Interpreter.QueryStrategy (Except ScriptError ExecState) :=
  if sigVersion.isPreTapscript && 10000 < script.length then pure (.error .scriptSize)
  else Interpreter.runStrategy flags sigVersion script script
    (ExecState.initial stack validationWeight)

/-- `eval` as a strategy over the checker. -/
def evalStrategy (flags : Flags) (sigVersion : SigVersion) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8)) :
    Interpreter.QueryStrategy (Except ScriptError (List (List UInt8))) := do
  let result ← evalStateStrategy flags sigVersion validationWeight script stack
  pure (result.map (·.stack))

namespace Interpreter

open Strategy (run_bind path_bind run_pure path_pure run_query path_query)

/-! ## The strategies are the rule -/

/-- Binding a success runs the continuation on its value. -/
private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a :=
  rfl

/-- Under the answers of the context's checker, the signature-check strategy
runs to `checkSignature`. -/
theorem run_checkSignatureStrategy (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    (checkSignatureStrategy ctx.flags ctx.sigVersion ctx.script s sig pubkey).run
        ctx.checker.answer =
      checkSignature ctx s sig pubkey := by
  unfold checkSignatureStrategy checkSignature
  cases ctx.sigVersion with
  | base =>
    cases checkSignatureEncoding ctx.flags sig <;> rfl
  | witnessV0 =>
    cases checkSignatureEncoding ctx.flags sig <;> rfl
  | tapscript =>
    simp only
    split_ifs <;> try rfl
    all_goals
      simp only [run_bind, run_query, run_pure, SignatureChecker.answer]
      cases ctx.checker.checkSchnorr _ _ _ <;> rfl

/-- Under the answers of the context's checker, the signature-check strategy
asks `checkSignatureQueries`. -/
theorem path_checkSignatureStrategy (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    (checkSignatureStrategy ctx.flags ctx.sigVersion ctx.script s sig pubkey).path
        ctx.checker.answer =
      checkSignatureQueries ctx s sig pubkey := by
  unfold checkSignatureStrategy checkSignatureQueries
  cases ctx.sigVersion with
  | base =>
    cases checkSignatureEncoding ctx.flags sig <;> rfl
  | witnessV0 =>
    cases checkSignatureEncoding ctx.flags sig <;> rfl
  | tapscript =>
    simp only
    split_ifs <;> rfl

/-- Under the answers of the context's checker, the `OP_CHECKMULTISIG` walk
strategy runs to `matchSignatures`. -/
theorem run_matchSignaturesStrategy (ctx : Context) (code : List UInt8)
    (sigs keys : List (List UInt8)) :
    (matchSignaturesStrategy ctx.flags ctx.sigVersion code sigs keys).run ctx.checker.answer =
      matchSignatures ctx code sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> rfl
  | cons key keys ih =>
    cases sigs with
    | nil => rfl
    | cons sig sigs =>
      simp only [matchSignaturesStrategy, matchSignatures]
      cases checkSignatureEncoding ctx.flags sig with
      | error e => rfl
      | ok u =>
        simp only [run_bind, run_query, SignatureChecker.answer, except_ok_bind]
        split_ifs <;> simp only [run_pure, ih]

/-- Under the answers of the context's checker, the `OP_CHECKMULTISIG` walk
strategy asks `matchSignaturesQueries`. -/
theorem path_matchSignaturesStrategy (ctx : Context) (code : List UInt8)
    (sigs keys : List (List UInt8)) :
    (matchSignaturesStrategy ctx.flags ctx.sigVersion code sigs keys).path ctx.checker.answer =
      matchSignaturesQueries ctx code sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> rfl
  | cons key keys ih =>
    cases sigs with
    | nil => rfl
    | cons sig sigs =>
      simp only [matchSignaturesStrategy, matchSignaturesQueries]
      cases checkSignatureEncoding ctx.flags sig with
      | error e => rfl
      | ok u =>
        simp only [path_bind, path_query, run_query, SignatureChecker.answer,
          List.singleton_append]
        split_ifs <;> simp only [path_pure, ih]

/-- Under the answers of the context's checker, the `OP_CHECKMULTISIG(VERIFY)`
strategy runs to `checkMultiSig`. -/
theorem run_checkMultiSigStrategy (ctx : Context) (verify : Bool) (s : ExecState) :
    (checkMultiSigStrategy ctx.flags ctx.sigVersion ctx.script verify s).run ctx.checker.answer =
      checkMultiSig ctx verify s := by
  unfold checkMultiSigStrategy checkMultiSig
  by_cases ht : ctx.sigVersion = .tapscript
  · simp only [ite_eq_left ht, run_pure]
  simp only [ite_eq_right ht]
  cases s.stack with
  | nil => rfl
  | cons keyCountItem rest =>
    simp only
    cases readNumber keyCountItem with
    | error e => rfl
    | ok keyCount =>
      simp only [except_ok_bind]
      by_cases hc : keyCount < 0 ∨ 20 < keyCount
      · simp only [ite_eq_left hc, run_pure]
      simp only [ite_eq_right hc]
      by_cases ho : 201 < s.opCount + keyCount.toNat
      · simp only [ite_eq_left ho, run_pure]
      simp only [ite_eq_right ho]
      cases (keyCountItem :: rest)[keyCount.toNat + 1]? with
      | none => rfl
      | some sigCountItem =>
        simp only
        cases readNumber sigCountItem with
        | error e => rfl
        | ok sigCount =>
          simp only [except_ok_bind]
          by_cases hc' : sigCount < 0 ∨ keyCount < sigCount
          · simp only [ite_eq_left hc', run_pure]
          simp only [ite_eq_right hc']
          cases (keyCountItem :: rest)[keyCount.toNat + sigCount.toNat + 2]? with
          | none => rfl
          | some dummy =>
            simp only [run_bind, run_pure, run_matchSignaturesStrategy]
            rfl

/-- Under the answers of the context's checker, the `OP_CHECKMULTISIG(VERIFY)`
strategy asks `checkMultiSigQueries`. -/
theorem path_checkMultiSigStrategy (ctx : Context) (verify : Bool) (s : ExecState) :
    (checkMultiSigStrategy ctx.flags ctx.sigVersion ctx.script verify s).path ctx.checker.answer =
      checkMultiSigQueries ctx s := by
  unfold checkMultiSigStrategy checkMultiSigQueries
  by_cases ht : ctx.sigVersion = .tapscript
  · simp only [ite_eq_left ht, path_pure]
  simp only [ite_eq_right ht]
  cases s.stack with
  | nil => rfl
  | cons keyCountItem rest =>
    simp only
    cases readNumber keyCountItem with
    | error e => rfl
    | ok keyCount =>
      simp only
      by_cases hc : keyCount < 0 ∨ 20 < keyCount
      · simp only [ite_eq_left hc, path_pure]
      simp only [ite_eq_right hc]
      by_cases ho : 201 < s.opCount + keyCount.toNat
      · simp only [ite_eq_left ho, path_pure]
      simp only [ite_eq_right ho]
      cases (keyCountItem :: rest)[keyCount.toNat + 1]? with
      | none => rfl
      | some sigCountItem =>
        simp only
        cases readNumber sigCountItem with
        | error e => rfl
        | ok sigCount =>
          simp only
          by_cases hc' : sigCount < 0 ∨ keyCount < sigCount
          · simp only [ite_eq_left hc', path_pure]
          simp only [ite_eq_right hc']
          cases (keyCountItem :: rest)[keyCount.toNat + sigCount.toNat + 2]? with
          | none => rfl
          | some dummy =>
            simp only [path_bind, path_pure, List.append_nil, path_matchSignaturesStrategy]
            rfl

/-- Under the answers of the context's checker, the strategy of one opcode
run in an executing branch runs to `execute`. -/
theorem run_executeStrategy (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) :
    (executeStrategy ctx.flags ctx.sigVersion ctx.script data nextByte op s).run
        ctx.checker.answer =
      execute ctx data nextByte op s := by
  cases op
  case checkLockTimeVerify =>
    simp only [executeStrategy, execute, checkLockTimeVerifyStrategy, checkLockTimeVerify]
    by_cases hf : (!ctx.flags.checkLockTimeVerify) = true
    · simp only [ite_eq_left hf, run_pure]
    simp only [ite_eq_right hf]
    cases s.stack with
    | nil => rfl
    | cons top rest =>
      simp only
      cases ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only
        by_cases hn : n < 0
        · simp only [ite_eq_left hn, run_pure]
        simp only [ite_eq_right hn, run_bind, run_query, run_pure, SignatureChecker.answer,
          except_ok_bind]
  case checkSequenceVerify =>
    simp only [executeStrategy, execute, checkSequenceVerifyStrategy, checkSequenceVerify]
    by_cases hf : (!ctx.flags.checkSequenceVerify) = true
    · simp only [ite_eq_left hf, run_pure]
    simp only [ite_eq_right hf]
    cases s.stack with
    | nil => rfl
    | cons top rest =>
      simp only
      cases ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only
        by_cases hn : n < 0
        · simp only [ite_eq_left hn, run_pure]
        simp only [ite_eq_right hn]
        by_cases hb : n.toNat.testBit 31 = true
        · simp only [ite_eq_left hb, run_pure]
        simp only [ite_eq_right hb, run_bind, run_query, run_pure, SignatureChecker.answer,
          except_ok_bind]
  case checkSig verify =>
    simp only [executeStrategy, execute, checkSigStrategy, checkSig]
    rcases s.stack with _ | ⟨pubkey, _ | ⟨sig, rest⟩⟩
    · rfl
    · rfl
    · simp only [run_bind, run_pure, run_checkSignatureStrategy]
  case checkSigAdd =>
    simp only [executeStrategy, execute, checkSigAddStrategy, checkSigAdd]
    by_cases ht : ctx.sigVersion ≠ .tapscript
    · simp only [ite_eq_left ht, run_pure]
    simp only [ite_eq_right ht]
    rcases s.stack with _ | ⟨pubkey, _ | ⟨num, _ | ⟨sig, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp only
      cases readNumber num with
      | error e => rfl
      | ok n => simp only [run_bind, run_pure, run_checkSignatureStrategy, except_ok_bind]
  case checkMultiSig verify =>
    exact run_checkMultiSigStrategy ctx verify s
  all_goals rfl

/-- Under the answers of the context's checker, the strategy of one opcode
run in an executing branch asks `executeQueries`. -/
theorem path_executeStrategy (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) :
    (executeStrategy ctx.flags ctx.sigVersion ctx.script data nextByte op s).path
        ctx.checker.answer =
      executeQueries ctx op s := by
  cases op
  case checkLockTimeVerify =>
    simp only [executeStrategy, executeQueries, checkLockTimeVerifyStrategy]
    by_cases hf : (!ctx.flags.checkLockTimeVerify) = true
    · simp only [ite_eq_left hf, path_pure]
    simp only [ite_eq_right hf]
    cases s.stack with
    | nil => rfl
    | cons top rest =>
      simp only
      cases ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only
        by_cases hn : n < 0
        · simp only [ite_eq_left hn, path_pure]
        simp only [ite_eq_right hn, path_bind, path_query, path_pure, List.append_nil]
  case checkSequenceVerify =>
    simp only [executeStrategy, executeQueries, checkSequenceVerifyStrategy]
    by_cases hf : (!ctx.flags.checkSequenceVerify) = true
    · simp only [ite_eq_left hf, path_pure]
    simp only [ite_eq_right hf]
    cases s.stack with
    | nil => rfl
    | cons top rest =>
      simp only
      cases ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only
        by_cases hn : n < 0
        · simp only [ite_eq_left hn, path_pure]
        simp only [ite_eq_right hn]
        by_cases hb : n.toNat.testBit 31 = true
        · simp only [ite_eq_left hb, path_pure]
        simp only [ite_eq_right hb, path_bind, path_query, path_pure, List.append_nil]
  case checkSig verify =>
    simp only [executeStrategy, executeQueries, checkSigStrategy]
    rcases s.stack with _ | ⟨pubkey, _ | ⟨sig, rest⟩⟩
    · rfl
    · rfl
    · simp only [path_bind, path_pure, List.append_nil, path_checkSignatureStrategy]
  case checkSigAdd =>
    simp only [executeStrategy, executeQueries, checkSigAddStrategy]
    by_cases ht : ctx.sigVersion ≠ .tapscript
    · simp only [ite_eq_left ht, path_pure]
    simp only [ite_eq_right ht]
    rcases s.stack with _ | ⟨pubkey, _ | ⟨num, _ | ⟨sig, rest⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp only
      cases readNumber num with
      | error e => rfl
      | ok n => simp only [path_bind, path_pure, List.append_nil, path_checkSignatureStrategy]
  case checkMultiSig verify =>
    exact path_checkMultiSigStrategy ctx verify s
  all_goals rfl

/-- Under the answers of the context's checker, the strategy of one
interpreter step runs to `step`. -/
theorem run_stepStrategy (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    (stepStrategy ctx.flags ctx.sigVersion ctx.script token nextByte s).run ctx.checker.answer =
      step ctx token nextByte s := by
  have hcount : countOpcode (rejectAllContext ctx.flags ctx.sigVersion ctx.script) token.opcode s =
      countOpcode ctx token.opcode s := rfl
  simp only [stepStrategy, run_bind, run_pure, step, dispatch, dispatchStrategy, hcount]
  by_cases hp : 520 < token.data.length
  · simp only [ite_eq_left hp, run_pure]
  simp only [ite_eq_right hp]
  cases countOpcode ctx token.opcode s with
  | error e => rfl
  | ok s₁ =>
    simp only [except_ok_bind]
    by_cases hd : (Opcode.ofByte token.opcode).isDisabled = true
    · simp only [ite_eq_left hd, run_pure]
    simp only [ite_eq_right hd]
    by_cases hx : s₁.conditions.all id = true
    · simp only [ite_eq_left hx, run_executeStrategy]
    simp only [ite_eq_right hx]
    by_cases hc : (Opcode.ofByte token.opcode).isConditional = true
    · simp only [ite_eq_left hc, run_pure]
      rfl
    · simp only [ite_eq_right hc, run_pure]

/-- Under the answers of the context's checker, the strategy of one
interpreter step asks `stepQueries`. -/
theorem path_stepStrategy (ctx : Context) (token : Token) (nextByte : Nat) (s : ExecState) :
    (stepStrategy ctx.flags ctx.sigVersion ctx.script token nextByte s).path ctx.checker.answer =
      stepQueries ctx token s := by
  have hcount : countOpcode (rejectAllContext ctx.flags ctx.sigVersion ctx.script) token.opcode s =
      countOpcode ctx token.opcode s := rfl
  simp only [stepStrategy, path_bind, path_pure, List.append_nil, stepQueries, dispatchStrategy,
    hcount]
  by_cases hp : 520 < token.data.length
  · simp only [ite_eq_left hp, path_pure]
  simp only [ite_eq_right hp]
  cases countOpcode ctx token.opcode s with
  | error e => rfl
  | ok s₁ =>
    simp only
    by_cases hd : (Opcode.ofByte token.opcode).isDisabled = true
    · simp only [ite_eq_left hd, path_pure]
    simp only [ite_eq_right hd]
    by_cases hx : s₁.conditions.all id = true
    · simp only [ite_eq_left hx, path_executeStrategy]
    simp only [ite_eq_right hx]
    by_cases hc : (Opcode.ofByte token.opcode).isConditional = true
    · simp only [ite_eq_left hc, path_pure]
    · simp only [ite_eq_right hc, path_pure]

/-- Running out of script, the run strategy ends at once with the
balanced-conditional check. -/
theorem runStrategy_nil (flags : Flags) (sigVersion : SigVersion) (script : List UInt8)
    (s : ExecState) :
    runStrategy flags sigVersion script [] s =
      pure (if s.conditions.isEmpty then .ok s else .error .unbalancedConditional) := by
  rw [runStrategy]

/-- When the next token reads successfully, the run strategy is the step
strategy followed, on success, by the run strategy on the bytes after it. -/
theorem runStrategy_cons_of_read {flags : Flags} {sigVersion : SigVersion} {script : List UInt8}
    {op : UInt8} {tail after : List UInt8} {token : Token} (s : ExecState)
    (h : Token.read op tail = some (token, after)) :
    runStrategy flags sigVersion script (op :: tail) s =
      stepStrategy flags sigVersion script token (script.length - after.length) s >>= fun result =>
        match result with
        | .error e => pure (.error e)
        | .ok next => runStrategy flags sigVersion script after next := by
  rw [runStrategy]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- A truncated token makes the run strategy end at once with `badOpcode`. -/
theorem runStrategy_cons_of_read_none {flags : Flags} {sigVersion : SigVersion}
    {script : List UInt8} {op : UInt8} {tail : List UInt8} (s : ExecState)
    (h : Token.read op tail = none) :
    runStrategy flags sigVersion script (op :: tail) s = pure (.error .badOpcode) := by
  rw [runStrategy]
  split
  · rfl
  · simp_all

/-- Under the answers of the context's checker, the strategy of running the
remaining script bytes runs to `run` and asks `runQueries`. -/
theorem run_runStrategy_and_path (ctx : Context) (rest : List UInt8) (s : ExecState) :
    (runStrategy ctx.flags ctx.sigVersion ctx.script rest s).run ctx.checker.answer =
        run ctx rest s ∧
      (runStrategy ctx.flags ctx.sigVersion ctx.script rest s).path ctx.checker.answer =
        runQueries ctx rest s := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil => exact ⟨by rw [runStrategy_nil, run_nil, run_pure], by rw [runStrategy_nil,
        runQueries_nil, path_pure]⟩
    | cons op tail =>
      cases hr : Token.read op tail with
      | none =>
        exact ⟨by rw [runStrategy_cons_of_read_none s hr, run_cons_of_read_none s hr, run_pure],
          by rw [runStrategy_cons_of_read_none s hr, runQueries_cons_of_read_none s hr,
            path_pure]⟩
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [runStrategy_cons_of_read s hr, run_cons_of_read s hr, runQueries_cons_of_read s hr,
          run_bind, path_bind, run_stepStrategy, path_stepStrategy]
        cases step ctx token (ctx.script.length - after.length) s with
        | error e => exact ⟨rfl, rfl⟩
        | ok next =>
          obtain ⟨h₁, h₂⟩ :=
            ih after.length (hn ▸ Token.read_progress hr) (rest := after) (s := next) rfl
          exact ⟨h₁, congrArg (_ ++ ·) h₂⟩

/-- Under the answers of the context's checker, the strategy of running the
remaining script bytes runs to `run`. -/
theorem run_runStrategy (ctx : Context) (rest : List UInt8) (s : ExecState) :
    (runStrategy ctx.flags ctx.sigVersion ctx.script rest s).run ctx.checker.answer =
      run ctx rest s :=
  (run_runStrategy_and_path ctx rest s).1

/-- Under the answers of the context's checker, the strategy of running the
remaining script bytes asks `runQueries`. -/
theorem path_runStrategy (ctx : Context) (rest : List UInt8) (s : ExecState) :
    (runStrategy ctx.flags ctx.sigVersion ctx.script rest s).path ctx.checker.answer =
      runQueries ctx rest s :=
  (run_runStrategy_and_path ctx rest s).2

end Interpreter

open Interpreter
open Strategy (run_bind path_bind run_pure path_pure)

/-- Under the answers of a checker, the `evalState` strategy runs to
`evalState` under that checker. -/
theorem run_evalStateStrategy (flags : Flags) (sigVersion : SigVersion) (c : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    (evalStateStrategy flags sigVersion validationWeight script stack).run c.answer =
      evalState flags sigVersion c validationWeight script stack := by
  unfold evalStateStrategy evalState
  split_ifs
  · rfl
  · exact run_runStrategy ⟨flags, sigVersion, c, script⟩ script _

/-- Under the answers of a checker, the `evalState` strategy asks
`evalQueries` under that checker. -/
theorem path_evalStateStrategy (flags : Flags) (sigVersion : SigVersion) (c : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    (evalStateStrategy flags sigVersion validationWeight script stack).path c.answer =
      evalQueries flags sigVersion c validationWeight script stack := by
  unfold evalStateStrategy evalQueries
  split_ifs
  · rfl
  · exact path_runStrategy ⟨flags, sigVersion, c, script⟩ script _

/-- Under the answers of a checker, the `eval` strategy runs to `eval` under
that checker. -/
theorem run_evalStrategy (flags : Flags) (sigVersion : SigVersion) (c : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    (evalStrategy flags sigVersion validationWeight script stack).run c.answer =
      eval flags sigVersion c validationWeight script stack := by
  simp only [evalStrategy, eval, run_bind, run_pure, run_evalStateStrategy]

/-- Under the answers of a checker, the `eval` strategy asks `evalQueries`
under that checker. -/
theorem path_evalStrategy (flags : Flags) (sigVersion : SigVersion) (c : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) :
    (evalStrategy flags sigVersion validationWeight script stack).path c.answer =
      evalQueries flags sigVersion c validationWeight script stack := by
  simp only [evalStrategy, path_bind, path_pure, List.append_nil, path_evalStateStrategy]

end BtcLean.Script
