import BtcLean.Script.Interpreter.Eval
import BtcLean.Script.Interpreter.Properties
import BtcLean.Script.Interpreter.Query

/-!
  # The checker queries a script run asks

  `eval` takes a whole `SignatureChecker`, but a run consults it only at a
  few points: each executed signature check, each step of an
  `OP_CHECKMULTISIG` walk, and each executed `OP_CHECKLOCKTIMEVERIFY` and
  `OP_CHECKSEQUENCEVERIFY` that reaches the transaction. `evalQueries` lists
  those calls, in order, as `Query` values. Each `…Queries` function follows
  the control flow of the interpreter function it is named after up to its
  checker calls and stops where that function fails, so that a query is
  listed exactly when the run makes that call. `Interpreter.EvalStrategy`
  proves this correspondence: it restates the run as a `Strategy` whose
  only access to the checker is asking a `Query` and continuing with the
  answer, and proves that under any checker's answers the strategy runs to
  `eval` and asks exactly `evalQueries` (`run_evalStrategy`,
  `path_evalStrategy`, and the same pair for each layer below). The
  strategy is the interpreter's own control flow restated and proved equal
  to it, so the claim is that the list is exactly that strategy's sequence
  of questions. It is not a minimality claim, and minimality is false: in
  `OP_CHECKSIG OP_DROP` the signature query is asked and its answer is
  discarded. The theorems in this module show the list is enough
  (agreement on it fixes the result). The list depends on the checker
  only through the answers it gives along the way: which key an
  `OP_CHECKMULTISIG` walk tries next depends on whether the last one
  verified, and a failed check can end the run.

  The headline: two checkers that answer the queries one of them is asked
  alike give the same evaluation, and are asked the same queries. Checkers
  may differ arbitrarily on every question the run does not ask. This is
  what lets a checker that is only known to agree with Core's on the
  signatures a spend actually checks stand in for it.

  The query functions do not depend on the token's byte offset or payload
  except through the state, so `stepQueries` takes neither.

  Checked claims:
  * `checkSignature_congr`, `matchSignatures_congr`, `checkMultiSig_congr`,
    `execute_congr`, `step_congr`, `run_congr`: each layer gives the same
    result, and asks the same queries, under a second checker that agrees
    with the context's checker on the queries the layer asks.
  * `evalState_congr_queries`, `eval_congr_queries`, `evalQueries_congr`:
    the same for a whole script.
  * `eval_congr_checker`: two checkers that agree on every query give the
    same evaluation (the corollary for unrestricted agreement).
-/

namespace BtcLean.Script

namespace Interpreter

open SignatureChecker

/-! ## The query lists -/

/-- The checker queries of one signature check (`checkSignature`): one ECDSA
query after a passed encoding check in legacy and witness v0 scripts; one
Schnorr query in tapscript for a non-empty signature under a 32-byte key
within the budget; none otherwise. -/
def checkSignatureQueries (ctx : Context) (s : ExecState) (sig pubkey : List UInt8) :
    List Query :=
  match ctx.sigVersion with
  | .base =>
    match checkSignatureEncoding ctx.flags sig with
    | .error _ => []
    | .ok () => [.ecdsa sig pubkey (findAndDelete (scriptCode ctx s) (pushEncoding sig)) .base]
  | .witnessV0 =>
    match checkSignatureEncoding ctx.flags sig with
    | .error _ => []
    | .ok () => [.ecdsa sig pubkey (scriptCode ctx s) .witnessV0]
  | .tapscript =>
    let success := !sig.isEmpty
    let weight := if success then s.validationWeight - 50 else s.validationWeight
    if success && decide (weight < 0) then [] else
    let s := { s with validationWeight := weight }
    if pubkey.isEmpty then [] else
    if pubkey.length = 32 && success then [.schnorr sig pubkey (codeSeparatorPosition s)]
    else []

/-- The checker queries of the `OP_CHECKMULTISIG` walk (`matchSignatures`):
one ECDSA query per key tried, each after its signature passed the encoding
check; whether the walk goes on, and with which signature, depends on the
answer. -/
def matchSignaturesQueries (ctx : Context) (code : List UInt8) :
    (sigs keys : List (List UInt8)) → List Query
  | [], _ => []
  | _ :: _, [] => []
  | sig :: sigs, key :: keys =>
    match checkSignatureEncoding ctx.flags sig with
    | .error _ => []
    | .ok () =>
      .ecdsa sig key code ctx.sigVersion ::
        if ctx.checker.checkEcdsa sig key code ctx.sigVersion then
          if keys.length < sigs.length then [] else matchSignaturesQueries ctx code sigs keys
        else
          if keys.length < sigs.length + 1 then []
          else matchSignaturesQueries ctx code (sig :: sigs) keys

/-- The checker queries of `OP_CHECKMULTISIG(VERIFY)` (`checkMultiSig`): those
of its walk, once the key and signature counts and the stack depth pass. -/
def checkMultiSigQueries (ctx : Context) (s : ExecState) : List Query :=
  if ctx.sigVersion = .tapscript then [] else
  match s.stack with
  | [] => []
  | keyCountItem :: _ =>
    match readNumber keyCountItem with
    | .error _ => []
    | .ok keyCount =>
      if keyCount < 0 ∨ 20 < keyCount then [] else
      let keys := keyCount.toNat
      if 201 < s.opCount + keys then [] else
      let s := { s with opCount := s.opCount + keys }
      match s.stack[keys + 1]? with
      | none => []
      | some sigCountItem =>
        match readNumber sigCountItem with
        | .error _ => []
        | .ok sigCount =>
          if sigCount < 0 ∨ keyCount < sigCount then [] else
          let sigs := sigCount.toNat
          match s.stack[keys + sigs + 2]? with
          | none => []
          | some _ =>
            let pubkeys := (s.stack.drop 1).take keys
            let signatures := (s.stack.drop (keys + 2)).take sigs
            let code :=
              if ctx.sigVersion = .base then
                signatures.foldl (fun code sig => findAndDelete code (pushEncoding sig))
                  (scriptCode ctx s)
              else scriptCode ctx s
            matchSignaturesQueries ctx code signatures pubkeys

/-- The checker queries of one opcode run in an executing branch (`execute`):
a lock-time or sequence query for `OP_CHECKLOCKTIMEVERIFY` or
`OP_CHECKSEQUENCEVERIFY` whose operand reaches the transaction check, the
signature check of `OP_CHECKSIG(VERIFY)` and `OP_CHECKSIGADD`, the walk of
`OP_CHECKMULTISIG(VERIFY)`, and none for any other opcode. -/
def executeQueries (ctx : Context) (op : Opcode) (s : ExecState) : List Query :=
  match op with
  | .checkLockTimeVerify =>
    if !ctx.flags.checkLockTimeVerify then [] else
    match s.stack with
    | [] => []
    | top :: _ =>
      match ScriptNum.read false 5 top with
      | none => []
      | some n => if n < 0 then [] else [.lockTime n]
  | .checkSequenceVerify =>
    if !ctx.flags.checkSequenceVerify then [] else
    match s.stack with
    | [] => []
    | top :: _ =>
      match ScriptNum.read false 5 top with
      | none => []
      | some n =>
        if n < 0 then [] else if n.toNat.testBit 31 then [] else [.sequence n]
  | .checkSig _ =>
    match s.stack with
    | pubkey :: sig :: _ => checkSignatureQueries ctx s sig pubkey
    | _ => []
  | .checkSigAdd =>
    if ctx.sigVersion ≠ .tapscript then [] else
    match s.stack with
    | pubkey :: num :: sig :: _ =>
      match readNumber num with
      | .error _ => []
      | .ok _ => checkSignatureQueries ctx s sig pubkey
    | _ => []
  | .checkMultiSig _ => checkMultiSigQueries ctx s
  | _ => []

/-- The checker queries of one interpreter step (`step`): those of its opcode
when the push size, opcode count and disabled-opcode checks pass and the
branch executes; none otherwise. -/
def stepQueries (ctx : Context) (token : Token) (s : ExecState) : List Query :=
  if 520 < token.data.length then [] else
  match countOpcode ctx token.opcode s with
  | .error _ => []
  | .ok s =>
    let op := Opcode.ofByte token.opcode
    if op.isDisabled then [] else
    if s.conditions.all id then executeQueries ctx op s else []

/-- The checker queries of running the remaining script bytes (`run`): those
of each step, in order, up to and including the first step that fails. -/
def runQueries (ctx : Context) (rest : List UInt8) (s : ExecState) : List Query :=
  match rest with
  | [] => []
  | op :: tail =>
    match _h : Token.read op tail with
    | none => []
    | some (token, after) =>
      stepQueries ctx token s ++
        match step ctx token (ctx.script.length - after.length) s with
        | .error _ => []
        | .ok next => runQueries ctx after next
termination_by rest.length
decreasing_by exact Token.read_progress _h

end Interpreter

/-- The checker queries `eval` asks running a script from its start on the
given stack, in order: none when the script is over the size limit,
otherwise those of the run. -/
def evalQueries (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8)) : List Query :=
  if sigVersion.isPreTapscript && 10000 < script.length then []
  else Interpreter.runQueries ⟨flags, sigVersion, checker, script⟩ script
    (ExecState.initial stack validationWeight)

namespace Interpreter

open SignatureChecker

/-! ## Agreement on the queries asked is enough -/

/-- A signature check gives the same result under a second checker that
agrees with the context's checker on its queries. -/
theorem checkSignature_congr {ctx : Context} {c : SignatureChecker} {s : ExecState}
    {sig pubkey : List UInt8} (h : AgreeOn ctx.checker c (checkSignatureQueries ctx s sig pubkey)) :
    checkSignature ctx s sig pubkey = checkSignature { ctx with checker := c } s sig pubkey := by
  unfold checkSignatureQueries at h
  unfold checkSignature
  cases hv : ctx.sigVersion with
  | base =>
    simp only [hv] at h ⊢
    cases he : checkSignatureEncoding ctx.flags sig with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [he] at h
      have hq := answer_ecdsa (h _ (List.mem_singleton_self _))
      simp only [bind, Except.bind]
      exact congrArg (fun b => Except.ok (b, s)) hq
  | witnessV0 =>
    simp only [hv] at h ⊢
    cases he : checkSignatureEncoding ctx.flags sig with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [he] at h
      have hq := answer_ecdsa (h _ (List.mem_singleton_self _))
      simp only [bind, Except.bind]
      exact congrArg (fun b => Except.ok (b, s)) hq
  | tapscript =>
    simp only [hv] at h ⊢
    split_ifs at h ⊢ <;> try rfl
    all_goals rw [answer_schnorr (h _ (List.mem_singleton_self _))]

/-- The `OP_CHECKMULTISIG` walk gives the same result, and asks the same
queries, under a second checker that agrees with the context's checker on
the queries it asks. -/
theorem matchSignatures_congr {ctx : Context} {c : SignatureChecker} {code : List UInt8}
    {sigs keys : List (List UInt8)}
    (h : AgreeOn ctx.checker c (matchSignaturesQueries ctx code sigs keys)) :
    matchSignatures ctx code sigs keys =
        matchSignatures { ctx with checker := c } code sigs keys ∧
      matchSignaturesQueries ctx code sigs keys =
        matchSignaturesQueries { ctx with checker := c } code sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> exact ⟨rfl, rfl⟩
  | cons key keys ih =>
    cases sigs with
    | nil => exact ⟨rfl, rfl⟩
    | cons sig sigs =>
      unfold matchSignaturesQueries at h
      cases he : checkSignatureEncoding ctx.flags sig with
      | error e => simp [matchSignatures, matchSignaturesQueries, he, bind, Except.bind]
      | ok u =>
        simp only [he] at h
        have hq := answer_ecdsa (h _ List.mem_cons_self)
        have ht : AgreeOn ctx.checker c _ := fun q hq' => h q (List.mem_cons_of_mem _ hq')
        simp only [matchSignatures, matchSignaturesQueries, he, bind, Except.bind]
        rw [← hq]
        split_ifs at ht ⊢
        · exact ⟨rfl, rfl⟩
        · obtain ⟨h₁, h₂⟩ := ih ht
          exact ⟨h₁, by rw [h₂]⟩
        · exact ⟨rfl, rfl⟩
        · obtain ⟨h₁, h₂⟩ := ih ht
          exact ⟨h₁, by rw [h₂]⟩

/-- `OP_CHECKMULTISIG(VERIFY)` gives the same result, and asks the same
queries, under a second checker that agrees with the context's checker on
the queries it asks. -/
theorem checkMultiSig_congr {ctx : Context} {c : SignatureChecker} {verify : Bool}
    {s : ExecState} (h : AgreeOn ctx.checker c (checkMultiSigQueries ctx s)) :
    checkMultiSig ctx verify s = checkMultiSig { ctx with checker := c } verify s ∧
      checkMultiSigQueries ctx s = checkMultiSigQueries { ctx with checker := c } s := by
  unfold checkMultiSigQueries at h
  unfold checkMultiSig checkMultiSigQueries
  by_cases ht : ctx.sigVersion = .tapscript
  · simp [ht]
  simp only [ht, ite_false] at h ⊢
  cases hs : s.stack with
  | nil => exact ⟨rfl, rfl⟩
  | cons keyCountItem rest =>
    simp only [hs] at h ⊢
    cases hk : readNumber keyCountItem with
    | error e => exact ⟨rfl, rfl⟩
    | ok keyCount =>
      simp only [hk, bind, Except.bind] at h ⊢
      by_cases hc : keyCount < 0 ∨ 20 < keyCount
      · simp [hc]
      simp only [hc, ite_false] at h ⊢
      by_cases ho : 201 < s.opCount + keyCount.toNat
      · simp [ho]
      simp only [ho, ite_false] at h ⊢
      cases h₁ : (keyCountItem :: rest)[keyCount.toNat + 1]? with
      | none =>
        simp
      | some sigCountItem =>
        simp only [h₁] at h ⊢
        cases hn : readNumber sigCountItem with
        | error e => exact ⟨rfl, rfl⟩
        | ok sigCount =>
          simp only [hn] at h ⊢
          by_cases hc' : sigCount < 0 ∨ keyCount < sigCount
          · simp [hc']
          simp only [hc', ite_false] at h ⊢
          cases h₂ : (keyCountItem :: rest)[keyCount.toNat + sigCount.toNat + 2]? with
          | none =>
            simp
          | some dummy =>
            simp only [h₂] at h ⊢
            obtain ⟨hm₁, hm₂⟩ := matchSignatures_congr h
            constructor
            · rw [hm₁]
              rfl
            · rw [hm₂]
              rfl

/-- One opcode gives the same result, and asks the same queries, under a
second checker that agrees with the context's checker on the queries it
asks. -/
theorem execute_congr {ctx : Context} {c : SignatureChecker} {data : List UInt8} {nextByte : Nat}
    {op : Opcode} {s : ExecState} (h : AgreeOn ctx.checker c (executeQueries ctx op s)) :
    execute ctx data nextByte op s = execute { ctx with checker := c } data nextByte op s ∧
      executeQueries ctx op s = executeQueries { ctx with checker := c } op s := by
  cases op
  case checkLockTimeVerify =>
    refine ⟨?_, rfl⟩
    simp only [executeQueries] at h
    simp only [execute, checkLockTimeVerify]
    split_ifs at h ⊢
    · rfl
    cases hs : s.stack with
    | nil => rfl
    | cons top rest =>
      simp only [hs] at h ⊢
      cases hn : ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only [hn] at h ⊢
        split_ifs at h with hneg
        · simp [hneg]
        · simp [hneg, answer_lockTime (h _ (List.mem_singleton_self _))]
  case checkSequenceVerify =>
    refine ⟨?_, rfl⟩
    simp only [executeQueries] at h
    simp only [execute, checkSequenceVerify]
    split_ifs at h ⊢
    · rfl
    cases hs : s.stack with
    | nil => rfl
    | cons top rest =>
      simp only [hs] at h ⊢
      cases hn : ScriptNum.read false 5 top with
      | none => rfl
      | some n =>
        simp only [hn] at h ⊢
        split_ifs at h with hneg hbit
        · simp [hneg]
        · simp [hneg, hbit]
        · simp [hneg, hbit, answer_sequence (h _ (List.mem_singleton_self _))]
  case checkSig verify =>
    refine ⟨?_, rfl⟩
    simp only [executeQueries] at h
    simp only [execute, checkSig]
    split at h
    · rename_i pubkey sig rest hs
      simp only [hs, checkSignature_congr h]
    · rename_i hs
      split
      · rename_i pubkey sig rest hs'
        exact absurd hs' (hs pubkey sig rest)
      · rfl
  case checkSigAdd =>
    refine ⟨?_, rfl⟩
    simp only [executeQueries] at h
    simp only [execute, checkSigAdd]
    split_ifs at h ⊢
    · rfl
    · split at h
      · rename_i pubkey num sig rest hs
        simp only [hs]
        cases hn : readNumber num with
        | error e => rfl
        | ok n =>
          simp only [hn] at h
          simp only [bind, Except.bind, checkSignature_congr h]
      · rename_i hs
        split
        · rename_i pubkey num sig rest hs'
          exact absurd hs' (hs pubkey num sig rest)
        · rfl
  case checkMultiSig verify =>
    exact checkMultiSig_congr h
  all_goals exact ⟨rfl, rfl⟩

/-- One interpreter step gives the same result, and asks the same queries,
under a second checker that agrees with the context's checker on the
queries it asks. -/
theorem step_congr {ctx : Context} {c : SignatureChecker} {token : Token} {nextByte : Nat}
    {s : ExecState} (h : AgreeOn ctx.checker c (stepQueries ctx token s)) :
    step ctx token nextByte s = step { ctx with checker := c } token nextByte s ∧
      stepQueries ctx token s = stepQueries { ctx with checker := c } token s := by
  have hcount : countOpcode { ctx with checker := c } token.opcode s =
      countOpcode ctx token.opcode s := rfl
  unfold stepQueries at h ⊢
  unfold step dispatch
  rw [hcount]
  by_cases hp : 520 < token.data.length
  · simp [hp]
  simp only [hp, ite_false] at h ⊢
  cases hc : countOpcode ctx token.opcode s with
  | error e => simp [bind, Except.bind]
  | ok s₁ =>
    simp only [hc, bind, Except.bind] at h ⊢
    by_cases hd : (Opcode.ofByte token.opcode).isDisabled
    · simp [hd]
    simp only [hd, Bool.false_eq_true, ite_false] at h ⊢
    by_cases hx : s₁.conditions.all id
    · simp only [hx, ite_true] at h ⊢
      obtain ⟨h₁, h₂⟩ := execute_congr (data := token.data) (nextByte := nextByte) h
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
    · have hcond : conditional { ctx with checker := c } (Opcode.ofByte token.opcode) false s₁ =
          conditional ctx (Opcode.ofByte token.opcode) false s₁ := rfl
      simp [hx, hcond]

/-- Running out of script asks no queries. -/
theorem runQueries_nil (ctx : Context) (s : ExecState) : runQueries ctx [] s = [] := by
  rw [runQueries]

/-- When the next token reads successfully, running asks the step's queries
and then, if the step succeeds, those of running the bytes after it. -/
theorem runQueries_cons_of_read {ctx : Context} {op : UInt8} {tail after : List UInt8}
    {token : Token} (s : ExecState) (h : Token.read op tail = some (token, after)) :
    runQueries ctx (op :: tail) s =
      stepQueries ctx token s ++
        match step ctx token (ctx.script.length - after.length) s with
        | .error _ => []
        | .ok next => runQueries ctx after next := by
  rw [runQueries]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- A truncated token asks no queries. -/
theorem runQueries_cons_of_read_none {ctx : Context} {op : UInt8} {tail : List UInt8}
    (s : ExecState) (h : Token.read op tail = none) : runQueries ctx (op :: tail) s = [] := by
  rw [runQueries]
  split
  · rfl
  · simp_all

/-- Running the remaining script bytes gives the same result, and asks the
same queries, under a second checker that agrees with the context's checker
on the queries the run asks. -/
theorem run_congr {ctx : Context} {c : SignatureChecker} {rest : List UInt8} {s : ExecState}
    (h : AgreeOn ctx.checker c (runQueries ctx rest s)) :
    run ctx rest s = run { ctx with checker := c } rest s ∧
      runQueries ctx rest s = runQueries { ctx with checker := c } rest s := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil => simp [run_nil, runQueries_nil]
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => simp [run_cons_of_read_none s hr, runQueries_cons_of_read_none s hr]
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [runQueries_cons_of_read s hr, AgreeOn.append] at h
        rw [run_cons_of_read s hr, run_cons_of_read s hr, runQueries_cons_of_read s hr,
          runQueries_cons_of_read s hr]
        obtain ⟨hs₁, hs₂⟩ := step_congr (nextByte := ctx.script.length - after.length) h.1
        have hlen : ({ ctx with checker := c } : Context).script.length = ctx.script.length := rfl
        rw [hlen, ← hs₁, ← hs₂]
        have h₂ := h.2
        cases hstep : step ctx token (ctx.script.length - after.length) s with
        | error e => exact ⟨rfl, rfl⟩
        | ok next =>
          rw [hstep] at h₂
          obtain ⟨hr₁, hr₂⟩ := ih after.length (hn ▸ Token.read_progress hr) h₂ rfl
          exact ⟨hr₁, by simp only [hr₂]⟩

end Interpreter

/-- Running a script gives the same final state under two checkers that
answer alike every query the run asks the first. -/
theorem evalState_congr_queries {flags : Flags} {sigVersion : SigVersion}
    {c₁ c₂ : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : c₁.AgreeOn c₂ (evalQueries flags sigVersion c₁ validationWeight script stack)) :
    evalState flags sigVersion c₁ validationWeight script stack =
      evalState flags sigVersion c₂ validationWeight script stack := by
  unfold evalQueries at h
  unfold evalState
  split_ifs at h ⊢
  · rfl
  · exact (Interpreter.run_congr (c := c₂) h).1

/-- `eval` returns the same result under two checkers that answer alike every
query the run asks the first. -/
theorem eval_congr_queries {flags : Flags} {sigVersion : SigVersion}
    {c₁ c₂ : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : c₁.AgreeOn c₂ (evalQueries flags sigVersion c₁ validationWeight script stack)) :
    eval flags sigVersion c₁ validationWeight script stack =
      eval flags sigVersion c₂ validationWeight script stack := by
  unfold eval
  rw [evalState_congr_queries h]

/-- Two checkers that answer alike every query the run asks the first are
asked the same queries, in the same order. -/
theorem evalQueries_congr {flags : Flags} {sigVersion : SigVersion}
    {c₁ c₂ : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : c₁.AgreeOn c₂ (evalQueries flags sigVersion c₁ validationWeight script stack)) :
    evalQueries flags sigVersion c₁ validationWeight script stack =
      evalQueries flags sigVersion c₂ validationWeight script stack := by
  unfold evalQueries at h ⊢
  split_ifs at h ⊢
  · rfl
  · exact (Interpreter.run_congr (c := c₂) h).2

namespace Interpreter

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
      eval flags sigVersion c₂ validationWeight script stack :=
  eval_congr_queries fun q _ => by
    cases q <;> simp [SignatureChecker.answer, hEcdsa, hSchnorr, hLockTime, hSequence]

end Interpreter

end BtcLean.Script
