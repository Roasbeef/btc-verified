import BtcLean.Script.Interpreter.Properties
import BtcLean.Script.Ext.TxCheck

/-!
  # The extension is conservative, and delegates to the consensus interpreter

  The extended rule changes nothing the table does not enable:

  * a token whose byte is not active runs exactly the consensus step, lifted
    to the extended state (`xstep_core`), so every lemma about
    `Interpreter.step` transfers;
  * a script none of whose tokens is active runs exactly as under the
    consensus interpreter (`xrun_eq_of_tokensInactive`,
    `xExecuteWitnessScript_eq_of_tokensInactive`), with an empty log;
  * with the empty table, every extended function is the consensus function
    with an empty log (`xExecuteWitnessScript_none`, `xVerifyTaproot_none`,
    `xVerifyWitnessProgram_none`, `xVerifyScript_none`,
    `xScriptCheck_none`, `xTxCheck_none`).

  LeanScript's combinator proofs use the step lemmas
  `step_if_exec`/`_inv`, `step_if_skip`, `step_else`, `step_endif`,
  `step_one`/`_inv`, `step_verify`/`_inv`, `step_tapscript_skip` and
  `step_nextByte`; their extended counterparts are proved here in the same
  shapes, with the residual, log and halt flag unchanged.

  Checked claims:
  * `xstep_core`, `xstep_none`: an inactive token is the lifted consensus
    step.
  * `xstep_ext_exec`, `xstep_ext_skip`: an active token runs its opcode in
    an executing branch and only advances the opcode position in a skipped
    one.
  * `xscan_eq_of_tokensInactive`, `xrun_eq_of_tokensInactive`,
    `xevalState_eq_of_tokensInactive`,
    `xExecuteWitnessScript_eq_of_tokensInactive`: scripts without active
    tokens run as under the consensus rule.
  * `xExecuteWitnessScript_none`, `xVerifyTaproot_none`,
    `xVerifyWitnessProgram_none`, `xVerifyScript_none`,
    `xScriptCheck_none`, `xTxCheck_none`: the empty table is the consensus
    rule.
  * `xstep_if_exec`, `xstep_if_exec_inv`, `xstep_if_skip`, `xstep_else`,
    `xstep_endif`, `xstep_one`, `xstep_one_inv`, `xstep_verify`,
    `xstep_verify_inv`, `xstep_tapscript_skip`, `xstep_nextByte`,
    `xstep_of_execute`, `xstep_ok_inv`: LeanScript's step lemmas for the
    extended interpreter.
-/

namespace BtcLean.Script.Ext

open BtcLean.Script.Interpreter

/-! ## Lifting -/

/-- A lifted step succeeds exactly when the consensus step does, and only
replaces the core state. -/
theorem liftStep_eq_ok_iff {r : Except ScriptError ExecState} {s s' : XState} :
    liftStep r s = .ok s' ↔ ∃ c, r = .ok c ∧ s' = { s with core := c } := by
  unfold liftStep
  split <;> simp_all [eq_comm]

/-- A lifted successful step. -/
@[simp] theorem liftStep_ok (c : ExecState) (s : XState) :
    liftStep (.ok c) s = .ok { s with core := c } := rfl

/-- A lifted failed step. -/
@[simp] theorem liftStep_error (e : ScriptError) (s : XState) :
    liftStep (.error e) s = .error (scriptError e) := rfl

/-- A token whose byte is not active runs the consensus step on the core
state and leaves the residual, log and halt flag unchanged. -/
theorem xstep_core {ops : ExtOpcodes} (v : TxView) {ctx : Context} {token : Token} (n : Nat)
    (s : XState) (h : ops.active ctx.sigVersion token.opcode = Option.none) :
    xstep ops v ctx token n s = liftStep (step ctx token n s.core) s := by
  simp [xstep, h]

/-- With the empty table every step is the lifted consensus step. -/
theorem xstep_none (v : TxView) (ctx : Context) (token : Token) (n : Nat) (s : XState) :
    xstep ExtOpcodes.none v ctx token n s = liftStep (step ctx token n s.core) s :=
  xstep_core v n s (ExtOpcodes.active_none _ _)

/-- In an executing branch an active token runs its proposed opcode; a halt
ends there, otherwise the stack-size check follows. -/
theorem xstep_ext_exec {ops : ExtOpcodes} (v : TxView) {ctx : Context} {token : Token}
    (n : Nat) {s : XState} {op : ExtOp} (h : ops.active ctx.sigVersion token.opcode = some op)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx token n s =
      match execOp op v s with
      | .error e => .error e
      | .ok s' => if s'.halted then .ok s' else liftStep (checkStackSize s'.core) s' := by
  unfold xstep
  rw [h]
  simp only [hexec, ↓reduceIte]
  rfl

/-- In a skipped branch an active token only advances the opcode position,
given at most 1,000 stack elements. -/
theorem xstep_ext_skip {ops : ExtOpcodes} (v : TxView) {ctx : Context} {token : Token}
    (n : Nat) {s : XState} {op : ExtOp} (h : ops.active ctx.sigVersion token.opcode = some op)
    (hexec : s.core.conditions.all id = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx token n s =
      .ok { s with core := { s.core with opcodePosition := s.core.opcodePosition + 1 } } := by
  simp [xstep, h, hexec, checkStackSize_of_le hroom]

/-! ## Scripts without active tokens -/

/-- Whether no token of the script, read from its start up to the end or a
truncated push, is active under the table. -/
def tokensInactive (ops : ExtOpcodes) (sigVersion : SigVersion) : List UInt8 → Bool
  | [] => true
  | op :: tail =>
    match _h : Token.read op tail with
    | Option.none => true
    | some (_, after) => (ops.active sigVersion op).isNone && tokensInactive ops sigVersion after
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

private theorem tokensInactive_cons_of_read {ops : ExtOpcodes} {sigVersion : SigVersion}
    {op : UInt8} {tail after : List UInt8} {token : Token}
    (h : Token.read op tail = some (token, after)) :
    tokensInactive ops sigVersion (op :: tail) =
      ((ops.active sigVersion op).isNone && tokensInactive ops sigVersion after) := by
  rw [tokensInactive]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

/-- Under the empty table no token is active. -/
theorem tokensInactive_none (sigVersion : SigVersion) :
    ∀ script : List UInt8, tokensInactive ExtOpcodes.none sigVersion script = true
  | [] => by rw [tokensInactive]
  | op :: tail => by
    cases hread : Token.read op tail with
    | none => rw [tokensInactive]; split <;> simp_all
    | some p =>
      obtain ⟨t, after⟩ := p
      have hprog := Token.read_progress hread
      rw [tokensInactive_cons_of_read hread, tokensInactive_none sigVersion after]
      simp
termination_by script => script.length
decreasing_by all_goals (simp_wf; simp only [List.length_cons] at *; omega)

private theorem xrun_nil (ops : ExtOpcodes) (v : TxView) (ctx : Context) (s : XState) :
    xrun ops v ctx [] s =
      if s.core.conditions.isEmpty then .ok s else .error (scriptError .unbalancedConditional) := by
  rw [xrun]

private theorem xrun_cons_of_read {ops : ExtOpcodes} {v : TxView} {ctx : Context} {op : UInt8}
    {tail after : List UInt8} {token : Token} (s : XState)
    (h : Token.read op tail = some (token, after)) :
    xrun ops v ctx (op :: tail) s =
      match xstep ops v ctx token (ctx.script.length - after.length) s with
      | .error e => .error e
      | .ok next => if next.halted then .ok next else xrun ops v ctx after next := by
  rw [xrun]
  split
  · simp_all
  · rename_i token' after' h'
    rw [h] at h'
    cases h'
    rfl

private theorem xrun_cons_of_read_none {ops : ExtOpcodes} {v : TxView} {ctx : Context}
    {op : UInt8} {tail : List UInt8} (s : XState) (h : Token.read op tail = Option.none) :
    xrun ops v ctx (op :: tail) s = .error (scriptError .badOpcode) := by
  rw [xrun]
  split
  · rfl
  · simp_all

/-- A script suffix none of whose tokens is active runs, from a state that
has not halted, exactly as under the consensus interpreter. -/
theorem xrun_eq_of_tokensInactive {ops : ExtOpcodes} (v : TxView) (ctx : Context) :
    ∀ (rest : List UInt8) (s : XState),
      tokensInactive ops ctx.sigVersion rest = true → s.halted = false →
        xrun ops v ctx rest s = liftStep (run ctx rest s.core) s
  | [], s, _, _ => by
    rw [xrun_nil, run_nil]
    split <;> rfl
  | op :: tail, s, hin, hs => by
    obtain ⟨core, residual, log, halted⟩ := s
    dsimp only at hs
    subst hs
    cases hread : Token.read op tail with
    | none => rw [xrun_cons_of_read_none _ hread, run_cons_of_read_none _ hread]; rfl
    | some p =>
      obtain ⟨token, after⟩ := p
      have hprog := Token.read_progress hread
      rw [tokensInactive_cons_of_read hread, Bool.and_eq_true, Option.isNone_iff_eq_none] at hin
      have hop : token.opcode = op := (Token.read_consumes hread).1
      rw [xrun_cons_of_read _ hread, run_cons_of_read _ hread,
        xstep_core v _ _ (by rw [hop]; exact hin.1)]
      cases hstep : step ctx token (ctx.script.length - after.length) core with
      | error e => rfl
      | ok c =>
        have ih := xrun_eq_of_tokensInactive v ctx after ⟨c, residual, log, false⟩ hin.2 rfl
        rw [liftStep_ok]
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        cases run ctx after c <;> rfl
termination_by rest => rest.length
decreasing_by all_goals (simp_wf; simp only [List.length_cons] at *; omega)

/-- A script none of whose tokens is active evaluates exactly as under the
consensus interpreter, from the initial extended state. -/
theorem xevalState_eq_of_tokensInactive {ops : ExtOpcodes} (v : TxView) (flags : Flags)
    (sigVersion : SigVersion) (checker : SignatureChecker) (validationWeight : Int)
    (script : List UInt8) (stack : List (List UInt8))
    (h : tokensInactive ops sigVersion script = true) :
    xevalState ops v flags sigVersion checker validationWeight script stack =
      liftStep (evalState flags sigVersion checker validationWeight script stack)
        (XState.initial stack validationWeight v.amount) := by
  unfold xevalState evalState
  split
  · rfl
  · exact xrun_eq_of_tokensInactive v _ script _ h rfl

/-- The extended pre-scan agrees with BIP342's on a tapscript none of whose
tokens is active. -/
theorem xscan_eq_of_tokensInactive {ops : ExtOpcodes} :
    ∀ (script : List UInt8), tokensInactive ops .tapscript script = true →
      xscan ops script = OpSuccessScan.scan script
  | [], _ => by simp [xscan, scanWith, OpSuccessScan.scan]
  | op :: tail, h => by
    rw [xscan, scanWith, OpSuccessScan.scan]
    cases hread : Token.read op tail with
    | none =>
      have hns : isOpSuccess op = false := by
        cases hs : isOpSuccess op
        · rfl
        · rw [read_of_isOpSuccess hs] at hread; cases hread
      simp [stillOpSuccess, hns]
    | some p =>
      obtain ⟨token, after⟩ := p
      have hprog := Token.read_progress hread
      rw [tokensInactive_cons_of_read hread, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      have hen : ops.enabled op = false := by
        simpa [ExtOpcodes.enabled, ExtOpcodes.active] using h.1
      have ih := xscan_eq_of_tokensInactive after h.2
      rw [xscan] at ih
      simp [stillOpSuccess, hen, ih]
termination_by script => script.length
decreasing_by all_goals (simp_wf; simp only [List.length_cons] at *; omega)

private theorem finish_eq (c : ExecState) {stack : List (List UInt8)} {w : Int} {a : UInt64} :
    (match (liftStep (.ok c) (XState.initial stack w a) : Except ExtError XState) with
      | .error e => .error e
      | .ok s =>
        if s.halted then .ok s.log
        else match s.core.stack with
          | [top] => if castToBool top then .ok s.log else .error (.spend .evalFalse)
          | _ => .error (.spend .cleanStack)) =
      liftSpend (match (Except.map ExecState.stack (.ok c) : Except ScriptError _) with
        | .error e => .error (SpendError.script e)
        | .ok [top] => if castToBool top then .ok () else .error .evalFalse
        | .ok _ => .error .cleanStack) := by
  simp only [liftStep_ok, XState.initial, Bool.false_eq_true, ite_false, Except.map]
  generalize c.stack = stk
  rcases stk with _ | ⟨top, _ | ⟨y, ys⟩⟩
  · rfl
  · by_cases ht : castToBool top <;> simp [ht, liftSpend]
  · rfl

/-- A witness script none of whose tokens is active is accepted by the
extended rule, with an empty log, exactly when the consensus rule accepts
it, and fails with the consensus error otherwise. -/
theorem xExecuteWitnessScript_eq_of_tokensInactive {ops : ExtOpcodes} (v : TxView)
    (flags : Flags) (sigVersion : SigVersion) (checker : SignatureChecker)
    (validationWeight : Int) (script : List UInt8) (stack : List (List UInt8))
    (h : tokensInactive ops sigVersion script = true) :
    xExecuteWitnessScript ops v flags sigVersion checker validationWeight script stack =
      liftSpend (executeWitnessScript flags sigVersion checker validationWeight script stack) := by
  have hscan : sigVersion = .tapscript → xscan ops script = OpSuccessScan.scan script := by
    rintro rfl; exact xscan_eq_of_tokensInactive script h
  unfold xExecuteWitnessScript executeWitnessScript eval
  rw [xevalState_eq_of_tokensInactive v flags sigVersion checker validationWeight script stack h]
  by_cases hv : sigVersion = .tapscript
  · rw [hscan hv]
    split_ifs <;> try rfl
    cases evalState flags sigVersion checker validationWeight script stack with
    | error e => rfl
    | ok c => exact finish_eq c
  · simp only [hv, false_and, ite_false]
    split_ifs <;> try rfl
    cases evalState flags sigVersion checker validationWeight script stack with
    | error e => rfl
    | ok c => exact finish_eq c

/-! ## The empty table is the consensus rule -/

/-- With the empty table, `xExecuteWitnessScript` is `executeWitnessScript`
with an empty log. -/
theorem xExecuteWitnessScript_none (v : TxView) (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) :
    xExecuteWitnessScript ExtOpcodes.none v flags sigVersion checker validationWeight script
        stack =
      liftSpend (executeWitnessScript flags sigVersion checker validationWeight script stack) :=
  xExecuteWitnessScript_eq_of_tokensInactive v flags sigVersion checker validationWeight script
    stack (tokensInactive_none _ _)

/-- With the empty table, `xVerifyTaproot` is `verifyTaproot` with an empty
log. -/
theorem xVerifyTaproot_none (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) :
    xVerifyTaproot ExtOpcodes.none flags ctx witness program =
      liftSpend (verifyTaproot flags ctx witness program) := by
  unfold xVerifyTaproot verifyTaproot
  dsimp only
  generalize (Taproot.stripAnnex witness).reverse = w
  rcases w with _ | ⟨sig, _ | ⟨script, inputs⟩⟩
  · rfl
  · rfl
  · dsimp only
    cases Taproot.ControlBlock.parse sig with
    | none => rfl
    | some cb =>
      dsimp only
      split_ifs <;> first | rfl | exact xExecuteWitnessScript_none _ _ _ _ _ _ _

/-- With the empty table, `xVerifyWitnessProgram` is `verifyWitnessProgram`
with an empty log. -/
theorem xVerifyWitnessProgram_none (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    xVerifyWitnessProgram ExtOpcodes.none flags ctx witness version program isP2sh =
      liftSpend (verifyWitnessProgram flags ctx witness version program isP2sh) := by
  unfold xVerifyWitnessProgram
  split_ifs with h
  · obtain ⟨rfl, hlen, hp2sh, htap⟩ := h
    rw [xVerifyTaproot_none]
    simp [verifyWitnessProgram, hlen, hp2sh, htap]
  · rfl

/-- With the empty table, `xVerifyScript` is `verifyScript` with an empty
log. -/
theorem xVerifyScript_none (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    xVerifyScript ExtOpcodes.none flags ctx scriptSig scriptPubKey witness =
      liftSpend (verifyScript flags ctx scriptSig scriptPubKey witness) := by
  unfold xVerifyScript verifyScript
  cases verifyLegacyStacks flags (ctx.signatureChecker Option.none Option.none) scriptSig
      scriptPubKey with
  | error e => rfl
  | ok stack =>
    simp only [xVerifyWitnessProgram_none, bind, Except.bind]
    cases hw : flags.witness <;> cases hp : witnessProgram? scriptPubKey
    case true.some val =>
      obtain ⟨version, program⟩ := val
      by_cases hs : scriptSig = []
      · subst hs
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        cases verifyWitnessProgram flags ctx witness version program false with
        | error e => rfl
        | ok u =>
          simp only [liftSpend, Except.map]
          by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
          · simp only [hq, ↓reduceIte]
            cases verifyPayToScriptHash flags ctx [] witness stack with
            | error e => rfl
            | ok b => dsimp only; split_ifs <;> rfl
          · simp only [hq, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> rfl
      · simp [hs, liftSpend]
    all_goals
      by_cases hq : (flags.p2sh && isPayToScriptHash scriptPubKey) = true
      · simp only [hq, ↓reduceIte]
        cases verifyPayToScriptHash flags ctx scriptSig witness stack with
        | error e => rfl
        | ok b => dsimp only; split_ifs <;> rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl

private theorem liftSpend_option (x : Except SpendError Unit) :
    (match liftSpend x with
      | .ok log => some log
      | .error _ => Option.none) = if spendVerdict x then some [] else Option.none := by
  cases x <;> rfl

/-- With the empty table, the extended script judgment is the consensus
judgment, with an empty log. -/
theorem xScriptCheck_none (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx) :
    xScriptCheck flags ExtOpcodes.none coins i tx =
      if scriptCheck flags coins i tx then some [] else Option.none := by
  unfold xScriptCheck scriptCheck
  by_cases hl : coins.length ≠ tx.body.inputs.val.length
  · simp [hl]
  · simp only [hl, ↓reduceIte]
    rcases tx.body.inputs.val[i]? with _ | input <;> rcases coins[i]? with _ | coin
    · rfl
    · rfl
    · rfl
    · dsimp only
      rw [xVerifyScript_none]
      exact liftSpend_option _

/-- With the empty table, the extended transaction check holds exactly when
every input passes the consensus script judgment. -/
theorem xTxCheck_none (flags : Flags) (coins : List Coin) (tx : Tx) :
    xTxCheck flags ExtOpcodes.none coins tx =
      (List.range tx.body.inputs.val.length).all fun i => scriptCheck flags coins i tx := by
  have hlogs : ccvTxOk tx.body.outputs.val (xLogs flags ExtOpcodes.none coins tx) = true := by
    apply ccvTxOk_nil_logs
    intro log hlog
    simp only [xLogs, List.mem_map, List.mem_range] at hlog
    obtain ⟨i, -, rfl⟩ := hlog
    rw [xScriptCheck_none]
    split <;> rfl
  rw [xTxCheck, hlogs, Bool.and_true]
  congr 1
  funext i
  rw [xScriptCheck_none]
  split <;> simp_all

/-! ## LeanScript's step lemmas for the extended interpreter -/

private theorem active_eq_none_of {ops : ExtOpcodes} {sigVersion : SigVersion} {b : UInt8}
    (h : isOpSuccess b = false) : ops.active sigVersion b = Option.none :=
  ExtOpcodes.active_of_not_isOpSuccess ops sigVersion h

/-- In an executing tapscript branch, `OP_IF` on a selector `[0x01]` or the
empty string pops it and opens a branch that executes exactly when the
selector is `[0x01]`. -/
theorem xstep_if_exec {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    {sel : List UInt8} {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hstack : s.core.stack = sel :: rest)
    (hsel : sel = [] ∨ sel = [1]) (hroom : rest.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x63, []⟩ n s =
      .ok { s with core := { s.core with
          stack := rest
          conditions := castToBool sel :: s.core.conditions
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), step_if_exec hv hexec hstack hsel hroom]
  rfl

/-- In an executing tapscript branch, a successful `OP_IF` popped a selector
`[0x01]` or the empty string and opened a branch that executes exactly when
it was `[0x01]`. -/
theorem xstep_if_exec_inv {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat}
    {s s' : XState} (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (h : xstep ops v ctx (⟨0x63, []⟩ : Token) n s = .ok s') :
    ∃ sel rest, s.core.stack = sel :: rest ∧ (sel = [] ∨ sel = [1]) ∧
      s' = { s with core := { s.core with
          stack := rest
          conditions := castToBool sel :: s.core.conditions
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), liftStep_eq_ok_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨sel, rest, hs, hsel, rfl⟩ := step_if_exec_inv hv hexec hc
  exact ⟨sel, rest, hs, hsel, rfl⟩

/-- In a skipped tapscript branch, `OP_IF` opens a skipped branch without
reading the stack. -/
theorem xstep_if_skip {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x63, []⟩ n s =
      .ok { s with core := { s.core with
          conditions := false :: s.core.conditions
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), step_if_skip hv hexec hroom]
  rfl

/-- In tapscript, `OP_ELSE` flips the innermost open branch, executing or
not. -/
theorem xstep_else {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    {c : Bool} {cs : List Bool} (hv : ctx.sigVersion = .tapscript)
    (hcond : s.core.conditions = c :: cs)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x67, []⟩ n s =
      .ok { s with core := { s.core with
          conditions := (!c) :: cs
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), step_else hv hcond hroom]
  rfl

/-- In tapscript, `OP_ENDIF` closes the innermost open branch, executing or
not. -/
theorem xstep_endif {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    {c : Bool} {cs : List Bool} (hv : ctx.sigVersion = .tapscript)
    (hcond : s.core.conditions = c :: cs)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x68, []⟩ n s =
      .ok { s with core := { s.core with
          conditions := cs
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), step_endif hv hcond hroom]
  rfl

/-- In an executing tapscript branch, `OP_1` pushes `[0x01]`, given room for
one more element. -/
theorem xstep_one {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hroom : s.core.stack.length + 1 + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x51, []⟩ n s =
      .ok { s with core := { s.core with
          stack := [1] :: s.core.stack
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), step_one hv hexec hroom]
  rfl

/-- In an executing tapscript branch, a successful `OP_1` pushed `[0x01]`. -/
theorem xstep_one_inv {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat}
    {s s' : XState} (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (h : xstep ops v ctx (⟨0x51, []⟩ : Token) n s = .ok s') :
    s' = { s with core := { s.core with
        stack := [1] :: s.core.stack
        opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), liftStep_eq_ok_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  rw [step_one_inv hv hexec hc]

/-- In an executing tapscript branch, `OP_VERIFY` on a true top element pops
it. -/
theorem xstep_verify {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}
    {top : List UInt8} {rest : List (List UInt8)} (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hstack : s.core.stack = top :: rest)
    (htrue : castToBool top = true) (hroom : rest.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx ⟨0x69, []⟩ n s =
      .ok { s with core := { s.core with
          stack := rest
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)),
    step_verify hv hexec hstack htrue hroom]
  rfl

/-- In an executing tapscript branch, a successful `OP_VERIFY` popped a true
top element. -/
theorem xstep_verify_inv {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat}
    {s s' : XState} (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (h : xstep ops v ctx (⟨0x69, []⟩ : Token) n s = .ok s') :
    ∃ top rest, s.core.stack = top :: rest ∧ castToBool top = true ∧
      s' = { s with core := { s.core with
          stack := rest
          opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s (active_eq_none_of (by decide)), liftStep_eq_ok_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨top, rest, hs, ht, rfl⟩ := step_verify_inv hv hexec hc
  exact ⟨top, rest, hs, ht, rfl⟩

/-- In a skipped tapscript branch, a step on an inactive token that is
neither conditional nor disabled and of at most 520 bytes only advances the
opcode position, given at most 1,000 stack elements. -/
theorem xstep_tapscript_skip {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token}
    {n : Nat} {s : XState} (hact : ops.active ctx.sigVersion t.opcode = Option.none)
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = false)
    (hsize : t.data.length ≤ 520) (hcond : (Opcode.ofByte t.opcode).isConditional = false)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hroom : s.core.stack.length + s.core.altStack.length ≤ 1000) :
    xstep ops v ctx t n s =
      .ok { s with core := { s.core with opcodePosition := s.core.opcodePosition + 1 } } := by
  rw [xstep_core v n s hact, step_tapscript_skip hv hexec hsize hcond hdis hroom]
  rfl

/-- A step on a token other than `OP_CODESEPARATOR` does not depend on the
byte offset after the token. -/
theorem xstep_nextByte {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token} (n m : Nat)
    (h : t.opcode ≠ 0xab) (s : XState) : xstep ops v ctx t n s = xstep ops v ctx t m s := by
  unfold xstep
  split
  · rw [step_nextByte n m h]
  · rfl

/-- In an executing tapscript branch, a step on an inactive, non-disabled
token of at most 520 bytes whose opcode executes to a state is the
stack-size check on that state. -/
theorem xstep_of_execute {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token} {n : Nat}
    {s : XState} {s₁ : ExecState} (hact : ops.active ctx.sigVersion t.opcode = Option.none)
    (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hsize : t.data.length ≤ 520) (hdis : (Opcode.ofByte t.opcode).isDisabled = false)
    (hx : execute ctx t.data n (Opcode.ofByte t.opcode) s.core = .ok s₁) :
    xstep ops v ctx t n s = liftStep (checkStackSize s₁) s := by
  rw [xstep_core v n s hact, step_of_execute hv hexec hsize hdis hx]

/-- In an executing tapscript branch, a successful step on an inactive,
non-disabled token of at most 520 bytes executed its opcode to a state with
at most 1,000 elements, advanced the opcode position, and left the residual,
log and halt flag unchanged. -/
theorem xstep_ok_inv {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token} {n : Nat}
    {s s' : XState} (h : xstep ops v ctx t n s = .ok s')
    (hact : ops.active ctx.sigVersion t.opcode = Option.none) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hsize : t.data.length ≤ 520)
    (hdis : (Opcode.ofByte t.opcode).isDisabled = false) :
    ∃ x, execute ctx t.data n (Opcode.ofByte t.opcode) s.core = .ok x ∧
      s' = { s with core := { x with opcodePosition := x.opcodePosition + 1 } } ∧
      x.stack.length + x.altStack.length ≤ 1000 := by
  rw [xstep_core v n s hact, liftStep_eq_ok_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨x, hx, rfl, hroom⟩ := step_ok_inv hc hv hexec hsize hdis
  exact ⟨x, hx, rfl, hroom⟩

end BtcLean.Script.Ext
