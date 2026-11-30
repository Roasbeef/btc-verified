import Txscript.Engine.Setup.NewEngineFullRule

/-!
  # The script sequence in the engine's order

  btcd's `Step` (`engine.go:1043-1141`) runs the scripts of a spend one after
  the other and, at the end of each, decides what comes next: after the
  scriptSig under BIP16 it saves the stack; after the scriptPubKey under
  BIP16 it requires a true top (`CheckErrorCondition(false)`), checks that the
  redeem script (the top of the saved stack) parses, and runs it on the rest
  of the saved stack; after the scriptPubKey of a native witness program, or
  after a redeem script that is one, it calls `verifyWitnessProgram`. Empty
  scripts are skipped. `Execute` then applies the final checks
  (`CheckErrorCondition(true)`).

  The Lean rule's `verifyScript` (`Spend/VerifyScript.lean`) is structured
  after Bitcoin Core instead: the scriptSig and scriptPubKey with a true top
  first, then the native witness program, then P2SH, then the unexpected
  witness check. `goVerify` is the engine's order as a Lean function, with
  `verifyWitnessProgram` taken as the rule's (the witness layer is related to
  the rule separately), and `goVerify_eq` shows it gives the rule's verdict on
  every spend that passes `NewEngine`'s checks (`NewEngineChecks`), assuming
  the recorded witness program reads as true (`castToBool`).

  `runScript` is one script run from its start the way the engine's loop
  runs it: `Interpreter.run` over the whole script, without the rule's
  10,000-byte size check, which `NewEngine` applies before.

  Checked claims:
  * `eval_eq_runScript`: under the size limit, the rule's `eval` of a legacy
    script is `runScript`.
  * `runScript_witnessProgram`: a witness program script leaves its program
    on top of the stack.
  * `runScript_p2sh_nil`: a P2SH scriptPubKey fails on an empty stack.
  * `read_noData`, `step_pushNumber`, `verifyLegacyStacks_of_runs`, `okB_map`,
    `runScript_sig_fits`, `buildOutcome_none`: the steps of `goVerify_eq`.
  * `goVerify_eq`: the engine-order verdict is the rule's.
-/

namespace Perennial
namespace TxscriptEngine
namespace Exec

open _root_.BtcVerified.Script
open _root_.BtcVerified.Script.Interpreter
open Setup (buildOutcome)

/-- One legacy script run from its start on a stack, as the engine's loop
runs it: every token through `Interpreter.run`, then the final stack. -/
def runScript (flags : Flags) (checker : SignatureChecker) (script : List UInt8)
    (stack : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  (run ⟨flags, .base, checker, script⟩ script (ExecState.initial stack 0)).map (·.stack)

/-- A non-empty stack whose top element is true. -/
def topTrue : List (List UInt8) → Bool
  | [] => false
  | top :: _ => castToBool top

/-- Whether a result is a success. -/
def okB {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The redeem-script stage in the engine's order: the saved stack's top is
the redeem script, which must parse; it runs on the rest; then the witness
program it records, if any, or a true top. -/
def goRedeem (flags : Flags) (sc : SpendContext) (witness : List (List UInt8))
    (wp : Option (Nat × List UInt8)) : List (List UInt8) → Bool
  | [] => false
  | redeem :: rest =>
    (Token.tokenize redeem).isSome &&
      match runScript flags (sc.signatureChecker none none) redeem rest with
      | .error _ => false
      | .ok st2 =>
        match wp with
        | some (v, p) => okB (verifyWitnessProgram flags sc witness v p true)
        | none => topTrue st2

/-- **The script sequence in the engine's order** (module header): the
scriptSig, the scriptPubKey on its stack, then under BIP16 a true top and the
redeem stage on the saved stack, otherwise the witness program the engine
recorded or a true top. -/
def goVerify (flags : Flags) (sc : SpendContext) (sig pk : List UInt8)
    (witness : List (List UInt8)) (bip16 : Bool) (wp : Option (Nat × List UInt8)) : Bool :=
  match runScript flags (sc.signatureChecker none none) sig [] with
  | .error _ => false
  | .ok st0 =>
    match runScript flags (sc.signatureChecker none none) pk st0 with
    | .error _ => false
    | .ok st1 =>
      if bip16 then topTrue st1 && goRedeem flags sc witness wp st0
      else
        match wp with
        | some (v, p) => okB (verifyWitnessProgram flags sc witness v p false)
        | none => topTrue st1

/-- What `NewEngine` has checked when it returns an engine (module header):
both scripts within 10,000 bytes and parsing, the P2SH bit, a push-only
scriptSig under it, and the witness program recorded as `buildOutcome`
decides under the witness flag (none without it). -/
structure NewEngineChecks (flags : Flags) (sig pk : List UInt8) (witness : List (List UInt8))
    (bip16 : Bool) (wp : Option (Nat × List UInt8)) : Prop where
  /-- The scriptSig is within 10,000 bytes. -/
  sigSize : sig.length ≤ 10000
  /-- The scriptPubKey is within 10,000 bytes. -/
  pkSize : pk.length ≤ 10000
  /-- The scriptSig parses. -/
  sigParses : (Token.tokenize sig).isSome = true
  /-- The scriptPubKey parses. -/
  pkParses : (Token.tokenize pk).isSome = true
  /-- The P2SH bit. -/
  bip16Eq : bip16 = (flags.p2sh && isPayToScriptHash pk)
  /-- Under BIP16 the scriptSig is push-only. -/
  pushOnly : bip16 = true → isPushOnly sig = true
  /-- The recorded program. -/
  program : if flags.witness then buildOutcome bip16 sig pk (!witness.isEmpty) = .ok wp
    else wp = none

/-- Under the size limit, the rule's `eval` of a legacy script is
`runScript`. -/
theorem eval_eq_runScript (flags : Flags) (checker : SignatureChecker) {script : List UInt8}
    (stack : List (List UInt8)) (h : script.length ≤ 10000) :
    eval flags .base checker 0 script stack = runScript flags checker script stack := by
  have hn : ¬ (10000 < script.length) := by omega
  simp [eval, evalState, runScript, SigVersion.isPreTapscript, hn]

/-- An opcode without a length field and without a direct-push length other
than zero reads no data and consumes only itself. -/
theorem read_noData {op : UInt8} (tail : List UInt8) (hfield : Token.lengthFieldSize op = 0)
    (hpush : op.toNat ≤ 75 → op.toNat = 0) :
    Token.read op tail = some (⟨op, []⟩, tail) := by
  have field : _root_.BtcVerified.Serialize.decodeBitVecLE (Token.lengthFieldSize op) tail =
      some (0, tail) := by
    rw [hfield]; rfl
  by_cases h : op.toNat ≤ 75
  · have h0 := hpush h
    simp [Token.read, field, Token.directPushLength, h0]
  · simp [Token.read, field, Token.directPushLength, h]

/-- In an executing branch, `OP_1` … `OP_16` on a state with fewer than 1,000
elements pushes its number. -/
theorem step_pushNumber {ctx : Context} {op : UInt8} {nextByte : Nat} {s : ExecState}
    (hlo : 0x51 ≤ op.toNat) (hhi : op.toNat ≤ 0x60) (hexec : s.conditions.all id = true)
    (hroom : s.stack.length + s.altStack.length < 1000) :
    step ctx ⟨op, []⟩ nextByte s =
      .ok { s with
        stack := ScriptNum.encode ((op.toNat : Int) - 0x50) :: s.stack
        opcodePosition := s.opcodePosition + 1 } := by
  have hcount : countOpcode ctx op s = .ok s := by
    simp [countOpcode, show ¬ 0x60 < op.toNat by omega]
  have hof : Opcode.ofByte op = .pushNumber ((op.toNat : Int) - 0x50) := by
    simp [Opcode.ofByte, show ¬ op.toNat ≤ 0x4e by omega, show op.toNat ≠ 0x4f by omega,
      show op.toNat ≠ 0x50 by omega, hhi]
  have hfit : ¬ 1000 < s.stack.length + 1 + s.altStack.length := by omega
  simp [step, dispatch, hcount, hof, Opcode.isDisabled, hexec, execute, push, bind,
    Except.bind, checkStackSize, hfit]

/-- A witness program script, run on fewer than 999 elements, leaves its
program on top of the version push and the input stack. -/
theorem runScript_witnessProgram (flags : Flags) (checker : SignatureChecker)
    {script : List UInt8} {v : Nat} {p : List UInt8} (h : witnessProgram? script = some (v, p))
    {stack : List (List UInt8)} (hroom : stack.length < 999) :
    ∃ x, runScript flags checker script stack = .ok (p :: x :: stack) := by
  unfold witnessProgram? at h
  rcases script with _ | ⟨op, _ | ⟨size, program⟩⟩
  · cases h
  · cases h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hp⟩ := h
    subst hp
    obtain ⟨-, hl42, hop, hsize⟩ := hc
    simp only [List.length_cons] at hl42 hsize
    have hfield0 : Token.lengthFieldSize op = 0 := by
      have ne (x : UInt8) (hx : 0x4c ≤ x.toNat ∧ x.toNat ≤ 0x4e) : op ≠ x := by
        rintro rfl; rcases hop with h0 | h0
        · subst h0; simp at hx
        · omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)]
    have hread1 : Token.read op (size :: program) = some (⟨op, []⟩, size :: program) :=
      read_noData _ hfield0 (by
        intro h75; rcases hop with h0 | h0
        · subst h0; rfl
        · omega)
    have hsz : size.toNat = program.length := by omega
    have hread2 : Token.read size program = some (⟨size, program⟩, []) := by
      have hfield : Token.lengthFieldSize size = 0 := by
        have ne (x : UInt8) (hx : 75 < x.toNat) : size ≠ x := by
          rintro rfl; omega
        simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
          ne 0x4e (by decide)]
      have field :
          _root_.BtcVerified.Serialize.decodeBitVecLE (Token.lengthFieldSize size) program =
          some (0, program) := by
        rw [hfield]; rfl
      simp [Token.read, field, Token.directPushLength, hsz, show program.length ≤ 75 by omega]
    let ctx : Context := ⟨flags, .base, checker, op :: size :: program⟩
    have hrun : ∀ (first : List UInt8) (s1 : ExecState),
        step ctx ⟨op, []⟩ (ctx.script.length - (size :: program).length)
          (ExecState.initial stack 0) =
          .ok s1 → s1.stack = first :: stack → s1.altStack = [] → s1.conditions = [] →
        ∃ x, runScript flags checker (op :: size :: program) stack =
          .ok (program :: x :: stack) := by
      intro first s1 hs1 hst halt hcond
      refine ⟨first, ?_⟩
      unfold runScript
      rw [run_cons_of_read _ hread1, hs1]
      simp only
      rw [run_cons_of_read _ hread2, step_push (by simp only; omega) (by simp only; omega)
        (by simp [hcond]) (by simp [hst, halt]; omega)]
      simp [run_nil, hcond, hst, Except.map]
    rcases hop with h0 | h0
    · subst h0
      exact hrun [] _ (step_push (by decide) (by simp) rfl
        (by simp [ExecState.initial]; omega)) rfl rfl rfl
    · exact hrun _ _ (step_pushNumber h0.1 h0.2 rfl (by simp [ExecState.initial]; omega))
        rfl rfl rfl
  · cases h

/-- A P2SH scriptPubKey fails on an empty stack (its first opcode,
`OP_HASH160`, needs an element). -/
theorem runScript_p2sh_nil (flags : Flags) (checker : SignatureChecker) {pk : List UInt8}
    (h : isPayToScriptHash pk = true) : ∃ e, runScript flags checker pk [] = .error e := by
  unfold isPayToScriptHash at h
  rcases pk with _ | ⟨op, tail⟩
  · simp at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_cons_zero, Option.some.injEq] at h
  obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h
  have hread : Token.read 0xa9 tail = some (⟨0xa9, []⟩, tail) :=
    read_noData _ (by decide) (by decide)
  have hof : Opcode.ofByte 0xa9 = .hash160 := rfl
  unfold runScript
  rw [run_cons_of_read _ hread]
  simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, hof, Opcode.isDisabled,
    ExecState.initial, execute, hashTop, bind,
    Except.bind, Except.map]

/-- The rule's legacy stage on runs that succeed: the scriptSig's stack when
the scriptPubKey leaves a true top, `evalFalse` otherwise. -/
theorem verifyLegacyStacks_of_runs {flags : Flags} {checker : SignatureChecker}
    {sig pk : List UInt8} {st0 st1 : List (List UInt8)} (hs : sig.length ≤ 10000)
    (hp : pk.length ≤ 10000) (h0 : runScript flags checker sig [] = .ok st0)
    (h1 : runScript flags checker pk st0 = .ok st1) :
    verifyLegacyStacks flags checker sig pk =
      if topTrue st1 then .ok st0 else .error .evalFalse := by
  unfold verifyLegacyStacks
  rw [eval_eq_runScript _ _ _ hs, h0]
  simp only
  rw [eval_eq_runScript _ _ _ hp, h1]
  cases st1 with
  | nil => rfl
  | cons top rest => by_cases h : castToBool top = true <;> simp [topTrue, h]

/-- `okB` of a mapped result is `okB` of the result. -/
theorem okB_map {ε α β : Type} (f : α → β) (r : Except ε α) : okB (r.map f) = okB r := by
  cases r <;> rfl

/-- The scriptSig's stack has elements of at most 520 bytes. -/
theorem runScript_sig_fits {flags : Flags} {checker : SignatureChecker} {sig : List UInt8}
    {st0 : List (List UInt8)} (hs : sig.length ≤ 10000)
    (h0 : runScript flags checker sig [] = .ok st0) : ∀ x ∈ st0, x.length ≤ 520 := by
  rw [← eval_eq_runScript _ _ _ hs] at h0
  exact (eval_fits (by simp) (by simp) h0).2

/-- A `buildOutcome` that records no program: the input has no witness, the
scriptPubKey is no witness program, and under BIP16 a non-empty push-only
scriptSig's final push is no witness program. -/
theorem buildOutcome_none {b : Bool} {sig pk : List UInt8} {hasWitness : Bool}
    (h : buildOutcome b sig pk hasWitness = .ok none) :
    hasWitness = false ∧ (b = true → sig ≠ [] → isPushOnly sig = true →
      (Token.finalData sig).bind Setup.programOf = none) := by
  unfold buildOutcome at h
  cases hpk : witnessProgram? pk with
  | some info =>
    rw [hpk] at h
    simp only at h
    split at h <;> cases h
  | none =>
    rw [hpk] at h
    simp only at h
    by_cases hc : b = true ∧ sig ≠ [] ∧ isPushOnly sig = true
    · rw [ite_eq_left hc] at h
      cases hfd : Token.finalData sig with
      | none =>
        rw [hfd] at h
        simp only [Option.bind_none] at h
        refine ⟨?_, fun _ _ _ => rfl⟩
        cases hasWitness
        · rfl
        · simp at h
      | some redeem =>
        rw [hfd] at h
        cases hr : witnessProgram? redeem with
        | none =>
          simp only [Option.bind_some, hr, Option.map_none] at h
          refine ⟨?_, fun _ _ _ => by simp [Setup.programOf, hr]⟩
          cases hasWitness
          · rfl
          · simp at h
        | some info =>
          simp only [Option.bind_some, hr, Option.map_some] at h
          split at h <;> cases h
    · rw [ite_eq_right hc] at h
      simp only at h
      refine ⟨?_, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
      cases hasWitness
      · rfl
      · simp at h

/-- **The engine-order verdict is the rule's.** For a spend passing
`NewEngine`'s checks, whose recorded witness program (if any) reads as true,
`goVerify` is `true` exactly when `verifyScript` succeeds. -/
theorem goVerify_eq (flags : Flags) (sc : SpendContext) (sig pk : List UInt8)
    (witness : List (List UInt8)) (bip16 : Bool) (wp : Option (Nat × List UInt8))
    (hc : NewEngineChecks flags sig pk witness bip16 wp)
    (htrue : ∀ v p, wp = some (v, p) → castToBool p = true) :
    goVerify flags sc sig pk witness bip16 wp = okB (verifyScript flags sc sig pk witness) := by
  have hleg0 := fun e (h : runScript flags (sc.signatureChecker none none) sig [] = .error e) =>
    Setup.verifyScript_error_of_legacy (ctx := sc) (scriptPubKey := pk) witness
      (show verifyLegacyStacks flags _ sig pk = .error (.script e) by
        unfold verifyLegacyStacks; rw [eval_eq_runScript _ _ _ hc.sigSize, h])
  cases h0 : runScript flags (sc.signatureChecker none none) sig [] with
  | error e => simp [goVerify, h0, hleg0 e h0, okB]
  | ok st0 =>
  cases h1 : runScript flags (sc.signatureChecker none none) pk st0 with
  | error e =>
    have : verifyLegacyStacks flags (sc.signatureChecker none none) sig pk =
        .error (.script e) := by
      unfold verifyLegacyStacks
      rw [eval_eq_runScript _ _ _ hc.sigSize, h0]
      simp only
      rw [eval_eq_runScript _ _ _ hc.pkSize, h1]
    simp [goVerify, h0, h1, Setup.verifyScript_error_of_legacy witness this, okB]
  | ok st1 =>
  have hleg := verifyLegacyStacks_of_runs hc.sigSize hc.pkSize h0 h1
  simp only [goVerify, h0, h1]
  have hfits := runScript_sig_fits hc.sigSize h0
  by_cases hb : bip16 = true
  · -- P2SH
    have hb' : (flags.p2sh && isPayToScriptHash pk) = true := hc.bip16Eq ▸ hb
    have hsh : isPayToScriptHash pk = true := by simp_all
    have hpk : witnessProgram? pk = none := by
      cases hw : witnessProgram? pk with
      | none => rfl
      | some info => rw [Setup.isPayToScriptHash_of_witnessProgram? hw] at hsh; cases hsh
    have hpo := hc.pushOnly hb
    rw [ite_eq_left hb]
    by_cases ht : topTrue st1 = true
    swap
    · rw [ite_eq_right ht] at hleg
      simp [ht, Setup.verifyScript_error_of_legacy witness hleg, okB]
    rw [ite_eq_left ht] at hleg
    simp only [ht, Bool.true_and, verifyScript, hleg, hpk, hb', bind, Except.bind,
      verifyPayToScriptHash, hpo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases st0 with _ | ⟨redeem, rest⟩
    · simp [goRedeem, okB]
    have hrl : redeem.length ≤ 10000 := (hfits redeem (by simp)).trans (by omega)
    simp only [eval_eq_runScript _ _ _ hrl, goRedeem]
    cases htok : Token.tokenize redeem with
    | none =>
      obtain ⟨e, he⟩ := Setup.run_error_of_tokenize_none
        ⟨flags, .base, sc.signatureChecker none none, redeem⟩ redeem
        (ExecState.initial rest 0) htok
      have : runScript flags (sc.signatureChecker none none) redeem rest = .error e := by
        simp [runScript, he, Except.map]
      cases hw : flags.witness <;> simp [this, okB]
    | some toks =>
    simp only [Option.isSome_some, Bool.true_and]
    cases h2 : runScript flags (sc.signatureChecker none none) redeem rest with
    | error e => cases hw : flags.witness <;> simp [okB]
    | ok st2 =>
    simp only
    cases hw : flags.witness
    · have hwp : wp = none := by simpa [hw] using hc.program
      subst hwp
      rcases st2 with _ | ⟨top, st2⟩
      · simp [topTrue, okB]
      · by_cases htop : castToBool top = true <;> simp [topTrue, htop, okB]
    · have hbo : buildOutcome bip16 sig pk (!witness.isEmpty) = .ok wp := by
        simpa [hw] using hc.program
      rw [hc.bip16Eq] at hbo
      rcases wp with _ | ⟨v, prog⟩
      · obtain ⟨hwit, hnest⟩ := buildOutcome_none hbo
        have hsig : sig ≠ [] := by
          rintro rfl
          simp [runScript, run_nil, ExecState.initial, Except.map] at h0
        have hfd := hnest hb' hsig hpo
        have htop := Setup.top_witnessProgram?_eq_finalData hpo
          ((eval_eq_runScript flags (sc.signatureChecker none none) [] hc.sigSize).trans h0)
        rw [hfd] at htop
        have hwr : witnessProgram? redeem = none := by
          cases hr : witnessProgram? redeem with
          | none => rfl
          | some i => simp [Setup.programOf, hr] at htop
        rcases st2 with _ | ⟨top, st2⟩
        · simp [topTrue, okB]
        · by_cases htop' : castToBool top = true <;>
            simp [topTrue, htop', okB, hwr, hwit]
      · rcases Setup.recordedProgram_eq_rule hw hbo with ⟨hpk', -⟩ | ⟨-, -, -, -, -, hall⟩
        · rw [hpk] at hpk'; cases hpk'
        obtain ⟨redeem', rest', heq, hwr, hsig⟩ := hall _ _
          ((eval_eq_runScript flags (sc.signatureChecker none none) [] hc.sigSize).trans h0)
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hrl' := Setup.length_of_witnessProgram? hwr
        have hpush : pushEncoding redeem = UInt8.ofNat redeem.length :: redeem := by
          simp [pushEncoding, show redeem.length < 0x4c by omega]
        have hd := eval_directPush (flags := flags) (sigVersion := .base)
          (checker := sc.signatureChecker none none) (validationWeight := 0)
          (data := redeem) (stack := []) (by omega) (by simp)
        rw [← hpush, ← hsig, eval_eq_runScript _ _ _ hc.sigSize, h0] at hd
        simp only [Except.ok.injEq, List.cons.injEq, true_and] at hd
        subst hd
        obtain ⟨x, hx⟩ := runScript_witnessProgram flags (sc.signatureChecker none none) hwr
          (stack := []) (by simp)
        rw [h2] at hx
        simp only [Except.ok.injEq] at hx
        subst hx
        have hp := htrue v prog rfl
        cases hv : verifyWitnessProgram flags sc witness v prog true <;>
          simp [okB, hp, hwr, ← hsig, hv, Except.map]
  · have hb0 : bip16 = false := by simpa using hb
    have hnb : (flags.p2sh && isPayToScriptHash pk) = false := hc.bip16Eq ▸ hb0
    rw [ite_eq_right hb]
    cases hw : flags.witness
    · have hwp : wp = none := by simpa [hw] using hc.program
      subst hwp
      by_cases ht : topTrue st1 = true
      · rw [ite_eq_left ht] at hleg
        simp [ht, verifyScript, hleg, hw, hnb, okB, bind, Except.bind]
      · rw [ite_eq_right ht] at hleg
        simp [ht, Setup.verifyScript_error_of_legacy witness hleg, okB]
    · have hbo : buildOutcome bip16 sig pk (!witness.isEmpty) = .ok wp := by
        simpa [hw] using hc.program
      rw [hc.bip16Eq] at hbo
      cases hpk : witnessProgram? pk with
      | some info =>
        obtain ⟨v, prog⟩ := info
        have hbo' := hbo
        unfold buildOutcome at hbo'
        rw [hpk] at hbo'
        simp only at hbo'
        by_cases hs : sig = []
        · rw [ite_eq_left hs] at hbo'
          simp only [Except.ok.injEq] at hbo'
          subst hbo' hs
          have h0' : st0 = [] := by
            have e : runScript flags (sc.signatureChecker none none) [] [] = .ok [] := by
              simp [runScript, run_nil, ExecState.initial, Except.map]
            rw [e] at h0
            exact (Except.ok.inj h0).symm
          subst h0'
          obtain ⟨x, hx⟩ := runScript_witnessProgram flags (sc.signatureChecker none none) hpk
            (stack := []) (by simp)
          rw [h1] at hx
          simp only [Except.ok.injEq] at hx
          subst hx
          have hp := htrue v prog rfl
          have ht : topTrue (prog :: x :: []) = true := by simp [topTrue, hp]
          rw [ite_eq_left ht] at hleg
          cases hv : verifyWitnessProgram flags sc witness v prog false <;>
            simp [verifyScript, hleg, hw, hpk, hnb, okB, hv, bind, Except.bind, Except.map]
        · rw [ite_eq_right hs] at hbo'
          cases hbo'
      | none =>
        have hwp : wp = none := by
          rcases wp with _ | ⟨v, prog⟩
          · rfl
          · rcases Setup.recordedProgram_eq_rule hw hbo with ⟨hpk', -⟩ | ⟨-, hp2, hsh, -⟩
            · rw [hpk] at hpk'; cases hpk'
            · simp [hp2, hsh] at hnb
        subst hwp
        have hwit := (buildOutcome_none hbo).1
        by_cases ht : topTrue st1 = true
        · rw [ite_eq_left ht] at hleg
          have hwe : witness = [] := by simpa using hwit
          simp [ht, verifyScript, hleg, hw, hpk, hnb, okB, bind, Except.bind, hwe]
        · rw [ite_eq_right ht] at hleg
          simp [ht, Setup.verifyScript_error_of_legacy witness hleg, okB]

end Exec
end TxscriptEngine
end Perennial
