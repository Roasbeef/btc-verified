import Txscript.Engine.Loop.ExecEndRule
import Txscript.Engine.Setup.WitnessProgramModel

/-!
  # The end of a script with a witness program: the pure facts

  For a spend whose engine records a witness program `(v, p)`, `Step` at
  the end of the scriptPubKey (native program) or of the redeem script
  (nested program) calls `verifyWitnessProgram`. This module states what the
  rule says about the state the engine is in at that call and about each
  outcome of the call (`Setup.goWitnessOutcome`).

  Checked claims:
  * `encode_small`: the numbers 1 to 16 encode as one byte.
  * `runScript_witnessProgram_bottom`: a witness program script leaves its
    program on top of the version push, which has at most one byte and is
    true exactly for a version other than 0.
  * `run_payToWitnessKeyHashScript_error`: the P2WPKH script fails on a key
    whose HASH160 is not the program.
  * `okB_verifyWitnessProgram_v0`: a version 0 program reading as false is
    rejected when the SHA-256 and HASH160 of the witness's last element read
    as true.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcLean.Script (Context ExecState SpendContext castToBool Token Flags
  SignatureChecker SigVersion)
open _root_.BtcLean.Script.Interpreter (run step)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasChecker)

/-- The numbers 1 to 16 encode as their one byte. -/
theorem encode_small {k : Nat} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    _root_.BtcLean.Script.ScriptNum.encode (k : Int) = [UInt8.ofNat k] := by
  unfold _root_.BtcLean.Script.ScriptNum.encode
  rw [show (k : Int).natAbs = k from rfl,
    _root_.BtcLean.Script.ScriptNum.magnitudeBytes_of_ne_zero (by omega),
    show k / 256 = 0 by omega, _root_.BtcLean.Script.ScriptNum.magnitudeBytes_zero]
  have hk : (UInt8.ofNat (k % 256)).toNat < 128 := by
    rw [show k % 256 = k by omega]
    simp; omega
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, hk, ↓reduceIte,
    show ¬ ((k : Int) < 0) by omega]
  simp [show k % 256 = k by omega]

open _root_.BtcLean _root_.BtcLean.Script _root_.BtcLean.Script.Interpreter in
/-- The P2WPKH script `OP_DUP OP_HASH160 <p> OP_EQUALVERIFY OP_CHECKSIG` of a
20-byte `p`, run before tapscript on the stack `[key, sig]` (top first) with
no alt stack, conditions or counted opcodes, fails when the HASH160 of `key`
is not `p`. -/
theorem run_payToWitnessKeyHashScript_error (ctx : Context) (p key sig : List UInt8)
    (hp : p.length = 20) (hne : Hash160.hash160 key ≠ p) (s : ExecState)
    (hs : s.stack = [key, sig]) (hc : s.conditions = []) (hop : s.opCount = 0)
    (ha : s.altStack = []) (hpre : ctx.sigVersion.isPreTapscript = true) :
    ∃ e, run ctx (payToWitnessKeyHashScript p) s = .error e := by
  obtain ⟨st, alt, cs, oc, pos, sep, w⟩ := s
  simp only at hs hc hop ha
  subst hs hc hop ha
  have hpe : pushEncoding p = 0x14 :: p := by
    simp [pushEncoding, hp]
  have h76 : Opcode.ofByte 0x76 = .dup := by decide
  have ha9 : Opcode.ofByte 0xa9 = .hash160 := by decide
  have h14 : Opcode.ofByte 0x14 = .pushData := by decide
  have h88 : Opcode.ofByte 0x88 = .equal true := by decide
  have hr14 : Token.read 0x14 (p ++ [0x88, 0xac]) = some (⟨0x14, p⟩, [0x88, 0xac]) := by
    simp [Token.read, Token.lengthFieldSize, Token.directPushLength, Serialize.decodeBitVecLE, hp]
  unfold payToWitnessKeyHashScript
  rw [hpe]
  simp only [List.cons_append, List.nil_append]
  rw [run_cons_of_read _ (by rfl : Token.read 0x76 (0xa9 :: 0x14 :: (p ++ [0x88, 0xac])) =
    some (⟨0x76, []⟩, 0xa9 :: 0x14 :: (p ++ [0x88, 0xac])))]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, hpre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, zero_add,
    Nat.not_ofNat_lt_one, Opcode.isDisabled, h76, Bool.false_eq_true, List.all_nil, execute,
    applyShuffle, shuffle, checkStackSize, List.length_cons, Nat.reduceAdd, add_zero]
  rw [run_cons_of_read _ (by rfl : Token.read 0xa9 (0x14 :: (p ++ [0x88, 0xac])) =
    some (⟨0xa9, []⟩, 0x14 :: (p ++ [0x88, 0xac])))]
  simp only [step, bind, Except.bind, dispatch, List.length_nil, not_lt_zero, ↓reduceIte,
    countOpcode, hpre, UInt8.reduceToNat, Nat.reduceLT, decide_true, Bool.and_self, Nat.reduceAdd,
    Order.lt_two_iff, Nat.not_ofNat_le_one, Opcode.isDisabled, ha9, Bool.false_eq_true,
    List.all_nil, execute, hashTop, checkStackSize, List.length_cons, zero_add, add_zero]
  rw [run_cons_of_read _ hr14]
  simp only [step, bind, Except.bind, dispatch, hp, Nat.reduceLT, ↓reduceIte, countOpcode, hpre,
    UInt8.reduceToNat, decide_false, Bool.and_false, Bool.false_eq_true, Opcode.isDisabled, h14,
    List.all_nil, execute, push, checkStackSize, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, add_zero]
  rw [run_cons_of_read _ (by rfl : Token.read 0x88 [0xac] = some (⟨0x88, []⟩, [0xac]))]
  simp [step, dispatch, countOpcode, hpre, h88, execute, equal, bind, Except.bind,
    Opcode.isDisabled, hne]

open _root_.BtcLean _root_.BtcLean.Script _root_.BtcLean.Script.Interpreter in
/-- **A version 0 program reading as false is rejected by the rule** when
the SHA-256 and the HASH160 of the witness's last element both read as true:
`verifyWitnessProgram` at version 0 does not succeed. -/
theorem okB_verifyWitnessProgram_v0 (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (p : List UInt8) (b16 : Bool) (hp : castToBool p = false)
    (hw : ∀ e, witness.getLast? = some e →
      castToBool (Sha256.sha256 e) = true ∧ castToBool (Hash160.hash160 e) = true) :
    okB (verifyWitnessProgram flags ctx witness 0 p b16) = false := by
  unfold verifyWitnessProgram
  simp only [↓reduceIte]
  split_ifs with h32 h20 h2
  · cases hl : witness.getLast? with
    | none => rfl
    | some s =>
      have hne : Sha256.sha256 s ≠ p := fun he => by
        have := (hw s hl).1
        rw [he, hp] at this
        cases this
      simp [hne, okB]
  · match witness, h2, hw with
    | [sig, key], _, hw =>
      have hne : Hash160.hash160 key ≠ p := by
        intro he
        have := (hw key rfl).2
        rw [he, hp] at this
        cases this
      unfold executeWitnessScript
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        reduceCtorEq, false_and, ↓reduceIte]
      split
      · rfl
      · unfold eval evalState
        have hlen : (payToWitnessKeyHashScript p).length = 25 := by
          simp [payToWitnessKeyHashScript, pushEncoding, h20]
        rw [hlen]
        simp only [show ¬ (10000 < 25) by omega, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e, he⟩ := run_payToWitnessKeyHashScript_error ⟨flags, .witnessV0,
          ctx.signatureChecker none none, payToWitnessKeyHashScript p⟩ p key sig h20 hne
          (ExecState.initial [key, sig] 0) rfl rfl rfl rfl rfl
        rw [he]
        rfl
  · rfl
  · rfl

/-- A witness program script, run on fewer than 999 elements, leaves its
program on top of the version push and the input stack; the version push has
at most one byte and is true exactly when the version is not 0. -/
theorem runScript_witnessProgram_bottom (flags : Flags) (checker : SignatureChecker)
    {script : List UInt8} {v : Nat} {p : List UInt8}
    (h : _root_.BtcLean.Script.witnessProgram? script = some (v, p))
    {stack : List (List UInt8)} (hroom : stack.length < 999) :
    ∃ x, runScript flags checker script stack = .ok (p :: x :: stack) ∧ x.length ≤ 1 ∧
      castToBool x = decide (v ≠ 0) := by
  unfold _root_.BtcLean.Script.witnessProgram? at h
  rcases script with _ | ⟨op, _ | ⟨size, program⟩⟩
  · cases h
  · cases h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hv, hp⟩ := h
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
          _root_.BtcLean.Serialize.decodeBitVecLE (Token.lengthFieldSize size) program =
          some (0, program) := by
        rw [hfield]; rfl
      simp [Token.read, field, Token.directPushLength, hsz, show program.length ≤ 75 by omega]
    let ctx : Context := ⟨flags, .base, checker, op :: size :: program⟩
    have hrun : ∀ (first : List UInt8) (s1 : ExecState),
        step ctx ⟨op, []⟩ (ctx.script.length - (size :: program).length)
          (ExecState.initial stack 0) =
          .ok s1 → s1.stack = first :: stack → s1.altStack = [] → s1.conditions = [] →
        runScript flags checker (op :: size :: program) stack =
          .ok (program :: first :: stack) := by
      intro first s1 hs1 hst halt hcond
      unfold runScript
      rw [_root_.BtcLean.Script.Interpreter.run_cons_of_read _ hread1, hs1]
      simp only
      rw [_root_.BtcLean.Script.Interpreter.run_cons_of_read _ hread2,
        _root_.BtcLean.Script.Interpreter.step_push (by simp only; omega)
        (by simp only; omega) (by simp [hcond]) (by simp [hst, halt]; omega)]
      simp [_root_.BtcLean.Script.Interpreter.run_nil, hcond, hst, Except.map]
    rcases hop with h0 | h0
    · subst h0
      refine ⟨[], hrun [] _ (_root_.BtcLean.Script.Interpreter.step_push (by decide)
        (by simp) rfl (by simp [ExecState.initial]; omega)) rfl rfl rfl, by simp, ?_⟩
      subst hv
      simp [castToBool]
    · have hne : op ≠ 0 := by rintro rfl; simp at h0
      have hk : ((op.toNat : Int) - 0x50) = ((op.toNat - 0x50 : Nat) : Int) := by omega
      refine ⟨_, hrun _ _ (step_pushNumber h0.1 h0.2 rfl
        (by simp [ExecState.initial]; omega)) rfl rfl rfl, ?_⟩
      rw [hk, encode_small (by omega) (by omega)]
      subst hv
      simp only [hne, ↓reduceIte, List.length_singleton, le_refl, true_and]
      have hv0 : op.toNat - 0x50 ≠ 0 := by omega
      simp only [hv0, ne_eq, not_false_eq_true, decide_true]
      have hb : UInt8.ofNat (op.toNat - 0x50) ≠ 0 := by
        intro h; have := congrArg UInt8.toNat h; simp at this; omega
      have hb8 : UInt8.ofNat (op.toNat - 0x50) ≠ 0x80 := by
        intro h; have := congrArg UInt8.toNat h; simp at this; omega
      simp [castToBool, hb, hb8]
  · cases h

/-- A recorded program means the witness flag is set and `buildOutcome` (with
the P2SH bit) recorded it. -/
theorem buildOutcome_of_checks {flags : Flags} {sig pk : List UInt8}
    {witness : List (List UInt8)} {bip16 : Bool} {v : Nat} {p : List UInt8}
    (hc : NewEngineChecks flags sig pk witness bip16 (some (v, p))) :
    flags.witness = true ∧
      Setup.buildOutcome bip16 sig pk (!witness.isEmpty) = .ok (some (v, p)) := by
  have h := hc.program
  cases hw : flags.witness
  · rw [hw] at h; simp at h
  · rw [hw] at h; exact ⟨rfl, by simpa using h⟩

/-- Without the P2SH bit, a recorded program is the scriptPubKey's, with an
empty scriptSig. -/
theorem native_of_checks {flags : Flags} {sig pk : List UInt8}
    {witness : List (List UInt8)} {v : Nat} {p : List UInt8}
    (hc : NewEngineChecks flags sig pk witness false (some (v, p))) :
    _root_.BtcLean.Script.witnessProgram? pk = some (v, p) ∧ sig = [] := by
  have h := (buildOutcome_of_checks hc).2
  unfold Setup.buildOutcome at h
  cases hpk : _root_.BtcLean.Script.witnessProgram? pk with
  | some info =>
    rw [hpk] at h
    simp only at h
    split at h
    · rename_i hs; cases h; exact ⟨rfl, hs⟩
    · cases h
  | none =>
    rw [hpk] at h
    simp only [Bool.false_eq_true, false_and, ↓reduceIte] at h
    split at h <;> cases h

/-- With a non-empty scriptSig, a recorded program means the P2SH bit. -/
theorem bip16_of_checks {flags : Flags} {sig pk : List UInt8}
    {witness : List (List UInt8)} {bip16 : Bool} {v : Nat} {p : List UInt8}
    (hc : NewEngineChecks flags sig pk witness bip16 (some (v, p))) (hs : sig ≠ []) :
    bip16 = true := by
  cases hb : bip16
  · rw [hb] at hc; exact absurd (native_of_checks hc).2 hs
  · rfl

/-- Under the P2SH bit, with a recorded program, the scriptSig leaves exactly
one element: a redeem script that is that witness program. -/
theorem nested_of_checks {flags : Flags} {sc : SpendContext} {sig pk : List UInt8}
    {witness : List (List UInt8)} {v : Nat} {p : List UInt8}
    (hc : NewEngineChecks flags sig pk witness true (some (v, p)))
    {st0 : List (List UInt8)}
    (h0 : runScript flags (sc.signatureChecker none none) sig [] = .ok st0) :
    ∃ redeem, st0 = [redeem] ∧ _root_.BtcLean.Script.witnessProgram? redeem = some (v, p) ∧
      sig = _root_.BtcLean.Script.pushEncoding redeem := by
  obtain ⟨hw, hbo⟩ := buildOutcome_of_checks hc
  have hb' := hc.bip16Eq
  rw [hb'] at hbo
  rcases Setup.recordedProgram_eq_rule hw hbo with ⟨hpk', -⟩ | ⟨-, -, hsh, -, -, hall⟩
  · have := Setup.isPayToScriptHash_of_witnessProgram? hpk'
    simp_all
  obtain ⟨redeem, rest, heq, hwr, hsig⟩ := hall _ _
    ((eval_eq_runScript flags (sc.signatureChecker none none) [] hc.sigSize).trans h0)
  subst heq
  have hrl' := Setup.length_of_witnessProgram? hwr
  have hpush : _root_.BtcLean.Script.pushEncoding redeem =
      UInt8.ofNat redeem.length :: redeem := by
    simp [_root_.BtcLean.Script.pushEncoding, show redeem.length < 0x4c by omega]
  have hd := _root_.BtcLean.Script.Interpreter.eval_directPush (flags := flags)
    (sigVersion := .base) (checker := sc.signatureChecker none none) (validationWeight := 0)
    (data := redeem) (stack := []) (by omega) (by simp)
  rw [← hpush, ← hsig, eval_eq_runScript _ _ _ hc.sigSize, h0] at hd
  simp only [Except.ok.injEq, List.cons.injEq, true_and] at hd
  exact ⟨redeem, by rw [hd], hwr, hsig⟩

/-- The data stack `verifyWitnessProgram` sees, a program on a version push,
never gives `rejectStack`. -/
theorem outcome_ne_rejectStack {taproot : Bool} {v : Nat} {p : List UInt8} {b16 : Bool}
    {wit : List (List UInt8)} {x : List UInt8} {keyOk : List UInt8 → Bool}
    (hp : castToBool p = true) (hx : x.length ≤ 1) :
    Setup.goWitnessOutcome taproot v p b16 wit [p, x] keyOk ≠ .rejectStack := by
  intro h
  obtain ⟨-, -, hc⟩ := Setup.rejectStack_cases h
  rcases hc with hc | ⟨top, rest, hst, hc⟩
  · cases hc
  · simp only [List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    rcases hc with hc | ⟨-, hc⟩
    · rw [hp] at hc; cases hc
    · simp at hc; omega

/-- A witness has at most as many items as its Go size. -/
theorem length_le_goWitnessSize (wit : List (List UInt8)) :
    wit.length ≤ Setup.goWitnessSize wit := by
  unfold Setup.goWitnessSize
  have : ∀ l : List (List UInt8),
      l.length ≤ (l.map fun e => Setup.goVarIntSize e.length + e.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      have : 1 ≤ Setup.goVarIntSize e.length := by
        unfold Setup.goVarIntSize; split_ifs <;> omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := this wit
  omega

/-- On a program reading as false on its version push, a version other than 0
outside the unwrapped 32-byte version 1 case gives `rejectStack`. -/
theorem outcome_rejectStack_of_false {taproot : Bool} {v : Nat} {p : List UInt8} {b16 : Bool}
    {wit : List (List UInt8)} {x : List UInt8} {keyOk : List UInt8 → Bool}
    (hp : castToBool p = false) (hv : v ≠ 0) (htc : ¬ (v = 1 ∧ p.length = 32 ∧ b16 = false)) :
    Setup.goWitnessOutcome taproot v p b16 wit [p, x] keyOk = .rejectStack := by
  unfold Setup.goWitnessOutcome
  rw [ite_eq_right hv, ite_eq_right htc]
  simp [hp]

/-- The implicit clean-stack check after a witness script is the rule's
`runWitnessScript` succeeding, for a tapscript or a script within 10,000
bytes. -/
theorem okB_runWitnessScript (flags : Flags) (sv : SigVersion) (chk : SignatureChecker)
    (w : Int) (script : List UInt8) (st : List (List UInt8))
    (h : sv = .tapscript ∨ script.length ≤ 10000) :
    okB (Setup.runWitnessScript flags sv chk w script st) =
      finishClean (run ⟨flags, sv, chk, script⟩ script (ExecState.initial st w)) := by
  have hs : ¬ (sv.isPreTapscript && decide (10000 < script.length)) = true := by
    rcases h with rfl | h
    · simp [SigVersion.isPreTapscript]
    · simp; omega
  unfold Setup.runWitnessScript _root_.BtcLean.Script.eval
    _root_.BtcLean.Script.evalState
  rw [ite_eq_right hs]
  cases run ⟨flags, sv, chk, script⟩ script (ExecState.initial st w) with
  | error e => rfl
  | ok s =>
    simp only [Except.map, finishClean]
    rcases s with ⟨_ | ⟨top, _ | ⟨y, ys⟩⟩, _, _, _, _, _, _⟩
    · rfl
    · simp only
      cases castToBool top <;> rfl
    · rfl

section Outcome
variable {taproot : Bool} {v : Nat} {p : List UInt8} {b16 : Bool}
  {wit stack : List (List UInt8)} {keyOk : List UInt8 → Bool}

set_option linter.unnecessarySeqFocus false in
/-- `accept` happens only for version 1. -/
theorem outcome_accept (h : Setup.goWitnessOutcome taproot v p b16 wit stack keyOk = .accept) :
    v = 1 := by
  unfold Setup.goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · exact htc.1
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      split at h <;> (try split_ifs at h) <;> cases h

set_option linter.unnecessarySeqFocus false in
/-- `succeed` happens only for an unwrapped 32-byte version 1 program under
the TAPROOT flag. -/
theorem outcome_succeed {a : Option (List UInt8)}
    (h : Setup.goWitnessOutcome taproot v p b16 wit stack keyOk = .succeed a) :
    v = 1 ∧ p.length = 32 ∧ b16 = false ∧ taproot = true := by
  unfold Setup.goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · refine ⟨htc.1, htc.2.1, htc.2.2, ?_⟩
      cases taproot
      · rw [ite_eq_right hv, ite_eq_left htc] at h; simp at h
      · rfl
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      split at h <;> (try split_ifs at h) <;> cases h

set_option linter.unnecessarySeqFocus false in
/-- `keepBottom` happens only for a version other than 0, with the bottom of
the data stack. -/
theorem outcome_keepBottom {b : List UInt8}
    (h : Setup.goWitnessOutcome taproot v p b16 wit stack keyOk = .keepBottom b) :
    v ≠ 0 ∧ b = stack.getLast?.getD [] := by
  unfold Setup.goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · rw [ite_eq_right hv, ite_eq_left htc] at h
      split_ifs at h <;> (try split at h) <;> (try split at h) <;> (try split_ifs at h) <;>
        cases h
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      refine ⟨hv, ?_⟩
      split at h <;> (try split_ifs at h) <;> cases h <;> rfl

set_option linter.unnecessarySeqFocus false in
/-- A witness v0 `run` runs a script that tokenizes, within 10,000 bytes, on
a stack no longer than the witness. -/
theorem outcome_run_v0 {script : List UInt8} {st : List (List UInt8)}
    (h : Setup.goWitnessOutcome taproot v p b16 wit stack keyOk = .run script st none) :
    v = 0 ∧ (Token.tokenize script).isSome = true ∧ script.length ≤ 10000 ∧
      st.length ≤ wit.length := by
  unfold Setup.goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h <;>
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp_all [Setup.goPayToPubKeyHash, Option.isSome_iff_ne_none]
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · rw [ite_eq_right hv, ite_eq_left htc] at h
      split_ifs at h <;> (try split at h) <;> (try split at h) <;> (try split_ifs at h) <;>
        cases h
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      split at h <;> (try split_ifs at h) <;> cases h

set_option linter.unnecessarySeqFocus false in
/-- A tapscript `run` happens only for an unwrapped 32-byte version 1 program
under the TAPROOT flag, runs a witness element that tokenizes on at most
1,000 elements, with the weight `witnessSerializedSize + 50`. -/
theorem outcome_run_tap {script : List UInt8} {st : List (List UInt8)}
    {a : Option (List UInt8)} {l : List UInt8} {w : Int}
    (h : Setup.goWitnessOutcome taproot v p b16 wit stack keyOk = .run script st (some (a, l, w))) :
    v = 1 ∧ p.length = 32 ∧ b16 = false ∧ taproot = true ∧
      (Token.tokenize script).isSome = true ∧ st.length ≤ 1000 ∧ script ∈ wit ∧
      w = _root_.BtcLean.Script.witnessSerializedSize wit + 50 := by
  unfold Setup.goWitnessOutcome at h
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte] at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> cases h
  · by_cases htc : v = 1 ∧ p.length = 32 ∧ b16 = false
    · rw [ite_eq_right hv, ite_eq_left htc] at h
      refine ⟨htc.1, htc.2.1, htc.2.2, ?_⟩
      cases taproot
      · simp at h
      simp only [Bool.true_eq_false, ↓reduceIte] at h
      by_cases hw : wit = []
      · simp [hw] at h
      rw [ite_eq_right hw] at h
      have hmem : ∀ e, e ∈ (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse →
          e ∈ wit := by
        intro e he
        have he' := List.mem_reverse.mp he
        unfold _root_.BtcLean.Script.Taproot.stripAnnex at he'
        split at he'
        · exact List.mem_of_mem_dropLast he'
        · exact he'
      rcases hr : (_root_.BtcLean.Script.Taproot.stripAnnex wit).reverse with
        _ | ⟨c, _ | ⟨s, inputs⟩⟩ <;> rw [hr] at h hmem
      · cases h
      · simp only at h; split_ifs at h
      · simp only at h
        split at h
        · cases h
        · split_ifs at h with h1 h2 h3 h4 h5 <;> cases h
          refine ⟨rfl, Option.isSome_iff_ne_none.mpr (by simpa using h4),
            (Setup.of_elementsOk (v := 1) (by norm_num) h5).1 rfl, hmem script (by simp), rfl⟩
    · rw [ite_eq_right hv, ite_eq_right htc] at h
      split at h <;> (try split_ifs at h) <;> cases h

end Outcome

/-- **The verdict through an outcome.** When the spend's engine-order verdict
is the rule's `verifyWitnessProgram` succeeding, and the key-path verdict is
the rule's Schnorr check, each outcome of `goWitnessOutcome` decides the
verdict: a rejection makes it `false`; a run makes it the implicit
clean-stack check of the script's run under witness v0 or under tapscript
(with a tapleaf hash of the outcome's bytes); every other outcome makes it
`true`. -/
theorem verdict_of_outcome (P : SpendParams) (b16 : Bool) {v : Nat} {p : List UInt8}
    (stack : List (List UInt8)) {keyOk : List UInt8 → Bool}
    (hkey : ∀ sig, keyOk sig =
      (match P.sc.checkSchnorrSignature (_root_.BtcLean.Script.Taproot.annex? P.witness)
          none sig p with
        | .ok () => true
        | .error _ => false))
    (hver : P.verdict =
      okB (_root_.BtcLean.Script.verifyWitnessProgram P.flags P.sc P.witness v p b16)) :
    match Setup.goWitnessOutcome P.flags.taproot v p b16 P.witness stack keyOk with
    | .reject => P.verdict = false
    | .run script st none => P.verdict = finishClean
        (run ⟨P.flags, .witnessV0, P.sc.signatureChecker none none, script⟩ script
          (ExecState.initial st 0))
    | .run script st (some (annex, leaf, w)) =>
        ∃ h : _root_.BtcLean.Hash256, h.bytes = leaf ∧ P.verdict = finishClean
          (run ⟨P.flags, .tapscript, P.sc.signatureChecker annex (some h), script⟩ script
            (ExecState.initial st w))
    | _ => P.verdict = true := by
  have hrule := Setup.verifyWitnessProgram_of_outcome P.flags P.sc P.witness stack v p b16 keyOk
    hkey
  generalize ho : Setup.goWitnessOutcome P.flags.taproot v p b16 P.witness stack keyOk = o
    at hrule ⊢
  rcases o with _ | _ | _ | _ | _ | ⟨script, st, _ | ⟨annex, leaf, w⟩⟩
  · obtain ⟨e, he⟩ := hrule
    rw [hver, he]; rfl
  · rw [hver, hrule]; rfl
  · rw [hver, hrule]; rfl
  · rw [hver, hrule]; rfl
  · rw [hver, hrule]; rfl
  · rw [hver, hrule]
    exact okB_runWitnessScript _ _ _ _ _ _ (Or.inr (outcome_run_v0 ho).2.2.1)
  · obtain ⟨h, hb, he⟩ := hrule
    refine ⟨h, hb, ?_⟩
    rw [hver, he]
    exact okB_runWitnessScript _ _ _ _ _ _ (Or.inl rfl)

/-- With a taproot context marked to succeed, the final check passes. -/
theorem checkErrorB_must [GooseExts] (m : EngineMode) (n : w64) (final : Bool)
    (st : List (List UInt8)) (ht : m.taprootCtx ≠ null) :
    checkErrorB m n true final st = true := by
  simp [checkErrorB, ht]

set_option linter.unnecessarySeqFocus false in
/-- With a taproot context not marked to succeed, or with no taproot context
and version 0 witness program active, and the index at or past the end of
the scripts, the final check is the implicit clean-stack check: exactly one
element, which is true. -/
theorem checkErrorB_one [GooseExts] (m : EngineMode) (n : w64) (must : Bool)
    (st : List (List UInt8))
    (h : (m.taprootCtx ≠ null ∧ must = false) ∨ (m.taprootCtx = null ∧ m.witnessActive (W64 0)))
    (hidx : ¬ sint.Z m.scriptIdx < sint.Z n) :
    checkErrorB m n must true st = match st with
      | [top] => castToBool top
      | _ => false := by
  unfold checkErrorB
  rcases h with ⟨ht, hm⟩ | ⟨ht, hw⟩
  · rcases st with _ | ⟨top, _ | ⟨y, ys⟩⟩ <;> simp [ht, hm, hidx]
  · have hw0 : m.witnessActive (0#64) := hw
    rcases st with _ | ⟨top, _ | ⟨y, ys⟩⟩ <;> simp [ht, hidx, hw0]

/-- Without a taproot context or an active version 0 program, with the
clean-stack bit clear and the index at or past the end of the scripts, the
final check is a true top. -/
theorem checkErrorB_top [GooseExts] (m : EngineMode) (n : w64) (must : Bool)
    (st : List (List UInt8)) (htap : m.taprootCtx = null) (hwa : ¬ m.witnessActive (W64 0))
    (hcl : hasFlagBit m.flags flagCleanStack = false) (hidx : ¬ sint.Z m.scriptIdx < sint.Z n) :
    checkErrorB m n must true st = topTrue st := by
  unfold checkErrorB
  simp only [htap, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hidx, hwa, and_false,
    hcl, Bool.false_eq_true, or_self]
  cases st <;> rfl

/-- Without a taproot context, a mode whose index is not the witness script's
runs under the base signature version. -/
theorem sigVersion_base_of_idx [GooseExts] (m : EngineMode) (htap : m.taprootCtx = null)
    (hidx : m.scriptIdx ≠ (if m.bip16 then W64 3 else W64 2)) : m.sigVersion = .base := by
  simp only [EngineMode.sigVersion, htap, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [ite_eq_right (fun h => absurd h.2 hidx)]

end Exec
end TxscriptEngine
end Perennial
