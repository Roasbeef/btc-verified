import Txscript.Engine.Setup.WitnessBuild
import Txscript.Engine.Setup.NewEngineRule

/-!
  # `buildWitnessProgram` against the Lean rule

  `buildOutcome` (the decision `buildWitnessProgram` makes) finds a nested
  witness program from the scriptSig's final push (`Token.finalData`); the
  Lean rule `verifyScript` takes it from the top of the stack the scriptSig
  leaves. For a push-only scriptSig the two agree: every token pushes one
  item (`pushValue`: its data, or the small number it denotes), so the top
  is the final token's item, and where that item is a witness program it is
  the final token's data (`top_witnessProgram?_eq_finalData`).

  With that, every rejection `buildOutcome` makes is a failure of the rule,
  when the engine's P2SH bit is the P2SH flag and a P2SH scriptPubKey (as
  `NewEngine` sets it) and "has a witness" means a non-empty witness
  (`verifyScript_error_of_buildOutcome`).

  Checked claims:
  * `step_pushOnly`: a successful step on an opcode at most `OP_16`, with no
    open conditional, pushes `pushValue` of the token and opens none.
  * `run_pushOnly`: running a push-only suffix with no open conditional
    leaves, on success, the last token's `pushValue` on top.
  * `top_witnessProgram?_eq_finalData`: for a non-empty push-only scriptSig
    that evaluates, the witness program read from the top of its stack is
    the one read from its final push.
  * `programOf_pushValue`, `lastPushFrom_programOf`: a push token reads the
    same witness program from its item as from its data, and so does the
    last token of a push-only suffix.
  * `verifyPayToScriptHash_ok`: under WITNESS, a successful P2SH step had a
    push-only scriptSig and a stack top `redeem`, reports a witness program
    exactly when `redeem` is one, and then the scriptSig is its canonical
    push.
  * `verifyScript_of_legacy_ok`, `eval_of_verifyLegacyStacks`: the shape of
    `verifyScript` after a successful scriptSig-then-scriptPubKey step, and
    the scriptSig's stack it returns.
  * `verifyScript_error_of_buildOutcome`: under WITNESS, when `buildOutcome`
    rejects, `verifyScript` fails.
  * `isPushOnly_cons_of_read`, `isPushOnly_cons_of_read_none`,
    `lastPushFrom_cons_of_read`: one-token unfoldings.
-/

namespace Perennial
namespace TxscriptEngine
namespace Setup

open _root_.BtcVerified.Script

/-- The item a push token puts on the stack: the number it denotes for
`OP_1NEGATE` and `OP_1 … OP_16`, its data otherwise. -/
def pushValue (t : Token) : List UInt8 :=
  match Opcode.ofByte t.opcode with
  | .pushNumber n => ScriptNum.encode n
  | _ => t.data

/-- The item the last token of a script pushes, or `acc` for the empty
script; `none` when the script does not tokenize. -/
def lastPushFrom (acc : Option (List UInt8)) : List UInt8 → Option (List UInt8)
  | [] => acc
  | op :: tail =>
    match _h : Token.read op tail with
    | none => none
    | some (t, rest) => lastPushFrom (some (pushValue t)) rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- When the first token reads, the rule's `isPushOnly` requires its opcode to
be at most `OP_16` and the rest to be push-only. -/
theorem isPushOnly_cons_of_read {op : UInt8} {tail rest : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) :
    isPushOnly (op :: tail) = (decide (op.toNat ≤ 0x60) && isPushOnly rest) := by
  rw [isPushOnly]
  split
  · next h' => rw [h] at h'; cases h'
  · next _ _ h' => rw [h] at h'; cases h'; rfl

/-- When the first token does not read, the script is not push-only. -/
theorem isPushOnly_cons_of_read_none {op : UInt8} {tail : List UInt8}
    (h : Token.read op tail = none) : isPushOnly (op :: tail) = false := by
  rw [isPushOnly]
  split
  · rfl
  · next _ _ h' => rw [h] at h'; cases h'

/-- When the first token reads, the last pushed item is that of the rest,
starting from the first token's item. -/
theorem lastPushFrom_cons_of_read (acc : Option (List UInt8)) {op : UInt8}
    {tail rest : List UInt8} {t : Token} (h : Token.read op tail = some (t, rest)) :
    lastPushFrom acc (op :: tail) = lastPushFrom (some (pushValue t)) rest := by
  rw [lastPushFrom]
  split
  · next h' => rw [h] at h'; cases h'
  · next _ _ h' => rw [h] at h'; cases h'; rfl

/-- A successful step on a token whose opcode is at most `OP_16`, in a state
with no open conditional, opens none and pushes `pushValue` of the token. -/
theorem step_pushOnly {ctx : Context} {t : Token} {nextByte : Nat} {s s' : ExecState}
    (hop : t.opcode.toNat ≤ 0x60) (hc : s.conditions = [])
    (h : Interpreter.step ctx t nextByte s = .ok s') :
    s'.conditions = [] ∧ s'.stack = pushValue t :: s.stack := by
  have hcount : Interpreter.countOpcode ctx t.opcode s = .ok s := by
    simp [Interpreter.countOpcode, show ¬ 0x60 < t.opcode.toNat by omega]
  unfold Interpreter.step Interpreter.dispatch at h
  by_cases hsz : 520 < t.data.length
  · simp [hsz, bind, Except.bind] at h
  have hcases : Opcode.ofByte t.opcode = .pushData ∨
      (∃ n, Opcode.ofByte t.opcode = .pushNumber n) ∨ Opcode.ofByte t.opcode = .invalid := by
    simp only [Opcode.ofByte]
    split_ifs <;> simp_all
  rcases hcases with h1 | ⟨n, h1⟩ | h1
  · simp only [hsz, ite_false, hcount, bind, Except.bind, h1, Opcode.isDisabled, hc,
      List.all_nil, ite_true, Interpreter.execute, Bool.false_eq_true,
      Interpreter.checkStackSize] at h
    split_ifs at h
    cases h
    simp [Interpreter.push, hc, pushValue, h1]
  · simp only [hsz, ite_false, hcount, bind, Except.bind, h1, Opcode.isDisabled, hc,
      List.all_nil, ite_true, Interpreter.execute, Bool.false_eq_true,
      Interpreter.checkStackSize] at h
    split_ifs at h
    cases h
    simp [Interpreter.push, hc, pushValue, h1]
  · simp [hsz, hcount, bind, Except.bind, h1, Opcode.isDisabled, hc,
      Interpreter.execute] at h

/-- Running a push-only suffix in a state with no open conditional leaves,
on success, the item the suffix's last token pushes on top (or the state's
own top for the empty suffix). -/
theorem run_pushOnly (ctx : Context) :
    ∀ (rest : List UInt8) (s s' : ExecState), isPushOnly rest = true → s.conditions = [] →
      Interpreter.run ctx rest s = .ok s' → s'.stack.head? = lastPushFrom s.stack.head? rest := by
  intro rest
  induction rest using isPushOnly.induct with
  | case1 =>
    intro s s' _ _ h
    rw [Interpreter.run_nil] at h
    split_ifs at h
    cases h
    simp [lastPushFrom]
  | case2 op tail hread =>
    intro s s' hp _ _
    rw [isPushOnly_cons_of_read_none hread] at hp
    cases hp
  | case3 op tail tok after hread ih =>
    intro s s' hp hc h
    rw [isPushOnly_cons_of_read hread] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [Interpreter.run_cons_of_read s hread] at h
    have hopc := (Token.read_consumes hread).1
    cases hs : Interpreter.step ctx tok (ctx.script.length - after.length) s with
    | error e => rw [hs] at h; cases h
    | ok next =>
      rw [hs] at h
      obtain ⟨hc', hst⟩ := step_pushOnly (by rw [hopc]; exact hp.1) hc hs
      rw [ih next s' hp.2 hc' h, lastPushFrom_cons_of_read _ hread, hst]
      rfl

/-- The witness program read from a byte string, paired with it. -/
def programOf (r : List UInt8) : Option (List UInt8 × Nat × List UInt8) :=
  (witnessProgram? r).map (r, ·)

/-- A push token read from a script reads the same witness program from the
item it pushes as from its data: they are equal, or both are at most one
byte long. -/
theorem programOf_pushValue {op : UInt8} {tail rest : List UInt8} {t : Token}
    (hread : Token.read op tail = some (t, rest)) :
    programOf (pushValue t) = programOf t.data := by
  have hopc := (Token.read_consumes hread).1
  unfold pushValue
  split
  · rename_i n h1
    have hn := Opcode.ofByte_eq_pushNumber h1
    have hgt : 0x4e < op.toNat := by
      rw [← hopc] at *
      by_contra hle
      rw [Interpreter.Opcode.ofByte_of_le (by omega)] at h1
      cases h1
    rw [Interpreter.Token.read_of_lt hgt] at hread
    simp only [Option.some.injEq, Prod.mk.injEq] at hread
    obtain ⟨rfl, -⟩ := hread
    have hshort : (ScriptNum.encode n).length < 4 := by
      have hm : ScriptNum.magnitudeBytes n.natAbs =
          if n.natAbs = 0 then [] else [UInt8.ofNat (n.natAbs % 256)] := by
        by_cases h0 : n.natAbs = 0
        · simp [h0]
        · rw [ScriptNum.magnitudeBytes_of_ne_zero h0, show n.natAbs / 256 = 0 by omega]
          simp [h0]
      unfold ScriptNum.encode
      rw [hm]
      split_ifs <;> simp <;> split_ifs <;> simp
    have hnone : witnessProgram? (ScriptNum.encode n) = none := by
      cases hw : witnessProgram? (ScriptNum.encode n) with
      | none => rfl
      | some _ => have := (length_of_witnessProgram? hw).1; omega
    simp only [programOf, hnone, Option.map_none]
    rfl
  · rfl

/-- For a push-only suffix, the witness program read from the item its last
token pushes is the one read from its last token's data, given that the two
starting values agree. -/
theorem lastPushFrom_programOf :
    ∀ (rest : List UInt8) (a : List UInt8) (b : Option (List UInt8)),
      isPushOnly rest = true → b.bind programOf = programOf a →
      (lastPushFrom b rest).bind programOf = (Token.finalDataFrom a rest).bind programOf := by
  intro rest
  induction rest using isPushOnly.induct with
  | case1 =>
    intro a b _ h
    simp [lastPushFrom, Token.finalDataFrom, Token.tokenize, h]
  | case2 op tail hread =>
    intro a b hp _
    rw [isPushOnly_cons_of_read_none hread] at hp
    cases hp
  | case3 op tail tok after hread ih =>
    intro a b hp h
    rw [isPushOnly_cons_of_read hread] at hp
    simp only [Bool.and_eq_true] at hp
    rw [TxscriptTokenizer.finalDataFrom_cons a op tail after tok hread,
      lastPushFrom_cons_of_read _ hread]
    exact ih tok.data (some (pushValue tok)) hp.2 (by simp [programOf_pushValue hread])

/-- For a push-only scriptSig that evaluates (from the empty stack) to
`stack`, the witness program read from the top of `stack` is the one read
from the scriptSig's final push. -/
theorem top_witnessProgram?_eq_finalData {flags : Flags} {checker : SignatureChecker}
    {sig : List UInt8} {stack : List (List UInt8)} (hp : isPushOnly sig = true)
    (h : eval flags .base checker 0 sig [] = .ok stack) :
    stack.head?.bind programOf = (Token.finalData sig).bind programOf := by
  unfold eval evalState at h
  split at h
  · cases h
  cases hr : Interpreter.run ⟨flags, .base, checker, sig⟩ sig (ExecState.initial [] 0) with
  | error e => rw [hr] at h; cases h
  | ok s' =>
    rw [hr] at h
    simp only [Except.map] at h
    cases h
    have htop := run_pushOnly _ sig _ s' hp rfl hr
    simp only [ExecState.initial, List.head?_nil] at htop
    rw [htop]
    exact lastPushFrom_programOf sig [] none hp (by simp [programOf, witnessProgram?])

/-- Under WITNESS, a successful P2SH step of the rule had a push-only
scriptSig and a stack with a top `redeem`; it reports a witness program
exactly when `redeem` is one, and then the scriptSig is the canonical push of
`redeem`. -/
theorem verifyPayToScriptHash_ok {flags : Flags} (hw : flags.witness = true)
    {ctx : SpendContext} {sig : List UInt8} {witness stack : List (List UInt8)} {b : Bool}
    (h : verifyPayToScriptHash flags ctx sig witness stack = .ok b) :
    isPushOnly sig = true ∧ ∃ redeem rest, stack = redeem :: rest ∧
      b = (witnessProgram? redeem).isSome ∧ (b = true → sig = pushEncoding redeem) := by
  unfold verifyPayToScriptHash at h
  by_cases hp : isPushOnly sig = true
  · refine ⟨hp, ?_⟩
    simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases stack with _ | ⟨redeem, rest⟩
    · cases h
    refine ⟨redeem, rest, rfl, ?_⟩
    simp only at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · rw [hw] at h
        cases hwp : witnessProgram? redeem with
        | none => simp only [hwp] at h; cases h; simp
        | some info =>
          obtain ⟨v, p⟩ := info
          simp only [hwp] at h
          split at h
          · cases h
          · rename_i heq
            simp only [Except.map] at h
            split at h
            · cases h
            · cases h
              simp only [Option.isSome_some, forall_const, true_and]
              simpa using heq
  · simp [hp] at h

/-- `verifyScript` after a successful scriptSig-then-scriptPubKey step, for
a scriptPubKey that is not a witness program: the P2SH step (when the P2SH
flag is set and the scriptPubKey is P2SH), then the unexpected-witness
check. -/
theorem verifyScript_of_legacy_ok {flags : Flags} {ctx : SpendContext}
    {sig pk : List UInt8} {witness stack : List (List UInt8)}
    (hl : verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk = .ok stack)
    (hpk : witnessProgram? pk = none) :
    verifyScript flags ctx sig pk witness =
      ((if flags.p2sh && isPayToScriptHash pk then
          verifyPayToScriptHash flags ctx sig witness stack else .ok false) >>= fun p =>
        if flags.witness && !p && !witness.isEmpty then .error .witnessUnexpected
        else .ok ()) := by
  unfold verifyScript
  simp only [hl, bind, Except.bind, hpk]
  cases flags.witness <;> simp only <;> split <;> simp

/-- The scriptSig's evaluation, from a successful scriptSig-then-scriptPubKey
step: the step returns the stack the scriptSig left. -/
theorem eval_of_verifyLegacyStacks {flags : Flags} {checker : SignatureChecker}
    {sig pk : List UInt8} {stack : List (List UInt8)}
    (h : verifyLegacyStacks flags checker sig pk = .ok stack) :
    eval flags .base checker 0 sig [] = .ok stack := by
  unfold verifyLegacyStacks at h
  cases he : eval flags .base checker 0 sig [] with
  | error e => rw [he] at h; cases h
  | ok st =>
    rw [he] at h
    simp only at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; rfl
      · cases h

/-- Under WITNESS, when `buildOutcome` rejects a spend (with the P2SH bit
`NewEngine` sets: the P2SH flag and a P2SH scriptPubKey; and "has a witness"
meaning a non-empty witness), the Lean rule `verifyScript` fails it. -/
theorem verifyScript_error_of_buildOutcome {flags : Flags} (hwit : flags.witness = true)
    (ctx : SpendContext) {sig pk : List UInt8} (witness : List (List UInt8))
    (h : buildOutcome (flags.p2sh && isPayToScriptHash pk) sig pk (!witness.isEmpty) =
      .error ()) :
    ∃ e, verifyScript flags ctx sig pk witness = .error e := by
  unfold buildOutcome at h
  cases hpk : witnessProgram? pk with
  | some info =>
    rw [hpk] at h
    obtain ⟨v, p⟩ := info
    by_cases hs : sig = []
    · simp [hs] at h
    · exact verifyScript_witnessMalleated hwit ctx witness hpk hs
  | none =>
    rw [hpk] at h
    simp only at h
    cases hl : verifyLegacyStacks flags (ctx.signatureChecker none none) sig pk with
    | error e => exact ⟨e, verifyScript_error_of_legacy witness hl⟩
    | ok stack =>
      have hev := eval_of_verifyLegacyStacks hl
      rw [verifyScript_of_legacy_ok hl hpk]
      -- The P2SH step either fails, or its result contradicts the rejection.
      cases hstep : (if flags.p2sh && isPayToScriptHash pk then
          verifyPayToScriptHash flags ctx sig witness stack else .ok false) with
      | error e => exact ⟨e, rfl⟩
      | ok b =>
        simp only [bind, Except.bind]
        by_cases hb : (flags.p2sh && isPayToScriptHash pk) = true
        · rw [ite_eq_left hb] at hstep
          obtain ⟨hpo, redeem, rest, rfl, hbv, hcan⟩ := verifyPayToScriptHash_ok hwit hstep
          have hsne : sig ≠ [] := by
            rintro rfl
            simp [Interpreter.eval_nil] at hev
          have htop := top_witnessProgram?_eq_finalData hpo hev
          simp only [List.head?_cons, Option.bind_some] at htop
          rw [ite_eq_left ⟨hb, hsne, hpo⟩] at h
          simp only [show ∀ r, (witnessProgram? r).map (r, ·) = programOf r from fun _ => rfl]
            at h
          rw [← htop] at h
          cases hr : witnessProgram? redeem with
          | none =>
            simp only [programOf, hr, Option.map_none] at h
            rw [hr] at hbv
            subst hbv
            cases hwe : witness.isEmpty
            · simp [hwit]
            · simp [hwe] at h
          | some info =>
            simp only [programOf, hr, Option.map_some] at h
            rw [hr] at hbv
            subst hbv
            simp only [Option.isSome_some, forall_const] at hcan
            simp [hcan] at h
        · rw [ite_eq_right hb] at hstep
          cases hstep
          rw [ite_eq_right (fun hc => hb hc.1)] at h
          cases hwe : witness.isEmpty
          · simp [hwit]
          · simp [hwe] at h

end Setup
end TxscriptEngine
end Perennial
