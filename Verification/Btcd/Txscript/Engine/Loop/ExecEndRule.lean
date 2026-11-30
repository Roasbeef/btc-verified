import Txscript.Engine.Loop.ExecBetween

/-!
  # The end of a script without a witness program: the pure facts

  For a spend that records no witness program, `Step` at the end of a
  script moves from the scriptSig to the scriptPubKey (saving the stack under
  BIP16), from the scriptPubKey to the redeem script under BIP16 (after
  `CheckErrorCondition(false)` and the parse check), and otherwise past the
  last script. These lemmas show the state `Step` reaches satisfies
  `Between` (`ExecBetween.lean`): either the final verdict is
  `CheckErrorCondition(true)`'s decision, or the next stage's facts hold.

  Checked claims:
  * `checkErrorB_legacy`: without a taproot context or a witness program,
    with the clean-stack bit clear and the index past the scripts, the final
    check is a true top.
  * `between_sig`, `between_pk_bip16`, `between_last`: the three
    transitions.
  * `run_nil_initial`, `sint_W64_small`, `runScript_of_run`,
    `sigVersion_legacy`, `runScript_sig_count`: their small steps.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcVerified.Script (Context ExecState SpendContext castToBool Token)
open _root_.BtcVerified.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasChecker)

variable [GooseExts]

/-- Without a taproot context or a witness program, with the clean-stack bit
clear and the index at or past the end of the scripts, the final check is a
true top. -/
theorem checkErrorB_legacy (m : EngineMode) (n : w64) (must : Bool)
    (st : List (List UInt8)) (htap : m.taprootCtx = null)
    (hwp : m.witnessProgram = slice.nil) (hclean : hasFlagBit m.flags flagCleanStack = false)
    (hidx : sint.Z n ≤ sint.Z m.scriptIdx) :
    checkErrorB m n must true st = topTrue st := by
  have hwa : ¬ m.witnessActive (W64 0) := fun h => h.1 hwp
  have hlt : ¬ sint.Z m.scriptIdx < sint.Z n := by omega
  unfold checkErrorB
  simp only [htap, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hlt, hwa, and_false,
    hclean, Bool.false_eq_true, or_self]
  cases st <;> rfl

/-- An empty script leaves its initial state. -/
theorem run_nil_initial (ctx : Context) (st : List (List UInt8)) (w : Int) :
    run ctx [] (ExecState.initial st w) = .ok (ExecState.initial st w) := by
  simp [_root_.BtcVerified.Script.Interpreter.run_nil, ExecState.initial]

/-- `sint.Z (W64 k)` is `k` for small `k`. -/
theorem sint_W64_small (k : Nat) (hk : k < 8) : sint.Z (W64 (k : Int)) = k := by
  interval_cases k <;> rfl

/-- The scriptSig's run gives `runScript`'s stack. -/
theorem runScript_of_run (P : SpendParams) (script : List UInt8) (st : List (List UInt8))
    (s : ExecState) (h : run (P.legacyCtx script) script (ExecState.initial st 0) = .ok s) :
    runScript P.flags P.chk script st = .ok s.stack := by
  simp [runScript, SpendParams.legacyCtx] at h ⊢
  simp [h, Except.map]

/-- Without a taproot context or a witness program, the signature version of
a mode is `base`. -/
theorem sigVersion_legacy (m : EngineMode) (htap : m.taprootCtx = null)
    (hwp : m.witnessProgram = slice.nil) : m.sigVersion = .base := by
  have hwa : ¬ m.witnessActive (W64 0) := fun h => h.1 hwp
  simp only [EngineMode.sigVersion, htap, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [ite_eq_right (fun h => absurd h.1 hwa)]

/-- **The end of the scriptSig.** For a spend without a witness program, the
state `Step` reaches after the scriptSig (index advanced to 1, alt stack and
counter cleared, extras with any saved stack that is the scriptSig's under
BIP16) satisfies `Between`. -/
theorem between_sig (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (BL : List (List UInt8)) (x : GoSlice) (items' : List (List w8))
    (hrel : StageRel P .sig F ctx BL [] 0) (hnw : P.wp = none)
    (hfin : run ctx ctx.script (ExecState.initial [] 0) = .ok s)
    (hver : P.verdict = Stage.sig.cont P (.ok s)) (hcond : s.conditions = [])
    (hsize : s.stack.length ≤ 1000) (hchk : extrasChecker sc F.extra ctx.checker)
    (hsaved : P.bip16 = true → items' = (s.stack.map ofU8).reverse)
    (hdmin : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData) :
    Between P sc { F.mode with scriptIdx := W64 1 } { F.extra with saved := x }
      { s with altStack := [], opCount := 0 } BL items' := by
  obtain ⟨hidx0, htap, hsig, hBL, hctx, -, -⟩ := hrel.facts
  subst hBL hctx
  have hwpn : F.mode.witnessProgram = slice.nil := by
    have := hrel.witness; rw [hnw] at this; exact this.1
  have hchecks := hrel.checks
  have h1 : (sint.Z (W64 1)).toNat = 1 := rfl
  unfold Between
  dsimp only
  rw [h1]
  refine ⟨by decide, by simp, by simp, ?_, ?_⟩
  · intro hk
    have hpk : P.pk = [] := by
      by_contra hne
      simp [skipIdx, hne] at hk
    have hsk : skipIdx [P.sig, P.pk] 1 = 2 := by simp [skipIdx, hpk]
    rw [hsk]
    refine ⟨?_, by omega⟩
    rw [hver]
    have hb : P.bip16 = false := by
      rw [hchecks.bip16Eq, hpk]; simp [_root_.BtcVerified.Script.isPayToScriptHash]
    have hcl : hasFlagBit F.mode.flags flagCleanStack = false := by
      rw [hrel.word]; exact hrel.cleanOff
    have h22 : ¬ sint.Z (W64 ((2 : Nat) : Int)) < sint.Z (W64 (([P.sig, P.pk].length : Nat) :
        Int)) := by simp
    simp only [checkErrorB, htap, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      EngineMode.witnessActive, hwpn, hcl, Bool.false_eq_true, or_self, Stage.cont, runScript,
      SpendParams.afterPk, hb, hnw, Except.map, h22, and_false]
    rw [hpk, run_nil_initial]
    cases s.stack <;> simp [ExecState.initial, topTrue]
  · intro hk
    have hpk : P.pk ≠ [] := by
      intro h; simp [skipIdx, h] at hk
    have hsk : skipIdx [P.sig, P.pk] 1 = 1 := by simp [skipIdx, hpk]
    rw [hsk]
    refine ⟨.pk s.stack, P.legacyCtx P.pk, P.pk, s.stack, 0, ?_⟩
    exact {
      scriptAt := rfl
      ctxScript := rfl
      nonempty := by assumption
      stack := rfl
      alt := rfl
      cond := hcond
      ops := rfl
      weight := fun h => absurd htap h
      codeSep := fun h => absurd htap h
      rel := {
        word := hrel.word
        bip16 := hrel.bip16
        version := hrel.version
        dmin := hrel.dmin
        amin := hrel.amin
        witness := hrel.witness
        checks := hrel.checks
        progTrue := hrel.progTrue
        witnessEq := hrel.witnessEq
        cleanOff := hrel.cleanOff
        policy := hrel.policy
        wpNone := fun _ => htap
        facts := ⟨rfl, htap, rfl, rfl, rfl, rfl, runScript_of_run P _ _ _ hfin⟩
        ready := fun h => absurd hnw h
        widx := fun h => by cases h
        tame := fun h => absurd hnw h
        tapVersion := fun h => absurd htap h }
      verdict := hver.trans (cont_sig_ok P s)
      stackSize := hsize
      budget := by norm_num
      scriptShort := by have := hchecks.pkSize; omega
      tokenizes := hchecks.pkParses
      flags := by simp [SpendParams.legacyCtx, SpendParams.flags, hrel.word]
      sigVersion := (sigVersion_legacy { F.mode with scriptIdx := W64 ((1 : Nat) : Int) } htap
        hwpn).symm
      dmin := hdmin
      checker := hchk
      saved := fun st0 h hb => by cases h; exact hsaved hb }

/-- **Past the last script.** With the script index at the number of scripts
(at most three), no taproot context or witness program, the clean-stack bit
clear, and the verdict a true top of the stack, the state satisfies
`Between`. -/
theorem between_last (P : SpendParams) (sc : SpendContext) (m : EngineMode)
    (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8)) (items : List (List w8))
    (hidx : m.scriptIdx = W64 (BL.length : Int)) (hlen : BL.length ≤ 3)
    (htap : m.taprootCtx = null) (hwp : m.witnessProgram = slice.nil)
    (hcl : hasFlagBit m.flags flagCleanStack = false) (hver : P.verdict = topTrue s.stack)
    (hsz : s.stack.length < 2 ^ 31) :
    Between P sc m ex s BL items := by
  have hz : (sint.Z m.scriptIdx).toNat = BL.length := by
    rw [hidx, sint_W64_small _ (by omega)]; simp
  have hsk : skipIdx BL BL.length = BL.length := by simp [skipIdx]
  unfold Between
  rw [hz, hsk]
  refine ⟨by rw [hidx, sint_W64_small _ (by omega)]; omega, le_refl _, by omega, ?_,
    fun h => absurd h (lt_irrefl _)⟩
  intro _
  refine ⟨?_, hsz⟩
  rw [hver]
  exact (checkErrorB_legacy { m with scriptIdx := W64 (BL.length : Int) } _ _ _ htap hwp hcl
    (le_refl _)).symm

/-- The scriptSig's stack has at most 1,000 elements. -/
theorem runScript_sig_count {flags : _root_.BtcVerified.Script.Flags}
    {checker : _root_.BtcVerified.Script.SignatureChecker} {sig : List UInt8}
    {st0 : List (List UInt8)} (hs : sig.length ≤ 10000)
    (h0 : runScript flags checker sig [] = .ok st0) : st0.length ≤ 1000 := by
  rw [← eval_eq_runScript _ _ _ hs] at h0
  exact (_root_.BtcVerified.Script.Interpreter.eval_fits (by simp) (by simp) h0).1

/-- **The end of the scriptPubKey under BIP16.** For a spend without a
witness program, after the scriptPubKey left a true top and the redeem script
(the top of the saved stack `redeem :: rest`) parses, the state `Step`
reaches (index 2, `redeem` appended, the data stack `rest`) satisfies
`Between`. -/
theorem between_pk_bip16 (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (BL : List (List UInt8)) (redeem : List UInt8) (rest : List (List UInt8))
    (ss : GoSlice) (x : GoSlice) (items : List (List w8))
    (hrel : StageRel P (.pk (redeem :: rest)) F ctx BL (redeem :: rest) 0) (hnw : P.wp = none)
    (hb : P.bip16 = true) (htop : topTrue s.stack = true)
    (htok : (Token.tokenize redeem).isSome = true)
    (hver : P.verdict = (Stage.pk (redeem :: rest)).cont P (.ok s))
    (hchk : extrasChecker sc F.extra ctx.checker)
    (hdmin : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData)
    (s' : ExecState) (hs' : s'.stack = rest ∧ s'.altStack = [] ∧ s'.conditions = [] ∧
      s'.opCount = 0) :
    Between P sc { F.mode with scriptIdx := W64 2 }
      { F.extra with
        sig := { F.extra.sig with
          scripts := ss
          scriptList := F.extra.sig.scriptList ++ [x] } }
      s' (BL ++ [redeem]) items := by
  obtain ⟨hidx1, htap, hBL, hctx, -, -, h0⟩ := hrel.facts
  subst hBL hctx
  have hwpn : F.mode.witnessProgram = slice.nil := by
    have := hrel.witness; rw [hnw] at this; exact this.1
  have hchecks := hrel.checks
  have hcl : hasFlagBit F.mode.flags flagCleanStack = false := by
    rw [hrel.word]; exact hrel.cleanOff
  have hfits := runScript_sig_fits hchecks.sigSize h0
  have hcnt := runScript_sig_count hchecks.sigSize h0
  have hrl : redeem.length ≤ 520 := hfits redeem (by simp)
  have hver' : P.verdict = (Stage.redeem (redeem :: rest)).cont P
      (run (P.legacyCtx redeem) redeem (ExecState.initial rest 0)) :=
    hver.trans (cont_pk_bip16 P hb redeem rest s htop htok)
  have h2 : (sint.Z (W64 2)).toNat = 2 := rfl
  unfold Between
  dsimp only
  rw [h2]
  refine ⟨by decide, by simp, by simp, ?_, ?_⟩
  · intro hk
    have hr : redeem = [] := by
      by_contra hne
      simp [skipIdx, hne] at hk
    have hsk : skipIdx [P.sig, P.pk, redeem] 2 = 3 := by simp [skipIdx, hr]
    simp only [List.cons_append, List.nil_append]
    rw [hsk]
    refine ⟨?_, by rw [hs'.1]; simp at hcnt; omega⟩
    rw [hver', hr, run_nil_initial, cont_redeem_ok, hnw, hs'.1]
    refine (checkErrorB_legacy { F.mode with scriptIdx := W64 ((3 : Nat) : Int) } _ _ _ htap hwpn
      hcl ?_).symm
    simp
  · intro hk
    have hr : redeem ≠ [] := by
      intro h; simp [skipIdx, h] at hk
    have hsk : skipIdx [P.sig, P.pk, redeem] 2 = 2 := by simp [skipIdx, hr]
    simp only [List.cons_append, List.nil_append]
    rw [hsk]
    refine ⟨.redeem (redeem :: rest), P.legacyCtx redeem, redeem, rest, 0, ?_⟩
    exact {
      scriptAt := rfl
      ctxScript := rfl
      nonempty := by assumption
      stack := hs'.1
      alt := hs'.2.1
      cond := hs'.2.2.1
      ops := hs'.2.2.2
      weight := fun h => absurd htap h
      codeSep := fun h => absurd htap h
      rel := {
        word := hrel.word
        bip16 := hrel.bip16
        version := hrel.version
        dmin := hrel.dmin
        amin := hrel.amin
        witness := hrel.witness
        checks := hrel.checks
        progTrue := hrel.progTrue
        witnessEq := hrel.witnessEq
        cleanOff := hrel.cleanOff
        policy := hrel.policy
        wpNone := fun _ => htap
        facts := ⟨rfl, htap, hb, ⟨redeem, rest, rfl, rfl, rfl, rfl⟩, rfl, h0⟩
        ready := fun h => absurd hnw h
        widx := fun h => by cases h
        tame := fun h => absurd hnw h
        tapVersion := fun h => absurd htap h }
      verdict := hver'
      stackSize := by simp at hcnt; omega
      budget := by norm_num
      scriptShort := by omega
      tokenizes := htok
      flags := by simp [SpendParams.legacyCtx, SpendParams.flags, hrel.word]
      sigVersion := (sigVersion_legacy { F.mode with scriptIdx := W64 ((2 : Nat) : Int) } htap
        hwpn).symm
      dmin := hdmin
      checker := hchk
      saved := fun st0 h _ => by cases h }

end Exec
end TxscriptEngine
end Perennial
