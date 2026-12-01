import Txscript.Engine.Loop.ExecEndRule
import Txscript.Engine.Loop.ExecBetweenMinimal

/-!
  # The end of a script without a witness program, MINIMALDATA free

  `between_sig`, `between_last` and `between_pk_bip16` of `ExecEndRule.lean`,
  with the same statements and proofs over the `StageRel`, `NextOK` and
  `Between` of the namespace `Exec.Minimal`. The proofs pass the minimal-data
  and policy fields of `StageRel` through unchanged.

  Checked claims:
  * `Exec.Minimal.between_sig`, `Exec.Minimal.between_last`,
    `Exec.Minimal.between_pk_bip16`: the statements of `ExecEndRule.lean`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcLean.Script (Context ExecState SpendContext castToBool Token)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec
namespace Minimal

open Setup (ExtrasState extrasChecker)

variable [GooseExts]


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
      rw [hchecks.bip16Eq, hpk]; simp [_root_.BtcLean.Script.isPayToScriptHash]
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
        falseProg := hrel.falseProg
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
      stackSize := by omega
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
        falseProg := hrel.falseProg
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

end Minimal
end Exec
end TxscriptEngine
end Perennial
