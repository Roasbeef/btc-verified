import Txscript.Engine.Loop.ExecWitnessRule

/-!
  # The end of a script with a witness program: `Between`

  For a spend whose engine records a witness program, the states `Step`
  reaches at the end of a script satisfy `Between` (`ExecBetween.lean`):
  after the scriptSig and after the scriptPubKey under BIP16 as without a
  program (`between_sig_w`, `between_pk_bip16_w`); after
  `verifyWitnessProgram` runs a witness script (`between_witness_run`: the
  next stage is the witness stage, or, for an empty witness script, the final
  check is the implicit clean-stack check); and after the witness script
  (`between_witness_end`). The outcomes that run no script leave the index
  at the end of the scripts; `done_accept`, `done_keepBottom` and
  `done_succeed` state the final check's decision there.

  Checked claims:
  * `between_sig_w`, `between_pk_bip16_w`, `between_witness_run`,
    `between_witness_end`: the transitions above.
  * `done_accept`, `done_keepBottom`, `done_succeed`: the final check after
    an outcome that runs no script is `true`.
  * `done_accept_top`: after an `accept`, the final check is whether the
    program reads as true.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcLean.Script (Context ExecState SpendContext castToBool Token Flags
  SignatureChecker SigVersion)
open _root_.BtcLean.Script.Interpreter (run)

namespace TxscriptEngine
namespace Exec

open Setup (ExtrasState extrasChecker)

variable [GooseExts]

/-- **The end of the scriptSig, with a recorded program.** The state `Step`
reaches after the scriptSig (index advanced to 1, alt stack and counter
cleared, extras with any saved stack that is the scriptSig's under BIP16)
satisfies `Between`. -/
theorem between_sig_w (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (BL : List (List UInt8)) (x : GoSlice) (items' : List (List w8)) {v : Nat}
    {p : List UInt8} (hrel : StageRel P .sig F ctx BL [] 0) (hw : P.wp = some (v, p))
    (hfin : run ctx ctx.script (ExecState.initial [] 0) = .ok s)
    (hver : P.verdict = Stage.sig.cont P (.ok s)) (hcond : s.conditions = [])
    (hsize : s.stack.length ≤ 1000) (hchk : extrasChecker sc F.extra ctx.checker)
    (hsaved : P.bip16 = true → items' = (s.stack.map ofU8).reverse)
    (hdmin : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData) :
    Between P sc { F.mode with scriptIdx := W64 1 } { F.extra with saved := x }
      { s with altStack := [], opCount := 0 } BL items' := by
  obtain ⟨hidx0, htap, hsig, hBL, hctx, -, -⟩ := hrel.facts
  subst hBL hctx
  have hchecks := hrel.checks
  rw [hw] at hchecks
  have hb := bip16_of_checks hchecks hsig
  have hpk : P.pk ≠ [] := by
    intro h
    have := hrel.checks.bip16Eq
    rw [hb, h] at this
    simp [_root_.BtcLean.Script.isPayToScriptHash] at this
  have h1 : (sint.Z (W64 1)).toNat = 1 := rfl
  have hsk : skipIdx [P.sig, P.pk] 1 = 1 := by simp [skipIdx, hpk]
  unfold Between
  dsimp only
  rw [h1, hsk]
  refine ⟨by decide, by simp, by simp, fun h => absurd h (by simp), ?_⟩
  intro _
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
      ready := hrel.ready
      widx := fun h => by cases h
      tame := fun _ _ => tame_of_p2sh (by
        have := hrel.checks.bip16Eq
        rw [hb] at this
        simp only [Bool.true_eq, Bool.and_eq_true] at this
        exact this.2)
      tapVersion := fun h => absurd htap h }
    verdict := hver.trans (cont_sig_ok P s)
    stackSize := by omega
    budget := by norm_num
    scriptShort := by have := hchecks.pkSize; omega
    tokenizes := hchecks.pkParses
    flags := by simp [SpendParams.legacyCtx, SpendParams.flags, hrel.word]
    sigVersion := (sigVersion_base_of_idx { F.mode with scriptIdx := W64 ((1 : Nat) : Int) }
      htap (by simp only [hrel.bip16, hb, ↓reduceIte]; decide)).symm
    dmin := hdmin
    checker := hchk
    saved := fun st0 h hb => by cases h; exact hsaved hb }

/-- **The end of the scriptPubKey under BIP16, with a recorded program.**
After the scriptPubKey left a true top and the redeem script (the top of the
saved stack `redeem :: rest`) parses, the state `Step` reaches (index 2,
`redeem` appended, the data stack `rest`) satisfies `Between`. -/
theorem between_pk_bip16_w (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s : ExecState)
    (BL : List (List UInt8)) (redeem : List UInt8) (rest : List (List UInt8))
    (ss : GoSlice) (x : GoSlice) (items : List (List w8)) {v : Nat} {p : List UInt8}
    (hrel : StageRel P (.pk (redeem :: rest)) F ctx BL (redeem :: rest) 0)
    (hw : P.wp = some (v, p))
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
  have hchecks := hrel.checks
  have hc' := hchecks
  rw [hw, hb] at hc'
  obtain ⟨redeem', hst, hwr, -⟩ := nested_of_checks (sc := P.sc) hc' h0
  simp only [List.cons.injEq] at hst
  obtain ⟨rfl, rfl⟩ := hst
  have hfits := runScript_sig_fits hchecks.sigSize h0
  have hrl : redeem.length ≤ 520 := hfits redeem (by simp)
  have hrl4 := Setup.length_of_witnessProgram? hwr
  have hver' : P.verdict = (Stage.redeem [redeem]).cont P
      (run (P.legacyCtx redeem) redeem (ExecState.initial [] 0)) :=
    hver.trans (cont_pk_bip16 P hb redeem [] s htop htok)
  have h2 : (sint.Z (W64 2)).toNat = 2 := rfl
  have hr : redeem ≠ [] := by intro h; rw [h] at hrl4; simp at hrl4
  have hsk : skipIdx [P.sig, P.pk, redeem] 2 = 2 := by simp [skipIdx, hr]
  unfold Between
  dsimp only
  rw [h2]
  simp only [List.cons_append, List.nil_append]
  rw [hsk]
  refine ⟨by decide, by simp, by simp, fun h => absurd h (by simp), ?_⟩
  intro _
  refine ⟨.redeem [redeem], P.legacyCtx redeem, redeem, [], 0, ?_⟩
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
      facts := ⟨rfl, htap, hb, ⟨redeem, [], rfl, rfl, rfl, rfl⟩, rfl, h0⟩
      ready := hrel.ready
      widx := fun h => by cases h
      tame := fun _ _ => tame_of_pushOnly (isPushOnly_of_witnessProgram hwr)
      tapVersion := fun h => absurd htap h }
    verdict := hver'
    stackSize := by simp
    budget := by norm_num
    scriptShort := by omega
    tokenizes := htok
    flags := by simp [SpendParams.legacyCtx, SpendParams.flags, hrel.word]
    sigVersion := (sigVersion_base_of_idx { F.mode with scriptIdx := W64 ((2 : Nat) : Int) }
      htap (by simp only [hrel.bip16, hb, ↓reduceIte]; decide)).symm
    dmin := hdmin
    checker := hchk
    saved := fun st0 h _ => by cases h }

/-- Without a taproot context, a mode whose version 0 program is active and
whose index is the witness script's runs under witness v0. -/
theorem sigVersion_witnessV0 (m : EngineMode) (htap : m.taprootCtx = null)
    (h : m.witnessActive (W64 0) ∧ m.scriptIdx = (if m.bip16 then W64 3 else W64 2)) :
    m.sigVersion = .witnessV0 := by
  simp only [EngineMode.sigVersion, htap, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ite_eq_left h

/-- **After `verifyWitnessProgram` runs a witness script.** With the engine
moved to the witness script `scripts[k]` (the last, index 2 for a native
program, 3 for a nested one, under witness v0; any index with a new taproot
context not marked to succeed, under tapscript), the state holding the
script's stack with the alt stack, conditions and counter cleared (and under
tapscript the budget `w` and no code separator), and the verdict being the
implicit clean-stack check of the script's run, the state satisfies
`Between`: the next stage is the witness stage, or for an empty script the
final check is the verdict. -/
theorem between_witness_run (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (stage0 : Stage) (ctx0 : Context)
    (BL0 stI0 : List (List UInt8)) (wI0 : Int) (hrel : StageRel P stage0 F ctx0 BL0 stI0 wI0)
    (hdmin : F.mode.dstackMinimal = hasFlagBit F.mode.flags flagMinimalData)
    {v : Nat} {p : List UInt8} (hw : P.wp = some (v, p))
    (t : Loc) (ex : ExtrasState) (s : ExecState) (BL : List (List UInt8))
    (items : List (List w8)) (k : Nat) (script : List UInt8) (st : List (List UInt8))
    (sv : SigVersion) (chk : SignatureChecker) (w : Int)
    (hBL : BL.length = k + 1) (hk : BL[k]? = some script) (hk4 : k < 4)
    (hs : s.stack = st ∧ s.altStack = [] ∧ s.conditions = [] ∧ s.opCount = 0)
    (htapS : t ≠ null → s.validationWeight = w ∧ s.codeSeparator = none)
    (hmode : (sv = .witnessV0 ∧ t = null ∧ v = 0 ∧ k = (if P.bip16 then 3 else 2)) ∨
      (sv = .tapscript ∧ t ≠ null ∧ ex.mustSucceed = false))
    (hver : P.verdict =
      finishClean (run ⟨P.flags, sv, chk, script⟩ script (ExecState.initial st w)))
    (hst : st.length + 4 ≤ 2 ^ 30) (hwt : -2 ^ 31 + 50 ≤ w) (hshort : script.length < 2 ^ 31)
    (htok : (Token.tokenize script).isSome = true) (hchk : extrasChecker sc ex chk)
    (hkb : k = if P.bip16 then 3 else 2) (htv : t ≠ null → F.mode.witnessVersion = W64 1)
    (hready : P.wp ≠ none → ex.sig.hashCache ≠ null ∧
      ∀ o, P.sc.spentOutputs[P.sc.index]? = some o →
        ex.prevOutEntries[P.sc.index]? = some (some o)) :
    Between P sc { F.mode with scriptIdx := W64 (k : Int), taprootCtx := t } ex s BL items := by
  have hkZ : sint.Z (W64 (k : Int)) = k := sint_W64_small k (by omega)
  have hkz : (sint.Z (W64 (k : Int))).toNat = k := by rw [hkZ]; simp
  have hwm := hrel.witness
  rw [hw] at hwm
  obtain ⟨hwv, -, hwpn⟩ := hwm
  have hone : ∀ m : EngineMode, m.taprootCtx = t → m.witnessProgram = F.mode.witnessProgram →
      m.witnessVersion = F.mode.witnessVersion →
      (m.taprootCtx ≠ null ∧ ex.mustSucceed = false) ∨
        (m.taprootCtx = null ∧ m.witnessActive (W64 0)) := by
    intro m h1 h2 h3
    rcases hmode with ⟨-, ht, hv0, -⟩ | ⟨-, ht, hm⟩
    · refine Or.inr ⟨h1.trans ht, ?_, ?_⟩
      · rw [h2]; exact hwpn
      · rw [h3, hwv, hv0]; rfl
    · exact Or.inl ⟨h1 ▸ ht, hm⟩
  unfold Between
  dsimp only
  rw [hkz]
  by_cases he : script = []
  · subst he
    have hsk : skipIdx BL k = k + 1 := by simp [skipIdx, hk]
    rw [hsk]
    refine ⟨by omega, by omega, by omega, ?_, fun h => absurd h (by omega)⟩
    intro _
    refine ⟨?_, by rw [hs.1]; omega⟩
    rw [hver, finishClean_initial, hs.1,
      checkErrorB_one { F.mode with scriptIdx := W64 ((k + 1 : Nat) : Int), taprootCtx := t } _ _ _
        (hone _ rfl rfl rfl)
        (by rw [hBL, sint_W64_small _ (by omega)]; omega)]
    rcases st with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  · have hsk : skipIdx BL k = k := by simp [skipIdx, hk, he]
    rw [hsk]
    refine ⟨by omega, by omega, by omega, fun h => absurd h (by omega), ?_⟩
    intro _
    have hsv : sv = (nextFrame { F.mode with scriptIdx := W64 (k : Int), taprootCtx := t } ex k
        script).mode.sigVersion := by
      rcases hmode with ⟨hsv, ht, hv0, hkb⟩ | ⟨hsv, ht, -⟩
      · subst hsv ht
        have hc : ({ F.mode with scriptIdx := W64 (k : Int), taprootCtx := null } :
            EngineMode).witnessActive (W64 0) ∧
            W64 (k : Int) = (if F.mode.bip16 then W64 3 else W64 2) := by
          refine ⟨⟨hwpn, by simp only; rw [hwv, hv0]; rfl⟩, ?_⟩
          rw [hrel.bip16]
          cases hb : P.bip16 <;> simp only [hb] at hkb <;> subst hkb <;> rfl
        exact (sigVersion_witnessV0 _ rfl hc).symm
      · simp [nextFrame, EngineMode.sigVersion, ht, hsv]
    refine ⟨.witness, ⟨P.flags, sv, chk, script⟩, script, st, w, ?_⟩
    exact {
      scriptAt := hk
      ctxScript := rfl
      nonempty := he
      stack := hs.1
      alt := hs.2.1
      cond := hs.2.2.1
      ops := hs.2.2.2
      weight := fun h => (htapS h).1
      codeSep := fun h => (htapS h).2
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
        wpNone := fun h => by rw [hw] at h; cases h
        facts := by
          refine ⟨by simp only [nextFrame]; rw [hkz]; omega, by simp only [nextFrame]; omega,
            by simp only [nextFrame]; omega, ?_, ?_⟩
          · rcases hmode with ⟨hsv, -⟩ | ⟨hsv, -⟩ <;> rw [hsv] <;> simp
          · intro ht
            rcases hmode with ⟨-, ht', -⟩ | ⟨-, -, hm⟩
            · exact absurd ht' ht
            · exact hm
        ready := hready
        widx := fun _ => by
          simp only [nextFrame]
          rw [hkb, hrel.bip16]
          cases P.bip16 <;> rfl
        tame := fun _ h => absurd rfl h
        tapVersion := htv }
      verdict := hver
      stackSize := hst
      budget := hwt
      scriptShort := hshort
      tokenizes := htok
      flags := by simp [SpendParams.flags, hrel.word]
      sigVersion := hsv
      dmin := hdmin
      checker := hchk
      saved := fun st0 h _ => by cases h }

/-- **The end of a witness script.** In the witness stage (whose signature
version is not the base one), after the script ran to `s` with the verdict
being the implicit clean-stack check of `s`, the index advanced past the
script satisfies `Between`: the final check is the verdict. -/
theorem between_witness_end (P : SpendParams) (sc : SpendContext)
    (F : EngineFrame TokenizerState ExtrasState) (ctx : Context) (s s' : ExecState)
    (BL stInit : List (List UInt8)) (wInit : Int) (items : List (List w8))
    (hrel : StageRel P .witness F ctx BL stInit wInit) (hsv : F.mode.sigVersion ≠ .base)
    (hver : P.verdict = finishClean (.ok s))
    (hst : s'.stack = s.stack) (hsz : s.stack.length < 2 ^ 31) :
    Between P sc
      { F.mode with scriptIdx := W64 (((sint.Z F.mode.scriptIdx).toNat + 1 : Nat) : Int) }
      F.extra s' BL items := by
  obtain ⟨hlen, h0, h4, -, hmust⟩ := hrel.facts
  generalize hk : (sint.Z F.mode.scriptIdx).toNat = k at hlen ⊢
  have hk4 : k < 4 := by omega
  have hkz : (sint.Z (W64 ((k + 1 : Nat) : Int))).toNat = k + 1 := by
    rw [sint_W64_small _ (by omega)]; simp
  have hsk : skipIdx BL (k + 1) = k + 1 := by
    simp [skipIdx, List.getElem?_eq_none (show BL.length ≤ k + 1 by omega)]
  unfold Between
  dsimp only
  rw [hkz, hsk]
  refine ⟨by rw [sint_W64_small _ (by omega)]; omega, by omega, by omega, ?_,
    fun h => absurd h (by omega)⟩
  intro _
  refine ⟨?_, by rw [hst]; exact hsz⟩
  have hone : (F.mode.taprootCtx ≠ null ∧ F.extra.mustSucceed = false) ∨
      (F.mode.taprootCtx = null ∧ F.mode.witnessActive (W64 0)) := by
    by_cases ht : F.mode.taprootCtx = null
    · refine Or.inr ⟨ht, ?_⟩
      unfold EngineMode.sigVersion at hsv
      simp only [ht, ne_eq, not_true_eq_false, ↓reduceIte] at hsv
      by_contra hc
      exact hsv (ite_eq_right (fun h => hc h.1))
    · exact Or.inl ⟨ht, hmust ht⟩
  rw [hver, hst, checkErrorB_one { F.mode with scriptIdx := W64 ((k + 1 : Nat) : Int) } _ _ _
    hone (by rw [← hlen, sint_W64_small _ (by omega)]; omega)]
  simp only [finishClean]
  rcases s.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

/-- After an `accept` (no taproot context, version 1), the final check on the
stack the program script left is whether the program reads as true. -/
theorem done_accept_top (m : EngineMode) (n : w64) (must : Bool) (p x : List UInt8)
    (htap : m.taprootCtx = null) (hv : m.witnessVersion = W64 1)
    (hcl : hasFlagBit m.flags flagCleanStack = false) (hidx : ¬ sint.Z m.scriptIdx < sint.Z n) :
    checkErrorB m n must true [p, x] = castToBool p := by
  rw [checkErrorB_top m n must [p, x] htap
    (fun h => absurd (hv.symm.trans h.2) (by decide)) hcl hidx]
  simp [topTrue]

/-- After an `accept` (no taproot context, version 1), the final check on the
stack the program script left is `true`. -/
theorem done_accept (m : EngineMode) (n : w64) (must : Bool) (p x : List UInt8)
    (htap : m.taprootCtx = null) (hv : m.witnessVersion = W64 1)
    (hcl : hasFlagBit m.flags flagCleanStack = false) (hidx : ¬ sint.Z m.scriptIdx < sint.Z n)
    (hp : castToBool p = true) :
    checkErrorB m n must true [p, x] = true := by
  rw [checkErrorB_top m n must [p, x] htap
    (fun h => absurd (hv.symm.trans h.2) (by decide)) hcl hidx]
  simp [topTrue, hp]

/-- After a `keepBottom` (no taproot context, a version other than 0), the
final check on the one true element left is `true`. -/
theorem done_keepBottom (m : EngineMode) (n : w64) (must : Bool) (b : List UInt8)
    (htap : m.taprootCtx = null) (hv : m.witnessVersion ≠ W64 0)
    (hcl : hasFlagBit m.flags flagCleanStack = false) (hidx : ¬ sint.Z m.scriptIdx < sint.Z n)
    (hb : castToBool b = true) :
    checkErrorB m n must true [b] = true := by
  rw [checkErrorB_top m n must [b] htap (fun h => hv h.2) hcl hidx]
  simp [topTrue, hb]

/-- After a `succeed` (a taproot context marked to succeed), the final check
is `true`. -/
theorem done_succeed (m : EngineMode) (n : w64) (st : List (List UInt8))
    (htap : m.taprootCtx ≠ null) : checkErrorB m n true true st = true :=
  checkErrorB_must m n true st htap

end Exec
end TxscriptEngine
end Perennial
