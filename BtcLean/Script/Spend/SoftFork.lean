import BtcLean.Script.Interpreter.SoftFork
import BtcLean.Script.Spend.PolicyOff
import Mathlib.Tactic.Tauto

/-!
  # Every flag only adds failures, for whole spends

  Bitcoin Core designs its script verification flags so that "the set of
  acceptable scripts under flags (A | B) is a subset of the acceptable
  scripts under flag (A)" (`src/script/interpreter.h:40-44`, v28.0). This
  module proves it for the spend verdict, given Core's own assertions on the
  flag combination (`interpreter.cpp:2056-2060, 2066-2070`): if a spend
  verifies under a flag set, it verifies under every smaller one that has
  the same consensus flags or in which WITNESS implies P2SH and CLEANSTACK
  implies P2SH and WITNESS. Without the assertion the statement is false:
  turning P2SH on next to WITNESS can let a P2SH-wrapped witness spend pass
  that failed with `WITNESS_UNEXPECTED`, which is why Core asserts it.

  For a policy flag this is the fact that relay policy is stricter than
  consensus; for the consensus flags it is the soft-fork property, which
  also reduces Core's `script_assets_test` rule over all 64 consensus flag
  combinations to its two extreme combinations (`Tests/ScriptSpend`).

  Checked claims:
  * `verifyScriptWith_mono`, `scriptCheckWith_mono`: a spend, or an input
    of a transaction, that passes under a flag set passes under every
    smaller flag set with the same consensus flags or satisfying Core's
    assertions.
  * `verifyScript_of_verifyScriptWith`, `scriptCheck_of_scriptCheckWith`:
    whatever passes under policy passes under consensus.
  * `verifyScriptWith_of_insert`: turning one policy flag on can only turn
    an accept into a reject.
  * `verifyScript_mono`, `scriptCheck_mono`: the consensus rule is monotone
    in the consensus flags wherever WITNESS implies P2SH.
-/

namespace BtcLean.Script

open Interpreter

/-- A witness script that succeeds under a flag set succeeds under every
smaller one. -/
theorem executeWitnessScriptWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)}
    (h : executeWitnessScriptWith q flags' sigVersion checker validationWeight script stack =
      .ok ()) :
    executeWitnessScriptWith p flags sigVersion checker validationWeight script stack = .ok () := by
  have hd := hle .discourageOpSuccess
  simp only [VerifyFlags.has] at hd
  unfold executeWitnessScriptWith at h ⊢
  split_ifs at h ⊢ <;>
    first
    | exact h
    | (cases he : evalWith q flags' sigVersion checker validationWeight script stack with
       | error e => simp [he] at h
       | ok final => rw [evalWith_mono hle he]; rw [he] at h; exact h)
    | simp_all

/-- A Taproot spend that succeeds under a flag set succeeds under every smaller
one. -/
theorem verifyTaprootWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {ctx : SpendContext}
    {witness : List (List UInt8)} {program : List UInt8}
    (h : verifyTaprootWith q flags' ctx witness program = .ok ()) :
    verifyTaprootWith p flags ctx witness program = .ok () := by
  have hd := hle .discourageUpgradableTaprootVersion
  simp only [VerifyFlags.has] at hd
  unfold verifyTaprootWith at h ⊢
  split at h
  · exact h
  · exact h
  · split at h
    · exact h
    · split_ifs at h ⊢ <;> first | exact h | exact executeWitnessScriptWith_mono hle h | simp_all

/-- A witness program spend that succeeds under a flag set succeeds under every
smaller one (with TAPROOT off a Taproot output succeeds outright). -/
theorem verifyWitnessProgramWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {ctx : SpendContext}
    {witness : List (List UInt8)} {version : Nat} {program : List UInt8} {isP2sh : Bool}
    (h : verifyWitnessProgramWith q flags' ctx witness version program isP2sh = .ok ()) :
    verifyWitnessProgramWith p flags ctx witness version program isP2sh = .ok () := by
  have hd := hle .discourageUpgradableWitnessProgram; have ht := hle .taproot
  simp only [VerifyFlags.has] at hd ht
  unfold verifyWitnessProgramWith at h ⊢
  split_ifs at h ⊢ <;>
    first
    | exact h
    | exact executeWitnessScriptWith_mono hle h
    | exact verifyTaprootWith_mono hle h
    | simp_all
    | (split at h
       · exact h
       · rename_i script hs
         try rw [hs]
         split_ifs at h ⊢
         exact executeWitnessScriptWith_mono hle h)

/-- The legacy step that succeeds under a flag set succeeds, with the same
stacks, under every smaller one. -/
theorem verifyLegacyStacksWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {checker : SignatureChecker}
    {scriptSig scriptPubKey : List UInt8} {r : List (List UInt8) × List (List UInt8)}
    (h : verifyLegacyStacksWith q flags' checker scriptSig scriptPubKey = .ok r) :
    verifyLegacyStacksWith p flags checker scriptSig scriptPubKey = .ok r := by
  unfold verifyLegacyStacksWith at h ⊢
  cases h1 : evalWith q flags' .base checker 0 scriptSig [] with
  | error e => simp [h1] at h
  | ok stack =>
    rw [h1] at h
    rw [evalWith_mono hle h1]
    simp only at h ⊢
    cases h2 : evalWith q flags' .base checker 0 scriptPubKey stack with
    | error e => simp [h2] at h
    | ok final => rw [h2] at h; rw [evalWith_mono hle h2]; exact h

/-- The P2SH step that succeeds under a flag set succeeds under every smaller
one, with the same result when both sets agree on WITNESS. -/
theorem verifyPayToScriptHashWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {ctx : SpendContext}
    {scriptSig : List UInt8} {witness stack : List (List UInt8)} {r' : Bool × Nat}
    (h : verifyPayToScriptHashWith q flags' ctx scriptSig witness stack = .ok r') :
    ∃ r, verifyPayToScriptHashWith p flags ctx scriptSig witness stack = .ok r ∧
      (flags.witness = flags'.witness → r = r') := by
  have hw := hle .witness
  simp only [VerifyFlags.has] at hw
  unfold verifyPayToScriptHashWith at h ⊢
  by_cases hpush : isPushOnly scriptSig = true
  · simp only [hpush, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
    rcases stack with _ | ⟨redeemScript, rest⟩
    · cases h
    · simp only at h ⊢
      cases h1 : evalWith q flags' .base (ctx.signatureChecker none none) 0 redeemScript rest with
      | error e => simp [h1] at h
      | ok final =>
        rw [h1] at h
        rw [evalWith_mono hle h1]
        rcases final with _ | ⟨top, final⟩
        · cases h
        · by_cases htop : castToBool top = true
          · simp only [htop, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
            rcases hprog : witnessProgram? redeemScript with _ | ⟨v, prog⟩
            · simp only [hprog] at h ⊢
              cases hwit : flags.witness <;> cases hwit' : flags'.witness <;>
                simp only [hwit'] at h <;> cases h <;> exact ⟨_, rfl, fun _ => rfl⟩
            · simp only [hprog] at h ⊢
              cases hwit : flags.witness
              · refine ⟨_, rfl, fun hweq => ?_⟩
                simp only [← hweq] at h
                cases h
                rfl
              · have hwit' := hw hwit
                simp only [hwit'] at h
                by_cases hm : scriptSig = pushEncoding redeemScript
                · simp only [hm, ne_eq, not_true_eq_false, ite_false] at h ⊢
                  cases hv : verifyWitnessProgramWith q flags' ctx witness v prog true with
                  | error e => rw [hv] at h; cases h
                  | ok u =>
                    rw [hv] at h
                    cases h
                    refine ⟨_, ?_, fun _ => rfl⟩
                    rw [verifyWitnessProgramWith_mono hle hv]
                    rfl
                · simp [hm] at h
          · simp [htop] at h
  · simp [hpush] at h

/-- The bare witness step that succeeds under a flag set succeeds under every
smaller one, with the same result when both sets agree on WITNESS. -/
theorem verifyBareWitnessWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)} {b' : Bool}
    (h : verifyBareWitnessWith q flags' ctx scriptSig scriptPubKey witness = .ok b') :
    ∃ b, verifyBareWitnessWith p flags ctx scriptSig scriptPubKey witness = .ok b ∧
      (flags.witness = flags'.witness → b = b') := by
  have hw := hle .witness
  simp only [VerifyFlags.has] at hw
  unfold verifyBareWitnessWith at h ⊢
  rcases hprog : witnessProgram? scriptPubKey with _ | ⟨v, prog⟩ <;> simp only [hprog] at h ⊢
  · cases hwit : flags.witness <;> cases hwit' : flags'.witness <;>
      simp only [hwit'] at h <;> cases h <;> exact ⟨_, rfl, fun _ => rfl⟩
  · cases hwit : flags.witness
    · refine ⟨_, rfl, fun hweq => ?_⟩
      simp only [← hweq] at h
      cases h
      rfl
    · simp only [hw hwit] at h
      by_cases hs : scriptSig = []
      · simp only [hs, ne_eq, not_true_eq_false, ite_false] at h ⊢
        cases hv : verifyWitnessProgramWith q flags' ctx witness v prog false with
        | error e => rw [hv] at h; cases h
        | ok u =>
          rw [hv] at h
          cases h
          exact ⟨_, by rw [verifyWitnessProgramWith_mono hle hv]; rfl, fun _ => rfl⟩
      · simp [hs] at h

/-- The P2SH step (or its absence) that succeeds under a flag set succeeds under
every smaller one, with the same result when both sets agree on P2SH and
WITNESS and the bare witness steps agree. -/
theorem verifyPayToScriptHashStepWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} {witness stack final : List (List UInt8)}
    {b b' : Bool} {r' : Bool × Nat}
    (h : verifyPayToScriptHashStepWith q flags' ctx scriptSig scriptPubKey witness stack final b' =
      .ok r') :
    ∃ r, verifyPayToScriptHashStepWith p flags ctx scriptSig scriptPubKey witness stack final b =
      .ok r ∧ (flags.p2sh = flags'.p2sh → flags.witness = flags'.witness → b = b' → r = r') := by
  have hp := hle .p2sh
  simp only [VerifyFlags.has] at hp
  unfold verifyPayToScriptHashStepWith at h ⊢
  by_cases hs : isPayToScriptHash scriptPubKey = true
  · cases hc : flags.p2sh
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, fun hpeq _ _ => ?_⟩
      simp only [← hpeq, Bool.false_and, Bool.false_eq_true, ite_false] at h
      cases h
      simp_all
    · simp only [hp hc, hs, Bool.and_self, ite_true] at h
      simp only [Bool.true_and, hs, ite_true]
      obtain ⟨r, hr, heq⟩ := verifyPayToScriptHashWith_mono hle h
      exact ⟨r, hr, fun _ hweq _ => heq hweq⟩
  · simp only [hs, Bool.and_false, Bool.false_eq_true, ite_false] at h ⊢
    cases h
    refine ⟨_, rfl, fun _ _ hbeq => ?_⟩
    rw [hbeq]

/-- The final checks that pass under a flag set pass, on the same values, under
every smaller one. -/
theorem verifyFinalChecksWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩) {witness : List (List UInt8)}
    {b p2 : Bool} {size : Nat}
    (h : verifyFinalChecksWith q flags' witness b p2 size = .ok ()) :
    verifyFinalChecksWith p flags witness b p2 size = .ok () := by
  have hc := hle .cleanStack; have hw := hle .witness
  simp only [VerifyFlags.has] at hc hw
  unfold verifyFinalChecksWith at h ⊢
  exact guard_mono (by simp only [Bool.and_eq_true]; tauto)
    (guard_mono (by simp only [Bool.and_eq_true]; tauto) id) h

/-- With CLEANSTACK and WITNESS off the final checks always pass. -/
theorem verifyFinalChecksWith_of_off {p : PolicyFlags} {flags : Flags}
    (hc : p.cleanStack = false) (hw : flags.witness = false) {witness : List (List UInt8)}
    {b p2 : Bool} {size : Nat} : verifyFinalChecksWith p flags witness b p2 size = .ok () := by
  simp [verifyFinalChecksWith, hc, hw]

/-- Every flag only adds failures: a spend that verifies under a flag set
verifies under every smaller one that either has the same consensus flags or
satisfies Core's flag assertions (WITNESS needs P2SH, CLEANSTACK needs P2SH and
WITNESS). -/
theorem verifyScriptWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩)
    (hvalid : flags = flags' ∨ (⟨flags, p⟩ : VerifyFlags).ValidCombination)
    {ctx : SpendContext} {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : verifyScriptWith q flags' ctx scriptSig scriptPubKey witness = .ok ()) :
    verifyScriptWith p flags ctx scriptSig scriptPubKey witness = .ok () := by
  have hsp := hle .sigPushOnly; have hw := hle .witness; have hp := hle .p2sh
  simp only [VerifyFlags.has] at hsp hw hp
  unfold verifyScriptWith at h ⊢
  refine guard_mono (by simp only [Bool.and_eq_true]; tauto) (fun h => ?_) h
  obtain ⟨⟨stack, final⟩, hL, h⟩ := bind_eq_ok.mp h
  rw [verifyLegacyStacksWith_mono hle hL]
  simp only [bind, Except.bind] at h ⊢
  obtain ⟨b', hb', h⟩ := bind_eq_ok.mp h
  obtain ⟨b, hb, hbeq⟩ := verifyBareWitnessWith_mono hle hb'
  rw [hb]
  simp only
  obtain ⟨⟨p2', size'⟩, hs', h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨p2, size⟩, hs, hseq⟩ := verifyPayToScriptHashStepWith_mono (b := b) hle hs'
  rw [hs]
  simp only at h ⊢
  by_cases hweq : flags.witness = flags'.witness
  · by_cases hpeq : flags.p2sh = flags'.p2sh
    · have hb := hbeq hweq
      subst hb
      have := hseq hpeq hweq rfl
      cases this
      exact verifyFinalChecksWith_mono hle h
    · -- P2SH turned on in the stronger set only.
      have hp0 : flags.p2sh = false := by cases hc : flags.p2sh <;> simp_all
      rcases hvalid with rfl | ⟨hv1, hv2⟩
      · exact absurd rfl hpeq
      · have hw0 : flags.witness = false := by cases hc : flags.witness <;> simp_all
        have hc0 : p.cleanStack = false := by cases hc : p.cleanStack <;> simp_all
        exact verifyFinalChecksWith_of_off hc0 hw0
  · -- WITNESS turned on in the stronger set only.
    have hw0 : flags.witness = false := by cases hc : flags.witness <;> simp_all
    rcases hvalid with rfl | ⟨hv1, hv2⟩
    · exact absurd rfl hweq
    · have hc0 : p.cleanStack = false := by cases hc : p.cleanStack <;> simp_all
      exact verifyFinalChecksWith_of_off hc0 hw0

/-- An input that passes the script judgment under a flag set passes it under
every smaller one with the same consensus flags or satisfying Core's flag
assertions. -/
theorem scriptCheckWith_mono {p q : PolicyFlags} {flags flags' : Flags}
    (hle : (⟨flags, p⟩ : VerifyFlags) ≤ ⟨flags', q⟩)
    (hvalid : flags = flags' ∨ (⟨flags, p⟩ : VerifyFlags).ValidCombination)
    {coins : List Coin} {i : Nat} {tx : Tx} (h : scriptCheckWith q flags' coins i tx = true) :
    scriptCheckWith p flags coins i tx = true := by
  unfold scriptCheckWith at h ⊢
  split_ifs at h ⊢
  split at h
  · rename_i input coin hi hc
    try simp only [hi, hc]
    unfold spendVerdict at h ⊢
    split at h
    · rename_i hv
      rw [verifyScriptWith_mono hle hvalid hv]
    · cases h
  · cases h

/-- A spend that verifies under any policy flags verifies under the consensus
rule `verifyScript`. -/
theorem verifyScript_of_verifyScriptWith {p : PolicyFlags} {flags : Flags} {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : verifyScriptWith p flags ctx scriptSig scriptPubKey witness = .ok ()) :
    verifyScript flags ctx scriptSig scriptPubKey witness = .ok () := by
  rw [← verifyScriptWith_none]
  exact verifyScriptWith_mono (VerifyFlags.ofConsensus_le flags p) (.inl rfl) h

/-- An input that passes the script judgment under any policy flags passes the
consensus judgment `scriptCheck`. -/
theorem scriptCheck_of_scriptCheckWith {p : PolicyFlags} {flags : Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} (h : scriptCheckWith p flags coins i tx = true) :
    scriptCheck flags coins i tx = true := by
  rw [← scriptCheckWith_none]
  exact scriptCheckWith_mono (VerifyFlags.ofConsensus_le flags p) (.inl rfl) h

/-- The consensus rule is monotone in its flags: a spend that verifies under a
set of consensus flags verifies under every smaller set in which WITNESS
implies P2SH. -/
theorem verifyScript_mono {flags flags' : Flags}
    (hle : VerifyFlags.ofConsensus flags ≤ VerifyFlags.ofConsensus flags')
    (hvalid : flags.witness = true → flags.p2sh = true) {ctx : SpendContext}
    {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    (h : verifyScript flags' ctx scriptSig scriptPubKey witness = .ok ()) :
    verifyScript flags ctx scriptSig scriptPubKey witness = .ok () := by
  rw [← verifyScriptWith_none] at h ⊢
  exact verifyScriptWith_mono hle (.inr ⟨hvalid, fun h => by cases h⟩) h

/-- The consensus judgment is monotone in its flags: an input that passes under
a set of consensus flags passes under every smaller set in which WITNESS
implies P2SH. -/
theorem scriptCheck_mono {flags flags' : Flags}
    (hle : VerifyFlags.ofConsensus flags ≤ VerifyFlags.ofConsensus flags')
    (hvalid : flags.witness = true → flags.p2sh = true) {coins : List Coin} {i : Nat} {tx : Tx}
    (h : scriptCheck flags' coins i tx = true) : scriptCheck flags coins i tx = true := by
  rw [← scriptCheckWith_none] at h ⊢
  exact scriptCheckWith_mono hle (.inr ⟨hvalid, fun h => by cases h⟩) h

/-- Turning one policy flag on can only turn an accept into a reject: if a
spend verifies with the policy flag `f` on, it verifies with the flags as
they were. -/
theorem verifyScriptWith_of_insert {v : VerifyFlags} {f : VerifyFlag}
    (hf : f.isConsensus = false) {ctx : SpendContext} {scriptSig scriptPubKey : List UInt8}
    {witness : List (List UInt8)}
    (h : verifyScriptWith (v.insert f).policy (v.insert f).consensus ctx scriptSig scriptPubKey
      witness = .ok ()) :
    verifyScriptWith v.policy v.consensus ctx scriptSig scriptPubKey witness = .ok () :=
  verifyScriptWith_mono (VerifyFlags.le_insert v f)
    (.inl (VerifyFlags.insert_consensus hf v).symm) h

end BtcLean.Script
