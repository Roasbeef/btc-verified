import BtcLean.Script.Interpreter.PolicyOff
import BtcLean.Script.Spend.PolicyScriptCheck

/-!
  # With every policy flag off, the spend verdict is the consensus rule

  `verifyScriptWith .none` is `verifyScript` and `scriptCheckWith .none` is
  `scriptCheck`, for every consensus flag set: modelling the policy flags
  leaves the consensus rule unchanged.

  Checked claims:
  * `executeWitnessScriptWith_none`, `verifyTaprootWith_none`,
    `verifyWitnessProgramWith_none`: the witness spend modes.
  * `verifyLegacyStacksWith_none`, `verifyPayToScriptHashWith_none`: the
    legacy and P2SH steps, forgetting the final stack they also return.
  * `verifyScriptWith_none`: `VerifyScript`.
  * `scriptCheckWith_none`: the script judgment.
-/

namespace BtcLean.Script

/-- With every policy flag off, `ExecuteWitnessScript` is the consensus one. -/
theorem executeWitnessScriptWith_none (flags : Flags) (sigVersion : SigVersion)
    (checker : SignatureChecker) (validationWeight : Int) (script : List UInt8)
    (stack : List (List UInt8)) :
    executeWitnessScriptWith .none flags sigVersion checker validationWeight script stack =
      executeWitnessScript flags sigVersion checker validationWeight script stack := by
  simp only [executeWitnessScriptWith, executeWitnessScript, evalWith_none]
  rfl

/-- With every policy flag off, a Taproot spend is the consensus one. -/
theorem verifyTaprootWith_none (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (program : List UInt8) :
    verifyTaprootWith .none flags ctx witness program =
      verifyTaproot flags ctx witness program := by
  simp only [verifyTaprootWith, verifyTaproot, executeWitnessScriptWith_none]
  rfl

/-- With every policy flag off, `VerifyWitnessProgram` is the consensus one. -/
theorem verifyWitnessProgramWith_none (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (version : Nat) (program : List UInt8) (isP2sh : Bool) :
    verifyWitnessProgramWith .none flags ctx witness version program isP2sh =
      verifyWitnessProgram flags ctx witness version program isP2sh := by
  simp only [verifyWitnessProgramWith, verifyWitnessProgram, executeWitnessScriptWith_none,
    verifyTaprootWith_none]
  rfl

/-- With every policy flag off, the legacy step returns the consensus
result, together with the final stack. -/
theorem verifyLegacyStacksWith_none (flags : Flags) (checker : SignatureChecker)
    (scriptSig scriptPubKey : List UInt8) :
    (verifyLegacyStacksWith .none flags checker scriptSig scriptPubKey).map Prod.fst =
      verifyLegacyStacks flags checker scriptSig scriptPubKey := by
  unfold verifyLegacyStacksWith verifyLegacyStacks
  simp only [evalWith_none]
  cases h1 : eval flags .base checker 0 scriptSig [] with
  | error e => rfl
  | ok stack =>
    simp only
    cases h2 : eval flags .base checker 0 scriptPubKey stack with
    | error e => rfl
    | ok final =>
      rcases final with _ | ⟨top, rest⟩
      · rfl
      · by_cases h : castToBool top <;> simp [h, Except.map]

/-- With every policy flag off, the P2SH step returns the consensus result,
together with the final stack size. -/
theorem verifyPayToScriptHashWith_none (flags : Flags) (ctx : SpendContext)
    (scriptSig : List UInt8) (witness stack : List (List UInt8)) :
    (verifyPayToScriptHashWith .none flags ctx scriptSig witness stack).map Prod.fst =
      verifyPayToScriptHash flags ctx scriptSig witness stack := by
  unfold verifyPayToScriptHashWith verifyPayToScriptHash
  simp only [evalWith_none, verifyWitnessProgramWith_none]
  by_cases hpush : isPushOnly scriptSig = true
  · simp only [hpush, Bool.not_true, Bool.false_eq_true, ite_false]
    rcases stack with _ | ⟨redeemScript, rest⟩
    · rfl
    · simp only
      cases h1 : eval flags .base (ctx.signatureChecker none none) 0 redeemScript rest with
      | error e => rfl
      | ok final =>
        rcases final with _ | ⟨top, final⟩
        · rfl
        · by_cases htop : castToBool top = true
          · simp only [htop, Bool.not_true, Bool.false_eq_true, ite_false]
            rcases flags.witness with _ | _ <;>
              rcases witnessProgram? redeemScript with _ | ⟨version, program⟩
            all_goals try rfl
            by_cases hm : scriptSig = pushEncoding redeemScript
            · simp only [hm, ne_eq, not_true_eq_false, ite_false]
              cases verifyWitnessProgram flags ctx witness version program true <;> rfl
            · simp [hm, Except.map]
          · simp [htop, Except.map]
  · simp [hpush, Except.map]

/-- With every policy flag off, `verifyScriptWith` is `verifyScript`, the
consensus rule, for every consensus flag set, input and witness. -/
theorem verifyScriptWith_none (flags : Flags) (ctx : SpendContext)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) :
    verifyScriptWith .none flags ctx scriptSig scriptPubKey witness =
      verifyScript flags ctx scriptSig scriptPubKey witness := by
  unfold verifyScriptWith verifyScript verifyBareWitnessWith verifyPayToScriptHashStepWith
    verifyFinalChecksWith
  rw [← verifyLegacyStacksWith_none]
  simp only [verifyWitnessProgramWith_none, show PolicyFlags.none.sigPushOnly = false from rfl,
    show PolicyFlags.none.cleanStack = false from rfl, Bool.false_and, Bool.false_eq_true,
    ite_false]
  rcases verifyLegacyStacksWith .none flags (ctx.signatureChecker none none) scriptSig
    scriptPubKey with e | ⟨stack, final⟩
  · rfl
  · simp only [bind, Except.bind, Except.map]
    rw [← verifyPayToScriptHashWith_none]
    rcases verifyPayToScriptHashWith .none flags ctx scriptSig witness stack with e | ⟨b, n⟩ <;>
    cases flags.witness <;> rcases witnessProgram? scriptPubKey with _ | ⟨v, prog⟩ <;>
    cases flags.p2sh && isPayToScriptHash scriptPubKey <;> simp [Except.map] <;>
    by_cases hs : scriptSig = [] <;> simp [hs]

/-- With every policy flag off, `scriptCheckWith` is `scriptCheck`. -/
theorem scriptCheckWith_none (flags : Flags) : scriptCheckWith .none flags = scriptCheck flags := by
  funext coins i tx
  simp only [scriptCheckWith, scriptCheck, verifyScriptWith_none]
  rfl

end BtcLean.Script
