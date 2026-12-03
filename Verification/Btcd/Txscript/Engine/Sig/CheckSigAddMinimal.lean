import Txscript.Engine.Sig.CheckSigAdd
import Txscript.Engine.Sig.StackMinimal
import Txscript.Engine.Sig.EncodingMinimal
import Txscript.Engine.LiftMinimal

/-!
  # `OP_CHECKSIGADD` with MINIMALDATA on: the model against the rule

  `CheckSigAdd.lean` proves the Go-order model `checkSigAdd` equal in verdict
  and state to the rule under `PolicyOff` and `env.dstackMinimal = false`.
  Here the flag word may have its MINIMALDATA bit set (`SigPolicyOff`)
  and the data stack's minimal flag may be either value. The accumulator is
  read with `popInt env.dstackMinimal`, the rule reads it with
  `ScriptNum.read false 4`; a successful read under either flag is a
  successful plain read of the same value (`read_false_of_read`), after
  which both sides run the same steps, and a failed read makes the model
  fail. The proof is that of `checkSigAdd_agrees` with the read under the
  model's flag; the conclusion is the accept-only `AgreesStrict`.

  Checked claims:
  * `checkSigAdd_agrees_minimal`: the model agrees accept-only with the
    rule's `checkSigAdd` under `SigPolicyOff`, for either value of the
    data stack's minimal flag.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState SigVersion)
open _root_.BtcLean.Script.Interpreter (readNumber)

/-- With every policy bit but MINIMALDATA clear and either value of the data
stack's minimal flag, `opcodeCheckSigAdd` agrees accept-only with the rule's
`checkSigAdd`: a success of the model is the rule's success with the same
state, and a failure of the rule is a failure of the model, under the mode
correspondence and the checker link on every query. -/
private theorem checkSigAdd_agrees_minimal_of_sigLink (ops : SigOps) (env : SigEnv)
    (ctx : Context) (s : ExecState)
    (hpol : SigPolicyOff env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    AgreesStrict (checkSigAdd ops env s)
        (_root_.BtcLean.Script.Interpreter.checkSigAdd ctx s) := by
  have hdisc' : env.hasFlag 524288#32 = false := hpol _ (by decide)
  unfold _root_.BtcLean.Script.Interpreter.checkSigAdd
  by_cases htap : ctx.sigVersion = .tapscript
  · rw [htap] at hmode
    obtain ⟨_, _, h3⟩ := hmode
    simp only [htap, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨stk, a, c, o, p, cs, w⟩ := s
    simp only [checkSigAdd, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, popInt,
      checkTapscriptPubKeyEncoding, popByteArray, bind, Except.bind]
    match stk with
    | [] => simp [AgreesStrict]
    | [_] => simp [AgreesStrict]
    | [_, num] =>
      cases hr : _root_.BtcLean.Script.ScriptNum.read env.dstackMinimal 4 num <;>
        simp [hr, AgreesStrict]
    | pk :: num :: sig :: rest =>
      simp only [readNumber]
      cases hr : _root_.BtcLean.Script.ScriptNum.read env.dstackMinimal 4 num with
      | none => simp [AgreesStrict]
      | some n =>
        simp only [read_false_of_read hr]
        simp only [_root_.BtcLean.Script.Interpreter.checkSignature, htap]
        by_cases hs : sig = []
        · subst hs
          by_cases hp : pk = []
          · subst hp
            simp [AgreesStrict]
          · have hpl : pk.length ≠ 0 := by simpa using hp
            simp [hp, hpl, hdisc', AgreesStrict, pushInt, pushByteArray]
        · have hl : sig.length ≠ 0 := by simpa using hs
          have hie : sig.isEmpty = false := by simpa using hs
          simp only [hl, hie, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.true_and, tallySigOp]
          by_cases hw : w - 50 < 0
          · simp [hw, AgreesStrict]
          · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hp : pk = []
            · subst hp
              simp [AgreesStrict]
            · have hpl : pk.length ≠ 0 := by simpa using hp
              have hpe : pk.isEmpty = false := by simpa using hp
              simp only [hpl, hpe, ↓reduceIte, Bool.false_eq_true, newBaseTapscriptSigVerifier]
              by_cases h32 : pk.length = 32
              · have hsch := hlink.schnorr htap sig pk
                  (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                    ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩) hs h32
                simp only [h32, ↓reduceIte, decide_true, Bool.true_and]
                -- Only whether the rule's Schnorr check succeeds is compared.
                rcases hc : ctx.checker.checkSchnorr sig pk
                    (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                      ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩) with e | ⟨⟩ <;>
                  simp only [hc, Except.isOk, Except.toBool, SigOps.schnorrOutcome] at hsch ⊢
                all_goals
                  cases hpar : parseTaprootSigAndPubKey ops pk sig with
                  | error e => simp [hpar, AgreesStrict, bind, Except.bind] at hsch ⊢
                  | ok r =>
                    obtain ⟨body, ht⟩ := r
                    have hpos : SigEnv.codeSepPos ⟨rest, a, c, o, p, cs, w - 50⟩ =
                        _root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                          ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩ := rfl
                    cases hT : ops.tapscriptSighash ht
                        (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                          ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩) with
                    | none =>
                      simp [SigVerifier.verify, hpar, hpos, hT, AgreesStrict, bind,
                        Except.bind] at hsch ⊢
                    | some hh =>
                      cases hV : ops.schnorrVerify pk body hh <;>
                        simp [SigVerifier.verify, hpar, hpos, hT, hV, AgreesStrict, bind,
                          Except.bind, pushInt, pushByteArray] at hsch ⊢
              · simp [h32, hdisc', SigVerifier.verify, AgreesStrict, pushInt,
                  pushByteArray]
  · have h3 : env.taprootActive = false := by
      cases hv : ctx.sigVersion with
      | base => rw [hv] at hmode; exact hmode.2.2
      | witnessV0 => rw [hv] at hmode; exact hmode.2.2
      | tapscript => exact absurd hv htap
    simp [checkSigAdd, h3, htap, AgreesStrict]

/-- With every policy bit but MINIMALDATA clear and either value of the data
stack's minimal flag, `opcodeCheckSigAdd` agrees accept-only with the rule's
`checkSigAdd`: a success of the model is the rule's success with the same
state, and a failure of the rule is a failure of the model, under the mode
correspondence and the checker link on the opcode's queries. -/
theorem checkSigAdd_agrees_minimal (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    (hpol : SigPolicyOff env.flags) (hmode : env.ModeAgrees ctx.sigVersion)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx .checkSigAdd s)) :
    AgreesStrict (checkSigAdd ops env s)
        (_root_.BtcLean.Script.Interpreter.checkSigAdd ctx s) := by
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [checkSigAdd_congr hagree]
  exact checkSigAdd_agrees_minimal_of_sigLink ops env { ctx with checker := c } s hpol hmode hc

end Sig
end TxscriptEngine
end Perennial
