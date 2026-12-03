import Txscript.Engine.Sig.LinkOn

/-!
  # `OP_CHECKSIGADD`: the fork's order against the rule

  ## The Go-order model

  `checkSigAdd ops env s` is `opcodeCheckSigAdd` (`txscript/opcode.go`, fork
  revision `9c971df`) statement by statement:

  1. outside tapscript (no taproot context) fail with `ErrReservedOpcode`;
  2. pop the public key, `PopInt` the accumulator, pop the signature;
  3. spend 50 units of the validation-weight budget for a non-empty signature
     (`tallysigOp`), failing if it goes negative;
  4. `checkTapscriptPubKeyEncoding`: fail on an empty public key
     (`ErrTaprootPubkeyIsEmpty`) and, under the unknown-key-type policy bit,
     on a key that is not 32 bytes long, even for an empty signature;
  5. for an empty signature push the accumulator back (`PushInt`);
  6. otherwise build the tapscript verifier (`newBaseTapscriptSigVerifier`,
     its errors fail), verify, fail with `ErrNullFail` on an invalid
     signature, and push the accumulator plus one.

  The accumulator is a `scriptNum` (`int64`) decoded from at most four
  bytes, so `acc + 1` cannot overflow; `PushInt` encodes it minimally, the
  Lean `ScriptNum.encode`.

  ## Agreement with the rule

  The Lean rule (`Interpreter.checkSigAdd`) requires three items before
  reading the number, then runs the tapscript `checkSignature`. Go pops and
  decodes one item at a time, so a two-item stack whose middle item is not a
  number fails on the number in Go and on the stack in the rule: both fail.
  `checkSigAdd_agrees` proves verdict and state agreement for every
  consensus flag word under `PolicyOff` (the unknown-key-type
  discouragement is the only policy bit read), `env.dstackMinimal = false`,
  `env.ModeAgrees ctx.sigVersion` and the checker link on the opcode's
  queries, `SigLinkOn ops ctx.checker ctx.sigVersion (executeQueries ctx
  .checkSigAdd s)` (`LinkOn.lean`), restated from the link on every query
  as in `CheckSig.lean`.

  Checked claims:
  * `checkSigAdd_agrees`: `opcodeCheckSigAdd` agrees with the rule's
    `checkSigAdd`: both fail, or both succeed with the same state.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState SigVersion)
open _root_.BtcLean.Script.Interpreter (readNumber)

/-- `opcodeCheckSigAdd` (module header). -/
def checkSigAdd (ops : SigOps) (env : SigEnv) (s : ExecState) : Except SigError ExecState := do
  if !env.taprootActive then .error .reservedOpcode else
  let (pubKey, s) ← popByteArray s
  let (acc, s) ← popInt env.dstackMinimal s
  let (sig, s) ← popByteArray s
  let s ← if sig.length != 0 then tallySigOp s else .ok s
  checkTapscriptPubKeyEncoding env pubKey
  if sig.length = 0 then .ok (pushInt acc s)
  else do
    let v ← newBaseTapscriptSigVerifier ops pubKey sig
    let result ← v.verify ops (SigEnv.codeSepPos s)
    if !result.sigValid then .error .nullFail
    else .ok (pushInt (acc + 1) s)

/-- `opcodeCheckSigAdd` agrees with the rule's `checkSigAdd`: both fail, or
both succeed with the same state, under `PolicyOff`, MINIMALDATA off on the
data stack, the mode correspondence and the checker link on every query. -/
private theorem checkSigAdd_agrees_of_sigLink (ops : SigOps) (env : SigEnv) (ctx : Context)
    (s : ExecState)
    (hpol : PolicyOff env.flags) (hmin : env.dstackMinimal = false)
    (hmode : env.ModeAgrees ctx.sigVersion) (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    Agrees (checkSigAdd ops env s) (_root_.BtcLean.Script.Interpreter.checkSigAdd ctx s) := by
  have hdisc' : env.hasFlag 524288#32 = false := hpol _ (by decide)
  unfold _root_.BtcLean.Script.Interpreter.checkSigAdd
  by_cases htap : ctx.sigVersion = .tapscript
  · rw [htap] at hmode
    obtain ⟨_, _, h3⟩ := hmode
    simp only [htap, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨stk, a, c, o, p, cs, w⟩ := s
    simp only [checkSigAdd, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, popInt,
      checkTapscriptPubKeyEncoding, popByteArray, hmin, bind, Except.bind]
    match stk with
    | [] => simp [Agrees]
    | [_] => simp [Agrees]
    | [_, num] =>
      cases hr : _root_.BtcLean.Script.ScriptNum.read false 4 num <;> simp [hr, Agrees]
    | pk :: num :: sig :: rest =>
      simp only [readNumber]
      cases hr : _root_.BtcLean.Script.ScriptNum.read false 4 num with
      | none => simp [Agrees]
      | some n =>
        simp only [_root_.BtcLean.Script.Interpreter.checkSignature, htap]
        by_cases hs : sig = []
        · subst hs
          by_cases hp : pk = []
          · subst hp
            simp [Agrees]
          · have hpl : pk.length ≠ 0 := by simpa using hp
            simp [hp, hpl, hdisc', Agrees, pushInt, pushByteArray]
        · have hl : sig.length ≠ 0 := by simpa using hs
          have hie : sig.isEmpty = false := by simpa using hs
          simp only [hl, hie, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.true_and, tallySigOp]
          by_cases hw : w - 50 < 0
          · simp [hw, Agrees]
          · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hp : pk = []
            · subst hp
              simp [Agrees]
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
                  | error e => simp [hpar, Agrees, bind, Except.bind] at hsch ⊢
                  | ok r =>
                    obtain ⟨body, ht⟩ := r
                    have hpos : SigEnv.codeSepPos ⟨rest, a, c, o, p, cs, w - 50⟩ =
                        _root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                          ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩ := rfl
                    cases hT : ops.tapscriptSighash ht
                        (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                          ⟨pk :: num :: sig :: rest, a, c, o, p, cs, w - 50⟩) with
                    | none =>
                      simp [SigVerifier.verify, hpar, hpos, hT, Agrees, bind, Except.bind] at hsch ⊢
                    | some hh =>
                      cases hV : ops.schnorrVerify pk body hh <;>
                        simp [SigVerifier.verify, hpar, hpos, hT, hV, Agrees, bind, Except.bind,
                          pushInt, pushByteArray] at hsch ⊢
              · simp [h32, hdisc', SigVerifier.verify, Agrees, pushInt,
                  pushByteArray]
  · have h3 : env.taprootActive = false := by
      cases hv : ctx.sigVersion with
      | base => rw [hv] at hmode; exact hmode.2.2
      | witnessV0 => rw [hv] at hmode; exact hmode.2.2
      | tapscript => exact absurd hv htap
    simp [checkSigAdd, h3, htap, Agrees]

/-- `opcodeCheckSigAdd` agrees with the rule's `checkSigAdd`: both fail, or
both succeed with the same state, under `PolicyOff`, MINIMALDATA off on the
data stack, the mode correspondence and the checker link on the opcode's
queries. -/
theorem checkSigAdd_agrees (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    (hpol : PolicyOff env.flags) (hmin : env.dstackMinimal = false)
    (hmode : env.ModeAgrees ctx.sigVersion)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx .checkSigAdd s)) :
    Agrees (checkSigAdd ops env s) (_root_.BtcLean.Script.Interpreter.checkSigAdd ctx s) := by
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [checkSigAdd_congr hagree]
  exact checkSigAdd_agrees_of_sigLink ops env { ctx with checker := c } s hpol hmin hmode hc

end Sig
end TxscriptEngine
end Perennial
