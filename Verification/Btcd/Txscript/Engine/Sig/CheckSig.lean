import Txscript.Engine.Sig.LinkOn
import Txscript.Engine.Sig.EncodingMinimal

/-!
  # `OP_CHECKSIG` and `OP_CHECKSIGVERIFY`: the fork's order against the rule

  ## The Go-order model

  `checkSig ops env s` is `opcodeCheckSig` (`txscript/opcode.go`, fork commit
  `9c971df`) statement by statement:

  1. pop the public key, then the signature (`PopByteArray` twice);
  2. with no witness program, the CONST_SCRIPTCODE policy: fail if removing
     the signature from `vm.subScript()` removes anything;
  3. outside tapscript, an empty signature: `checkPubKeyEncoding` (policy),
     then push false — before any encoding check of the signature;
  4. the verifier switch (`selectVerifier`), in Go's case order:
     * no witness program: `newBaseSigVerifier`; a script error fails, any
       other error (`errECDSAParse`) leaves no verifier;
     * an active v0 program: `newBaseSegwitSigVerifier`, likewise;
     * a taproot context: spend 50 units of budget for a non-empty
       signature (`tallysigOp`), `checkTapscriptPubKeyEncoding` (an empty
       key fails; an unknown key type fails under a policy bit), push the
       empty item for an empty signature, else
       `newBaseTapscriptSigVerifier` (its errors fail);
     * otherwise the zero verifier (unreachable in the engine);
  5. the verdict is false without a verifier and `Verify().sigValid`
     otherwise (the legacy verifier removes the signature from the script
     code here); then the BIP342 rule that an invalid non-empty tapscript
     signature fails, then NULLFAIL (policy), then push the verdict
     (`finishValid`).

  `checkSigVerify` is `opcodeCheckSigVerify`: `checkSig`, then
  `abstractVerify(…, ErrCheckSigVerify)`. The signature cache is modelled
  away (`Ops.lean`).

  ## Agreement with the rule

  The Lean rule (`Interpreter.checkSig`, Core's order) removes the
  signature first, checks strict DER on the full signature under DERSIG,
  and asks `checkEcdsa`; in tapscript it charges the budget, rejects an
  empty key, and asks `checkSchnorr` for a 32-byte key. `checkSig_agrees`
  proves the two give the same verdict and, on success, the same state, for
  every consensus flag word, under:

  * `SigPolicyOff env.flags` (STRICTENC, LOW_S, WITNESS_PUBKEYTYPE,
    CONST_SCRIPTCODE, NULLFAIL and DISCOURAGE_UPGRADEABLE_PUBKEYTYPE are the
    policy bits the handler reads);
  * `ctx.flags = flagsOf env.flags` and `env.script = ctx.script`
    (`FrameRel`);
  * `env.ModeAgrees ctx.sigVersion` (`Env.lean`);
  * `SigLinkOn ops ctx.checker ctx.sigVersion (executeQueries ctx (.checkSig verify) s)`:
    the checker link on the queries this opcode asks (`LinkOn.lean`;
    `SigLink.on` derives it from the link on every query, which
    `sigLink_ofSpend` proves for the Lean instantiation).

  The orders differ only in when a check fails, never in whether: the
  encoding check is a function of the signature alone, so running it before
  or after the removal gives the same verdict, and for an empty signature
  the rule's removal and check are followed by an `checkEcdsa []` that is
  false (`SigLink.ecdsa_nil`), which is what Go pushes at once.

  Each theorem is proved under the link on every query and restated under
  the link on its queries: `SigLinkOn.exists_sigLink` replaces the checker
  by one linked everywhere that answers those queries alike, and the rule's
  congruence (`checkSignature_congr`, `checkSig_congr`) shows the rule's
  result does not change.

  Checked claims:
  * `checkSig_core`: on a stack `pk :: sig :: rest`, the Go model of
    `OP_CHECKSIG` agrees with the rule's `checkSignature` followed by
    pushing its Boolean onto `rest`.
  * `checkSig_agrees`: `opcodeCheckSig` (`verify = false`) and
    `opcodeCheckSigVerify` (`verify = true`) agree with the rule's
    `checkSig ctx verify`: both fail, or both succeed with the same state.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (Context ExecState SigVersion)
open _root_.BtcLean.Script.Interpreter (encodeBool checkSignature)

/-- `opcodeCheckSig`'s verifier switch (module header, step 4): either an
early result state, or the verifier, if the constructor built one, and the
state to finish with. -/
def selectVerifier (ops : SigOps) (env : SigEnv) (pubKey fullSig : List UInt8) (s : ExecState) :
    Except SigError (ExecState ⊕ (Option SigVerifier × ExecState)) :=
  if env.witnessProgramNil then
    match newBaseSigVerifier ops env s pubKey fullSig with
    | .error e => if e.isScriptError then .error e else .ok (.inr (Option.none, s))
    | .ok v => .ok (.inr (some v, s))
  else if env.witnessV0Active then
    match newBaseSegwitSigVerifier ops env s pubKey fullSig with
    | .error e => if e.isScriptError then .error e else .ok (.inr (Option.none, s))
    | .ok v => .ok (.inr (some v, s))
  else if env.taprootActive then do
    let s ← if fullSig.length > 0 then tallySigOp s else .ok s
    checkTapscriptPubKeyEncoding env pubKey
    if fullSig.length = 0 then .ok (.inl (pushByteArray [] s))
    else do
      let v ← newBaseTapscriptSigVerifier ops pubKey fullSig
      .ok (.inr (some v, s))
  else .ok (.inr (some .none, s))

/-- The tests on the verdict at the end of `opcodeCheckSig` (module header,
step 5): the BIP342 rule, NULLFAIL, then push the verdict. -/
def finishValid (env : SigEnv) (fullSig : List UInt8) (valid : Bool) (s : ExecState) :
    Except SigError ExecState :=
  if !valid && env.taprootActive && fullSig.length != 0 then .error .nullFail
  else if !valid && env.hasFlag flagNullFail && fullSig.length > 0 then .error .nullFail
  else .ok (pushBool valid s)

/-- The end of `opcodeCheckSig` (module header, step 5): the verdict is false
without a verifier, and the verifier's otherwise. -/
def finishCheckSig (ops : SigOps) (env : SigEnv) (fullSig : List UInt8) :
    Option SigVerifier → ExecState → Except SigError ExecState
  | Option.none, s => finishValid env fullSig false s
  | some v, s => do
    let result ← v.verify ops (SigEnv.codeSepPos s)
    finishValid env fullSig result.sigValid s

/-- `opcodeCheckSig` (module header). -/
def checkSig (ops : SigOps) (env : SigEnv) (s : ExecState) : Except SigError ExecState := do
  let (pubKey, s) ← popByteArray s
  let (fullSig, s) ← popByteArray s
  if env.witnessProgramNil && env.hasFlag flagConstScriptCode &&
      (removeSignature (env.subScript s) fullSig).2 then .error .nonConstScriptCode
  else if !env.taprootActive && fullSig.length < 1 then do
    checkPubKeyEncoding env.flags env.witnessV0Active pubKey
    .ok (pushBool false s)
  else
    match ← selectVerifier ops env pubKey fullSig s with
    | .inl s => .ok s
    | .inr (v, s) => finishCheckSig ops env fullSig v s

/-- `opcodeCheckSigVerify`: `opcodeCheckSig`, then `abstractVerify`. -/
def checkSigVerify (ops : SigOps) (env : SigEnv) (s : ExecState) : Except SigError ExecState := do
  let s ← checkSig ops env s
  abstractVerify .checkSigVerify s

/-- On a stack `pk :: sig :: rest`, the Go model of `OP_CHECKSIG` agrees with
the rule's `checkSignature` followed by pushing its Boolean onto `rest`, under
the checker link on every query. -/
private theorem checkSig_core_of_sigLink (ops : SigOps) (env : SigEnv) (ctx : Context)
    (s : ExecState) {pk sig : List UInt8} {rest : List (List UInt8)}
    (hstack : s.stack = pk :: sig :: rest)
    (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hscript : env.script = ctx.script)
    (hlink : SigLink ops ctx.checker ctx.sigVersion) :
    Agrees (checkSig ops env s)
      ((checkSignature ctx s sig pk).map fun r =>
        { r.2 with stack := encodeBool r.1 :: rest }) := by
  have hpk := checkPubKeyEncoding_of_sigPolicyOff hpol
  have hht := checkHashTypeEncoding_of_sigPolicyOff hpol
  have hconst : env.hasFlag flagConstScriptCode = false := hpol _ (by decide)
  have hnf : env.hasFlag flagNullFail = false := hpol _ (by decide)
  have hdisc : env.hasFlag flagDiscourageUpgradeablePubkeyType = false := hpol _ (by decide)
  have hnf' : env.hasFlag 512#32 = false := hpol _ (by decide)
  obtain ⟨st, a, c, o, p, cs, w⟩ := s
  dsimp only at hstack
  subst hstack
  have hsub : env.subScript ⟨rest, a, c, o, p, cs, w⟩ =
      _root_.BtcLean.Script.Interpreter.scriptCode ctx ⟨pk :: sig :: rest, a, c, o, p, cs, w⟩ :=
    subScript_eq_scriptCode env ctx _ hscript
  have hder : ∀ x, _root_.BtcLean.Script.Interpreter.checkSignatureEncoding ctx.flags x =
      if hasFlagBit env.flags flagDERSignatures && !x.isEmpty &&
        !_root_.BtcLean.Script.isValidSignatureEncoding x then .error .sigDer else .ok () := by
    intro x; rw [hflags]; rfl
  unfold checkSig
  simp only [popByteArray, bind, Except.bind]
  simp only [hconst, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold checkSignature
  revert hmode hlink
  cases ctx.sigVersion with
  | base =>
    rintro ⟨h1, h2, h3⟩ hlink
    by_cases hs : sig = []
    · subst hs
      simp [h3, hpk, hder, hlink.ecdsa_nil, Agrees, pushBool, pushByteArray, Except.map, bind,
        Except.bind]
    · obtain ⟨init, last, rfl⟩ := List.eq_nil_or_concat sig |>.resolve_left hs
      simp only [List.concat_eq_append] at hs hsub ⊢
      have hlen : ¬ ((init ++ [last]).length < 1) := by simp
      simp only [h3, hlen, Bool.not_false, decide_false, Bool.and_false, Bool.false_eq_true,
        ite_false, selectVerifier, h1, ite_true, newBaseSigVerifier, parseBaseSigAndPubkey,
        List.getLast?_concat, hht, checkSignatureEncoding_of_sigPolicyOff hpol init last,
        hpk, hder,
        List.dropLast_concat, bind, Except.bind]
      have hne : (init ++ [last]).isEmpty = false := by simp
      have hecdsa := hlink.ecdsa (init ++ [last]) pk
        (_root_.BtcLean.Script.findAndDelete
          (_root_.BtcLean.Script.Interpreter.scriptCode ctx
            ⟨pk :: (init ++ [last]) :: rest, a, c, o, p, cs, w⟩)
          (_root_.BtcLean.Script.pushEncoding (init ++ [last]))) .base hs
        (by decide)
      rw [hne, hecdsa, ← hsub]
      simp only [Bool.not_false, Bool.and_true]
      cases hd : (hasFlagBit env.flags flagDERSignatures &&
          !_root_.BtcLean.Script.isValidSignatureEncoding (init ++ [last]))
      · simp only [Bool.false_eq_true, ite_false, SigOps.ecdsaOutcome, List.getLast?_concat,
          Option.getD_some, List.dropLast_concat]
        cases hP : ops.ecdsaPubKeyParses pk <;> cases hS : ops.ecdsaSignatureParses init <;>
          simp [SigError.isScriptError, finishCheckSig, finishValid, SigVerifier.verify,
            removeSignature,
            hnf', h3, Agrees, Except.map, pushBool, pushByteArray, bind, Except.bind]
      · simp [Agrees, Except.map, SigError.isScriptError]
  | witnessV0 =>
    rintro ⟨h1, h2, h3⟩ hlink
    by_cases hs : sig = []
    · subst hs
      simp [h3, hpk, hder, hlink.ecdsa_nil, Agrees, pushBool, pushByteArray, Except.map, bind,
        Except.bind]
    · obtain ⟨init, last, rfl⟩ := List.eq_nil_or_concat sig |>.resolve_left hs
      simp only [List.concat_eq_append] at hs hsub ⊢
      have hlen : ¬ ((init ++ [last]).length < 1) := by simp
      simp only [h3, hlen, Bool.not_false, decide_false, Bool.and_false, Bool.false_eq_true,
        ite_false, selectVerifier, h1, h2, ite_true, newBaseSegwitSigVerifier,
        parseBaseSigAndPubkey, List.getLast?_concat, hht,
        checkSignatureEncoding_of_sigPolicyOff hpol init last, hpk, hder, List.dropLast_concat,
        bind,
        Except.bind]
      have hne : (init ++ [last]).isEmpty = false := by simp
      have hecdsa := hlink.ecdsa (init ++ [last]) pk
        (_root_.BtcLean.Script.Interpreter.scriptCode ctx
          ⟨pk :: (init ++ [last]) :: rest, a, c, o, p, cs, w⟩) .witnessV0 hs (by decide)
      rw [hne, hecdsa, ← hsub]
      simp only [Bool.not_false, Bool.and_true]
      cases hd : (hasFlagBit env.flags flagDERSignatures &&
          !_root_.BtcLean.Script.isValidSignatureEncoding (init ++ [last]))
      · simp only [Bool.false_eq_true, ite_false, SigOps.ecdsaOutcome, List.getLast?_concat,
          Option.getD_some, List.dropLast_concat]
        cases hP : ops.ecdsaPubKeyParses pk <;> cases hS : ops.ecdsaSignatureParses init <;>
          cases hW : ops.witnessV0Sighash (env.subScript ⟨rest, a, c, o, p, cs, w⟩)
            last.toUInt32 <;>
          simp [SigError.isScriptError, finishCheckSig, finishValid, SigVerifier.verify,
            hnf', h3, hW, Agrees, Except.map, pushBool, pushByteArray, bind, Except.bind]
      · simp [Agrees, Except.map, SigError.isScriptError]
  | tapscript =>
    rintro ⟨h1, h2, h3⟩ hlink
    simp only [h3, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, selectVerifier,
      h1, h2, ite_true, bind, Except.bind, checkTapscriptPubKeyEncoding, hdisc]
    by_cases hs : sig = []
    · subst hs
      by_cases hp : pk = []
      · subst hp
        simp [Agrees, Except.map]
      · have hpl : pk.length ≠ 0 := by simpa using hp
        simp [hp, hpl, Agrees, Except.map, pushByteArray, encodeBool]
    · have hl : 0 < sig.length := List.length_pos_iff.mpr hs
      have hie : sig.isEmpty = false := by simpa using hs
      simp only [hl, ↓reduceIte, hie, Bool.not_false, Bool.true_and, tallySigOp]
      by_cases hw : w - 50 < 0
      · simp [hw, Agrees, Except.map]
      · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : pk = []
        · subst hp
          simp [Agrees, Except.map]
        · have hpl : pk.length ≠ 0 := by simpa using hp
          have hsl : sig.length ≠ 0 := by omega
          have hpe : pk.isEmpty = false := by simpa using hp
          simp only [hpl, hsl, hpe, ↓reduceIte, Bool.false_eq_true, newBaseTapscriptSigVerifier]
          by_cases h32 : pk.length = 32
          · have hsch := hlink.schnorr rfl sig pk
              (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                ⟨pk :: sig :: rest, a, c, o, p, cs, w - 50⟩) hs h32
            simp only [h32, ↓reduceIte, decide_true, Bool.true_and]
            -- Only whether the rule's Schnorr check succeeds is compared.
            rcases hc : ctx.checker.checkSchnorr sig pk
                (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                  ⟨pk :: sig :: rest, a, c, o, p, cs, w - 50⟩) with e | ⟨⟩ <;>
              simp only [hc, Except.isOk, Except.toBool, SigOps.schnorrOutcome] at hsch ⊢
            all_goals
              cases hpar : parseTaprootSigAndPubKey ops pk sig with
              | error e => simp [hpar, Agrees, Except.map, bind, Except.bind] at hsch ⊢
              | ok r =>
                obtain ⟨body, ht⟩ := r
                have hpos : SigEnv.codeSepPos ⟨rest, a, c, o, p, cs, w - 50⟩ =
                    _root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                      ⟨pk :: sig :: rest, a, c, o, p, cs, w - 50⟩ := rfl
                cases hT : ops.tapscriptSighash ht
                    (_root_.BtcLean.Script.Interpreter.codeSeparatorPosition
                      ⟨pk :: sig :: rest, a, c, o, p, cs, w - 50⟩) with
                | none =>
                  simp [finishCheckSig, finishValid, SigVerifier.verify, hpar, hpos, hT, hsl, h3,
                    Agrees, Except.map, bind, Except.bind] at hsch ⊢
                | some hh =>
                  cases hV : ops.schnorrVerify pk body hh <;>
                    simp [finishCheckSig, finishValid, SigVerifier.verify, hpar, hpos, hT, hV, hsl,
                      h3, hnf', Agrees, Except.map, bind, Except.bind, pushBool, pushByteArray,
                      encodeBool] at hsch ⊢
          · simp [h32, finishCheckSig, finishValid, SigVerifier.verify, hnf', Agrees, Except.map,
              bind, Except.bind, pushBool, pushByteArray, encodeBool]

/-- On a stack `pk :: sig :: rest`, the Go model of `OP_CHECKSIG` agrees with
the rule's `checkSignature` followed by pushing its Boolean onto `rest`, under
the checker link on the queries of that signature check. -/
theorem checkSig_core (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    {pk sig : List UInt8} {rest : List (List UInt8)} (hstack : s.stack = pk :: sig :: rest)
    (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.checkSignatureQueries ctx s sig pk)) :
    Agrees (checkSig ops env s)
      ((checkSignature ctx s sig pk).map fun r =>
        { r.2 with stack := encodeBool r.1 :: rest }) := by
  obtain ⟨c, hc, hagree⟩ := hlink.exists_sigLink
  rw [_root_.BtcLean.Script.Interpreter.checkSignature_congr hagree]
  exact checkSig_core_of_sigLink ops env { ctx with checker := c } s hstack hpol hflags hmode
    hscript hc

/-- `opcodeCheckSig` (`verify = false`) and `opcodeCheckSigVerify`
(`verify = true`) agree with the rule's `checkSig ctx verify`: both fail, or
both succeed with the same state, under `SigPolicyOff`, the frame links, the
mode correspondence and the checker link on the opcode's queries. -/
theorem checkSig_agrees (ops : SigOps) (env : SigEnv) (ctx : Context) (s : ExecState)
    (verify : Bool) (hpol : SigPolicyOff env.flags) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkSig verify) s)) :
    Agrees (if verify then checkSigVerify ops env s else checkSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkSig ctx verify s) := by
  match hstack : s.stack with
  | [] =>
    have hgo : checkSig ops env s = .error .invalidStackOperation := by
      simp [checkSig, popByteArray, hstack, bind, Except.bind]
    unfold _root_.BtcLean.Script.Interpreter.checkSig
    rw [hstack]
    cases verify <;> simp [checkSigVerify, hgo, Agrees, bind, Except.bind]
  | [_] =>
    have hgo : checkSig ops env s = .error .invalidStackOperation := by
      simp [checkSig, popByteArray, hstack, bind, Except.bind]
    unfold _root_.BtcLean.Script.Interpreter.checkSig
    rw [hstack]
    cases verify <;> simp [checkSigVerify, hgo, Agrees, bind, Except.bind]
  | pk :: sig :: rest =>
    have hq : _root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkSig verify) s =
        _root_.BtcLean.Script.Interpreter.checkSignatureQueries ctx s sig pk := by
      simp only [_root_.BtcLean.Script.Interpreter.executeQueries, hstack]
    have core := checkSig_core ops env ctx s hstack hpol hflags hmode hscript (hq ▸ hlink)
    unfold _root_.BtcLean.Script.Interpreter.checkSig
    rw [hstack]
    cases hc : checkSignature ctx s sig pk with
    | error e =>
      rw [hc] at core
      obtain ⟨e', he'⟩ := Agrees.eq_error core
      cases verify <;> simp [checkSigVerify, he', hc, Agrees, bind, Except.bind]
    | ok r =>
      obtain ⟨b, s'⟩ := r
      rw [hc] at core
      have he := Agrees.eq_ok core
      cases verify
      · simp [he, hc, Agrees, bind, Except.bind]
      · simp only [checkSigVerify, he, hc, ite_true, bind, Except.bind]
        cases b <;>
          simp [abstractVerify, popBool, popByteArray, castToBool_encodeBool, Agrees, bind,
            Except.bind]

end Sig
end TxscriptEngine
end Perennial
