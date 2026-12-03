import Txscript.Engine.Sig.CheckSig
import Txscript.Engine.Sig.CheckSigAddMinimal
import Txscript.Engine.Sig.MultiSigMinimal
import Txscript.Engine.FlagsMinimal

/-!
  # The signature policy bits only add failures to the Go-order models

  The Go-order models of `OP_CHECKSIG(VERIFY)`, `OP_CHECKSIGADD` and
  `OP_CHECKMULTISIG(VERIFY)` (`CheckSig.lean`, `CheckSigAdd.lean`,
  `MultiSig.lean`) read six policy bits of the flag word: CONST_SCRIPTCODE
  (the signature found in the legacy script code), STRICTENC, LOW_S and
  WITNESS_PUBKEYTYPE (the hash-type, signature and key encoding checks),
  NULLFAIL (a failed check with a non-empty signature) and
  DISCOURAGE_UPGRADEABLE_PUBKEYTYPE (a tapscript key of unknown type). Each
  read either returns an error or lets the run continue as with the bit
  clear. `SigEnv.clear env` is `env` with the six bits cleared
  (`sigClear`), and the theorems here state that a model success under
  `env` is a success, with the same state, under `env.clear` (`OkMono`).

  With the bits cleared the exact comparisons with the rule apply
  (`checkSig_agrees`, `checkMultiSig_agrees_minimal`,
  `checkSigAdd_agrees_minimal`, all under `SigPolicyOff`, which `sigClear`
  gives), and the rule's flags are unchanged (`flagsOf_sigClear`). So a model
  run under any flag word compares accept-only with the rule
  (`AgreesStrict.of_okMono`): a model success is a rule success with the same
  state, and a rule failure is a model failure.

  Checked claims:
  * `AgreesStrict.of_okMono`: an accept-only comparison of the second run
    with the rule is one of the first, when every success of the first is a
    success of the second.
  * `checkHashTypeEncoding_sigClear`, `checkPubKeyEncoding_sigClear`: with
    the bits cleared the two checks succeed;
    `checkSignatureEncoding_sigClear`: a success of the signature check is a
    success with the bits cleared.
  * `checkTapscriptPubKeyEncoding_clear`, `parseBaseSigAndPubkey_clear`,
    `parseBaseSigAndPubkey_clear_error`, `selectVerifier_clear`,
    `finishValid_clear`, `finishCheckSig_clear`, `multiSigLoop_clear`,
    `removeSignatures_clear`: the same for the pieces of the models; a
    parse failure that is not a script error is the same failure with the
    bits cleared.
  * `parseBaseSigAndPubkey_error_cases`: a parse failure is a script error
    or `.ecdsaParse`.
  * `checkSig_clear`, `checkSigVerify_clear`, `checkSigAdd_clear`,
    `checkMultiSig_clear`, `checkMultiSigVerify_clear`: a success of a model
    under `env` is a success with the same state under `env.clear`.
  * `checkSig_agrees_any`, `checkMultiSig_agrees_any`,
    `checkSigAdd_agrees_any`: each model agrees accept-only with the rule for
    every flag word, under the links of the exact comparisons without the
    policy hypothesis.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (ExecState)

/-- `env` with the six signature policy bits of its flag word cleared. -/
def SigEnv.clear (env : SigEnv) : SigEnv := { env with flags := sigClear env.flags }

/-- `env.clear` keeps the flag word cleared. -/
@[simp] theorem SigEnv.clear_flags (env : SigEnv) : env.clear.flags = sigClear env.flags := rfl
/-- `env.clear` keeps the data stack's minimal flag. -/
@[simp] theorem SigEnv.clear_dstackMinimal (env : SigEnv) :
    env.clear.dstackMinimal = env.dstackMinimal := rfl
/-- `env.clear` keeps the witness-program test. -/
@[simp] theorem SigEnv.clear_witnessProgramNil (env : SigEnv) :
    env.clear.witnessProgramNil = env.witnessProgramNil := rfl
/-- `env.clear` keeps the version 0 test. -/
@[simp] theorem SigEnv.clear_witnessV0Active (env : SigEnv) :
    env.clear.witnessV0Active = env.witnessV0Active := rfl
/-- `env.clear` keeps the taproot-context test. -/
@[simp] theorem SigEnv.clear_taprootActive (env : SigEnv) :
    env.clear.taprootActive = env.taprootActive := rfl
/-- `env.clear` keeps the script code. -/
@[simp] theorem SigEnv.clear_subScript (env : SigEnv) (s : ExecState) :
    env.clear.subScript s = env.subScript s := rfl

/-- Every success of `x` is a success of `y` with the same value. -/
def OkMono {ε α : Type} (x y : Except ε α) : Prop := ∀ a, x = .ok a → y = .ok a

/-- An accept-only comparison of `y` with `r` is one of `x`, when every
success of `x` is a success of `y` with the same value. -/
theorem AgreesStrict.of_okMono {ε ε' α : Type} {x y : Except ε α} {r : Except ε' α}
    (hy : AgreesStrict y r) (h : OkMono x y) : AgreesStrict x r := by
  cases x with
  | error e => trivial
  | ok a => rw [h a rfl] at hy; exact hy

/-- With the signature policy bits cleared, `checkHashTypeEncoding`
succeeds. -/
theorem checkHashTypeEncoding_sigClear (w : BitVec 32) (hashType : UInt32) :
    checkHashTypeEncoding (sigClear w) hashType = .ok () :=
  checkHashTypeEncoding_of_strictEncoding_off (sigPolicyOff_sigClear w _ (by decide)) hashType

/-- With the signature policy bits cleared, `checkPubKeyEncoding`
succeeds. -/
theorem checkPubKeyEncoding_sigClear (w : BitVec 32) (witnessV0Active : Bool)
    (pubKey : List UInt8) : checkPubKeyEncoding (sigClear w) witnessV0Active pubKey = .ok () :=
  checkPubKeyEncoding_of_policy_off (sigPolicyOff_sigClear w _ (by decide))
    (sigPolicyOff_sigClear w _ (by decide)) witnessV0Active pubKey

/-- A success of `checkSignatureEncoding` is a success with the signature
policy bits cleared. -/
theorem checkSignatureEncoding_sigClear (w : BitVec 32) (sig : List UInt8)
    (h : checkSignatureEncoding w sig = .ok ()) :
    checkSignatureEncoding (sigClear w) sig = .ok () := by
  have hd : hasFlagBit (sigClear w) flagDERSignatures = hasFlagBit w flagDERSignatures :=
    hasFlagBit_sigClear w _ (by decide)
  have hl : hasFlagBit (sigClear w) flagLowS = false := sigPolicyOff_sigClear w _ (by decide)
  have hs : hasFlagBit (sigClear w) flagStrictEncoding = false :=
    sigPolicyOff_sigClear w _ (by decide)
  cases hder : hasFlagBit w flagDERSignatures
  · exact checkSignatureEncoding_of_gate_off sig (hd.trans hder) hl hs
  · unfold checkSignatureEncoding at h ⊢
    rw [hd, hl, hs, hder]
    simp only [hder, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, false_and,
      ← ite_or] at h ⊢
    split_ifs at h ⊢
    rfl

/-- A success of `checkTapscriptPubKeyEncoding` is a success with the
signature policy bits cleared. -/
theorem checkTapscriptPubKeyEncoding_clear (env : SigEnv) (pubKey : List UInt8)
    (h : checkTapscriptPubKeyEncoding env pubKey = .ok ()) :
    checkTapscriptPubKeyEncoding env.clear pubKey = .ok () := by
  have hc : env.clear.hasFlag flagDiscourageUpgradeablePubkeyType = false :=
    sigPolicyOff_sigClear env.flags _ (by decide)
  unfold checkTapscriptPubKeyEncoding at h ⊢
  rw [hc]
  split_ifs at h ⊢ <;> simp_all

/-- A failure of an `if` is a failure of one of its branches. -/
theorem ite_error {c : Prop} [Decidable c] {x y : Except SigError Unit} {e : SigError}
    (h : (if c then x else y) = .error e) : x = .error e ∨ y = .error e := by
  by_cases hc : c
  · left; rwa [ite_eq_left hc] at h
  · right; rwa [ite_eq_right hc] at h

/-- A failure of `checkHashTypeEncoding` is a script error. -/
theorem checkHashTypeEncoding_isScriptError {w : BitVec 32} {hashType : UInt32} {e : SigError}
    (h : checkHashTypeEncoding w hashType = .error e) : e.isScriptError = true := by
  unfold checkHashTypeEncoding at h
  extract_lets a1 at h
  repeat' (first | contradiction | (cases h; rfl) | (rcases ite_error h with h | h))

/-- A failure of `checkSignatureEncoding` is a script error. -/
theorem checkSignatureEncoding_isScriptError {w : BitVec 32} {sig : List UInt8} {e : SigError}
    (h : checkSignatureEncoding w sig = .error e) : e.isScriptError = true := by
  unfold checkSignatureEncoding at h
  extract_lets a1 a2 a3 a4 a5 a6 a7 at h
  repeat' (first | contradiction | (cases h; rfl) | (rcases ite_error h with h | h))

/-- A failure of `checkPubKeyEncoding` is a script error. -/
theorem checkPubKeyEncoding_isScriptError {w : BitVec 32} {b : Bool} {pk : List UInt8}
    {e : SigError} (h : checkPubKeyEncoding w b pk = .error e) : e.isScriptError = true := by
  unfold checkPubKeyEncoding at h
  split_ifs at h <;> cases h <;> rfl

/-- A failure of `parseBaseSigAndPubkey` is a script error other than
`.ecdsaParse`, or `.ecdsaParse`. -/
theorem parseBaseSigAndPubkey_error_cases {ops : SigOps} {env : SigEnv}
    {pubKey fullSig : List UInt8} {e : SigError}
    (h : parseBaseSigAndPubkey ops env pubKey fullSig = .error e) :
    (e.isScriptError = true ∧ e ≠ .ecdsaParse) ∨ e = .ecdsaParse := by
  cases hse : e.isScriptError
  · right
    unfold parseBaseSigAndPubkey at h
    revert h
    cases fullSig.getLast? with
    | none => intro h; cases h; cases hse
    | some last =>
      simp only [bind, Except.bind]
      cases h1 : checkHashTypeEncoding env.flags last.toUInt32 with
      | error e' =>
        intro h; cases h
        rw [checkHashTypeEncoding_isScriptError h1] at hse; cases hse
      | ok u =>
        cases hs : checkSignatureEncoding env.flags fullSig.dropLast with
        | error e' =>
          intro h; cases h
          rw [checkSignatureEncoding_isScriptError hs] at hse; cases hse
        | ok u' =>
          cases hp : checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
          | error e' =>
            intro h; cases h
            rw [checkPubKeyEncoding_isScriptError hp] at hse; cases hse
          | ok u'' =>
            simp only
            split_ifs <;> intro h <;> cases h <;> rfl
  · left
    exact ⟨rfl, by rintro rfl; cases hse⟩

/-- A success of `parseBaseSigAndPubkey` is a success with the signature
policy bits cleared. -/
theorem parseBaseSigAndPubkey_clear (ops : SigOps) (env : SigEnv) (pubKey fullSig : List UInt8) :
    OkMono (parseBaseSigAndPubkey ops env pubKey fullSig)
      (parseBaseSigAndPubkey ops env.clear pubKey fullSig) := by
  intro a h
  unfold parseBaseSigAndPubkey at h ⊢
  revert h
  cases fullSig.getLast? with
  | none => intro h; cases h
  | some last =>
    simp only [bind, Except.bind, SigEnv.clear, checkHashTypeEncoding_sigClear,
      checkPubKeyEncoding_sigClear]
    cases checkHashTypeEncoding env.flags last.toUInt32 with
    | error e => intro h; cases h
    | ok u =>
      cases hs : checkSignatureEncoding env.flags fullSig.dropLast with
      | error e => intro h; cases h
      | ok u' =>
        cases u'
        rw [checkSignatureEncoding_sigClear env.flags _ hs]
        cases checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
        | error e => intro h; cases h
        | ok u'' => exact id

/-- A failure of `parseBaseSigAndPubkey` that is not a script error is the
same failure with the signature policy bits cleared. -/
theorem parseBaseSigAndPubkey_clear_error (ops : SigOps) (env : SigEnv)
    (pubKey fullSig : List UInt8) {e : SigError}
    (h : parseBaseSigAndPubkey ops env pubKey fullSig = .error e) (he : e.isScriptError = false) :
    parseBaseSigAndPubkey ops env.clear pubKey fullSig = .error e := by
  unfold parseBaseSigAndPubkey at h ⊢
  revert h
  cases fullSig.getLast? with
  | none => intro h; cases h; cases he
  | some last =>
    simp only [bind, Except.bind, SigEnv.clear, checkHashTypeEncoding_sigClear,
      checkPubKeyEncoding_sigClear]
    cases h1 : checkHashTypeEncoding env.flags last.toUInt32 with
    | error e' =>
      intro h; cases h
      rw [checkHashTypeEncoding_isScriptError h1] at he; cases he
    | ok u =>
      cases hs : checkSignatureEncoding env.flags fullSig.dropLast with
      | error e' =>
        intro h; cases h
        rw [checkSignatureEncoding_isScriptError hs] at he; cases he
      | ok u' =>
        cases u'
        rw [checkSignatureEncoding_sigClear env.flags _ hs]
        cases hp : checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
        | error e' =>
          intro h; cases h
          rw [checkPubKeyEncoding_isScriptError hp] at he; cases he
        | ok u'' => exact id

/-- A success of the verifier switch is a success with the signature policy
bits cleared. -/
theorem selectVerifier_clear (ops : SigOps) (env : SigEnv) (pubKey fullSig : List UInt8)
    (s : ExecState) :
    OkMono (selectVerifier ops env pubKey fullSig s)
      (selectVerifier ops env.clear pubKey fullSig s) := by
  intro a h
  have e1 : env.clear.witnessProgramNil = env.witnessProgramNil := rfl
  have e2 : env.clear.witnessV0Active = env.witnessV0Active := rfl
  have e3 : env.clear.taprootActive = env.taprootActive := rfl
  unfold selectVerifier at h ⊢
  rw [e1, e2, e3]
  by_cases h1 : env.witnessProgramNil = true
  · simp only [h1, ↓reduceIte, newBaseSigVerifier, bind, Except.bind] at h ⊢
    cases hp : parseBaseSigAndPubkey ops env pubKey fullSig with
    | error e =>
      cases he : e.isScriptError
      · rw [parseBaseSigAndPubkey_clear_error ops env pubKey fullSig hp he]
        simpa [hp, he] using h
      · simp [hp, he] at h
    | ok ht =>
      rw [parseBaseSigAndPubkey_clear ops env pubKey fullSig ht hp]
      simpa [hp, SigEnv.clear_subScript] using h
  by_cases h2 : env.witnessV0Active = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, newBaseSegwitSigVerifier, bind,
      Except.bind] at h ⊢
    cases hp : parseBaseSigAndPubkey ops env pubKey fullSig with
    | error e =>
      cases he : e.isScriptError
      · rw [parseBaseSigAndPubkey_clear_error ops env pubKey fullSig hp he]
        simpa [hp, he] using h
      · simp [hp, he] at h
    | ok ht =>
      rw [parseBaseSigAndPubkey_clear ops env pubKey fullSig ht hp]
      simpa [hp, SigEnv.clear_subScript] using h
  by_cases h3 : env.taprootActive = true
  swap
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
  cases hk : checkTapscriptPubKeyEncoding env pubKey with
  | error e =>
    exfalso
    simp only [hk] at h
    repeat' (first | contradiction | split at h)
  | ok u =>
    rw [checkTapscriptPubKeyEncoding_clear env pubKey hk]
    rw [hk] at h
    exact h

/-- A success of the verdict tests is a success with the signature policy
bits cleared. -/
theorem finishValid_clear (env : SigEnv) (fullSig : List UInt8) (valid : Bool) (s : ExecState) :
    OkMono (finishValid env fullSig valid s) (finishValid env.clear fullSig valid s) := by
  intro a h
  have hc : env.clear.hasFlag flagNullFail = false := sigPolicyOff_sigClear env.flags _ (by decide)
  unfold finishValid at h ⊢
  rw [hc]
  have ht : env.clear.taprootActive = env.taprootActive := rfl
  rw [ht]
  split_ifs at h ⊢ <;> simp_all

/-- A success of the end of `opcodeCheckSig` is a success with the signature
policy bits cleared. -/
theorem finishCheckSig_clear (ops : SigOps) (env : SigEnv) (fullSig : List UInt8)
    (v : Option SigVerifier) (s : ExecState) :
    OkMono (finishCheckSig ops env fullSig v s) (finishCheckSig ops env.clear fullSig v s) := by
  intro a h
  cases v with
  | none => exact finishValid_clear env fullSig false s a h
  | some v =>
    simp only [finishCheckSig, bind, Except.bind] at h ⊢
    revert h
    cases v.verify ops (SigEnv.codeSepPos s) with
    | error e => intro h; cases h
    | ok r => exact finishValid_clear env fullSig r.sigValid s a

/-- **`OP_CHECKSIG`.** A success of the Go-order model under `env` is a
success with the same state with the signature policy bits cleared. -/
theorem checkSig_clear (ops : SigOps) (env : SigEnv) (s : ExecState) :
    OkMono (checkSig ops env s) (checkSig ops env.clear s) := by
  intro a h
  have hc : env.clear.hasFlag flagConstScriptCode = false :=
    sigPolicyOff_sigClear env.flags _ (by decide)
  unfold checkSig at h ⊢
  simp only [bind, Except.bind] at h ⊢
  cases hp1 : popByteArray s with
  | error e => simp [hp1] at h
  | ok p =>
    obtain ⟨pubKey, s1⟩ := p
    cases hp2 : popByteArray s1 with
    | error e => simp [hp1, hp2] at h
    | ok q =>
      obtain ⟨fullSig, s2⟩ := q
      simp only [hp1, hp2] at h ⊢
      by_cases hcon : (env.witnessProgramNil && env.hasFlag flagConstScriptCode &&
          (removeSignature (env.subScript s2) fullSig).2) = true
      · rw [ite_eq_left hcon] at h; cases h
      rw [ite_eq_right hcon] at h
      rw [ite_eq_right (by rw [hc]; simp)]
      simp only [SigEnv.clear_taprootActive, SigEnv.clear_flags, SigEnv.clear_witnessV0Active,
        checkPubKeyEncoding_sigClear]
      by_cases h2 : (!env.taprootActive && decide (fullSig.length < 1)) = true
      · rw [ite_eq_left h2] at h ⊢
        cases hk : checkPubKeyEncoding env.flags env.witnessV0Active pubKey with
        | error e => simp [hk] at h
        | ok u => simpa [hk] using h
      · rw [ite_eq_right h2] at h ⊢
        cases hsel : selectVerifier ops env pubKey fullSig s2 with
        | error e => simp [hsel] at h
        | ok r =>
          rw [selectVerifier_clear ops env pubKey fullSig s2 r hsel]
          simp only [hsel] at h
          cases r with
          | inl s3 => exact h
          | inr p => exact finishCheckSig_clear ops env fullSig p.1 p.2 a h

/-- **`OP_CHECKSIGVERIFY`.** A success of the Go-order model under `env` is a
success with the same state with the signature policy bits cleared. -/
theorem checkSigVerify_clear (ops : SigOps) (env : SigEnv) (s : ExecState) :
    OkMono (checkSigVerify ops env s) (checkSigVerify ops env.clear s) := by
  intro a h
  unfold checkSigVerify at h ⊢
  simp only [bind, Except.bind] at h ⊢
  revert h
  cases hc : checkSig ops env s with
  | error e => intro h; cases h
  | ok s1 => rw [checkSig_clear ops env s s1 hc]; exact id

/-- **`OP_CHECKSIGADD`.** A success of the Go-order model under `env` is a
success with the same state with the signature policy bits cleared. -/
theorem checkSigAdd_clear (ops : SigOps) (env : SigEnv) (s : ExecState) :
    OkMono (checkSigAdd ops env s) (checkSigAdd ops env.clear s) := by
  intro a h
  unfold checkSigAdd at h ⊢
  simp only [SigEnv.clear_taprootActive, SigEnv.clear_dstackMinimal]
  simp only [bind, Except.bind] at h ⊢
  by_cases ht : env.taprootActive = true
  swap
  · simp only [ht, Bool.not_false, ↓reduceIte] at h
    cases h
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hp1 : popByteArray s with
  | error e => simp [hp1] at h
  | ok p =>
    obtain ⟨pubKey, s1⟩ := p
    simp only [hp1] at h ⊢
    cases hp2 : popInt env.dstackMinimal s1 with
    | error e => simp [hp2] at h
    | ok q =>
      obtain ⟨acc, s2⟩ := q
      simp only [hp2] at h ⊢
      cases hp3 : popByteArray s2 with
      | error e => simp [hp3] at h
      | ok r =>
        obtain ⟨sig, s3⟩ := r
        simp only [hp3] at h ⊢
        cases hk : checkTapscriptPubKeyEncoding env pubKey with
        | error e =>
          exfalso
          simp only [hk] at h
          repeat' (first | contradiction | split at h)
        | ok u =>
          rw [checkTapscriptPubKeyEncoding_clear env pubKey hk]
          rw [hk] at h
          exact h

/-- The key walk of `OP_CHECKMULTISIG` after the signature info is parsed:
the rest of one round under `env` and `env.clear`, given the statement for
the remaining keys. -/
private theorem multiSigLoop_clear_tail (ops : SigOps) (env : SigEnv) (script pk : List UInt8)
    (keys : List (List UInt8))
    (ih : ∀ sigs si ns np, OkMono (multiSigLoop ops env script keys sigs si ns np)
      (multiSigLoop ops env.clear script keys sigs si ns np))
    (info : ParsedSigInfo) (sigs : List ParsedSigInfo) (si ns np : Nat) (ht : UInt32)
    (sg : List UInt8) (a : Bool) :
    (if (!info.parses) = true then
        multiSigLoop ops env script keys (sigs.set si info) si ns (np - 1)
      else match checkPubKeyEncoding env.flags env.witnessV0Active pk with
      | .error e => .error e
      | .ok () =>
        if (!ops.ecdsaPubKeyParses pk) = true then
          multiSigLoop ops env script keys (sigs.set si info) si ns (np - 1)
        else
          match (if env.witnessV0Active = true then
              (match ops.witnessV0Sighash script ht with
              | none => .error .witnessSighash
              | some h => .ok h : Except SigError (List UInt8))
            else .ok (ops.legacySighash script ht)) with
          | .error e => .error e
          | .ok hash =>
            if ops.ecdsaVerify pk sg hash = true then
              multiSigLoop ops env script keys (sigs.set si info) (si + 1) (ns - 1) (np - 1)
            else multiSigLoop ops env script keys (sigs.set si info) si ns (np - 1)) = .ok a →
    (if (!info.parses) = true then
        multiSigLoop ops env.clear script keys (sigs.set si info) si ns (np - 1)
      else
        if (!ops.ecdsaPubKeyParses pk) = true then
          multiSigLoop ops env.clear script keys (sigs.set si info) si ns (np - 1)
        else
          match (if env.witnessV0Active = true then
              (match ops.witnessV0Sighash script ht with
              | none => .error .witnessSighash
              | some h => .ok h : Except SigError (List UInt8))
            else .ok (ops.legacySighash script ht)) with
          | .error e => .error e
          | .ok hash =>
            if ops.ecdsaVerify pk sg hash = true then
              multiSigLoop ops env.clear script keys (sigs.set si info) (si + 1) (ns - 1) (np - 1)
            else multiSigLoop ops env.clear script keys (sigs.set si info) si ns (np - 1)) =
      .ok a := by
  intro h
  by_cases h3 : info.parses = true
  swap
  · simp only [h3, Bool.not_false, ↓reduceIte] at h ⊢
    exact ih _ _ _ _ a h
  simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hk : checkPubKeyEncoding env.flags env.witnessV0Active pk with
  | error e => simp [hk] at h
  | ok u =>
    simp only [hk] at h
    by_cases h4 : ops.ecdsaPubKeyParses pk = true
    swap
    · simp only [h4, Bool.not_false, ↓reduceIte] at h ⊢
      exact ih _ _ _ _ a h
    simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    revert h
    split
    · intro h; cases h
    · split
      · exact ih _ _ _ _ a
      · exact ih _ _ _ _ a

/-- The key walk of `OP_CHECKMULTISIG`: a success under `env` is a success
with the same verdict with the signature policy bits cleared. -/
theorem multiSigLoop_clear (ops : SigOps) (env : SigEnv) (script : List UInt8)
    (keys : List (List UInt8)) (sigs : List ParsedSigInfo) (si ns np : Nat) :
    OkMono (multiSigLoop ops env script keys sigs si ns np)
      (multiSigLoop ops env.clear script keys sigs si ns np) := by
  induction keys generalizing sigs si ns np with
  | nil =>
    intro a h
    rw [multiSigLoop] at h ⊢
    exact h
  | cons pk keys ih =>
    intro a h
    rw [multiSigLoop] at h ⊢
    simp only [SigEnv.clear_flags, SigEnv.clear_witnessV0Active, checkPubKeyEncoding_sigClear,
      checkHashTypeEncoding_sigClear, bind, Except.bind] at h ⊢
    by_cases h0 : ns = 0
    · simp only [h0, ↓reduceIte] at h ⊢; exact h
    by_cases h1 : ns > np - 1
    · simp only [h0, h1, ↓reduceIte] at h ⊢; exact h
    simp only [h0, h1, ↓reduceIte] at h ⊢
    generalize sigs.getD si (ParsedSigInfo.fresh []) = info at h ⊢
    by_cases h2 : info.signature.length = 0
    · simp only [h2, ↓reduceIte] at h ⊢
      cases hk : checkPubKeyEncoding env.flags env.witnessV0Active pk with
      | error e => simp [hk] at h
      | ok u => simp only [hk] at h; exact ih _ _ _ _ a h
    simp only [h2, ↓reduceIte] at h ⊢
    generalize (info.signature.getLast?.getD 0).toUInt32 = ht at h ⊢
    generalize info.signature.dropLast = sg at h ⊢
    -- The parsed signature info: the same under both words when the checks pass.
    by_cases hp : info.parsed = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      revert h
      exact multiSigLoop_clear_tail ops env script pk keys ih info sigs si ns np ht sg a
    simp only [hp, Bool.not_false, ↓reduceIte] at h ⊢
    cases hht : checkHashTypeEncoding env.flags ht with
    | error e => simp [hht] at h
    | ok u =>
      cases hs : checkSignatureEncoding env.flags sg with
      | error e => simp [hht, hs] at h
      | ok u' =>
        cases u'
        rw [checkSignatureEncoding_sigClear env.flags _ hs]
        simp only [hht, hs] at h ⊢
        revert h
        exact multiSigLoop_clear_tail ops env script pk keys ih
          { signature := info.signature, parses := ops.ecdsaSignatureParses sg, parsed := true }
          sigs si ns np ht sg a

/-- The signature removal of `OP_CHECKMULTISIG`: a success under `env` is a
success with the same script code with the signature policy bits cleared. -/
theorem removeSignatures_clear (env : SigEnv) (script : List UInt8) (sigs : List (List UInt8)) :
    OkMono (removeSignatures env script sigs) (removeSignatures env.clear script sigs) := by
  intro a h
  have hc : env.clear.hasFlag flagConstScriptCode = false :=
    sigPolicyOff_sigClear env.flags _ (by decide)
  rw [removeSignatures_eq_foldl hc]
  induction sigs generalizing script with
  | nil => exact h
  | cons sig sigs ih =>
    simp only [removeSignatures] at h
    split_ifs at h
    simp only [List.foldl_cons]
    exact ih _ h

/-- **`OP_CHECKMULTISIG`.** A success of the Go-order model under `env` is a
success with the same state with the signature policy bits cleared. -/
theorem checkMultiSig_clear (ops : SigOps) (env : SigEnv) (s : ExecState) :
    OkMono (checkMultiSig ops env s) (checkMultiSig ops env.clear s) := by
  intro a h
  have hn : env.clear.hasFlag flagNullFail = false := sigPolicyOff_sigClear env.flags _ (by decide)
  have hm : env.clear.hasFlag flagStrictMultiSig = env.hasFlag flagStrictMultiSig :=
    hasFlagBit_sigClear env.flags _ (by decide)
  unfold checkMultiSig at h ⊢
  simp only [SigEnv.clear_taprootActive, SigEnv.clear_dstackMinimal,
    SigEnv.clear_witnessV0Active, SigEnv.clear_subScript, hm, hn, bind, Except.bind] at h ⊢
  -- Each test and pop of `h` in turn, mirrored in the goal.
  split at h
  · cases h
  rename_i ht
  rw [ite_eq_right ht]
  split at h
  · cases h
  rename_i p hp
  try rw [hp]
  try dsimp only at h ⊢
  split at h
  · cases h
  rename_i c1
  try rw [ite_eq_right c1]
  split at h
  · cases h
  rename_i c2
  try rw [ite_eq_right c2]
  split at h
  · cases h
  rename_i c3
  try rw [ite_eq_right c3]
  split at h
  · cases h
  rename_i q hq
  try rw [hq]
  try dsimp only at h ⊢
  split at h
  · cases h
  rename_i r hr
  try rw [hr]
  try dsimp only at h ⊢
  split at h
  · cases h
  rename_i c4
  try rw [ite_eq_right c4]
  split at h
  · cases h
  rename_i c5
  try rw [ite_eq_right c5]
  split at h
  · cases h
  rename_i t htt
  try rw [htt]
  try dsimp only at h ⊢
  split at h
  · cases h
  rename_i u hu
  try rw [hu]
  try dsimp only at h ⊢
  split at h
  · cases h
  rename_i c6
  try rw [ite_eq_right c6]
  -- The signature removal, then the key walk.
  revert h
  split
  · rename_i hv
    try rw [ite_eq_left hv]
    cases hrs : removeSignatures env (env.subScript u.2) t.1 with
    | error e => intro h; cases h
    | ok code =>
      rw [removeSignatures_clear env _ _ code hrs]
      dsimp only
      cases hl : multiSigLoop ops env code q.1 (List.map ParsedSigInfo.fresh t.1) 0
          (clampInt32 r.1).toNat ((clampInt32 p.1).toNat + 1) with
      | error e => intro h; cases h
      | ok b =>
        rw [multiSigLoop_clear ops env code q.1 _ 0 _ _ b hl]
        dsimp only
        split_ifs <;> simp_all
  · rename_i hv
    try rw [ite_eq_right hv]
    cases hl : multiSigLoop ops env (env.subScript u.2) q.1 (List.map ParsedSigInfo.fresh t.1) 0
        (clampInt32 r.1).toNat ((clampInt32 p.1).toNat + 1) with
    | error e => intro h; cases h
    | ok b =>
      rw [multiSigLoop_clear ops env _ q.1 _ 0 _ _ b hl]
      dsimp only
      split_ifs <;> simp_all

/-- **`OP_CHECKMULTISIGVERIFY`.** A success of the Go-order model under `env`
is a success with the same state with the signature policy bits cleared. -/
theorem checkMultiSigVerify_clear (ops : SigOps) (env : SigEnv) (s : ExecState) :
    OkMono (checkMultiSigVerify ops env s) (checkMultiSigVerify ops env.clear s) := by
  intro a h
  unfold checkMultiSigVerify at h ⊢
  simp only [bind, Except.bind] at h ⊢
  revert h
  cases hc : checkMultiSig ops env s with
  | error e => intro h; cases h
  | ok s1 => rw [checkMultiSig_clear ops env s s1 hc]; exact id

/-- **`OP_CHECKSIG(VERIFY)` under any flag word.** The Go-order model agrees
accept-only with the rule's `checkSig ctx verify`: a model success is the
rule's success with the same state, and a rule failure is a model failure,
for every value of the policy bits, under the frame links, the mode
correspondence and the checker link on the opcode's queries. -/
theorem checkSig_agrees_any (ops : SigOps) (env : SigEnv) (ctx : _root_.BtcLean.Script.Context)
    (s : ExecState) (verify : Bool) (hflags : ctx.flags = flagsOf env.flags)
    (hmode : env.ModeAgrees ctx.sigVersion) (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkSig verify) s)) :
    AgreesStrict (if verify then checkSigVerify ops env s else checkSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkSig ctx verify s) := by
  have h := checkSig_agrees ops env.clear ctx s verify (sigPolicyOff_sigClear env.flags)
    (hflags.trans (flagsOf_sigClear env.flags).symm) hmode hscript hlink
  cases verify
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h.strict.of_okMono (checkSig_clear ops env s)
  · simp only [↓reduceIte] at h ⊢
    exact h.strict.of_okMono (checkSigVerify_clear ops env s)

/-- **`OP_CHECKMULTISIG(VERIFY)` under any flag word.** The Go-order model
agrees accept-only with the rule's `checkMultiSig ctx verify` for every value
of the policy bits, under the frame links, the mode correspondence and the
checker link on the opcode's queries. -/
theorem checkMultiSig_agrees_any (ops : SigOps) (env : SigEnv)
    (ctx : _root_.BtcLean.Script.Context) (s : ExecState) (verify : Bool)
    (hflags : ctx.flags = flagsOf env.flags) (hmode : env.ModeAgrees ctx.sigVersion)
    (hscript : env.script = ctx.script)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx (.checkMultiSig verify) s)) :
    AgreesStrict (if verify then checkMultiSigVerify ops env s else checkMultiSig ops env s)
      (_root_.BtcLean.Script.Interpreter.checkMultiSig ctx verify s) := by
  have h := checkMultiSig_agrees_minimal ops env.clear ctx s verify
    (sigPolicyOff_sigClear env.flags) (hflags.trans (flagsOf_sigClear env.flags).symm) hmode
    hscript hlink
  cases verify
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h.of_okMono (checkMultiSig_clear ops env s)
  · simp only [↓reduceIte] at h ⊢
    exact h.of_okMono (checkMultiSigVerify_clear ops env s)

/-- **`OP_CHECKSIGADD` under any flag word.** The Go-order model agrees
accept-only with the rule's `checkSigAdd` for every value of the policy bits
and of the data stack's minimal flag, under the mode correspondence and the
checker link on the opcode's queries. -/
theorem checkSigAdd_agrees_any (ops : SigOps) (env : SigEnv)
    (ctx : _root_.BtcLean.Script.Context) (s : ExecState)
    (hmode : env.ModeAgrees ctx.sigVersion)
    (hlink : SigLinkOn ops ctx.checker ctx.sigVersion
      (_root_.BtcLean.Script.Interpreter.executeQueries ctx .checkSigAdd s)) :
    AgreesStrict (checkSigAdd ops env s) (_root_.BtcLean.Script.Interpreter.checkSigAdd ctx s) :=
  (checkSigAdd_agrees_minimal ops env.clear ctx s (sigPolicyOff_sigClear env.flags) hmode
    hlink).of_okMono (checkSigAdd_clear ops env s)

end Sig
end TxscriptEngine
end Perennial
