import Txscript.Engine.Sig.CheckSig
import Txscript.Engine.Sig.CheckSigAdd

/-!
  # A tapscript sighash that may be undefined only removes successes

  The tapscript handler triples without the resolution precondition
  (`wpOpcodeCheckSigTapscript_any`, `wpOpcodeCheckSigAdd_minimal_any`) return
  the Go-order model for a `SigOps` whose tapscript sighash is undefined
  (`none`) where the fork's sighash returns `ErrMissingPrevOut`. A `none`
  sighash makes the verifier report an invalid signature, and in a tapscript
  an invalid non-empty signature fails the opcode (BIP342). So if the model
  with such a restricted sighash succeeds, the model with the full sighash
  succeeds with the same state.

  `SigOps.restrictTap ops f` is `ops` with the tapscript sighash `f`;
  `TapRestricts f ops` says each value of `f` is `none` or the value of
  `ops`.

  Checked claims:
  * `verify_restrictTap`: a verifier's valid result under the restricted
    sighash is its result under the full one, and its errors are the same.
  * `finishCheckSig_restrictTap`, `selectVerifier_tap_nonempty`: the end of
    `checkSig` for a non-empty signature; a verifier is built only for one.
  * `checkSig_restrictTap`, `checkSigVerify_restrictTap`: in a tapscript
    environment, a success of `checkSig` (`checkSigVerify`) under the
    restricted sighash is a success with the same state under the full one.
  * `checkSigAdd_restrictTap`: the same for `checkSigAdd`.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcLean.Script (ExecState)

/-- `ops` with the tapscript sighash `f`. -/
def SigOps.restrictTap (ops : SigOps) (f : UInt8 → UInt32 → Option (List UInt8)) : SigOps :=
  { ops with tapscriptSighash := f }

/-- Each value of `f` is undefined or the tapscript sighash of `ops`. -/
def TapRestricts (f : UInt8 → UInt32 → Option (List UInt8)) (ops : SigOps) : Prop :=
  ∀ h p, f h p = none ∨ f h p = ops.tapscriptSighash h p

/-- A verifier's result under the restricted sighash: an error is the error
under the full sighash, and a valid result is the result under it. -/
theorem verify_restrictTap {ops : SigOps} {f : UInt8 → UInt32 → Option (List UInt8)}
    (hf : TapRestricts f ops) (v : SigVerifier) (pos : UInt32) :
    (∀ e, v.verify (ops.restrictTap f) pos = .error e → v.verify ops pos = .error e) ∧
    (∀ r, v.verify (ops.restrictTap f) pos = .ok r → r.sigValid = true →
      v.verify ops pos = .ok r) := by
  cases v with
  | base => exact ⟨fun e h => h, fun r h _ => h⟩
  | segwitV0 => exact ⟨fun e h => h, fun r h _ => h⟩
  | tapscriptUnknownKey => exact ⟨fun e h => h, fun r h _ => h⟩
  | none => exact ⟨fun e h => h, fun r h _ => h⟩
  | tapscript pk sig full ht =>
    refine ⟨fun e h => ?_, fun r h hv => ?_⟩
    · simp only [SigVerifier.verify, SigOps.restrictTap] at h
      split at h <;> cases h
    · simp only [SigVerifier.verify, SigOps.restrictTap] at h ⊢
      rcases hf ht pos with h0 | h0
      · rw [h0] at h
        simp only [Except.ok.injEq] at h
        subst h
        cases hv
      · rw [h0] at h
        exact h

/-- `finishCheckSig` with a restricted tapscript sighash, in a taproot
context and for a non-empty signature: a success is a success with the same
state under the full sighash. -/
theorem finishCheckSig_restrictTap {ops : SigOps} {f : UInt8 → UInt32 → Option (List UInt8)}
    (hf : TapRestricts f ops) (env : SigEnv) (htap : env.taprootActive = true)
    (fs : List UInt8) (hfs : fs ≠ []) (v : Option SigVerifier) {st s' : ExecState}
    (h : finishCheckSig (ops.restrictTap f) env fs v st = .ok s') :
    finishCheckSig ops env fs v st = .ok s' := by
  rcases v with _ | v
  · exact h
  have hl : fs.length ≠ 0 := by simpa using hfs
  simp only [finishCheckSig, bind, Except.bind] at h ⊢
  obtain ⟨-, hok⟩ := verify_restrictTap hf v (SigEnv.codeSepPos st)
  cases hr : v.verify (ops.restrictTap f) (SigEnv.codeSepPos st) with
  | error e => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    cases hval : r.sigValid
    · simp [finishValid, hval, htap, hl] at h
    · rw [hok r hr hval]
      exact h

/-- In a tapscript environment the verifier switch returns a verifier only
for a non-empty signature. -/
theorem selectVerifier_tap_nonempty (ops : SigOps) (env : SigEnv)
    (hnil : env.witnessProgramNil = false) (hv0 : env.witnessV0Active = false)
    (htap : env.taprootActive = true) (pk : List UInt8) (st : ExecState)
    {v : Option SigVerifier} {st' : ExecState}
    (h : selectVerifier ops env pk [] st = .ok (.inr (v, st'))) : False := by
  simp only [selectVerifier, hnil, hv0, htap, Bool.false_eq_true, ↓reduceIte, List.length_nil,
    gt_iff_lt, Nat.lt_irrefl, bind, Except.bind] at h
  cases hc : checkTapscriptPubKeyEncoding env pk with
  | error e => rw [hc] at h; cases h
  | ok u => rw [hc] at h; cases h

/-- **`checkSig` with a restricted tapscript sighash** (module header): in a
tapscript environment (a witness program, no active version 0, a taproot
context), a success under the restricted sighash is a success with the same
state under the full one. -/
theorem checkSig_restrictTap {ops : SigOps} {f : UInt8 → UInt32 → Option (List UInt8)}
    (hf : TapRestricts f ops) (env : SigEnv) (hnil : env.witnessProgramNil = false)
    (hv0 : env.witnessV0Active = false) (htap : env.taprootActive = true)
    {s s' : ExecState} (h : checkSig (ops.restrictTap f) env s = .ok s') :
    checkSig ops env s = .ok s' := by
  have hsel : ∀ pk fs st, selectVerifier (ops.restrictTap f) env pk fs st =
      selectVerifier ops env pk fs st := fun _ _ _ => rfl
  unfold checkSig at h ⊢
  cases hp1 : popByteArray s with
  | error e => simp [hp1, bind, Except.bind] at h
  | ok p1 =>
  obtain ⟨pk, s1⟩ := p1
  cases hp2 : popByteArray s1 with
  | error e => simp [hp1, hp2, bind, Except.bind] at h
  | ok p2 =>
  obtain ⟨fs, s2⟩ := p2
  simp only [hp1, hp2, hsel, hnil, htap, bind, Except.bind, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Bool.not_true] at h ⊢
  cases hs : selectVerifier ops env pk fs s2 with
  | error e => rw [hs] at h; cases h
  | ok r =>
    rw [hs] at h
    rcases r with st | ⟨v, st⟩
    · exact h
    · have hfs : fs ≠ [] := by
        rintro rfl
        exact selectVerifier_tap_nonempty ops env hnil hv0 htap pk s2 hs
      exact finishCheckSig_restrictTap hf env htap fs hfs v h

/-- `checkSigVerify` with a restricted tapscript sighash: a success is a
success with the same state under the full one. -/
theorem checkSigVerify_restrictTap {ops : SigOps} {f : UInt8 → UInt32 → Option (List UInt8)}
    (hf : TapRestricts f ops) (env : SigEnv) (hnil : env.witnessProgramNil = false)
    (hv0 : env.witnessV0Active = false) (htap : env.taprootActive = true)
    {s s' : ExecState} (h : checkSigVerify (ops.restrictTap f) env s = .ok s') :
    checkSigVerify ops env s = .ok s' := by
  unfold checkSigVerify at h ⊢
  simp only [bind, Except.bind] at h ⊢
  revert h
  rcases hc : checkSig (ops.restrictTap f) env s with e | s1
  · intro h; cases h
  rw [checkSig_restrictTap hf env hnil hv0 htap hc]
  exact id

/-- **`checkSigAdd` with a restricted tapscript sighash** (module header): a
success under the restricted sighash is a success with the same state under
the full one. -/
theorem checkSigAdd_restrictTap {ops : SigOps} {f : UInt8 → UInt32 → Option (List UInt8)}
    (hf : TapRestricts f ops) (env : SigEnv) {s s' : ExecState}
    (h : checkSigAdd (ops.restrictTap f) env s = .ok s') :
    checkSigAdd ops env s = .ok s' := by
  have hnb : ∀ pk sg, newBaseTapscriptSigVerifier (ops.restrictTap f) pk sg =
      newBaseTapscriptSigVerifier ops pk sg := fun _ _ => rfl
  unfold checkSigAdd at h ⊢
  cases ht : env.taprootActive
  · simp [ht] at h
  cases hp1 : popByteArray s with
  | error e => simp [ht, hp1, bind, Except.bind] at h
  | ok p1 =>
  obtain ⟨pk, s1⟩ := p1
  cases hp2 : popInt env.dstackMinimal s1 with
  | error e => simp [ht, hp1, hp2, bind, Except.bind] at h
  | ok p2 =>
  obtain ⟨acc, s2⟩ := p2
  cases hp3 : popByteArray s2 with
  | error e => simp [ht, hp1, hp2, hp3, bind, Except.bind] at h
  | ok p3 =>
  obtain ⟨sg, s3⟩ := p3
  rcases sg with _ | ⟨b, sg⟩
  · simpa [ht, hp1, hp2, hp3, bind, Except.bind] using h
  cases hy : tallySigOp s3 with
  | error e => simp [ht, hp1, hp2, hp3, hy, bind, Except.bind] at h
  | ok s4 =>
  cases hc : checkTapscriptPubKeyEncoding env pk with
  | error e => simp [ht, hp1, hp2, hp3, hy, hc, bind, Except.bind] at h
  | ok u =>
  cases hn : newBaseTapscriptSigVerifier ops pk (b :: sg) with
  | error e => simp [ht, hp1, hp2, hp3, hy, hc, hnb, hn, bind, Except.bind] at h
  | ok v =>
  simp only [ht, hp1, hp2, hp3, hy, hc, hnb, hn, bind, Except.bind, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, List.length_cons, bne_iff_ne, ne_eq,
    Nat.add_one_ne_zero, not_false_eq_true] at h ⊢
  obtain ⟨-, hok⟩ := verify_restrictTap hf v (SigEnv.codeSepPos s4)
  cases hr : v.verify (ops.restrictTap f) (SigEnv.codeSepPos s4) with
  | error e => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    cases hval : r.sigValid
    · simp [hval] at h
    · rw [hok r hr hval]
      exact h

end Sig
end TxscriptEngine
end Perennial
