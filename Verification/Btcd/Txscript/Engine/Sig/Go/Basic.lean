import Txscript.Engine.Trivial
import Txscript.Engine.Sig.Error

/-!
  # Shared definitions of the signature-opcode triples

  ## Go error values against `SigError` outcomes

  The Go-order models (`Engine/Sig/`) return `Except SigError _`. The
  Perennial triples of this directory relate the `error` interface a Go
  function returns to the model's outcome:

  * `IsScriptErrorValue err`: `err` is a script `Error` struct converted to
    `error` (what `scriptError(code, desc)` returns, `Convert Error.ty go.error`).
  * `ScriptErrRel r err`: nil on success, a script `Error` on failure. The three
    encoding checks and `tallysigOp` satisfy it.
  * `SigErrRel ecdsaErr r err`: nil on success; the value `ecdsaErr` of the
    package variable `errECDSAParse` on `.ecdsaParse`; otherwise non-nil, and a
    script `Error` when the model's error is one (`SigError.isScriptError`).
    `opcodeCheckSig` only distinguishes these classes (`errors.As`).

  ## Slice facts

  `sliceLen_eq_iff`: a slice's length word is `n` exactly when its list has
  `n` items; `ofBitVec_eq_iff`: a Go byte read as a Lean byte.

  Checked claims:
  * `sliceLen_eq_iff`, `ofBitVec_eq_iff`.
  * `isScriptErrorValue_ne_nil`: a script `Error` value is not nil.
  * `ScriptErrRel.sigErrRel`: a script-error outcome whose errors are script
    errors other than `.ecdsaParse` is also a `SigErrRel` outcome.
-/

namespace Perennial
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig

/-- A slice's length word is `W64 n` exactly when its list has `n` items. -/
theorem sliceLen_eq_iff {sl : GoSlice} {α : Type} {xs : List α}
    (h : xs.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) (n : Nat) (hn : n < 2 ^ 63) :
    sl.len = W64 n ↔ xs.length = n := by
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  unfold sint.nat
  constructor
  · intro e; rw [e]; word
  · intro e; word

/-- Index `0` is in bounds of a slice holding a non-empty list. -/
theorem idx0_inBounds {sl : GoSlice} {α : Type} {b : α} {rest : List α}
    (h : (b :: rest).length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) :
    0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
  obtain ⟨h1, h2⟩ := h
  unfold sint.nat at h1
  simp only [List.length_cons] at h1
  have h0 : sint.Z (W64 0) = 0 := rfl
  have h3 : sint.Z sl.len = BitVec.toInt sl.len := rfl
  rw [h0, h3]
  omega

/-- A Go byte read as a Lean byte equals `c` exactly when it is `c`'s bits. -/
theorem ofBitVec_eq_iff (b : w8) (c : UInt8) : UInt8.ofBitVec b = c ↔ b = c.toBitVec := by
  constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

section
variable [GooseExts] [GoSemanticsFunctions] [GoGlobalContext]

/-- `err` is a script `Error` struct converted to `error`. -/
def IsScriptErrorValue (err : GoInterface) : Prop :=
  ∃ (code : w64) (d : GoString),
    err = interface.mkOk txscript.v2.Error.ty #(txscript.v2.Error.mk code d)

/-- A script `Error` value is not nil. -/
theorem isScriptErrorValue_ne_nil {err : GoInterface} (h : IsScriptErrorValue err) :
    err ≠ interface.nil := by
  obtain ⟨code, d, rfl⟩ := h
  simp [interface.mkOk]

/-- The Go error is the outcome of a check whose failures are script errors:
nil on success, a script `Error` on failure. -/
def ScriptErrRel {α : Type} : Except SigError α → GoInterface → Prop
  | .ok _, err => err = interface.nil
  | .error _, err => IsScriptErrorValue err

/-- The Go error is the model's outcome: nil on success; the value `ecdsaErr`
of `errECDSAParse` on `.ecdsaParse`; otherwise a non-nil error that is a
script `Error` whenever the model's error is one. -/
def SigErrRel {α : Type} (ecdsaErr : GoInterface) : Except SigError α → GoInterface → Prop
  | .ok _, err => err = interface.nil
  | .error .ecdsaParse, err => err = ecdsaErr
  | .error e, err => err ≠ interface.nil ∧ (e.isScriptError = true → IsScriptErrorValue err)

/-- A check whose model errors are never `.ecdsaParse` and whose Go errors are
script errors relates to its outcome as `SigErrRel` does. -/
theorem ScriptErrRel.sigErrRel {α : Type} {r : Except SigError α} {err : GoInterface}
    (ecdsaErr : GoInterface) (h : ScriptErrRel r err) (hne : ∀ e, r = .error e → e ≠ .ecdsaParse) :
    SigErrRel ecdsaErr r err := by
  cases r with
  | ok a => exact h
  | error e =>
    have he := hne e rfl
    cases e <;> first
      | exact absurd rfl he
      | exact ⟨isScriptErrorValue_ne_nil h, fun _ => h⟩

end

end Sig
end TxscriptEngine
end Perennial
