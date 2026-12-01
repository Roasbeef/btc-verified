import Txscript.Engine.Trivial
import Txscript.Crypto.Contracts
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

  The tactic `merge_two_goals` closes the second of two goals with the first
  when their types agree, so that two branches of a handler proof that reach
  the same program point share one proof.

  Checked claims:
  * `sliceLen_eq_iff`, `ofBitVec_eq_iff`.
  * `isScriptErrorValue_ne_nil`: a script `Error` value is not nil.
  * `SigErrRel.of_ne`: a model error other than `.ecdsaParse` is a non-nil
    Go error, a script `Error` when the model's error is a script error.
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

/-- An in-bounds natural index `n` of a slice, as a word `i`: the bounds Go
checks hold, and the slice's element there is the list's. -/
theorem sliceIdx {sl : GoSlice} {xs : List w8}
    (h : xs.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) (i : w64) (n : Nat)
    (hi : sint.Z i = n) (hn : n < xs.length) :
    (0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len) ∧ xs[(sint.Z i).toNat]? = some (xs.getD n 0) := by
  obtain ⟨h1, h2⟩ := h
  unfold sint.nat at h1
  have h3 : sint.Z sl.len = BitVec.toInt sl.len := rfl
  refine ⟨⟨by omega, by rw [hi]; omega⟩, ?_⟩
  rw [hi, Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rfl

/-- A slice's signed length is its list's length. -/
theorem sliceLen_Z {sl : GoSlice} {α : Type} {xs : List α}
    (h : xs.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) : sint.Z sl.len = (xs.length : Int) := by
  obtain ⟨h1, h2⟩ := h
  unfold sint.nat at h1
  have h3 : sint.Z sl.len = BitVec.toInt sl.len := rfl
  omega

/-- A small natural literal as an `int` word has its value. -/
theorem sint_W64_nat (n : Nat) (h : n < 2 ^ 63) : sint.Z (W64 (n : Int)) = (n : Int) := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

/-- A byte zero-extended to `int` keeps its value. -/
theorem sint_W64_uint_w8 (b : w8) : sint.Z (W64 (uint.Z b)) = (b.toNat : Int) := by
  have h : uint.Z b = (b.toNat : Int) := rfl
  have hlt := b.isLt
  rw [h]
  word

/-- A subslice from `a` of length `n`. -/
theorem subslice_add {α : Type} (xs : List α) (a n : Nat) :
    subslice a (a + n) xs = (xs.drop a).take n := by
  simp [subslice, List.drop_take]

/-- Two `int` words are equal exactly when their signed values are. -/
theorem w64_eq_iff_sint (a b : w64) : a = b ↔ sint.Z a = sint.Z b := by
  constructor
  · rintro rfl; rfl
  · intro h; exact BitVec.toInt_inj.mp h

/-- The sum of two small non-negative `int` words is exact. -/
theorem sint_add_small (a b : w64) (ha : 0 ≤ sint.Z a ∧ sint.Z a < 2 ^ 61)
    (hb : 0 ≤ sint.Z b ∧ sint.Z b < 2 ^ 61) : sint.Z (a + b) = sint.Z a + sint.Z b := by
  word

/-- The difference of two small non-negative `int` words is exact. -/
theorem sint_sub_small (a b : w64) (ha : 0 ≤ sint.Z a ∧ sint.Z a < 2 ^ 61)
    (hb : 0 ≤ sint.Z b ∧ sint.Z b < 2 ^ 61) : sint.Z (a - b) = sint.Z a - sint.Z b := by
  word

/-- Decrementing a positive `int` word is exact. -/
theorem sint_sub_one (a : w64) (h : 1 ≤ sint.Z a) : sint.Z (a - W64 1) = sint.Z a - 1 := by
  word

/-- A byte widened to `uint32` (Go's `SigHashType(b)`) is the Lean widening. -/
theorem ofBitVec_W32_uint (b : w8) :
    UInt32.ofBitVec (W32 (uint.Z b)) = (UInt8.ofBitVec b).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h1 : (UInt32.ofBitVec (W32 (uint.Z b))).toNat = (W32 (uint.Z b)).toNat := rfl
  have h2 : uint.Z b = (b.toNat : Int) := rfl
  have hlt := b.isLt
  rw [h1, UInt8.toNat_toUInt32, h2]
  have : (W32 (b.toNat : Int)).toNat = b.toNat := by
    simp only [W32, BitVec.toNat_ofInt]; omega
  rw [this]; rfl

/-- Reading a Go byte list as Lean bytes keeps each byte's value. -/
theorem toU8_getD_toNat (xs : List w8) (i : Nat) :
    ((TxscriptCrypto.toU8 xs).getD i 0).toNat = (xs.getD i 0).toNat := by
  simp only [TxscriptCrypto.toU8, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

/-- An `if` whose condition holds is its first branch. -/
theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- An `if` whose condition fails is its second branch. -/
theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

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

/-- A model failure other than `.ecdsaParse` relates to a non-nil Go error
that is a script `Error` whenever the model's error is a script error. -/
theorem SigErrRel.of_ne {α : Type} {E err : GoInterface} {e : SigError}
    (h : SigErrRel (α := α) E (.error e) err) (hne : e ≠ .ecdsaParse) :
    err ≠ interface.nil ∧ (e.isScriptError = true → IsScriptErrorValue err) := by
  cases e <;> first | exact absurd rfl hne | exact h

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

open Lean Elab Tactic Meta in
/-- `merge_two_goals`: close the second goal with the first when their types
agree, so that two branches reaching the same program point share one proof. -/
elab "merge_two_goals" : tactic => do
  match ← getGoals with
  | g1 :: g2 :: rest =>
    let t1 ← g1.getType
    g2.withContext do
      let t2 ← g2.getType
      unless ← isDefEq t1 t2 do
        throwError m!"merge_two_goals: the goals differ:{indentExpr t1}\n----{indentExpr t2}"
    g2.assign (mkMVar g1)
    setGoals (g1 :: rest)
  | _ => throwError "merge_two_goals: two goals expected"

end Sig
end TxscriptEngine
end Perennial
