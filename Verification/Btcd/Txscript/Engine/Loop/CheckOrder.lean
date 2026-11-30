import Txscript.Engine.Loop.OpcodeClass

/-!
  # The generic opcode checks in the fork's order

  btcd's `executeOpcode` (`engine.go:524-588`) runs the checks every opcode
  is subject to in this order: the disabled opcodes, `OP_VERIF` and
  `OP_VERNOTIF`, then either the opcode count (outside tapscript, above
  `OP_16`) or the push size, the CONST_SCRIPTCODE rule, the return of a
  non-conditional opcode in a skipped branch, the MINIMALDATA push rule, and
  dispatch. The Lean `dispatch` checks the push size, counts the opcode,
  rejects disabled opcodes, then runs `runOpcode`. This module states the
  rule-side facts the `executeOpcode` proof (`Execute.lean`) uses to match
  the two orders, each as an equation for `dispatch` on the bytes of one Go
  branch.

  The facts about token data are what the tokenizer produces: an opcode
  above `OP_16` carries no data (`CountedNoData`). Under it the push-size
  check the rule applies to counted opcodes always passes, which is why the
  fork may skip it.

  Checked claims:
  * `dispatch_of_disabled`: a disabled opcode without data fails.
  * `dispatch_of_verIf`: `OP_VERIF` and `OP_VERNOTIF` without data fail, in
    executing and skipped branches.
  * `dispatch_of_enabled`: for an opcode that is neither, `dispatch` is the
    push-size check, `countOpcode`, then `runOpcode`.
  * `countOpcode_of_counted`, `countOpcode_of_uncounted`: the opcode count
    on the two sides of the fork's `taprootCtx == nil && value > OP_16`
    test.
  * `runOpcode_of_skipped`: in a skipped branch a non-conditional opcode is
    skipped.
  * `isConditional_eq_goConditional`: on bytes other than `OP_VERIF` and
    `OP_VERNOTIF`, the rule's `isConditional` is the fork's
    `isOpcodeConditional`.
-/

namespace Perennial
open github_com.btcsuite.btcd
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError Token)
open _root_.BtcVerified.Script.Interpreter (execute conditional countOpcode dispatch)

namespace TxscriptEngine

/-- The token shape the tokenizer guarantees: an opcode above `OP_16`
carries no data. -/
def CountedNoData (v : w8) (data : List UInt8) : Prop := 0x60 < v.toNat → data = []

/-- On the bytes other than `OP_VERIF` and `OP_VERNOTIF`, the rule's
conditional opcodes are the fork's `isOpcodeConditional` bytes. -/
theorem isConditional_eq_goConditional :
    ∀ b : w8, goAlwaysIllegal b = false →
      (Opcode.ofByte (UInt8.ofBitVec b)).isConditional = goConditional b := by
  decide +kernel

/-- `OP_VERIF` and `OP_VERNOTIF` mean `verIf` to the rule, and the disabled
bytes lie above `OP_16`. -/
theorem ofByte_of_goAlwaysIllegal :
    ∀ b : w8, goAlwaysIllegal b = true → Opcode.ofByte (UInt8.ofBitVec b) = .verIf := by
  decide +kernel

/-- The disabled opcodes lie above `OP_16`. -/
theorem lt_of_isDisabled :
    ∀ b : w8, (Opcode.ofByte (UInt8.ofBitVec b)).isDisabled = true → 0x60 < b.toNat := by
  decide +kernel

/-- `OP_VERIF` and `OP_VERNOTIF` lie above `OP_16`. -/
theorem lt_of_goAlwaysIllegal :
    ∀ b : w8, goAlwaysIllegal b = true → 0x60 < b.toNat := by
  decide +kernel

/-- `runOpcode` on `verIf` fails, executing or skipped. -/
theorem runOpcode_verIf (ctx : Context) (data : List UInt8) (nextByte : Nat) (s : ExecState) :
    ∃ e, runOpcode ctx data nextByte .verIf s = .error e := by
  unfold runOpcode
  split_ifs <;> simp_all [execute, conditional, Opcode.isConditional]

/-- A disabled opcode without data fails `dispatch`. -/
theorem dispatch_of_disabled (ctx : Context) (v : w8) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) (hd : (Opcode.ofByte (UInt8.ofBitVec v)).isDisabled = true)
    (hdata : CountedNoData v data) :
    ∃ e, dispatch ctx ⟨UInt8.ofBitVec v, data⟩ nextByte s = .error e := by
  have h0 : data = [] := hdata (lt_of_isDisabled v hd)
  subst h0
  rw [dispatch_eq]
  simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, hd]
  cases countOpcode ctx (UInt8.ofBitVec v) s <;> simp [bind, Except.bind]

/-- `OP_VERIF` and `OP_VERNOTIF` without data fail `dispatch`. -/
theorem dispatch_of_verIf (ctx : Context) (v : w8) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) (hi : goAlwaysIllegal v = true) (hdata : CountedNoData v data) :
    ∃ e, dispatch ctx ⟨UInt8.ofBitVec v, data⟩ nextByte s = .error e := by
  have h0 : data = [] := hdata (lt_of_goAlwaysIllegal v hi)
  subst h0
  rw [dispatch_eq]
  simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, ofByte_of_goAlwaysIllegal v hi]
  cases countOpcode ctx (UInt8.ofBitVec v) s with
  | error e => exact ⟨e, rfl⟩
  | ok s1 =>
    obtain ⟨e, he⟩ := runOpcode_verIf ctx [] nextByte s1
    exact ⟨e, by simp [bind, Except.bind, Opcode.isDisabled, he]⟩

/-- For an opcode that is not disabled, `dispatch` is the push-size check,
the opcode count, then `runOpcode`. -/
theorem dispatch_of_enabled (ctx : Context) (v : w8) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) (hd : (Opcode.ofByte (UInt8.ofBitVec v)).isDisabled = false) :
    dispatch ctx ⟨UInt8.ofBitVec v, data⟩ nextByte s =
      (if 520 < data.length then .error .pushSize else
        countOpcode ctx (UInt8.ofBitVec v) s >>= fun s1 =>
          runOpcode ctx data nextByte (Opcode.ofByte (UInt8.ofBitVec v)) s1) := by
  rw [dispatch_eq]
  simp only [hd, Bool.false_eq_true, ↓reduceIte]

/-- A counted opcode (pre-tapscript, above `OP_16`) adds one to the opcode
count, failing above 201. -/
theorem countOpcode_of_counted (ctx : Context) (v : w8) (s : ExecState)
    (ht : ctx.sigVersion.isPreTapscript = true) (hv : 0x60 < v.toNat) :
    countOpcode ctx (UInt8.ofBitVec v) s =
      (if 201 < s.opCount + 1 then .error .opCount
       else .ok { s with opCount := s.opCount + 1 }) := by
  unfold countOpcode
  have : 0x60 < (UInt8.ofBitVec v).toNat := hv
  simp only [ht, Bool.true_and, decide_eq_true_eq, this, ↓reduceIte]

/-- An opcode that is not counted (tapscript, or at most `OP_16`) leaves the
state unchanged. -/
theorem countOpcode_of_uncounted (ctx : Context) (v : w8) (s : ExecState)
    (h : ¬ (ctx.sigVersion.isPreTapscript = true ∧ 0x60 < v.toNat)) :
    countOpcode ctx (UInt8.ofBitVec v) s = .ok s := by
  unfold countOpcode
  have : ¬ (ctx.sigVersion.isPreTapscript = true ∧ 0x60 < (UInt8.ofBitVec v).toNat) := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, this, ↓reduceIte]

/-- In a skipped branch a non-conditional opcode is skipped. -/
theorem runOpcode_of_skipped (ctx : Context) (data : List UInt8) (nextByte : Nat) (op : Opcode)
    (s : ExecState) (he : s.conditions.all id = false) (hc : op.isConditional = false) :
    runOpcode ctx data nextByte op s = .ok s := by
  simp [runOpcode, he, hc]

end TxscriptEngine
end Perennial
