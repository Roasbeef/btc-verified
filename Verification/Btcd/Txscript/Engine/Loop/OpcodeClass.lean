import Txscript.Engine.Handler

/-!
  # The opcode classifiers `executeOpcode` calls

  `executeOpcode` (`engine.go:524-588`) classifies the opcode byte with three
  `switch`-based helpers before dispatch (`engine.go:404-470`):

  * `isOpcodeDisabled(b)`: true exactly for the fifteen disabled opcodes
    (`OP_CAT` … `OP_RSHIFT`);
  * `isOpcodeAlwaysIllegal(b)`: true exactly for `OP_VERIF` and
    `OP_VERNOTIF`;
  * `isOpcodeConditional(b)`: true exactly for `OP_IF`, `OP_NOTIF`,
    `OP_ELSE`, `OP_ENDIF`.

  Each triple states the returned Boolean as a decision on the byte's value.
  For the disabled opcodes the decision is the Lean rule's
  `(Opcode.ofByte b).isDisabled`, by the kernel-checked agreement of the two
  tables on all 256 bytes (`isOpcodeDisabled_table`).

  Snapshot bodies unfolded: `isOpcodeDisabled`, `isOpcodeAlwaysIllegal`,
  `isOpcodeConditional` (`Engine.lean`).

  Checked claims:
  * `wpIsOpcodeDisabled`: `isOpcodeDisabled(b)` returns
    `(Opcode.ofByte b).isDisabled`.
  * `wpIsOpcodeAlwaysIllegal`: `isOpcodeAlwaysIllegal(b)` returns whether
    `b` is `0x65` or `0x66`.
  * `wpIsOpcodeConditional`: `isOpcodeConditional(b)` returns whether `b`
    is one of `0x63`, `0x64`, `0x67`, `0x68`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open _root_.BtcVerified.Script (Opcode)

namespace TxscriptEngine

/-- The byte list of the Go `isOpcodeDisabled` switch, as a decision. -/
def goDisabled (b : w8) : Bool :=
  decide (b = W8 126 ∨ b = W8 127 ∨ b = W8 128 ∨ b = W8 129 ∨ b = W8 131 ∨ b = W8 132 ∨
    b = W8 133 ∨ b = W8 134 ∨ b = W8 141 ∨ b = W8 142 ∨ b = W8 149 ∨ b = W8 150 ∨
    b = W8 151 ∨ b = W8 152 ∨ b = W8 153)

/-- On every byte, the Go switch of `isOpcodeDisabled` and the Lean rule's
`isDisabled` agree. -/
theorem isOpcodeDisabled_table :
    ∀ b : w8, goDisabled b = (Opcode.ofByte (UInt8.ofBitVec b)).isDisabled := by
  decide +kernel

/-- Whether a byte is `OP_VERIF` (`0x65`) or `OP_VERNOTIF` (`0x66`). -/
def goAlwaysIllegal (b : w8) : Bool := decide (b = W8 101 ∨ b = W8 102)

/-- Whether a byte is `OP_IF`, `OP_NOTIF`, `OP_ELSE` or `OP_ENDIF`
(`0x63`, `0x64`, `0x67`, `0x68`). -/
def goConditional (b : w8) : Bool :=
  decide (b = W8 99 ∨ b = W8 100 ∨ b = W8 103 ∨ b = W8 104)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `isOpcodeDisabled(b)` returns whether the Lean rule calls the opcode `b`
disabled. -/
theorem wpIsOpcodeDisabled
    [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl] (b : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.isOpcodeDisabled [])) (Val #b))
    {{ RET #((Opcode.ofByte (UInt8.ofBitVec b)).isDisabled); True }} := by
  rw [← isOpcodeDisabled_table]
  generalize hr : goDisabled b = r
  unfold goDisabled at hr
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (have hr' : r = true := by simp_all
       subst hr'; iapply HΦ; try itrivial)
    | (have hr' : r = false := by simp_all
       subst hr'; iapply HΦ; try itrivial)

/-- `isOpcodeAlwaysIllegal(b)` returns whether `b` is `OP_VERIF` or
`OP_VERNOTIF`. -/
theorem wpIsOpcodeAlwaysIllegal
    [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
    (b : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.isOpcodeAlwaysIllegal [])) (Val #b))
    {{ RET #(goAlwaysIllegal b); True }} := by
  generalize hr : goAlwaysIllegal b = r
  unfold goAlwaysIllegal at hr
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (have hr' : r = true := by simp_all
       subst hr'; iapply HΦ; try itrivial)
    | (have hr' : r = false := by simp_all
       subst hr'; iapply HΦ; try itrivial)

/-- `isOpcodeConditional(b)` returns whether `b` is `OP_IF`, `OP_NOTIF`,
`OP_ELSE` or `OP_ENDIF`. -/
theorem wpIsOpcodeConditional
    [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
    (b : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.isOpcodeConditional [])) (Val #b))
    {{ RET #(goConditional b); True }} := by
  generalize hr : goConditional b = r
  unfold goConditional at hr
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (have hr' : r = true := by simp_all
       subst hr'; iapply HΦ; try itrivial)
    | (have hr' : r = false := by simp_all
       subst hr'; iapply HΦ; try itrivial)

end

end TxscriptEngine
end Perennial
