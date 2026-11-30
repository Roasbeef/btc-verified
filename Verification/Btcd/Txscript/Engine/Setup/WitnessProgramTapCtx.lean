import Txscript.Engine.Setup.EngineStruct

/-!
  # The taproot execution context: struct points-to and `newTaprootExecutionCtx`

  For a Taproot spend, `verifyWitnessProgram` allocates the taproot
  execution context with `newTaprootExecutionCtx(int32(witness.SerializeSize()))`
  (`engine.go`, fork commit `520cb47`), which returns a pointer to
  `taprootExecutionCtx{codeSepPos: blankCodeSepValue, sigOpsBudget:
  sigOpsDelta + inputWitnessSize}`; the method then writes its `annex`,
  `tapLeafHash` and `mustSucceed` fields. This file states the struct
  points-to instance in the form Goose's `proofgen` emits (proved by the
  tactics it emits), splits a struct points-to into its fields, and proves the
  constructor.

  Checked claims:
  * `taprootExecutionCtx_fields`: a struct points-to is its fields'
    points-tos (at the same fraction).
  * `wpNewTaprootExecutionCtx`: the constructor returns a fresh non-`nil`
    pointer whose fields are the `nil` annex, `codeSepPos` `0xFFFFFFFF`, the
    zero tapleaf hash, the budget `50 + inputWitnessSize` (32-bit) and
    `mustSucceed` false.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [chainhash.v2.Hash.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]

local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- Points-to of a `taprootExecutionCtx`: one points-to per field (Goose
`proofgen`). -/
noncomputable instance taprootExecutionCtx_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.taprootExecutionCtx where
  typedPointstoDef l v dq := iprop(
    "annex" ∷ typedPointsto (tapField go!"annex" l) v.annex' dq ∗
    "codeSepPos" ∷ typedPointsto (tapField go!"codeSepPos" l) v.codeSepPos' dq ∗
    "tapLeafHash" ∷ typedPointsto (tapField go!"tapLeafHash" l) v.tapLeafHash' dq ∗
    "sigOpsBudget" ∷ typedPointsto (tapField go!"sigOpsBudget" l) v.sigOpsBudget' dq ∗
    "mustSucceed" ∷ typedPointsto (tapField go!"mustSucceed" l) v.mustSucceed' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `taprootExecutionCtx` value is typed by its underlying struct type
(Goose `proofgen`). -/
noncomputable instance taprootExecutionCtx_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.taprootExecutionCtx
      txscript.v2.taprootExecutionCtx.underlying := by
  solve_into_val_typed_struct

/-- A `taprootExecutionCtx` points-to is its fields' points-tos (at the same
fraction). -/
theorem taprootExecutionCtx_fields (l : Loc) (v : txscript.v2.taprootExecutionCtx)
    (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (tapField go!"annex" l) v.annex' dq ∗
      typedPointsto (tapField go!"codeSepPos" l) v.codeSepPos' dq ∗
      typedPointsto (tapField go!"tapLeafHash" l) v.tapLeafHash' dq ∗
      typedPointsto (tapField go!"sigOpsBudget" l) v.sigOpsBudget' dq ∗
      typedPointsto (tapField go!"mustSucceed" l) v.mustSucceed' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, -⟩, -⟩
  iframe

/-- `newTaprootExecutionCtx(size)` returns a fresh non-`nil` pointer to a
context with the `nil` annex, `codeSepPos` `0xFFFFFFFF`, the zero tapleaf
hash, the 32-bit budget `50 + size`, and `mustSucceed` false. -/
theorem wpNewTaprootExecutionCtx
    [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
    (size : w32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.newTaprootExecutionCtx [])) (Val #size))
    {{ (t : Loc), RET #t; ⌜t ≠ null⌝ ∗
        tapField go!"annex" t ↦ slice.nil ∗ tapField go!"codeSepPos" t ↦ W32 0xFFFFFFFF ∗
        tapField go!"tapLeafHash" t ↦ (zero_val chainhash.v2.Hash) ∗
        tapField go!"sigOpsBudget" t ↦ (W32 50 + size) ∗
        tapField go!"mustSucceed" t ↦ false }} := by
  wp_start as -
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  ihave ⟨H0, H1, H2, H3, H4⟩ := taprootExecutionCtx_fields _ _ _ $$ «$r0»
  iapply HΦ
  iframe
  ipureintro; exact Hnn

end

end Setup
end TxscriptEngine
end
end Perennial
