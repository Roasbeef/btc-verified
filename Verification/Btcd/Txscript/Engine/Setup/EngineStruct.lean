import Txscript.Sighash.Struct
import Txscript.Tokenizer.State
import TxscriptStack

/-!
  # Struct points-to instances for the engine and its stacks

  `NewEngine` builds the engine as a struct value (`vm := Engine{…}`) and
  allocates it; its stacks are `stack` structs embedded by value. A
  whole-struct points-to needs a `TypedPointsto` instance, which Goose's
  `proofgen` generates; this file states the two instances in that form,
  proved by the tactics `proofgen` emits, and the lemmas that split a struct
  points-to into its fields' points-tos. Nothing is assumed beyond the
  snapshot's per-type `TypeAssumptions`.

  Checked claims:
  * `Engine_fields`, `stack_fields`: a struct points-to is its fields'
    points-tos (at the same fraction).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProofMode
noncomputable section
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

section stack
variable [txscript.v2.stack.TypeAssumptions]

/-- Points-to of a `stack`: one points-to per field (Goose `proofgen`). -/
noncomputable instance stack_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.stack where
  typedPointstoDef l v dq := iprop(
    "stk" ∷ typedPointsto (structFieldRef txscript.v2.stack go!"stk" l) v.stk' dq ∗
    "verifyMinimalData" ∷
      typedPointsto (structFieldRef txscript.v2.stack go!"verifyMinimalData" l)
        v.verifyMinimalData' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `stack` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance stack_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.stack txscript.v2.stack.underlying := by
  solve_into_val_typed_struct

/-- A `stack` points-to is its fields' points-tos (at the same fraction). -/
theorem stack_fields (l : Loc) (v : txscript.v2.stack) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.stack go!"stk" l) v.stk' dq ∗
      typedPointsto (structFieldRef txscript.v2.stack go!"verifyMinimalData" l)
        v.verifyMinimalData' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, -⟩, -⟩
  iframe

end stack

section engine
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions]

/-- Points-to of an `Engine`: one points-to per field (Goose `proofgen`). -/
noncomputable instance Engine_typed_pointsto :
    TypedPointsto (GF := GF) txscript.v2.Engine where
  typedPointstoDef l v dq := iprop(
    "flags" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"flags" l) v.flags' dq ∗
    "tx" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"tx" l) v.tx' dq ∗
    "txIdx" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"txIdx" l) v.txIdx' dq ∗
    "version" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"version" l) v.version' dq ∗
    "bip16" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"bip16" l) v.bip16' dq ∗
    "sigCache" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"sigCache" l) v.sigCache' dq ∗
    "hashCache" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"hashCache" l) v.hashCache' dq ∗
    "prevOuts" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"prevOuts" l) v.prevOuts' dq ∗
    "scripts" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"scripts" l) v.scripts' dq ∗
    "scriptIdx" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"scriptIdx" l) v.scriptIdx' dq ∗
    "opcodeIdx" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"opcodeIdx" l) v.opcodeIdx' dq ∗
    "lastCodeSep" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"lastCodeSep" l) v.lastCodeSep' dq ∗
    "tokenizer" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"tokenizer" l) v.tokenizer' dq ∗
    "savedFirstStack" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"savedFirstStack" l) v.savedFirstStack' dq ∗
    "dstack" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"dstack" l) v.dstack' dq ∗
    "astack" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"astack" l) v.astack' dq ∗
    "condStack" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"condStack" l) v.condStack' dq ∗
    "numOps" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"numOps" l) v.numOps' dq ∗
    "witnessVersion" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"witnessVersion" l) v.witnessVersion' dq ∗
    "witnessProgram" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"witnessProgram" l) v.witnessProgram' dq ∗
    "inputAmount" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"inputAmount" l) v.inputAmount' dq ∗
    "taprootCtx" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"taprootCtx" l) v.taprootCtx' dq ∗
    "stepCallback" ∷ typedPointsto (structFieldRef txscript.v2.Engine go!"stepCallback" l) v.stepCallback' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- An `Engine` value is typed by its underlying struct type (Goose `proofgen`). -/
noncomputable instance Engine_into_val_typed :
    IntoValTypedUnderlying (GF := GF) txscript.v2.Engine txscript.v2.Engine.underlying := by
  solve_into_val_typed_struct

/-- An `Engine` points-to is its fields' points-tos (at the same fraction). -/
theorem Engine_fields (l : Loc) (v : txscript.v2.Engine) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢
      typedPointsto (structFieldRef txscript.v2.Engine go!"flags" l) v.flags' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"tx" l) v.tx' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"txIdx" l) v.txIdx' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"version" l) v.version' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"bip16" l) v.bip16' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"sigCache" l) v.sigCache' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"hashCache" l) v.hashCache' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"prevOuts" l) v.prevOuts' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"scripts" l) v.scripts' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"scriptIdx" l) v.scriptIdx' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"opcodeIdx" l) v.opcodeIdx' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"lastCodeSep" l) v.lastCodeSep' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"tokenizer" l) v.tokenizer' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"savedFirstStack" l) v.savedFirstStack' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"dstack" l) v.dstack' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"astack" l) v.astack' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"condStack" l) v.condStack' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"numOps" l) v.numOps' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"witnessVersion" l) v.witnessVersion' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"witnessProgram" l) v.witnessProgram' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"inputAmount" l) v.inputAmount' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"taprootCtx" l) v.taprootCtx' dq ∗
      typedPointsto (structFieldRef txscript.v2.Engine go!"stepCallback" l) v.stepCallback' dq := by
  rw [typedPointsto_unseal_eq]
  dsimp only [typedPointstoDef]
  iintro ⟨⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21, H22, -⟩, -⟩
  iframe

end engine

end

end Setup
end TxscriptEngine
end
end Perennial
