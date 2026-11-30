import Txscript.Engine.Setup.WitnessStack

/-!
  # Copying the data stack out: the `GetStack` contract

  At the end of the scriptSig under BIP16, `Step` saves the data stack with
  `vm.savedFirstStack = vm.GetStack()`. `GetStack` calls `getStack(&vm.dstack)`,
  which makes an array of `Depth()` slices and fills index `len - i - 1` with
  `PeekByteArray(i)` for each `i`, so the array lists the stack bottom first.
  On the Lean side, whose stacks are top first, the array holds
  `items.reverse`, read-only (`ownElements`, `Setup/WitnessStack.lean`).

  The snapshot passes `Depth()`'s `int32` result to `make` without a
  conversion, and the Goose semantics defines `make` on `int` lengths only,
  so the translated body cannot be run. `GetStackContract` states the triple
  of the Go source; the proofs that use it take it as a hypothesis.

  Checked claims: none; this module states a contract.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Exec

open Setup (ownElements)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]

/-- **The `GetStack` contract** (module header): on a represented data stack
of fewer than `2 ^ 31` items, `vm.GetStack()` returns a slice of read-only
elements `items.reverse` (bottom first) and leaves the stack unchanged. -/
def GetStackContract : Prop :=
  ∀ (vm : Loc) (minimal : Bool) (items : List (List w8)), items.length < 2 ^ 31 →
    {{ (ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"GetStack"))
        (Val #()))
    {{ (sl : GoSlice), RET #sl;
        ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items ∗
        ownElements sl items.reverse }}

end

end Exec
end TxscriptEngine
end Perennial
