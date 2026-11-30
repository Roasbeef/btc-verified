import Txscript.Engine.Loop.DispatchBytes.Range0
import Txscript.Engine.Loop.DispatchBytes.Range1
import Txscript.Engine.Loop.DispatchBytes.Range2
import Txscript.Engine.Loop.DispatchBytes.Range3
import Txscript.Engine.Loop.DispatchBytes.Range4
import Txscript.Engine.Loop.DispatchBytes.Range5
import Txscript.Engine.Loop.DispatchBytes.Range6
import Txscript.Engine.Loop.DispatchBytes.Range7

/-!
  # `dispatchOpcode` calls the handler of its byte

  The eight `DispatchBytes/Range*` modules prove, for each opcode byte `n`,
  that the translated `switch` of `vm.dispatchOpcode(op, data)` reaches the
  call `handlerOf n (op, data, vm)` and returns what it returns. This module
  joins them into one statement over an arbitrary byte.

  The statement is a rule on triples: any specification of the handler call
  whose precondition holds the opcode struct (`ownOpcode`, read-only, which
  the switch reads `op.value` from) is a specification of the dispatch.
  `Table.lean` instantiates it with the handler refinement theorems.

  Checked claims:
  * `wpDispatchOpcode`: for every byte `v`, a triple of
    `handlerOf v.toNat (op, data, vm)` from `P ∗ ownOpcode op v name` is a
    triple of `vm.dispatchOpcode(op, data)` with the same pre- and
    postcondition.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine

/-- A byte is the `W8` of its value. -/
theorem w8_eq_W8_toNat (v : w8) : v = W8 (v.toNat : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp [W8]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

/-- **`dispatchOpcode`.** For every opcode byte `v`: whatever the call
`handlerOf v.toNat (op, data, vm)` guarantees from `P` and the opcode struct
holding `v`, `vm.dispatchOpcode(op, data)` guarantees from the same. -/
theorem wpDispatchOpcode (vm opp : Loc) (dataSl : GoSlice) (v : w8) (name : GoString)
    (P : IProp GF) (Q : GoInterface → IProp GF)
    (hh : {{ P ∗ ownOpcode opp v name }}
      (App (App (App (Val #(functions (handlerOf v.toNat) [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
      {{ (err : GoInterface), RET #err; Q err }}) :
    {{ (P ∗ ownOpcode opp v name : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"dispatchOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err; Q err }} := by
  have hlt : v.toNat < 256 := v.isLt
  generalize hn : v.toNat = n at hh hlt
  have hv : v = W8 (n : Int) := by rw [← hn]; exact w8_eq_W8_toNat v
  subst hv
  by_cases h0 : n < 32
  · exact wpDispatchOpcode_range0 vm opp dataSl n ⟨Nat.zero_le _, h0⟩ name P Q hh
  by_cases h1 : n < 64
  · exact wpDispatchOpcode_range1 vm opp dataSl n ⟨by omega, h1⟩ name P Q hh
  by_cases h2 : n < 96
  · exact wpDispatchOpcode_range2 vm opp dataSl n ⟨by omega, h2⟩ name P Q hh
  by_cases h3 : n < 128
  · exact wpDispatchOpcode_range3 vm opp dataSl n ⟨by omega, h3⟩ name P Q hh
  by_cases h4 : n < 160
  · exact wpDispatchOpcode_range4 vm opp dataSl n ⟨by omega, h4⟩ name P Q hh
  by_cases h5 : n < 192
  · exact wpDispatchOpcode_range5 vm opp dataSl n ⟨by omega, h5⟩ name P Q hh
  by_cases h6 : n < 224
  · exact wpDispatchOpcode_range6 vm opp dataSl n ⟨by omega, h6⟩ name P Q hh
  · exact wpDispatchOpcode_range7 vm opp dataSl n ⟨by omega, hlt⟩ name P Q hh

end

end TxscriptEngine
end Perennial
