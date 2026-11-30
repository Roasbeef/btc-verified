import Txscript.Engine.Loop.HandlerOf
import Mathlib.Tactic.IntervalCases

/-!
  # `dispatchOpcode` on the bytes 160 to 191

  One of eight modules that together cover the 256 opcode bytes (split so
  that they elaborate in parallel). For each byte, the proof runs the
  translated `switch` with the byte as a constant: every earlier `case`
  test evaluates to false, the matching one to true, and the case body
  calls `handlerOf n`.

  Checked claims:
  * `wpDispatchOpcode_range5`: for an opcode byte `n` with
    `160 ≤ n < 192`, `vm.dispatchOpcode(op, data)` behaves as the call
    `handlerOf n (op, data, vm)`: any triple of that call with the opcode
    struct in its precondition is a triple of the dispatch.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

set_option maxHeartbeats 0 in
-- 32 byte cases, each running the 256-way switch to the case of its byte
/-- For a byte `n` with `160 ≤ n < 192`: whatever a call of `handlerOf n` on
`(op, data, vm)` guarantees from `P` and the opcode struct holding `n`, the
call `vm.dispatchOpcode(op, data)` guarantees from the same. -/
theorem wpDispatchOpcode_range5 (vm opp : Loc) (dataSl : GoSlice) (n : Nat)
    (hn : 160 ≤ n ∧ n < 192) (name : GoString) (P : IProp GF) (Q : GoInterface → IProp GF)
    (hh : {{ P ∗ ownOpcode opp (W8 n) name }}
      (App (App (App (Val #(functions (handlerOf n) [])) (Val #opp)) (Val #dataSl))
        (Val #vm))
      {{ (err : GoInterface), RET #err; Q err }}) :
    {{ (P ∗ ownOpcode opp (W8 n) name : IProp GF) }}
      (App (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"dispatchOpcode"))
        (Val #opp)) (Val #dataSl))
    {{ (err : GoInterface), RET #err; Q err }} := by
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;>
  · simp (config := {decide := true}) only [handlerOf, ↓reduceIte] at hh
    wp_start as ⟨HP, #Hop⟩
    unfold ownOpcode
    icases Hop with ⟨#Hv, #Hn⟩
    wp_auto
    wp_apply hh $$ [$HP] as %err HQ
    · unfold ownOpcode; isplitr <;> iassumption
    iapply HΦ
    iexact HQ

end

end TxscriptEngine
end Perennial
