import Txscript.Stack.Loops
import Txscript.Stack.Depth
import Txscript.Engine.Setup.EngineStruct

/-!
  # Initialising the data stack from a witness: `setStack`, `SetStack`

  `verifyWitnessProgram` starts the witness script on the witness elements it
  keeps: `vm.SetStack(data)` calls `setStack(&vm.dstack, data)`, which empties
  the stack (`DropN(Depth())`) and pushes `data[0]`, `data[1]`, … in order,
  so the last element ends on top. On the Lean side, whose stacks are top
  first, the stack is `data.reverse`, which is what the rule's
  `verifyWitnessProgram` passes to `executeWitnessScript` (`witness.reverse`
  for P2WPKH, `witness.dropLast.reverse` for P2WSH).

  Snapshot bodies unfolded: `setStack`, `Engine.SetStack` (`Engine.lean`);
  through their triples `stack.Depth`, `stack.DropN`, `stack.PushByteArray`.

  Checked claims:
  * `wpSetStack`: on a represented stack of fewer than `2 ^ 31` items and a
    slice of read-only elements `data`, `setStack` leaves the stack
    representing `data.reverse`.
  * `wpEngineSetStack`: `vm.SetStack(data)` does so on `vm.dstack`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- A slice of byte slices holding, read-only, the elements `data`. -/
def ownElements (dsl : GoSlice) (data : List (List w8)) : IProp GF :=
  iprop(∃ ws : List GoSlice, dsl ↦*□ ws ∗ ⌜ws.length = data.length⌝ ∗
    [∗list] x ∈ ws.zip data, x.1 ↦*□ x.2)

instance ownElements_persistent (dsl : GoSlice) (data : List (List w8)) :
    Persistent (ownElements (GF := GF) dsl data) := by
  unfold ownElements; infer_instance

/-- On a represented stack of fewer than `2 ^ 31` items and a slice of
read-only elements `data`, `setStack(s, data)` leaves the stack representing
`data.reverse` (the last element on top), with the flag unchanged. -/
theorem wpSetStack [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
    (s : Loc) (minimal : Bool) (items : List (List w8)) (dsl : GoSlice)
    (data : List (List w8)) (fits : items.length < 2 ^ 31) :
    {{ (ownStack s minimal items ∗ ownElements dsl data : IProp GF) }}
      (App (App (Val #(functions txscript.v2.setStack [])) (Val #s)) (Val #dsl))
    {{ RET #(); ownStack s minimal data.reverse }} := by
  wp_start as ⟨Hst, #Hel⟩
  unfold ownElements
  icases Hel with ⟨%ws, #Hws, %Hwl, #Hitems⟩
  ihave %Hwslen := ownSlice_len $$ Hws
  wp_auto
  wp_apply wpDepth s minimal items $$ [$Hst] as Hst
  wp_apply wpDropN s minimal items (W32 items.length) fits $$ [$Hst] as %err Hst
  ihave Hst : ownStack (GF := GF) s minimal [] $$ [Hst]
  · have hz : sint.Z (W32 (items.length : Int)) = items.length := by
      have := TxscriptTokenizer.sint_W32 (items.length : Int) ⟨by omega, by omega⟩
      exact this
    rw [hz]
    by_cases h0 : (items.length : Int) < 1
    · rw [ite_eq_left h0]
      icases Hst with ⟨-, Hst⟩
      have : items = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      iexact Hst
    · rw [ite_eq_right h0, ite_eq_left (by simp)]
      icases Hst with ⟨-, Hst⟩
      simp only [Int.toNat_natCast, List.drop_length]
      iexact Hst
  rename_i ki_ptr
  irename : (ki_ptr ↦ zero_val w64 : IProp GF) => ki
  ihave IH : iprop(∃ (n k : w64),
      "i" ∷ i_ptr ↦ n ∗ "ki" ∷ ki_ptr ↦ k ∗
      "Hst" ∷ ownStack s minimal (data.take (sint.Z n).toNat).reverse ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z dsl.len⌝) $$ [i ki Hst]
  · iexists (W64 0), zero_val w64
    simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero,
      List.reverse_nil]
    iframe
    ipureintro
    exact ⟨le_refl _, Hwslen.2⟩
  wp_for IH
  have e2 : sint.nat dsl.len = (sint.Z dsl.len).toNat := rfl
  by_cases live : sint.Z n < sint.Z dsl.len
  · rw [decide_eq_true live]
    cleanup_bool_decide
    wp_auto
    have hk : (sint.Z n).toNat < ws.length := by omega
    obtain ⟨w, hw⟩ : ∃ w, ws[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨x, hx⟩ : ∃ x, data[(sint.Z n).toNat]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave Hw := BigSepL.bigSepL_lookup (Φ := fun _ y => (y.1 ↦*□ y.2 : IProp GF))
      (i := (sint.Z n).toNat) (x := (w, x))
      (by simp [List.getElem?_zip_eq_some, hw, hx]) $$ Hitems
    simp only
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index dsl (sint.Z n) ws DFrac.discard w Hn.1 $$ [] as -
    · iframe Hws; ipureintro; exact hw
    rw [ite_eq_left ⟨Hn.1, live⟩]
    wp_apply wp_load_slice_index dsl (sint.Z n) ws DFrac.discard w Hn.1 $$ [] as -
    · iframe Hws; ipureintro; exact hw
    wp_apply wpPushByteArray s minimal _ w x $$ [$Hst $Hw] as Hst
    wp_for_post
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    iexists _, _
    iframe
    have htake : (List.take (sint.Z (n + W64 1)).toNat data).reverse =
        x :: (List.take (sint.Z n).toNat data).reverse := by
      rw [advance, show (sint.Z n + 1).toNat = (sint.Z n).toNat + 1 by omega,
        List.take_add_one, hx]
      simp
    rw [htake]
    iframe
    ipureintro
    omega
  · rw [decide_eq_false live]
    simp only [Bool.false_eq_true, ite_false]
    wp_auto
    have hall : (sint.Z n).toNat = data.length := by omega
    rw [hall, List.take_length]
    iapply HΦ
    iexact Hst

variable [wire.v2.MsgTx.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]

/-- `vm.SetStack(data)`, on a represented data stack `vm.dstack` of fewer
than `2 ^ 31` items and a slice of read-only elements `data`, leaves
`vm.dstack` representing `data.reverse`. -/
theorem wpEngineSetStack [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
    (vm : Loc) (minimal : Bool) (items : List (List w8)) (dsl : GoSlice)
    (data : List (List w8)) (fits : items.length < 2 ^ 31) :
    {{ (ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal items ∗
        ownElements dsl data : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"SetStack"))
        (Val #dsl))
    {{ RET #(); ownStack (structFieldRef txscript.v2.Engine go!"dstack" vm) minimal
        data.reverse }} := by
  wp_start as ⟨Hst, #Hel⟩
  wp_auto
  wp_apply wpSetStack _ minimal items dsl data fits $$ [$Hst $Hel] as Hst
  iapply HΦ
  iexact Hst

end

end
end Setup
end TxscriptEngine
end Perennial
