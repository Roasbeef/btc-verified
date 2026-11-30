import Txscript.Engine.Setup.WitnessProgramContracts
import Txscript.Stack.Peek

/-!
  # The two `verifyWitnessProgram` callee contracts, proved

  `WitnessProgramContracts.lean` states two callee contracts of the
  `verifyWitnessProgram` triple. Both are proved here from the translated
  bodies, given each function's `FuncUnfold` instance (the link every
  snapshot body has in these proofs):

  * `wire.VarIntSerializeSize(v)` (`wire/common.go`, translated with the
    other `wire/v2` declarations): three unsigned comparisons, returning `1`,
    `3`, `5` or `9`, which is `goVarIntSize` of the value.
  * `getStack(s)` (`engine.go`): `make([][]byte, int(s.Depth()))`, then for
    each index `i` the slot `len(array) - i - 1` gets `s.PeekByteArray(int32(i))`.
    On a stack of fewer than `2 ^ 31` items, `Depth()` is the item count, its
    conversion to `int` is exact, and every peek finds its item; the slice
    ends up holding the top-first items in reverse, bottom first.

  Snapshot bodies unfolded: `wire.VarIntSerializeSize` (`Wire.lean`),
  `getStack` (`Engine.lean`); through their triples `stack.Depth`,
  `stack.PeekByteArray`.

  Checked claims:
  * `varIntSerializeSizeContract_holds`: `VarIntSerializeSizeContract`
    holds.
  * `getStackContract_holds`: `GetStackContract` holds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup

/-- Setting position `a` of `a + 1` copies of `x` followed by `l` to `y` gives
`a` copies of `x`, then `y`, then `l`. -/
theorem set_replicate_append {α : Type} (a : Nat) (x y : α) (l : List α) :
    (List.replicate (a + 1) x ++ l).set a y = List.replicate a x ++ y :: l := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, List.set_cons_succ, ih, List.replicate_succ,
      List.cons_append]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With `wire.VarIntSerializeSize` unfolding to its translated body,
`VarIntSerializeSizeContract` holds: the call returns `goVarIntSize` of the
value. -/
theorem varIntSerializeSizeContract_holds
    [FuncUnfold wire.v2.VarIntSerializeSize [] wire.v2.VarIntSerializeSize.impl] :
    VarIntSerializeSizeContract (GF := GF) := by
  intro v
  wp_start
  wp_auto
  unfold goVarIntSize
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    iapply HΦ; ipureintro; trivial
  · rw [ite_eq_right (by word)]
    wp_if_destruct
    · rw [ite_eq_left (by word)]
      iapply HΦ; ipureintro; trivial
    · rw [ite_eq_right (by word)]
      wp_if_destruct
      · rw [ite_eq_left (by word)]
        iapply HΦ; ipureintro; trivial
      · rw [ite_eq_right (by word)]
        iapply HΦ; ipureintro; trivial

variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- With `getStack` unfolding to its translated body, `GetStackContract`
holds: on a represented stack of fewer than `2 ^ 31` items, `getStack(s)`
returns a fresh slice of the items bottom first and leaves the stack
unchanged. -/
theorem getStackContract_holds [FuncUnfold txscript.v2.getStack [] txscript.v2.getStack.impl] :
    GetStackContract (GF := GF) := by
  intro s minimal items fits
  wp_start as Hst
  wp_auto
  wp_apply wpDepth s minimal items $$ [$Hst] as Hst
  have hL : sint.Z (W32 (items.length : Int)) = items.length :=
    TxscriptTokenizer.sint_W32 (items.length : Int) ⟨by omega, by omega⟩
  rw [hL]
  wp_apply (wp_slice_make2 (V := GoSlice) (W64 (items.length : Int))) $$ [] as %sl ⟨Hsl, -⟩
  · ipureintro; word
  have hLn : sint.nat (W64 (items.length : Int)) = items.length := by
    have : sint.Z (W64 (items.length : Int)) = items.length := by word
    rw [show sint.nat (W64 (items.length : Int)) = (sint.Z (W64 (items.length : Int))).toNat
      from rfl, this]
    simp
  rw [hLn]
  ihave %Hsll := ownSlice_len $$ Hsl
  simp only [List.length_replicate] at Hsll
  rename_i ki_ptr
  irename : (ki_ptr ↦ zero_val w64 : IProp GF) => ki
  have e2 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
  ihave IH : iprop(∃ (n k : w64) (us : List GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "ki" ∷ ki_ptr ↦ k ∗
      "Hsl" ∷ sl ↦* (List.replicate (items.length - (sint.Z n).toNat) (zero_val GoSlice) ++ us) ∗
      "Hus" ∷ ([∗list] x ∈ us.zip (items.take (sint.Z n).toNat).reverse, x.1 ↦*□ x.2) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ items.length ∧ us.length = (sint.Z n).toNat⌝)
      $$ [i ki Hsl]
  · iexists (W64 0), zero_val w64, []
    simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, Nat.sub_zero, List.append_nil,
      List.take_zero, List.reverse_nil, List.zip_nil_left]
    iframe
    isplitl
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · ipureintro; simp
  wp_for IH
  by_cases live : sint.Z n < sint.Z sl.len
  · simp only [decide_eq_true live, ↓reduceIte]
    wp_auto
    have hslZ : sint.Z sl.len = items.length := by omega
    have hmL : (sint.Z n).toNat < items.length := by omega
    rw [ite_eq_left ⟨Hn.1, live⟩]
    obtain ⟨w, hw⟩ : ∃ w, (List.replicate (items.length - (sint.Z n).toNat) (zero_val GoSlice)
        ++ us)[(sint.Z n).toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem
        (by simp only [List.length_append, List.length_replicate]; omega)⟩
    wp_apply wp_load_slice_index sl (sint.Z n) _ (DFrac.own 1) w Hn.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hw
    have hidx : sint.Z (sl.len - n - W64 1) =
        ((items.length - (sint.Z n).toNat - 1 : Nat) : Int) := by
      have : sint.Z (sl.len - n - W64 1) = sint.Z sl.len - sint.Z n - 1 := by word
      omega
    rw [hidx, ite_eq_left ⟨by omega, by omega⟩]
    wp_auto
    obtain ⟨it, hit⟩ : ∃ it, items[(sint.Z n).toNat]? = some it :=
      ⟨_, List.getElem?_eq_getElem hmL⟩
    have hW : sint.Z (W32 (sint.Z n)) = sint.Z n :=
      TxscriptTokenizer.sint_W32 (sint.Z n) ⟨by omega, by omega⟩
    have hitem : stackItem items (W32 (sint.Z n)) = some it := by
      unfold stackItem; rw [hW, ite_eq_left Hn.1]; exact hit
    wp_apply wpPeekByteArray s minimal items (W32 (sint.Z n)) fits $$ [$Hst]
      as %so %err ⟨Hst, Hpost⟩
    rw [hitem]
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    wp_apply wp_store_slice_index sl _ _ so $$ [Hsl] as Hsl
    · iframe; ipureintro
      simp only [List.length_append, List.length_replicate]
      omega
    wp_for_post
    iframe
    iexists _, _, so :: us
    iframe
    have advance : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    have hsucc : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by rw [advance]; omega
    rw [hsucc]
    have hset : (List.replicate (items.length - (sint.Z n).toNat) (zero_val GoSlice) ++ us).set
        (((items.length - (sint.Z n).toNat - 1 : Nat) : Int)).toNat so =
        List.replicate (items.length - ((sint.Z n).toNat + 1)) (zero_val GoSlice) ++ so :: us := by
      obtain ⟨a, ha⟩ : ∃ a, items.length - (sint.Z n).toNat = a + 1 :=
        ⟨items.length - (sint.Z n).toNat - 1, by omega⟩
      rw [Int.toNat_natCast, ha, Nat.add_sub_cancel, set_replicate_append,
        show items.length - ((sint.Z n).toNat + 1) = a by omega]
    have htake : (items.take ((sint.Z n).toNat + 1)).reverse =
        it :: (items.take (sint.Z n).toNat).reverse := by
      rw [List.take_add_one, hit]
      simp
    rw [hset, htake, List.zip_cons_cons]
    iframe
    isplitr
    · iexact Hso
    · ipureintro
      refine ⟨by omega, by omega, ?_⟩
      simp only [List.length_cons]
      omega
  · simp only [decide_eq_false live, Bool.false_eq_true, ↓reduceIte]
    have hm : (sint.Z n).toNat = items.length := by omega
    rw [hm, Nat.sub_self, List.replicate_zero, List.nil_append, List.take_length]
    imod ownSlice_persist $$ Hsl with #Hsl
    wp_auto
    iapply HΦ
    iframe
    unfold ownElements
    iexists us
    isplitr
    · iexact Hsl
    isplitr
    · ipureintro
      rw [List.length_reverse]
      omega
    iexact Hus

end

end Setup
end TxscriptEngine
end Perennial
