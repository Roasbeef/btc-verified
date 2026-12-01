import Txscript.Engine.If

/-!
  # The end-of-script check: `CheckErrorCondition`

  `vm.CheckErrorCondition(finalScript)` (`engine.go:992-1036`) returns nil at
  once when a taproot context has `mustSucceed` set; otherwise it fails when
  the script index is still inside `scripts`; with `finalScript` it requires
  exactly one stack element when a version 0 witness program is active, and
  when the clean-stack flag is set or a taproot context exists; it requires
  at least one element; then it pops the top and requires it to be true.

  `checkErrorB` is that decision as a Lean function of the mode, the length
  of `scripts`, the `mustSucceed` value, `finalScript` and the Lean data
  stack (top first).

  Snapshot bodies unfolded: `Engine.CheckErrorCondition` (`Engine.lean`);
  through their triples `Engine.hasFlag`, `Engine.isWitnessVersionActive`,
  `stack.Depth`, `stack.PopBool`, `scriptError`.

  Checked claims:
  * `wpCheckErrorCondition`: `vm.CheckErrorCondition(final)` returns nil
    exactly when `checkErrorB` holds, leaving the mode, `scripts`,
    `mustSucceed`, and a data stack no longer than before; without a taproot
    context, a nil error leaves the stack without its top.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Exec

open Classical in
/-- The decision of `CheckErrorCondition(final)` (module header) for the
mode `m`, `len(scripts) = n`, the `mustSucceed` value and the data stack
(top first). -/
noncomputable def checkErrorB [GooseExts] (m : EngineMode) (n : w64) (must final : Bool)
    (stack : List (List UInt8)) : Bool :=
  if m.taprootCtx ≠ null ∧ must = true then true
  else if sint.Z m.scriptIdx < sint.Z n then false
  else if final = true ∧ m.witnessActive (W64 0) ∧ stack.length ≠ 1 then false
  else if final = true ∧ (hasFlagBit m.flags flagCleanStack = true ∨ m.taprootCtx ≠ null) ∧
      stack.length ≠ 1 then false
  else
    match stack with
    | [] => false
    | top :: _ => _root_.BtcLean.Script.castToBool top

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

open Classical in
/-- The `mustSucceed` field of a taproot context, when there is one. -/
noncomputable def ownMust (m : EngineMode) (must : Bool) : IProp GF :=
  iprop(if m.taprootCtx = null then True else tapField go!"mustSucceed" m.taprootCtx ↦ must)

set_option hygiene false in
/-- The last part of `CheckErrorCondition`: `Depth() < 1`, then `PopBool`. -/
local macro "ce_pop" : tactic => `(tactic| (
  wp_apply wpDepth (dstackRef vm) m.dstackMinimal (stack.map ofU8) $$ [Hd] as Hd
  · iexact Hd
  rw [hsl]
  wp_if_destruct
  · simp only [txscript.v2.ErrEmptyStack]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    isplitl []
    · iexact Hwpb
    ipureintro
    have h0 : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp_all [checkErrorB, scriptErrorValue_ne_nil]
  obtain ⟨top, rest, rfl⟩ : ∃ top rest, stack = top :: rest := by
    rcases stack with _ | ⟨top, rest⟩
    · exact absurd (by simp [h1] : ((([] : List (List UInt8)).length : Int) <
        sint.Z (W32 1))) Hif
    · exact ⟨top, rest, rfl⟩
  wp_apply wpPopBool (dstackRef vm) m.dstackMinimal ((top :: rest).map ofU8)
    (by simp only [List.length_map]; omega) $$ [Hd] as %b %err Hpost
  · iexact Hd
  icases Hpost with ⟨%Hb, Hd⟩
  obtain ⟨rfl, rfl⟩ := Hb
  wp_auto
  rw [show List.map UInt8.ofBitVec (ofU8 top) = top from TxscriptCrypto.toU8_ofU8 top]
  cases hcb : _root_.BtcLean.Script.castToBool top
  · simp only [Bool.not_false]
    wp_auto
    simp only [txscript.v2.ErrEvalFalse]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    isplitl []
    · iexact Hwpb
    ipureintro
    simp_all [checkErrorB, scriptErrorValue_ne_nil]
  · simp only [Bool.not_true]
    wp_auto
    iapply HΦ
    iframe
    isplitl []
    · iexact Hwpb
    ipureintro
    simp_all [checkErrorB]))

set_option hygiene false in
/-- The `Depth() != 1` test and its failure. -/
local macro "ce_one" : tactic => `(tactic| (
  wp_apply wpDepth (dstackRef vm) m.dstackMinimal (stack.map ofU8) $$ [Hd] as Hd
  · iexact Hd
  by_cases hl : stack.length = 1
  · rw [decide_eq_true ((hw1 _ (by simp only [List.length_map]; omega)).2
      (by simpa using hl))]
    simp only [Bool.not_true]
    wp_auto
    ce_pop
  · rw [decide_eq_false (fun h => hl (by simpa using
      (hw1 _ (by simp only [List.length_map]; omega)).1 h))]
    simp only [Bool.not_false]
    wp_auto
    simp only [txscript.v2.ErrCleanStack]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    isplitl []
    · iexact Hwpb
    ipureintro
    simp_all [checkErrorB, scriptErrorValue_ne_nil]))

set_option hygiene false in
/-- `CheckErrorCondition` after the `mustSucceed` test. -/
local macro "ce_rest" : tactic => `(tactic| (
  wp_if_destruct
  · simp only [txscript.v2.ErrScriptUnfinished]
    wp_apply wpScriptError
    iapply HΦ
    iframe
    isplitl []
    · iexact Hwpb
    ipureintro
    simp_all [checkErrorB, scriptErrorValue_ne_nil]
  have hidx := Hif
  clear Hif
  cases final
  · wp_auto
    simp only [txscript.v2.ScriptVerifyCleanStack]
    wp_apply wpHasFlag vm m.flags (W32 32) $$ [Hf] as Hf
    · iexact Hf
    cases hcs : hasFlagBit m.flags (W32 32) <;> wp_auto <;> (try rw [decide_eq_false ht]) <;>
      (try wp_auto) <;> ce_pop
  · wp_auto
    wp_apply wpIsWitnessVersionActive vm m.witnessProgram m.witnessVersion _ $$ [Hwp Hwv]
      as ⟨Hwp, Hwv⟩
    · iframe
    by_cases hw : m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0
    · have hwa : m.witnessActive (W64 0) := hw
      rw [decide_eq_true hw]
      wp_auto
      wp_apply wpDepth (dstackRef vm) m.dstackMinimal (stack.map ofU8) $$ [Hd] as Hd
      · iexact Hd
      by_cases hl0 : stack.length = 1
      · rw [decide_eq_true ((hw1 _ (by simp only [List.length_map]; omega)).2
          (by simpa using hl0))]
        simp only [Bool.not_true]
        wp_auto
        simp only [txscript.v2.ScriptVerifyCleanStack]
        wp_apply wpHasFlag vm m.flags (W32 32) $$ [Hf] as Hf
        · iexact Hf
        cases hcs : hasFlagBit m.flags (W32 32) <;> wp_auto <;> (try rw [decide_eq_false ht]) <;>
          (try wp_auto) <;> first | ce_one | ce_pop
      · rw [decide_eq_false (fun h => hl0 (by simpa using
          (hw1 _ (by simp only [List.length_map]; omega)).1 h))]
        simp only [Bool.not_false]
        wp_auto
        simp only [txscript.v2.ErrCleanStack]
        wp_apply wpScriptError
        iapply HΦ
        iframe
        isplitl []
        · iexact Hwpb
        ipureintro
        simp_all [checkErrorB, scriptErrorValue_ne_nil]
    · have hwa : ¬ m.witnessActive (W64 0) := hw
      rw [decide_eq_false hw]
      wp_auto
      simp only [txscript.v2.ScriptVerifyCleanStack]
      wp_apply wpHasFlag vm m.flags (W32 32) $$ [Hf] as Hf
      · iexact Hf
      cases hcs : hasFlagBit m.flags (W32 32) <;> wp_auto <;> (try rw [decide_eq_false ht]) <;>
        (try wp_auto) <;> first | ce_one | ce_pop))

/-- **`CheckErrorCondition`.** On a data stack of fewer than `2 ^ 31`
items, `vm.CheckErrorCondition(final)` returns nil exactly when `checkErrorB`
holds of the mode, `len(scripts)`, `mustSucceed`, `final` and the stack; it
leaves the mode, `scripts` and `mustSucceed` unchanged and the data stack
representing a stack no longer than before, which, without a taproot context
and with a nil error, is the stack without its top. -/
theorem wpCheckErrorCondition (vm : Loc) (m : EngineMode) (scr : GoSlice) (must final : Bool)
    (stack : List (List UInt8)) (hsmall : stack.length < 2 ^ 31) :
    {{ (ownMode vm m ∗ engineField go!"scripts" vm ↦ scr ∗ ownMust m must ∗
        ownDStack vm m stack : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!!
          go!"CheckErrorCondition")) (Val #final))
    {{ (err : GoInterface), RET #err;
        ownMode vm m ∗ engineField go!"scripts" vm ↦ scr ∗ ownMust m must ∗
        (∃ st', ownDStack vm m st' ∗ ⌜st'.length ≤ stack.length ∧
          (m.taprootCtx = null → err = interface.nil → st' = stack.drop 1)⌝) ∗
        ⌜err = interface.nil ↔ checkErrorB m scr.len must final stack = true⌝ }} := by
  wp_start as ⟨Hm, Hscr, Hmust, Hd⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hv, Hb, Hsi, Hwv, Hwp, #Hwpb, Ht⟩
  unfold ownMust
  have hsl : sint.Z (W32 (stack.map ofU8).length) = stack.length := by
    simp only [List.length_map]
    exact sint_W32_of_lt _ (by omega)
  have h1 : sint.Z (W32 1) = 1 := rfl
  have hw1 : ∀ n : Nat, n < 2 ^ 31 → (W32 (n : Int) = W32 1 ↔ n = 1) := by
    intro n hn
    constructor
    · intro h
      have := congrArg sint.Z h
      rw [sint_W32_of_lt n hn] at this
      omega
    · intro h; subst h; rfl
  by_cases ht : m.taprootCtx = null
  · rw [ite_eq_left ht]
    rw [ht]
    wp_auto
    ce_rest
  · rw [ite_eq_right ht]
    wp_auto
    rw [decide_eq_false ht]
    wp_auto
    cases must
    · wp_auto
      ce_rest
    · wp_auto
      iapply HΦ
      iframe
      isplitl []
      · iexact Hwpb
      ipureintro
      simp [checkErrorB, ht]

end

end Exec
end TxscriptEngine
end Perennial
