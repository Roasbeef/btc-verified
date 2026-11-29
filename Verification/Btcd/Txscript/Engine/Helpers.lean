import Txscript.Engine.Handler

/-!
  # Engine helper methods: `hasFlag` and `isBranchExecuting`

  The two `Engine` methods the handlers call before branching.

  * `vm.hasFlag(f)` reads `vm.flags` and returns `vm.flags & f == f`, which
    is `hasFlagBit` (`Flags.lean`); it needs only the `flags` field.
  * `vm.isBranchExecuting()` returns true on an empty `condStack` and
    otherwise compares its last entry with `OpCondTrue`. On a represented
    condition stack this is `s.conditions.all id`: the key lemma
    `CondRel.executing_iff` (`CondStack.lean`) carried through the slice
    representation.

  Snapshot bodies unfolded: `Engine.hasFlag`, `Engine.isBranchExecuting`
  (`Engine.lean`), through `Engine.TypeAssumptions`' `MethodUnfold`
  instances.

  Checked claims:
  * `wpHasFlag`: `hasFlag(f)` returns `hasFlagBit flags f`.
  * `wpIsBranchExecuting`: on `ownCondStack vm cs`, `isBranchExecuting()`
    returns `cs.all id` and leaves the condition stack unchanged.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ScriptFlags.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- `vm.hasFlag(f)` returns `hasFlagBit` of the engine's flag word and `f`,
and leaves the field unchanged. -/
theorem wpHasFlag (vm : Loc) (w f : w32) :
    {{ (engineField go!"flags" vm ↦ w : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"hasFlag")) (Val #f))
    {{ RET #(hasFlagBit w f); engineField go!"flags" vm ↦ w }} := by
  rw [show hasFlagBit w f = decide (w &&& f = f) from rfl]
  wp_start as Hf
  wp_auto
  iapply HΦ
  iexact Hf

omit [txscript.v2.ScriptFlags.TypeAssumptions] in
/-- On a represented condition stack, `vm.isBranchExecuting()` returns
whether every Lean condition is true, and changes nothing. -/
theorem wpIsBranchExecuting (vm : Loc) (cs : List Bool) :
    {{ (ownCondStack vm cs : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"isBranchExecuting"))
        (Val #()))
    {{ RET #(cs.all id); ownCondStack vm cs }} := by
  wp_start as Hc
  unfold ownCondStack
  icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  wp_if_destruct
  · have hgs : gs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst hgs
    have hcs : cs = [] := (Hrel.nil_iff).mp rfl
    subst hcs
    rw [show ([] : List Bool).all id = true from rfl]
    iapply HΦ
    iexists sl, []
    iframe
    ipureintro; exact Hrel
  · have HlenZ : (gs.length : Int) = sint.Z sl.len := by
      rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
    have hne : gs ≠ [] := by
      intro h; subst h; apply Hif; simp at HlenZ; word
    have hpos : 0 < gs.length := List.length_pos_iff.mpr hne
    have Hidx : sint.Z (sl.len - W64 1) = (gs.length : Int) - 1 := by rw [HlenZ]; word
    have Hb : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
      omega
    simp only [Hb, _root_.and_self, ↓reduceIte]
    have Hlast : gs[(sint.Z (sl.len - W64 1)).toNat]? = some (gs.getLast hne) := by
      rw [Hidx, List.getLast_eq_getElem,
        show ((gs.length : Int) - 1).toNat = gs.length - 1 by omega]
      exact List.getElem?_eq_getElem _
    wp_apply wp_load_slice_index sl _ gs (DFrac.own 1) (gs.getLast hne) Hb.1 $$ [Hsl] with Hsl
    · iframe; ipureintro; exact Hlast
    have key : decide (gs.getLast hne = W64 1) = cs.all id := by
      have hrev : (gs.map sint.Z).reverse.head? = some (sint.Z (gs.getLast hne)) := by
        rw [List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hne]; rfl
      have hnil : (gs.map sint.Z).reverse ≠ [] := by simp [hne]
      have := Hrel.executing_iff
      rw [hrev] at this
      apply Bool.eq_iff_iff.mpr
      rw [← this, decide_eq_true_iff]
      constructor
      · intro h; right; rw [h]; rfl
      · rintro (h | h)
        · exact absurd h hnil
        · simp only [Option.some.injEq] at h; word
    rw [← key]
    iapply HΦ
    iexists sl, gs
    iframe
    ipureintro; exact Hrel

end

end TxscriptEngine
end Perennial
