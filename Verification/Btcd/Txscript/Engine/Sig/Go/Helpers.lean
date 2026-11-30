import Txscript.Engine.Sig.Go.Basic
import Txscript.Engine.Sig.Stack
import Txscript.Tokenizer.State

/-!
  # Engine helpers of the signature opcodes

  Triples for the two small engine methods the signature handlers call
  (`engine.go`, commit `adf3176`):

  * `vm.subScript()`, `vm.scripts[vm.scriptIdx][vm.lastCodeSep:]`: given
    read-only ownership of `scripts`, its elements and the running script's
    bytes, a non-negative `scriptIdx` naming that script and `lastCodeSep` at
    most its length, it returns a read-only subslice holding the bytes from
    `lastCodeSep` on.
  * `taprootCtx.tallysigOp()`: subtracts 50 from `sigOpsBudget` and returns
    `ErrTaprootMaxSigOps` when the result is negative; with the budget at
    least `-2 ^ 31 + 50` (no `int32` wrap) the new budget is the old one
    minus 50 and the error is the transcription `tallySigOp`'s.

  `scriptNum.Int32` (`clampInt32`) already has its triple, `wpInt32`
  (`Engine/Rearrange/PickRoll.lean`).

  Snapshot bodies unfolded: `Engine.subScript`, `taprootExecutionCtx.tallysigOp`,
  `scriptError`.

  Checked claims:
  * `wpSubScript`, `wpTallysigOp`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

local notation "engineField" => structFieldRef txscript.v2.Engine
local notation "tapField" => structFieldRef txscript.v2.taprootExecutionCtx

/-- `vm.subScript()` returns the running script's bytes from `lastCodeSep`
on, as a read-only subslice, and changes nothing (the `scripts` field is
handed back unchanged). -/
theorem wpSubScript [txscript.v2.Engine.TypeAssumptions] (vm : Loc) (scripts : GoSlice)
    (scriptList : List GoSlice) (idx : w64) (script : GoSlice) (bytes : List w8) (lcs : w64)
    (hidx : 0 ≤ sint.Z idx) (hget : scriptList[(sint.Z idx).toNat]? = some script)
    (hlcs : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ bytes.length) :
    {{ (engineField go!"scripts" vm ↦ scripts ∗ scripts ↦*□ scriptList ∗ script ↦*□ bytes ∗
        engineField go!"scriptIdx" vm ↦ idx ∗ engineField go!"lastCodeSep" vm ↦ lcs : IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"subScript"))
        (Val #()))
    {{ (sub : GoSlice), RET #sub; sub ↦*□ bytes.drop (sint.Z lcs).toNat ∗
        engineField go!"scripts" vm ↦ scripts ∗
        engineField go!"scriptIdx" vm ↦ idx ∗ engineField go!"lastCodeSep" vm ↦ lcs }} := by
  wp_start as ⟨Hs, #Hsl, #Hscr, Hidx, Hlcs⟩
  ihave %HlenS := ownSlice_len $$ Hsl
  ihave %Hlen := ownSlice_len $$ Hscr
  ihave %Hwf := ownSlice_wf $$ Hscr
  wp_auto
  have hb : 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z scripts.len := by
    refine ⟨hidx, ?_⟩
    have := (List.getElem?_eq_some_iff.mp hget).1
    rw [sliceLen_Z HlenS]; omega
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index scripts _ scriptList DFrac.discard script hidx
  on_goal 1 => (isplitr; iexact Hsl; ipureintro; exact hget)
  iintro -
  wp_auto
  have hL := sliceLen_Z Hlen
  have hb2 : 0 ≤ sint.Z lcs ∧ sint.Z lcs ≤ sint.Z script.len ∧
      sint.Z script.len ≤ sint.Z script.cap := ⟨hlcs.1, by omega, Hwf.2⟩
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_auto
  ihave #Hsub := TxscriptTokenizer.ownSlice_slice_discard script bytes lcs script.len
    ⟨hlcs.1, by omega, le_refl _⟩ $$ Hscr
  have e : subslice (sint.nat lcs) (sint.nat script.len) bytes =
      bytes.drop (sint.Z lcs).toNat := by
    have e1 : sint.nat script.len = bytes.length := by
      change (sint.Z _).toNat = _; omega
    rw [e1, subslice, List.take_length]
  rw [e]
  iapply HΦ
  iframe
  iexact Hsub

/-- `t.tallysigOp()` on a budget of at least `-2 ^ 31 + 50` stores the budget
minus 50 and returns the transcription's outcome: a script error exactly when
the new budget is negative. -/
theorem wpTallysigOp [txscript.v2.taprootExecutionCtx.TypeAssumptions]
    [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
    [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
    (t : Loc) (b : w32) (hb : -2 ^ 31 + 50 ≤ sint.Z b) :
    {{ (tapField go!"sigOpsBudget" t ↦ b : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType txscript.v2.taprootExecutionCtx.ty @!!
          go!"tallysigOp")) (Val #()))
    {{ (err : GoInterface), RET #err; ∃ b' : w32, tapField go!"sigOpsBudget" t ↦ b' ∗
        ⌜sint.Z b' = sint.Z b - 50 ∧
          ScriptErrRel (if sint.Z b - 50 < 0 then (.error .taprootMaxSigOps : Except SigError Unit)
            else .ok ()) err⌝ }} := by
  wp_start as Hb
  wp_auto
  have e : sint.Z (b - W32 50) = sint.Z b - 50 := by word
  wp_if_destruct
  · wp_apply wpScriptError
    iapply HΦ
    iexists (b - W32 50)
    iframe
    ipureintro
    refine ⟨e, ?_⟩
    rw [ite_of_pos (by rw [e] at Hif; exact Hif)]
    exact ⟨_, _, rfl⟩
  · iapply HΦ
    iexists (b - W32 50)
    iframe
    ipureintro
    refine ⟨e, ?_⟩
    rw [ite_of_neg (by rw [e] at Hif; exact Hif)]
    rfl

/-- A read-only slice holding `init ++ [last]` has the in-bounds subslice
`[0 : len - 1]`, which holds `init`. -/
theorem dropLast_slice (sl : GoSlice) (init : List w8) (last : w8) :
    (sl ↦*□ (init ++ [last]) : IProp GF) ⊢
      ⌜sint.Z (sl.len - W64 1) = (init.length : Int) ∧ 0 ≤ sint.Z (W64 0) ∧
        sint.Z (W64 0) ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) ≤ sint.Z sl.cap⌝ ∗
      slice.slice sl w8 (W64 0) (sl.len - W64 1) ↦*□ init := by
  iintro #Hsl
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  have hL := sliceLen_Z Hlen
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hL
  have hsub1 : sint.Z (sl.len - W64 1) = (init.length : Int) := by
    rw [sint_sub_one _ (by omega), hL]; ring
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (sl.len - W64 1) ∧
      sint.Z (sl.len - W64 1) ≤ sint.Z sl.cap := ⟨by decide, by rw [hsub1]; simp, by omega⟩
  ihave #Hinit := TxscriptTokenizer.ownSlice_slice_discard sl (init ++ [last]) (W64 0)
    (sl.len - W64 1) ⟨hb.1, hb.2.1, by omega⟩ $$ Hsl
  have hsubl : subslice (sint.nat (W64 0)) (sint.nat (sl.len - W64 1)) (init ++ [last]) = init := by
    have e1 : sint.nat (sl.len - W64 1) = init.length := by
      change (sint.Z _).toNat = _; omega
    rw [e1, show sint.nat (W64 0) = 0 from rfl, subslice, List.drop_zero, List.take_left]
  rw [hsubl]
  isplitr
  · ipureintro; exact ⟨hsub1, hb⟩
  · iexact Hinit

end

end Sig
end TxscriptEngine
end Perennial
