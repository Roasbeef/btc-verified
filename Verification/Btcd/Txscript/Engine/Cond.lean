import Txscript.Engine.Trivial

/-!
  # Conditional handlers: `OP_ELSE` and `OP_ENDIF`

  Both handlers run in executing and skipped branches alike, and the Lean
  `conditional` treats `OP_ELSE`/`OP_ENDIF` the same in both, so these
  theorems cover every call btcd makes.

  * `opcodeElse` fails on an empty condition stack; otherwise it swaps
    `OpCondTrue`/`OpCondFalse` at the top and leaves `OpCondSkip`. The Lean
    rule negates the top Boolean; `CondRel.toggle` is the bridge.
  * `opcodeEndif` fails on an empty condition stack; otherwise it reslices
    `condStack[:len-1]`, handing the removed slot back to the capacity. The
    Lean rule drops the top Boolean; `CondRel.pop` is the bridge.

  Both are proved for every flag word and sig version.

  Snapshot bodies unfolded: `opcodeElse`, `opcodeEndif` (`Opcode.lean`),
  `scriptError`.

  Checked claims:
  * `map_reverse_eq_getLast_cons`, `set_length_sub_one`: list facts for the
    top of a bottom-first slice.
  * `refines_opcodeElse`: `OP_ELSE` (`0x67`).
  * `refines_opcodeEndif`: `OP_ENDIF` (`0x68`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute conditional)

namespace TxscriptEngine

/-- The innermost-first values of a nonempty bottom-first slice: its last
element, then the rest. -/
theorem map_reverse_eq_getLast_cons (gs : List w64) (h : gs ≠ []) :
    (gs.map sint.Z).reverse = sint.Z (gs.getLast h) :: (gs.dropLast.map sint.Z).reverse := by
  conv => lhs; rw [← List.dropLast_concat_getLast h]
  simp

/-- Overwriting the last element of a nonempty list. -/
theorem set_length_sub_one {α : Type _} (gs : List α) (h : gs ≠ []) (v : α) :
    gs.set (gs.length - 1) v = gs.dropLast ++ [v] := by
  conv => lhs; rw [← List.dropLast_concat_getLast h]
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]

/-- Overwriting the top of a bottom-first condition slice with `v` gives the
innermost-first values `v :: rest`. -/
theorem condRel_set_last (gs : List w64) (hne : gs ≠ []) (idx : Nat) (hidx : idx = gs.length - 1)
    (v : w64) (cs : List Bool)
    (h : CondRel (sint.Z v :: (gs.dropLast.map sint.Z).reverse) cs) :
    CondRel ((gs.set idx v).map sint.Z).reverse cs := by
  rw [hidx, set_length_sub_one gs hne v]
  simpa using h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- `opcodeElse` refines `OP_ELSE` (`0x67`) for every flag word, in executing
and skipped branches. -/
theorem refines_opcodeElse [FuncUnfold txscript.v2.opcodeElse [] txscript.v2.opcodeElse.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeElse (· = W8 0x67) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hrun : runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec (W8 0x67)))
      s = match s.conditions with
        | [] => .error .unbalancedConditional
        | c :: cs => .ok { s with conditions := (!c) :: cs } := by
    rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x67)) = .opElse by decide]
    unfold runOpcode
    split <;> rfl
  rw [hrun]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  unfold ownCondStack
  icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  wp_if_destruct
  · have hgs : gs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst hgs
    have hcs : s.conditions = [] := Hcr.nil_iff.mp rfl
    rw [hcs]
    simp only [txscript.v2.ErrUnbalancedConditional]
    wp_apply wpScriptError
    iapply HΦ
    rw [handlerPost_error]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists { s with stack := s.stack, conditions := [] }
      iapply Hclose $$ [$Hm] [$Hd]
      iexists sl, []
      iframe
      ipureintro; exact CondRel.nil
  · have HlenZ : (gs.length : Int) = sint.Z sl.len := by
      rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
    have hne : gs ≠ [] := by
      intro h; subst h; apply Hif; simp at HlenZ; word
    have hpos : 0 < gs.length := List.length_pos_iff.mpr hne
    have Hidx : sint.Z (sl.len - W64 1) = (gs.length : Int) - 1 := by rw [HlenZ]; word
    have Hb : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
      omega
    have Hlast : gs[(sint.Z (sl.len - W64 1)).toNat]? = some (gs.getLast hne) := by
      rw [Hidx, List.getLast_eq_getElem,
        show ((gs.length : Int) - 1).toNat = gs.length - 1 by omega]
      exact List.getElem?_eq_getElem _
    have Hset : ∀ v : w64, gs.set (sint.Z (sl.len - W64 1)).toNat v = gs.dropLast ++ [v] := by
      intro v
      rw [Hidx, show ((gs.length : Int) - 1).toNat = gs.length - 1 by omega]
      exact set_length_sub_one gs hne v
    have Hsplit := map_reverse_eq_getLast_cons gs hne
    rw [Hsplit] at Hcr
    obtain ⟨c, cs, hcs⟩ : ∃ c cs, s.conditions = c :: cs := by
      cases h : s.conditions with
      | nil => rw [h] at Hcr; exact absurd (Hcr.nil_iff.mpr rfl) (by simp)
      | cons c cs => exact ⟨c, cs, rfl⟩
    rw [hcs] at Hcr ⊢
    have Htog := CondRel.toggle Hcr
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl _ gs (DFrac.own 1) (gs.getLast hne) Hb.1 $$ [Hsl] with Hsl
    · iframe; ipureintro; exact Hlast
    have Hidxn : (sint.Z (sl.len - W64 1)).toNat = gs.length - 1 := by omega
    wp_if_destruct
    · -- `OpCondTrue` becomes `OpCondFalse`.
      have hg : sint.Z (gs.getLast hne) = 1 := by rw [Hif]; rfl
      rw [hg] at Htog
      simp only [Hb, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index sl _ gs (W64 0) $$ [Hsl] as Hsl
      · iframe; ipureintro; omega
      iapply HΦ
      rw [handlerPost_ok]
      isplitr
      · ipureintro; rfl
      · iapply Hclose $$ [$Hm] [$Hd]
        iexists sl, _
        iframe
        ipureintro
        exact condRel_set_last gs hne _ Hidxn _ _ (by simpa [toggleCond] using Htog)
    · wp_if_destruct
      · -- `OpCondFalse` becomes `OpCondTrue`.
        have hg : sint.Z (gs.getLast hne) = 0 := by rw [Hif]; rfl
        rw [hg] at Htog
        simp only [Hb, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index sl _ gs (W64 1) $$ [Hsl] as Hsl
        · iframe; ipureintro; omega
        iapply HΦ
        rw [handlerPost_ok]
        isplitr
        · ipureintro; rfl
        · iapply Hclose $$ [$Hm] [$Hd]
          iexists sl, _
          iframe
          ipureintro
          exact condRel_set_last gs hne _ Hidxn _ _ (by simpa [toggleCond] using Htog)
      · -- Any other value (`OpCondSkip`) is left alone.
        rename_i Hif1
        have hg0 : sint.Z (gs.getLast hne) ≠ 0 := fun h => Hif (by word)
        have hg1 : sint.Z (gs.getLast hne) ≠ 1 := fun h => Hif1 (by word)
        have hkeep : toggleCond (sint.Z (gs.getLast hne)) = sint.Z (gs.getLast hne) := by
          simp [toggleCond, hg1, hg0]
        rw [hkeep, ← Hsplit] at Htog
        wp_if_destruct
        all_goals
          iapply HΦ
          rw [handlerPost_ok]
          isplitr
          · ipureintro; rfl
          · iapply Hclose $$ [$Hm] [$Hd]
            iexists sl, gs
            iframe
            ipureintro; exact Htog

/-- `opcodeEndif` refines `OP_ENDIF` (`0x68`) for every flag word, in
executing and skipped branches. -/
theorem refines_opcodeEndif [FuncUnfold txscript.v2.opcodeEndif [] txscript.v2.opcodeEndif.impl] :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEndif (· = W8 0x68) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hrun : runOpcode ctx (toU8 data) (I.offset F.tok) (Opcode.ofByte (UInt8.ofBitVec (W8 0x68)))
      s = match s.conditions with
        | [] => .error .unbalancedConditional
        | _ :: cs => .ok { s with conditions := cs } := by
    rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x68)) = .endIf by decide]
    unfold runOpcode
    split <;> rfl
  rw [hrun]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  unfold ownCondStack
  icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  wp_if_destruct
  · have hgs : gs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst hgs
    have hcs : s.conditions = [] := Hcr.nil_iff.mp rfl
    rw [hcs]
    simp only [txscript.v2.ErrUnbalancedConditional]
    wp_apply wpScriptError
    iapply HΦ
    rw [handlerPost_error]
    isplitr
    · ipureintro; exact scriptErrorValue_ne_nil _ _
    · iexists { s with stack := s.stack, conditions := [] }
      iapply Hclose $$ [$Hm] [$Hd]
      iexists sl, []
      iframe
      ipureintro; exact CondRel.nil
  · have HlenZ : (gs.length : Int) = sint.Z sl.len := by
      rw [Hlen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]; omega
    have hne : gs ≠ [] := by
      intro h; subst h; apply Hif; simp at HlenZ; word
    have hpos : 0 < gs.length := List.length_pos_iff.mpr hne
    have Hidx : sint.Z (sl.len - W64 1) = (gs.length : Int) - 1 := by rw [HlenZ]; word
    have Hsplit := map_reverse_eq_getLast_cons gs hne
    rw [Hsplit] at Hcr
    obtain ⟨c, cs, hcs⟩ : ∃ c cs, s.conditions = c :: cs := by
      cases h : s.conditions with
      | nil => rw [h] at Hcr; exact absurd (Hcr.nil_iff.mpr rfl) (by simp)
      | cons c cs => exact ⟨c, cs, rfl⟩
    rw [hcs] at Hcr ⊢
    have Hpop := CondRel.pop Hcr
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (sl.len - W64 1) ∧
        sint.Z (sl.len - W64 1) ≤ sint.Z sl.cap := by
      rw [Hidx, show sint.Z (W64 0) = 0 from rfl]; omega
    simp only [Hb, _root_.and_self, ↓reduceIte]
    ihave ⟨-, Hsl, Hcap⟩ := ownSlice_slice_with_cap (W64 0) (sl.len - W64 1) sl gs
      ⟨by decide, Hb.2.1, by rw [Hidx]; omega⟩ $$ [$Hsl $Hcap]
    wp_auto
    iapply HΦ
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · iapply Hclose $$ [$Hm] [$Hd]
      iexists _, _
      iframe
      ipureintro
      have Hm1 : sint.nat (sl.len - W64 1) = gs.length - 1 := by
        rw [show sint.nat (sl.len - W64 1) = (sint.Z (sl.len - W64 1)).toNat from rfl, Hidx]
        omega
      rw [Hm1, show sint.nat (W64 0) = 0 from rfl, subslice, List.drop_zero,
        ← List.dropLast_eq_take]
      exact Hpop

end

end TxscriptEngine
end Perennial
