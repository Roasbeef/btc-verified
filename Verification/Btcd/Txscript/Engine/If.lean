import Txscript.Engine.Cond
import Txscript.Engine.Compare

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError castToBool)
open _root_.BtcVerified.Script.Interpreter (execute conditional)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.Engine.TypeAssumptions]

local notation "engineField" => structFieldRef txscript.v2.Engine

/-- `vm.isWitnessVersionActive(v)` returns whether a witness program is
recorded and its version is `v`. -/
theorem wpIsWitnessVersionActive (vm : Loc) (prog : GoSlice) (wv v : w64) :
    {{ (engineField go!"witnessProgram" vm ↦ prog ∗ engineField go!"witnessVersion" vm ↦ wv :
        IProp GF) }}
      (App (Val (vm @!! go.GoType.PointerType txscript.v2.Engine.ty @!! go!"isWitnessVersionActive"))
        (Val #v))
    {{ RET #(decide (prog ≠ slice.nil ∧ wv = v));
        engineField go!"witnessProgram" vm ↦ prog ∗ engineField go!"witnessVersion" vm ↦ wv }} := by
  wp_start as ⟨Hp, Hv⟩
  wp_auto
  wp_if_destruct
  · rw [show decide (slice.nil ≠ slice.nil ∧ wv = v) = false by simp]
    iapply HΦ
    iframe
  · rw [show decide (prog ≠ slice.nil ∧ wv = v) = decide (wv = v) by simp [Hif]]
    iapply HΦ
    iframe

/-- btcd's `popIfBool` applies the MINIMALIF check: always with witness
version 1 active, and with witness version 0 active under
`ScriptVerifyMinimalIf`. -/
def MinimalIfStrict (m : EngineMode) : Prop :=
  (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 1) ∨
  (m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0 ∧
    hasFlagBit m.flags flagMinimalIf = true)

variable [SliceInt32Semantics] [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

/-- `popIfBool(vm)` on a represented data stack pops the top item. Under
`MinimalIfStrict` an item other than empty or `[0x01]` gives a non-nil
error; otherwise it returns the item's Script Boolean and the nil error.
An empty stack gives a non-nil error. -/
theorem wpPopIfBool [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
    (vm : Loc) (m : EngineMode) (items : List (List w8)) (fits : items.length < 2 ^ 31) :
    {{ (ownMode vm m ∗ ownStack (dstackRef vm) m.dstackMinimal items : IProp GF) }}
      (App (Val #(functions txscript.v2.popIfBool [])) (Val #vm))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); ownMode vm m ∗
       match items with
       | [] => ⌜err ≠ interface.nil⌝ ∗ ownStack (dstackRef vm) m.dstackMinimal []
       | x :: rest => ownStack (dstackRef vm) m.dstackMinimal rest ∗
           ⌜((MinimalIfStrict m ∧ x ≠ [] ∧ x ≠ [W8 1]) ∧ err ≠ interface.nil) ∨
             (¬(MinimalIfStrict m ∧ x ≠ [] ∧ x ≠ [W8 1]) ∧ err = interface.nil ∧
               b = castToBool (toU8 x))⌝ }} := by
  wp_start as ⟨Hm, Hd⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hver, Hb16, Hidx, Hwv, Hwp, Hwpb, Htap⟩
  wp_auto
  wp_apply wpIsWitnessVersionActive vm _ _ (W64 1) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
  by_cases h1 : m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 1
  · rw [decide_eq_true h1]
    have hstrict : MinimalIfStrict m := Or.inl h1
    wp_auto
    wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal items fits $$ [$Hd] as %so %err Hpost
    cases items with
    | nil =>
      icases Hpost with ⟨%Herr, Hd⟩
      obtain ⟨rfl, rfl⟩ := Herr
      simp only [stackError]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; exact stackError_ne_nil _
    | cons x rest =>
      icases Hpost with ⟨%Herr, #Hso, Hd⟩
      subst Herr
      ihave %Hlen := ownSlice_len $$ Hso
      wp_auto
      wp_if_destruct
      · -- longer than one byte
        have hx : x ≠ [] ∧ x ≠ [W8 1] := by
          constructor <;> intro h <;> subst h <;> simp at Hlen <;> word
        simp only [txscript.v2.ErrMinimalIf]
        wp_apply wpScriptError
        iapply HΦ
        iframe
        ipureintro; left; exact ⟨⟨hstrict, hx⟩, scriptErrorValue_ne_nil _ _⟩
      · wp_if_destruct
        · -- exactly one byte
          obtain ⟨y, rfl⟩ : ∃ y, x = [y] := by
            match x, Hlen with
            | [y], _ => exact ⟨y, rfl⟩
            | [], h => simp at h; word
            | _ :: _ :: _, h => simp at h; word
          simp only [show sint.Z (W64 0) = 0 from rfl]
          have Hb0 : 0 ≤ (0 : Int) ∧ (0 : Int) < sint.Z so.len := by
            constructor
            · decide
            · simp at Hlen; word
          simp only [Hb0, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index so 0 [y] DFrac.discard y (le_refl _) $$ [Hso] with Hso2
          · isplitr
            · iexact Hso
            · ipureintro; rfl
          wp_if_destruct
          · rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
            wp_apply wpAsBool so [W8 1] DFrac.discard $$ [$Hso] as -
            iapply HΦ
            iframe
            ipureintro; right; exact ⟨fun h => h.2.2 rfl, rfl, rfl⟩
          · -- the byte is not 0x01
            have hx : [y] ≠ [] ∧ [y] ≠ [W8 1] := ⟨by simp, by simpa using Hif⟩
            simp only [txscript.v2.ErrMinimalIf]
            wp_apply wpScriptError
            iapply HΦ
            iframe
            ipureintro; left; exact ⟨⟨hstrict, hx⟩, scriptErrorValue_ne_nil _ _⟩
        · -- empty
          have hx : x = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1]; word)
          subst hx
          rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
          wp_apply wpAsBool so [] DFrac.discard $$ [$Hso] as -
          iapply HΦ
          iframe
          ipureintro; right; exact ⟨fun h => h.2.1 rfl, rfl, rfl⟩
  · rw [decide_eq_false h1]
    wp_auto
    wp_apply wpIsWitnessVersionActive vm _ _ (W64 0) $$ [$Hwp $Hwv] as ⟨Hwp, Hwv⟩
    by_cases h0 : m.witnessProgram ≠ slice.nil ∧ m.witnessVersion = W64 0
    · rw [decide_eq_true h0]
      wp_auto
      simp only [txscript.v2.ScriptVerifyMinimalIf]
      wp_apply wpHasFlag vm m.flags (W32 16384) $$ [$Hf] as Hf
      by_cases hfl : hasFlagBit m.flags (W32 16384) = true
      · rw [hfl]
        have hstrict : MinimalIfStrict m := Or.inr ⟨h0.1, h0.2, hfl⟩
        wp_auto
        wp_apply wpPopByteArray (dstackRef vm) m.dstackMinimal items fits $$ [$Hd] as %so %err Hpost
        cases items with
        | nil =>
          icases Hpost with ⟨%Herr, Hd⟩
          obtain ⟨rfl, rfl⟩ := Herr
          simp only [stackError]
          wp_auto
          iapply HΦ
          iframe
          ipureintro; exact stackError_ne_nil _
        | cons x rest =>
          icases Hpost with ⟨%Herr, #Hso, Hd⟩
          subst Herr
          ihave %Hlen := ownSlice_len $$ Hso
          wp_auto
          wp_if_destruct
          · -- longer than one byte
            have hx : x ≠ [] ∧ x ≠ [W8 1] := by
              constructor <;> intro h <;> subst h <;> simp at Hlen <;> word
            simp only [txscript.v2.ErrMinimalIf]
            wp_apply wpScriptError
            iapply HΦ
            iframe
            ipureintro; left; exact ⟨⟨hstrict, hx⟩, scriptErrorValue_ne_nil _ _⟩
          · wp_if_destruct
            · -- exactly one byte
              obtain ⟨y, rfl⟩ : ∃ y, x = [y] := by
                match x, Hlen with
                | [y], _ => exact ⟨y, rfl⟩
                | [], h => simp at h; word
                | _ :: _ :: _, h => simp at h; word
              simp only [show sint.Z (W64 0) = 0 from rfl]
              have Hb0 : 0 ≤ (0 : Int) ∧ (0 : Int) < sint.Z so.len := by
                constructor
                · decide
                · simp at Hlen; word
              simp only [Hb0, _root_.and_self, ↓reduceIte]
              wp_apply wp_load_slice_index so 0 [y] DFrac.discard y (le_refl _) $$ [Hso] with Hso2
              · isplitr
                · iexact Hso
                · ipureintro; rfl
              wp_if_destruct
              · rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
                wp_apply wpAsBool so [W8 1] DFrac.discard $$ [$Hso] as -
                iapply HΦ
                iframe
                ipureintro; right; exact ⟨fun h => h.2.2 rfl, rfl, rfl⟩
              · -- the byte is not 0x01
                have hx : [y] ≠ [] ∧ [y] ≠ [W8 1] := ⟨by simp, by simpa using Hif⟩
                simp only [txscript.v2.ErrMinimalIf]
                wp_apply wpScriptError
                iapply HΦ
                iframe
                ipureintro; left; exact ⟨⟨hstrict, hx⟩, scriptErrorValue_ne_nil _ _⟩
            · -- empty
              have hx : x = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1]; word)
              subst hx
              rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
              wp_apply wpAsBool so [] DFrac.discard $$ [$Hso] as -
              iapply HΦ
              iframe
              ipureintro; right; exact ⟨fun h => h.2.1 rfl, rfl, rfl⟩
      · rw [Bool.not_eq_true] at hfl
        rw [hfl]
        have hlax : ¬ MinimalIfStrict m := by
          rintro (h | h)
          · exact h1 h
          · exact absurd (h.2.2.symm.trans hfl) (by decide)
        wp_auto
        wp_apply wpPopBool (dstackRef vm) m.dstackMinimal items fits $$ [$Hd] as %b %err Hpost
        cases items with
        | nil =>
          icases Hpost with ⟨%Herr, Hd⟩
          obtain ⟨rfl, rfl⟩ := Herr
          iapply HΦ
          dsimp only
          iframe
          ipureintro; exact stackError_ne_nil _
        | cons x rest =>
          icases Hpost with ⟨%Herr, Hd⟩
          obtain ⟨rfl, rfl⟩ := Herr
          iapply HΦ
          dsimp only
          iframe
          ipureintro; right; exact ⟨fun h => hlax h.1, rfl, rfl⟩
    · rw [decide_eq_false h0]
      have hlax : ¬ MinimalIfStrict m := by
        rintro (h | h)
        · exact h1 h
        · exact h0 ⟨h.1, h.2.1⟩
      wp_auto
      wp_apply wpPopBool (dstackRef vm) m.dstackMinimal items fits $$ [$Hd] as %b %err Hpost
      cases items with
      | nil =>
        icases Hpost with ⟨%Herr, Hd⟩
        obtain ⟨rfl, rfl⟩ := Herr
        iapply HΦ
        dsimp only
        iframe
        ipureintro; exact stackError_ne_nil _
      | cons x rest =>
        icases Hpost with ⟨%Herr, Hd⟩
        obtain ⟨rfl, rfl⟩ := Herr
        iapply HΦ
        dsimp only
        iframe
        ipureintro; right; exact ⟨fun h => hlax h.1, rfl, rfl⟩

end

end TxscriptEngine
end Perennial
