import Txscript.Engine.Cond
import Txscript.Engine.Compare

/-!
  # `OP_IF` and `popIfBool`

  `opcodeIf` sets `condVal := OpCondFalse`; in an executing branch it calls
  `popIfBool` and returns its error, or sets `OpCondTrue` when the popped
  Boolean is true; in a skipped branch it sets `OpCondSkip`. It then
  appends `condVal` to `condStack`. The Lean `conditional` pops the
  condition in an executing branch (failing on an empty stack, and in
  tapscript on an argument other than empty or `0x01`) and pushes its
  value, and pushes `false` in a skipped branch. `CondRel.push_exec` and
  `CondRel.push_skip` carry the relation across.

  `popIfBool` (`opcode.go:833`) decides MINIMALIF from the *witness
  version*, not from the script being run: the strict check applies when
  `isWitnessVersionActive(1)`, or when `isWitnessVersionActive(0)` and
  `ScriptVerifyMinimalIf` is set (`MinimalIfStrict`). The Lean rule applies
  it exactly in tapscript. `refines_opcodeIf` therefore assumes
  `IfModeAgrees`: `MinimalIfStrict ↔ taprootCtx ≠ nil`. It holds

  * in tapscript (witness v1 active, taproot context set);
  * in every legacy script of a spend without a witness program, and in
    witness v0 scripts with `ScriptVerifyMinimalIf` off (in particular under
    `PolicyOff`).

  It fails, and the Go and Lean verdicts can differ, in two places
  (`README.md`, findings E1 and E2): witness v0 with the MINIMALIF policy
  bit (policy, the Lean rule models it off), and the legacy scripts of a
  witness v1 spend (the scriptSig and scriptPubKey, and a P2SH redeem
  script), where btcd applies the tapscript rule to a base-sig-version
  script. The second is not reachable through `Execute`: those scripts are
  empty, push-only or the fixed witness-program template, none of which
  contains `OP_IF`.

  Snapshot bodies unfolded: `opcodeIf`, `popIfBool` (`Opcode.lean`),
  `Engine.isWitnessVersionActive`, `Engine.isBranchExecuting`,
  `Engine.hasFlag` (`Engine.lean`); through the stack triples
  `stack.PopBool`, `stack.PopByteArray`, `stack.nipN`, `asBool`,
  `scriptError`.

  Checked claims:
  * `wpIsWitnessVersionActive`: returns `wp ≠ nil ∧ witnessVersion = v`.
  * `wpPopIfBool`: pops the top item; under `MinimalIfStrict` an item other
    than empty or `[0x01]` fails; otherwise the item's Script Boolean and
    the nil error.
  * `refines_opcodeIf`: `OP_IF` (`0x63`) in executing and skipped branches,
    under `IfModeAgrees`.
-/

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

/-- The mode agreement `opcodeIf`'s theorem assumes: btcd's `popIfBool`
applies MINIMALIF exactly when the Lean rule does, that is exactly in
tapscript (`taprootCtx ≠ nil`). -/
def IfModeAgrees (m : EngineMode) : Prop := MinimalIfStrict m ↔ m.taprootCtx ≠ null

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `opcodeIf` refines `OP_IF` (`0x63`) in executing and skipped branches,
whenever btcd's MINIMALIF test agrees with the Lean rule's
(`IfModeAgrees`). -/
theorem refines_opcodeIf [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
    [FuncUnfold txscript.v2.opcodeIf [] txscript.v2.opcodeIf.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => IfModeAgrees F.mode) txscript.v2.opcodeIf (· = W8 0x63) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x63)) = .opIf false by decide]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
  unfold runOpcode
  by_cases hex : s.conditions.all id = true
  · rw [hex]
    simp only [ite_true, execute]
    wp_auto
    wp_apply wpPopIfBool vm F.mode (s.stack.map ofU8) (by simp only [List.length_map]; omega)
      $$ [$Hm $Hd] as %b %err ⟨Hm, Hpost⟩
    unfold conditional
    cases hst : s.stack with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Herr, Hd⟩
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
      rw [handlerPost_error]
      isplitr
      · ipureintro; exact Herr
      · iexists { s with stack := [], conditions := s.conditions }
        ispecialize Hclose $$ %([] : List (List UInt8)) %s.conditions
        iapply Hclose $$ [$Hm] [Hd] [$Hc]
        iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨Hd, %Hres⟩
      have htap : ctx.sigVersion = .tapscript ↔ MinimalIfStrict F.mode := by
        rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]; exact hcov.symm
      have hbytes : (x ≠ [] ∧ x ≠ [1]) ↔ (ofU8 x ≠ [] ∧ ofU8 x ≠ [W8 1]) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (ofU8_injective (by rw [h]; rfl)),
            fun h => h2 (ofU8_injective (by rw [h]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
      rcases Hres with ⟨⟨hstrict, hx⟩, Herr⟩ | ⟨hns, rfl, rfl⟩
      · have hlean : ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1] :=
          ⟨htap.mpr hstrict, hbytes.mpr hx⟩
        simp only [hlean, ne_eq, not_false_eq_true, _root_.and_self, ite_true]
        cases err
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        rw [handlerPost_error]
        isplitr
        · ipureintro; exact Herr
        · iexists { s with stack := rest, conditions := s.conditions }
          ispecialize Hclose $$ %rest %s.conditions
          iapply Hclose $$ [$Hm] [Hd] [$Hc]
          iExactEq Hd; rfl
      · have hlean : ¬ (ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1]) := by
          rintro ⟨h1, h2⟩; exact hns ⟨htap.mp h1, hbytes.mp h2⟩
        rw [ite_cond_eq_false _ _ (eq_false hlean)]
        simp only [Bool.false_eq_true, ite_false, toU8_ofU8]
        wp_auto
        by_cases hb : castToBool x = true
        · rw [hb]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 1]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 1] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
          rw [handlerPost_ok]
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(true :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 1]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex true
        · rw [Bool.not_eq_true] at hb
          rw [hb]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 0]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 0] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
          rw [handlerPost_ok]
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(false :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 0]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex false
  · rw [Bool.not_eq_true] at hex
    rw [hex]
    simp only [Bool.false_eq_true, ite_false]
    unfold conditional
    simp only [Opcode.isConditional, ite_true]
    wp_auto
    unfold ownCondStack
    icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
    wp_auto
    wp_apply wp_slice_literal [W64 2]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 2] (DFrac.own 1)
      $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
    iapply HΦ
    simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %s.stack %(false :: s.conditions)
      iapply Hclose $$ [$Hm] [Hd]
      · iExactEq Hd; rfl
      iexists grown, gs ++ [W64 2]
      iframe
      ipureintro
      simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      exact CondRel.push_skip Hcr hex

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `opcodeNotIf` refines `OP_NOTIF` (`0x64`) in executing and skipped
branches, whenever btcd's MINIMALIF test agrees with the Lean rule's
(`IfModeAgrees`). -/
theorem refines_opcodeNotIf [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
    [FuncUnfold txscript.v2.opcodeNotIf [] txscript.v2.opcodeNotIf.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => IfModeAgrees F.mode) txscript.v2.opcodeNotIf (· = W8 0x64) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x64)) = .opIf true by decide]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_condStack I X vm F ctx s $$ Heng with ⟨Hm, Hd, Hc, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpIsBranchExecuting vm s.conditions $$ [$Hc] as Hc
  unfold runOpcode
  by_cases hex : s.conditions.all id = true
  · rw [hex]
    simp only [ite_true, execute]
    wp_auto
    wp_apply wpPopIfBool vm F.mode (s.stack.map ofU8) (by simp only [List.length_map]; omega)
      $$ [$Hm $Hd] as %b %err ⟨Hm, Hpost⟩
    unfold conditional
    cases hst : s.stack with
    | nil =>
      simp only [List.map_nil]
      icases Hpost with ⟨%Herr, Hd⟩
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
      rw [handlerPost_error]
      isplitr
      · ipureintro; exact Herr
      · iexists { s with stack := [], conditions := s.conditions }
        ispecialize Hclose $$ %([] : List (List UInt8)) %s.conditions
        iapply Hclose $$ [$Hm] [Hd] [$Hc]
        iExactEq Hd; rfl
    | cons x rest =>
      simp only [List.map_cons]
      icases Hpost with ⟨Hd, %Hres⟩
      have htap : ctx.sigVersion = .tapscript ↔ MinimalIfStrict F.mode := by
        rw [Hrel.sigVersion, EngineMode.sigVersion_eq_tapscript_iff]; exact hcov.symm
      have hbytes : (x ≠ [] ∧ x ≠ [1]) ↔ (ofU8 x ≠ [] ∧ ofU8 x ≠ [W8 1]) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (ofU8_injective (by rw [h]; rfl)),
            fun h => h2 (ofU8_injective (by rw [h]; rfl))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
      rcases Hres with ⟨⟨hstrict, hx⟩, Herr⟩ | ⟨hns, rfl, rfl⟩
      · have hlean : ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1] :=
          ⟨htap.mpr hstrict, hbytes.mpr hx⟩
        simp only [hlean, ne_eq, not_false_eq_true, _root_.and_self, ite_true]
        cases err
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        rw [handlerPost_error]
        isplitr
        · ipureintro; exact Herr
        · iexists { s with stack := rest, conditions := s.conditions }
          ispecialize Hclose $$ %rest %s.conditions
          iapply Hclose $$ [$Hm] [Hd] [$Hc]
          iExactEq Hd; rfl
      · have hlean : ¬ (ctx.sigVersion = .tapscript ∧ x ≠ [] ∧ x ≠ [1]) := by
          rintro ⟨h1, h2⟩; exact hns ⟨htap.mp h1, hbytes.mp h2⟩
        rw [if_neg hlean]
        simp only [ite_true, toU8_ofU8]
        wp_auto
        by_cases hb : castToBool x = true
        · rw [hb]
          simp only [Bool.not_true]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 0]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 0] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPost_ok]
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(false :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 0]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex false
        · rw [Bool.not_eq_true] at hb
          rw [hb]
          simp only [Bool.not_false]
          wp_auto
          unfold ownCondStack
          icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
          wp_auto
          wp_apply wp_slice_literal [W64 1]
          isplitr
          · ipureintro; rfl
          iintro %single ⟨Hsingle, -⟩
          wp_auto
          wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 1] (DFrac.own 1)
            $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
          iapply HΦ
          rw [handlerPost_ok]
          isplitr
          · ipureintro; rfl
          · ispecialize Hclose $$ %rest %(true :: s.conditions)
            iapply Hclose $$ [$Hm] [Hd]
            · iExactEq Hd; rfl
            iexists grown, gs ++ [W64 1]
            iframe
            ipureintro
            simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            exact CondRel.push_exec Hcr hex true
  · rw [Bool.not_eq_true] at hex
    rw [hex]
    simp only [Bool.false_eq_true, ite_false]
    unfold conditional
    simp only [Opcode.isConditional, ite_true]
    wp_auto
    unfold ownCondStack
    icases Hc with ⟨%sl, %gs, Hfield, Hsl, Hcap, %Hcr⟩
    wp_auto
    wp_apply wp_slice_literal [W64 2]
    isplitr
    · ipureintro; rfl
    iintro %single ⟨Hsingle, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) (t := go.int) sl gs _ [W64 2] (DFrac.own 1)
      $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hsl, Hcap, -⟩
    iapply HΦ
    simp only [_root_.and_self, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %s.stack %(false :: s.conditions)
      iapply Hclose $$ [$Hm] [Hd]
      · iExactEq Hd; rfl
      iexists grown, gs ++ [W64 2]
      iframe
      ipureintro
      simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      exact CondRel.push_skip Hcr hex

end

end TxscriptEngine
end Perennial
