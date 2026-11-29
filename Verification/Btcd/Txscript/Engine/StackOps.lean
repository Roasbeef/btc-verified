import Txscript.Engine.Lift

/-!
  # Stack-only handlers: `OP_DUP`, `OP_DROP`, `OP_TOALTSTACK`, `OP_FROMALTSTACK`

  `opcodeDup` is `vm.dstack.DupN(1)` and `opcodeDrop` is
  `vm.dstack.DropN(1)`; each is a `StackHandler` (`Lift.lean`) whose stack
  function is the Lean `shuffleStack`, and `refines_of_stackHandler` lifts
  it. They are the worked examples of `README.md`.

  `opcodeToAltStack` pops the data stack and pushes onto the alt stack;
  `opcodeFromAltStack` the reverse. They open both stacks
  (`ownEngine_stacks`). On an empty source stack Go returns the
  `ErrInvalidStackOperation` error from `PopByteArray`; the Lean rule
  returns `invalidStackOperation` for `OP_TOALTSTACK` and
  `invalidAltstackOperation` for `OP_FROMALTSTACK` (an error-class
  difference only; both fail).

  Every theorem here holds for every flag word and sig version (cover
  `True`): none of these handlers reads a flag.

  Snapshot bodies unfolded: `opcodeDup`, `opcodeDrop`, `opcodeToAltStack`,
  `opcodeFromAltStack` (`Opcode.lean`), and through the stack triples
  `stack.DupN`, `stack.DropN`, `stack.PopByteArray`, `stack.nipN`,
  `stack.PushByteArray`, `scriptError`.

  Checked claims:
  * `stackHandler_opcodeDup`, `refines_opcodeDup`: `OP_DUP` (`0x76`).
  * `stackHandler_opcodeDrop`, `refines_opcodeDrop`: `OP_DROP` (`0x75`).
  * `refines_opcodeToAltStack`: `OP_TOALTSTACK` (`0x6b`).
  * `refines_opcodeFromAltStack`: `OP_FROMALTSTACK` (`0x6c`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute applyShuffle shuffle)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

omit [GooseSemantics] [GooseInterp] [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions]
  [txscript.v2.Engine.TypeAssumptions] [txscript.v2.ErrorCode.TypeAssumptions]
  [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl] in
/-- A `stackError` is a non-nil error. -/
theorem stackError_ne_nil (d : GoString) : stackError d ≠ interface.nil := by
  simp [stackError, interface.mkOk]

omit [SliceInt32Semantics] in
/-- `opcodeDup` computes `OP_DUP`'s stack function. -/
theorem stackHandler_opcodeDup [FuncUnfold txscript.v2.opcodeDup [] txscript.v2.opcodeDup.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeDup (shuffleStack .dup) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : 2 * (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDupN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil, List.length_nil, shuffle, Nat.one_le_iff_ne_zero, ne_eq,
      not_true_eq_false, ite_false]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons a rest =>
    simp only [List.map_cons, List.length_cons, shuffle, le_add_iff_nonneg_left, zero_le,
      ite_true]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp

omit [SliceInt32Semantics] in
/-- `opcodeDup` refines `OP_DUP` for every flag word. -/
theorem refines_opcodeDup [FuncUnfold txscript.v2.opcodeDup [] txscript.v2.opcodeDup.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDup (· = W8 0x76) :=
  refines_of_stackHandler I X stackHandler_opcodeDup
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .dup s)

/-- `opcodeDrop` computes `OP_DROP`'s stack function. -/
theorem stackHandler_opcodeDrop
    [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeDrop (shuffleStack .drop) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDropN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil, List.length_nil, shuffle, Nat.one_le_iff_ne_zero, ne_eq,
      not_true_eq_false, ite_false]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons a rest =>
    simp only [List.map_cons, List.length_cons, shuffle, le_add_iff_nonneg_left, zero_le,
      ite_true]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp

/-- `opcodeDrop` refines `OP_DROP` for every flag word. -/
theorem refines_opcodeDrop [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDrop (· = W8 0x75) :=
  refines_of_stackHandler I X stackHandler_opcodeDrop
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .drop s)

/-- `opcodeToAltStack` refines `OP_TOALTSTACK` for every flag word. -/
theorem refines_opcodeToAltStack
    [FuncUnfold txscript.v2.opcodeToAltStack [] txscript.v2.opcodeToAltStack.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeToAltStack (· = W8 0x6b) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hexec := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x6b)) = .toAltStack by decide,
    runOpcode_of_executing hexec]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_stacks I X vm F ctx s $$ Heng with ⟨Hd, Ha, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) F.mode.dstackMinimal (s.stack.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err Hpost
  simp only [execute]
  cases hst : s.stack with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    rw [handlerPost_error]
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists { s with stack := [], altStack := s.altStack }
      ispecialize Hclose $$ %([] : List (List UInt8)) %s.altStack
      iapply Hclose $$ [Hd] [$Ha]
      iExactEq Hd; rfl
  | cons a rest =>
    rw [hst] at hsmall
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hso, Hd⟩
    subst Herr
    wp_auto
    wp_apply wpPushByteArray (astackRef vm) F.mode.astackMinimal (s.altStack.map ofU8) so
      (ofU8 a) $$ [$Ha $Hso] as Ha
    iapply HΦ
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %rest %(a :: s.altStack)
      iapply Hclose $$ [$Hd] [Ha]
      iExactEq Ha; rfl

/-- `opcodeFromAltStack` refines `OP_FROMALTSTACK` for every flag word. -/
theorem refines_opcodeFromAltStack
    [FuncUnfold txscript.v2.opcodeFromAltStack [] txscript.v2.opcodeFromAltStack.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeFromAltStack (· = W8 0x6c) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hexec := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x6c)) = .fromAltStack by decide,
    runOpcode_of_executing hexec]
  have hsmall := hpre.small
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_stacks I X vm F ctx s $$ Heng with ⟨Hd, Ha, %Hrel, Hclose⟩
  wp_auto
  wp_apply wpPopByteArray (astackRef vm) F.mode.astackMinimal (s.altStack.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Ha] as %so %err Hpost
  simp only [execute]
  cases hst : s.altStack with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Ha⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    rw [handlerPost_error]
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists { s with stack := s.stack, altStack := [] }
      ispecialize Hclose $$ %s.stack %([] : List (List UInt8))
      iapply Hclose $$ [$Hd] [Ha]
      iExactEq Ha; rfl
  | cons a rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Herr, #Hso, Ha⟩
    subst Herr
    wp_auto
    wp_apply wpPushByteArray (dstackRef vm) F.mode.dstackMinimal (s.stack.map ofU8) so
      (ofU8 a) $$ [$Hd $Hso] as Hd
    iapply HΦ
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · ispecialize Hclose $$ %(a :: s.stack) %rest
      iapply Hclose $$ [Hd] [$Ha]
      iExactEq Hd; rfl

end

end TxscriptEngine
end Perennial
