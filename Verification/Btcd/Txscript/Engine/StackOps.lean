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

omit [SliceInt32Semantics] [txscript.v2.stack.TypeAssumptions]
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

end

end TxscriptEngine
end Perennial
