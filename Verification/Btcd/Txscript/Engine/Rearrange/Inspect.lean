import Txscript.Engine.StackOps

/-!
  # Inspection handlers: `OP_IFDUP`, `OP_DEPTH`, `OP_SIZE`

  `opcodeIfDup` peeks the top item and pushes the same slice again when
  `asBool` holds of it: the Lean `shuffle .ifDup` (`castToBool`). On an
  empty stack `PeekByteArray` fails and so does the Lean rule.

  `opcodeDepth` pushes `scriptNum(vm.dstack.Depth())`: `Depth` is the item
  count as an `int32` (`wpDepth`), the conversion to `scriptNum` sign-extends,
  and below `2 ^ 30` items the pushed number is the item count. It never
  fails; neither does the Lean rule.

  `opcodeSize` peeks the top item and pushes `scriptNum(len(so))`: the slice
  length is the item's length (`ownSlice_len`), never negative and so never
  `-2 ^ 63`. On an empty stack both fail.

  Neither handler reads a flag: every theorem holds for every flag word and
  sig version (cover `True`).

  Snapshot bodies unfolded: `opcodeIfDup`, `opcodeDepth`, `opcodeSize`
  (`Opcode.lean`), `asBool`, and through the stack triples
  `stack.{PeekByteArray,PushByteArray,Depth,PushInt}`, `scriptNum.Bytes`,
  `scriptError`.

  Checked claims:
  * `depth_eq_liftStack`, `size_eq_liftStack`: `OP_DEPTH` and `OP_SIZE` are
    `liftStack` of `depthStack` and `sizeStack`.
  * `stackHandler_opcodeIfDup`, `refines_opcodeIfDup`: `OP_IFDUP` (`0x73`).
  * `stackHandler_opcodeDepth`, `refines_opcodeDepth`: `OP_DEPTH` (`0x74`).
  * `stackHandler_opcodeSize`, `refines_opcodeSize`: `OP_SIZE` (`0x82`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute shuffle)

namespace TxscriptEngine

/-- The stack function of `OP_DEPTH`: push the item count. -/
def depthStack (st : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  .ok (_root_.BtcVerified.Script.ScriptNum.encode st.length :: st)

/-- `OP_DEPTH` is `liftStack` of `depthStack`. -/
theorem depth_eq_liftStack (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) : execute ctx data nextByte .depth s = liftStack depthStack s := rfl

/-- The stack function of `OP_SIZE`: push the top item's length, failing on an
empty stack. -/
def sizeStack (st : List (List UInt8)) : Except ScriptError (List (List UInt8)) :=
  match st with
  | [] => .error .invalidStackOperation
  | x :: rest => .ok (_root_.BtcVerified.Script.ScriptNum.encode x.length :: x :: rest)

/-- `OP_SIZE` is `liftStack` of `sizeStack`. -/
theorem size_eq_liftStack (ctx : Context) (data : List UInt8) (nextByte : Nat)
    (s : ExecState) : execute ctx data nextByte .size s = liftStack sizeStack s := by
  simp only [execute, liftStack, sizeStack]
  cases h : s.stack <;> simp [_root_.BtcVerified.Script.Interpreter.push, h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- `opcodeIfDup` computes `OP_IFDUP`'s stack function. -/
theorem stackHandler_opcodeIfDup
    [FuncUnfold txscript.v2.opcodeIfDup [] txscript.v2.opcodeIfDup.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeIfDup (shuffleStack .ifDup) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPeekByteArray (dstackRef vm) minimal (st.map ofU8) (W32 0)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err ⟨Hd, Hpost⟩
  unfold shuffleStack StackPost
  cases st with
  | nil =>
    have hnone : stackItem ([] : List (List w8)) (W32 0) = none := by simp [stackItem]
    simp only [List.map_nil, hnone, shuffle]
    icases Hpost with %Herr
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons a rest =>
    have hsome : stackItem ((a :: rest).map ofU8) (W32 0) = some (ofU8 a) := by
      simp [stackItem]
    simp only [hsome, shuffle]
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    wp_auto
    rw [FuncUnfold.func_unfold (f := txscript.v2.asBool) (type_args := [])]
    wp_apply wpAsBool so (ofU8 a) DFrac.discard $$ [$Hso] as -
    rw [show (ofU8 a).map UInt8.ofBitVec = a from toU8_ofU8 a]
    cases hb : _root_.BtcVerified.Script.castToBool a with
    | false =>
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd; rfl
    | true =>
      wp_auto
      wp_apply wpPushByteArray (dstackRef vm) minimal ((a :: rest).map ofU8) so (ofU8 a)
        $$ [$Hd $Hso] as Hd
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd; rfl

/-- `opcodeIfDup` refines `OP_IFDUP` for every flag word. -/
theorem refines_opcodeIfDup
    [FuncUnfold txscript.v2.opcodeIfDup [] txscript.v2.opcodeIfDup.impl]
    [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeIfDup (· = W8 0x73) :=
  refines_of_stackHandler I X stackHandler_opcodeIfDup
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .ifDup s)

variable [txscript.v2.scriptNum.TypeAssumptions]

omit [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl] in
/-- `opcodeDepth` computes `OP_DEPTH`'s stack function. -/
theorem stackHandler_opcodeDepth
    [FuncUnfold txscript.v2.opcodeDepth [] txscript.v2.opcodeDepth.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeDepth depthStack := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpDepth (dstackRef vm) minimal (st.map ofU8) $$ [$Hd] as Hd
  have hlen : sint.Z (W32 ((st.map ofU8).length : Int)) = st.length := by
    rw [sint_W32_of_lt _ (by simp only [List.length_map]; omega), List.length_map]
  have hval : sint.Z (W64 (sint.Z (W32 ((st.map ofU8).length : Int)))) = st.length := by
    rw [hlen]; word
  wp_apply wpPushInt (dstackRef vm) minimal (st.map ofU8)
    (W64 (sint.Z (W32 ((st.map ofU8).length : Int)))) (by rw [hval]; omega)
    $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
  iapply HΦ
  unfold depthStack StackPost
  isplitr
  · ipureintro; rfl
  · iExactEq Hd
    rw [hval] at Hbs
    rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

omit [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
  [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl] in
/-- `opcodeDepth` refines `OP_DEPTH` for every flag word. -/
theorem refines_opcodeDepth
    [FuncUnfold txscript.v2.opcodeDepth [] txscript.v2.opcodeDepth.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDepth (· = W8 0x74) :=
  refines_of_stackHandler I X stackHandler_opcodeDepth
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact depth_eq_liftStack ctx data nextByte s)

/-- `opcodeSize` computes `OP_SIZE`'s stack function. -/
theorem stackHandler_opcodeSize
    [FuncUnfold txscript.v2.opcodeSize [] txscript.v2.opcodeSize.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeSize sizeStack := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPeekByteArray (dstackRef vm) minimal (st.map ofU8) (W32 0)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %so %err ⟨Hd, Hpost⟩
  unfold sizeStack StackPost
  cases st with
  | nil =>
    have hnone : stackItem ([] : List (List w8)) (W32 0) = none := by simp [stackItem]
    simp only [List.map_nil, hnone]
    icases Hpost with %Herr
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons a rest =>
    have hsome : stackItem ((a :: rest).map ofU8) (W32 0) = some (ofU8 a) := by
      simp [stackItem]
    simp only [hsome]
    icases Hpost with ⟨%Herr, #Hso⟩
    subst Herr
    ihave %Hlen := ownSlice_len $$ Hso
    have hval : sint.Z so.len = a.length := by
      have h1 := Hlen.1
      rw [List.length_map, show sint.nat so.len = (sint.Z so.len).toNat from rfl] at h1
      omega
    wp_auto
    wp_apply wpPushInt (dstackRef vm) minimal ((a :: rest).map ofU8) so.len
      (by rw [hval]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
    iapply HΦ
    isplitr
    · ipureintro; rfl
    · iExactEq Hd
      rw [hval] at Hbs
      rw [← Hbs]
      simp [List.map_map, Function.comp_def]

/-- `opcodeSize` refines `OP_SIZE` for every flag word. -/
theorem refines_opcodeSize
    [FuncUnfold txscript.v2.opcodeSize [] txscript.v2.opcodeSize.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSize (· = W8 0x82) :=
  refines_of_stackHandler I X stackHandler_opcodeSize
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact size_eq_liftStack ctx data nextByte s)

end

end TxscriptEngine
end Perennial
