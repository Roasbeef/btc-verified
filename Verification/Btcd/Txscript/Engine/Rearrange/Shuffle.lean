import Txscript.Engine.StackOps

/-!
  # Stack rearrangements: `OP_2DROP` … `OP_2SWAP`, `OP_NIP` … `OP_TUCK`

  Each handler here is a single call of a stack method: `opcode2Drop` is
  `DropN(2)`, `opcode2Dup` `DupN(2)`, `opcode3Dup` `DupN(3)`, `opcode2Over`
  `OverN(2)`, `opcode2Rot` `RotN(2)`, `opcode2Swap` `SwapN(2)`, `opcodeNip`
  `NipN(1)`, `opcodeOver` `OverN(1)`, `opcodeRot` `RotN(1)`, `opcodeSwap`
  `SwapN(1)`, `opcodeTuck` `Tuck()`. Each is a `StackHandler` whose stack
  function is the Lean `shuffleStack`, lifted with `refines_of_stackHandler`
  exactly as `OP_DUP` (`StackOps.lean`).

  The stack triples state their results with `take`/`drop`; the Lean rule
  states them by pattern matching. `shuffle_dropN` … `shuffle_nipN` bridge
  the two: on a stack with enough items the Lean result is the triple's
  list, and on a shorter stack the Lean rule fails, as the triple does.
  `OP_TUCK` is proved by cases on the stack's first two items. `DropN`
  and `Tuck` leave the stack emptied on failure, the others leave it
  unchanged; the template only asks for some stack after an error.

  Every theorem holds for every flag word and sig version (cover `True`):
  none of these handlers reads a flag. `RotN(1)` and `RotN(2)` meet
  `wpRotN`'s `3n ≤ 2 ^ 31`.

  Snapshot bodies unfolded: `opcode2Drop`, `opcode2Dup`, `opcode3Dup`,
  `opcode2Over`, `opcode2Rot`, `opcode2Swap`, `opcodeNip`, `opcodeOver`,
  `opcodeRot`, `opcodeSwap`, `opcodeTuck` (`Opcode.lean`), and through the
  stack triples `stack.{DropN,DupN,OverN,RotN,SwapN,NipN,Tuck,PeekByteArray,PopByteArray,
  PushByteArray,nipN}`, `scriptError`.

  Checked claims:
  * `shuffle_dropN`, `shuffle_dupN`, `shuffle_overN`, `shuffle_swapN`,
    `shuffle_rotN`, `shuffle_nipN`: the Lean rearrangements in the stack
    triples' `take`/`drop` form.
  * `refines_opcode2Drop` (`0x6d`), `refines_opcode2Dup` (`0x6e`),
    `refines_opcode3Dup` (`0x6f`), `refines_opcode2Over` (`0x70`),
    `refines_opcode2Rot` (`0x71`), `refines_opcode2Swap` (`0x72`),
    `refines_opcodeNip` (`0x77`), `refines_opcodeOver` (`0x78`),
    `refines_opcodeRot` (`0x7b`), `refines_opcodeSwap` (`0x7c`),
    `refines_opcodeTuck` (`0x7d`), each from its `stackHandler_…` triple.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (shuffle)

namespace TxscriptEngine

/-- `OP_2DROP` drops the top two items of a stack with at least two, and
fails on a shorter one. -/
theorem shuffle_dropN (st : List (List UInt8)) :
    shuffle .twoDrop st = if 2 ≤ st.length then some (st.drop 2) else none := by
  rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [shuffle]

/-- `OP_2DUP` and `OP_3DUP` put a copy of the top `n` items on a stack with at
least `n`, and fail on a shorter one. -/
theorem shuffle_dupN (st : List (List UInt8)) :
    shuffle .twoDup st = (if 2 ≤ st.length then some (st.take 2 ++ st) else none) ∧
    shuffle .threeDup st = (if 3 ≤ st.length then some (st.take 3 ++ st) else none) := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp [shuffle]

/-- `OP_OVER` and `OP_2OVER` put a copy of items `n .. 2n - 1` on top of a
stack with at least `2n` items, and fail on a shorter one. -/
theorem shuffle_overN (st : List (List UInt8)) :
    shuffle .over st =
      (if 2 ≤ st.length then some ((st.take 2).drop 1 ++ st) else none) ∧
    shuffle .twoOver st =
      (if 4 ≤ st.length then some ((st.take 4).drop 2 ++ st) else none) := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> simp [shuffle]

/-- `OP_SWAP` and `OP_2SWAP` exchange the top `n` items with the `n` below them
on a stack with at least `2n` items, and fail on a shorter one. -/
theorem shuffle_swapN (st : List (List UInt8)) :
    shuffle .swap st =
      (if 2 ≤ st.length then some ((st.take 2).drop 1 ++ (st.take 1 ++ st.drop 2))
        else none) ∧
    shuffle .twoSwap st =
      (if 4 ≤ st.length then some ((st.take 4).drop 2 ++ (st.take 2 ++ st.drop 4))
        else none) := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> simp [shuffle]

/-- `OP_ROT` and `OP_2ROT` move items `2n .. 3n - 1` above items `0 .. 2n - 1`
on a stack with at least `3n` items, and fail on a shorter one. -/
theorem shuffle_rotN (st : List (List UInt8)) :
    shuffle .rot st =
      (if 3 ≤ st.length then some ((st.take 3).drop 2 ++ (st.take 2 ++ st.drop 3))
        else none) ∧
    shuffle .twoRot st =
      (if 6 ≤ st.length then some ((st.take 6).drop 4 ++ (st.take 4 ++ st.drop 6))
        else none) := by
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, r⟩⟩⟩⟩⟩⟩ <;>
    simp [shuffle]

/-- `OP_NIP` erases item 1 of a stack with at least two items, and fails on a
shorter one. -/
theorem shuffle_nipN (st : List (List UInt8)) :
    shuffle .nip st = if 2 ≤ st.length then some (st.eraseIdx 1) else none := by
  rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [shuffle]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]

/-- `opcode2Drop` computes `OP_2DROP`'s stack function. -/
theorem stackHandler_opcode2Drop
    [FuncUnfold txscript.v2.opcode2Drop [] txscript.v2.opcode2Drop.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode2Drop (shuffleStack .twoDrop) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDropN (dstackRef vm) minimal (st.map ofU8) (W32 2) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [shuffle_dropN st]
  simp only [List.length_map]
  by_cases hlen : 2 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcode2Drop` refines `OP_2DROP` for every flag word. -/
theorem refines_opcode2Drop [FuncUnfold txscript.v2.opcode2Drop [] txscript.v2.opcode2Drop.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Drop (· = W8 0x6d) :=
  refines_of_stackHandler I X stackHandler_opcode2Drop
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .twoDrop s)

omit [SliceInt32Semantics] in
/-- `opcode2Dup` computes `OP_2DUP`'s stack function. -/
theorem stackHandler_opcode2Dup
    [FuncUnfold txscript.v2.opcode2Dup [] txscript.v2.opcode2Dup.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode2Dup (shuffleStack .twoDup) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : 2 * (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDupN (dstackRef vm) minimal (st.map ofU8) (W32 2) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_dupN st).1]
  simp only [List.length_map]
  by_cases hlen : 2 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

omit [SliceInt32Semantics] in
/-- `opcode2Dup` refines `OP_2DUP` for every flag word. -/
theorem refines_opcode2Dup [FuncUnfold txscript.v2.opcode2Dup [] txscript.v2.opcode2Dup.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Dup (· = W8 0x6e) :=
  refines_of_stackHandler I X stackHandler_opcode2Dup
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .twoDup s)

omit [SliceInt32Semantics] in
/-- `opcode3Dup` computes `OP_3DUP`'s stack function. -/
theorem stackHandler_opcode3Dup
    [FuncUnfold txscript.v2.opcode3Dup [] txscript.v2.opcode3Dup.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode3Dup (shuffleStack .threeDup) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : 2 * (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpDupN (dstackRef vm) minimal (st.map ofU8) (W32 3) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_dupN st).2]
  simp only [List.length_map]
  by_cases hlen : 3 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

omit [SliceInt32Semantics] in
/-- `opcode3Dup` refines `OP_3DUP` for every flag word. -/
theorem refines_opcode3Dup [FuncUnfold txscript.v2.opcode3Dup [] txscript.v2.opcode3Dup.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode3Dup (· = W8 0x6f) :=
  refines_of_stackHandler I X stackHandler_opcode3Dup
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .threeDup s)

omit [SliceInt32Semantics] in
/-- `opcode2Over` computes `OP_2OVER`'s stack function. -/
theorem stackHandler_opcode2Over
    [FuncUnfold txscript.v2.opcode2Over [] txscript.v2.opcode2Over.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode2Over (shuffleStack .twoOver) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : 2 * (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpOverN (dstackRef vm) minimal (st.map ofU8) (W32 2) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_overN st).2]
  simp only [List.length_map]
  by_cases hlen : 4 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

omit [SliceInt32Semantics] in
/-- `opcode2Over` refines `OP_2OVER` for every flag word. -/
theorem refines_opcode2Over [FuncUnfold txscript.v2.opcode2Over [] txscript.v2.opcode2Over.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Over (· = W8 0x70) :=
  refines_of_stackHandler I X stackHandler_opcode2Over
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .twoOver s)

/-- `opcode2Rot` computes `OP_2ROT`'s stack function. -/
theorem stackHandler_opcode2Rot
    [FuncUnfold txscript.v2.opcode2Rot [] txscript.v2.opcode2Rot.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode2Rot (shuffleStack .twoRot) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpRotN (dstackRef vm) minimal (st.map ofU8) (W32 2) hfits (by decide)
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_rotN st).2]
  simp only [List.length_map]
  by_cases hlen : 6 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcode2Rot` refines `OP_2ROT` for every flag word. -/
theorem refines_opcode2Rot [FuncUnfold txscript.v2.opcode2Rot [] txscript.v2.opcode2Rot.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Rot (· = W8 0x71) :=
  refines_of_stackHandler I X stackHandler_opcode2Rot
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .twoRot s)

/-- `opcode2Swap` computes `OP_2SWAP`'s stack function. -/
theorem stackHandler_opcode2Swap
    [FuncUnfold txscript.v2.opcode2Swap [] txscript.v2.opcode2Swap.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcode2Swap (shuffleStack .twoSwap) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpSwapN (dstackRef vm) minimal (st.map ofU8) (W32 2) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_swapN st).2]
  simp only [List.length_map]
  by_cases hlen : 4 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcode2Swap` refines `OP_2SWAP` for every flag word. -/
theorem refines_opcode2Swap [FuncUnfold txscript.v2.opcode2Swap [] txscript.v2.opcode2Swap.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Swap (· = W8 0x72) :=
  refines_of_stackHandler I X stackHandler_opcode2Swap
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .twoSwap s)

omit [SliceInt32Semantics] in
/-- `opcodeOver` computes `OP_OVER`'s stack function. -/
theorem stackHandler_opcodeOver
    [FuncUnfold txscript.v2.opcodeOver [] txscript.v2.opcodeOver.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeOver (shuffleStack .over) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : 2 * (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpOverN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_overN st).1]
  simp only [List.length_map]
  by_cases hlen : 2 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

omit [SliceInt32Semantics] in
/-- `opcodeOver` refines `OP_OVER` for every flag word. -/
theorem refines_opcodeOver [FuncUnfold txscript.v2.opcodeOver [] txscript.v2.opcodeOver.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeOver (· = W8 0x78) :=
  refines_of_stackHandler I X stackHandler_opcodeOver
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .over s)

/-- `opcodeRot` computes `OP_ROT`'s stack function. -/
theorem stackHandler_opcodeRot
    [FuncUnfold txscript.v2.opcodeRot [] txscript.v2.opcodeRot.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeRot (shuffleStack .rot) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpRotN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits (by decide)
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_rotN st).1]
  simp only [List.length_map]
  by_cases hlen : 3 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcodeRot` refines `OP_ROT` for every flag word. -/
theorem refines_opcodeRot [FuncUnfold txscript.v2.opcodeRot [] txscript.v2.opcodeRot.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeRot (· = W8 0x7b) :=
  refines_of_stackHandler I X stackHandler_opcodeRot
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .rot s)

/-- `opcodeSwap` computes `OP_SWAP`'s stack function. -/
theorem stackHandler_opcodeSwap
    [FuncUnfold txscript.v2.opcodeSwap [] txscript.v2.opcodeSwap.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeSwap (shuffleStack .swap) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpSwapN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [(shuffle_swapN st).1]
  simp only [List.length_map]
  by_cases hlen : 2 ≤ st.length
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp
  · simp only [hlen, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcodeSwap` refines `OP_SWAP` for every flag word. -/
theorem refines_opcodeSwap [FuncUnfold txscript.v2.opcodeSwap [] txscript.v2.opcodeSwap.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSwap (· = W8 0x7c) :=
  refines_of_stackHandler I X stackHandler_opcodeSwap
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .swap s)


/-- `opcodeNip` computes `OP_NIP`'s stack function. -/
theorem stackHandler_opcodeNip
    [FuncUnfold txscript.v2.opcodeNip [] txscript.v2.opcodeNip.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeNip (shuffleStack .nip) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpNipN (dstackRef vm) minimal (st.map ofU8) (W32 1) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rw [shuffle_nipN st]
  have hn : (sint.Z (W32 1)).toNat = 1 := rfl
  have hitem : stackItem (st.map ofU8) (W32 1) = (st.map ofU8)[1]? := by
    simp only [stackItem, show (0 : Int) ≤ sint.Z (W32 1) by decide, ↓reduceIte, hn]
  rw [hitem]
  by_cases hlen : 2 ≤ st.length
  · obtain ⟨y, hy⟩ : ∃ y, (st.map ofU8)[1]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by simp only [List.length_map]; omega)⟩
    simp only [hlen, hy, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp [List.eraseIdx_map]
  · have hy : (st.map ofU8)[1]? = none :=
      List.getElem?_eq_none (by simp only [List.length_map]; omega)
    simp only [hlen, hy, ↓reduceIte]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd

/-- `opcodeNip` refines `OP_NIP` for every flag word. -/
theorem refines_opcodeNip [FuncUnfold txscript.v2.opcodeNip [] txscript.v2.opcodeNip.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeNip (· = W8 0x77) :=
  refines_of_stackHandler I X stackHandler_opcodeNip
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .nip s)

/-- `opcodeTuck` computes `OP_TUCK`'s stack function. -/
theorem stackHandler_opcodeTuck
    [FuncUnfold txscript.v2.opcodeTuck [] txscript.v2.opcodeTuck.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeTuck (shuffleStack .tuck) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  have hfits : (st.map ofU8).length < 2 ^ 31 := by simp only [List.length_map]; omega
  wp_apply wpTuck (dstackRef vm) minimal (st.map ofU8) hfits
    $$ [$Hd] as %err Hpost
  iapply HΦ
  unfold shuffleStack StackPost
  rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp only [List.map_nil, shuffle]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd
  · simp only [List.map_cons, List.map_nil, shuffle]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; subst Herr; exact stackError_ne_nil _
    · iexists _; iexact Hd
  · simp only [List.map_cons, shuffle]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iExactEq Hd; simp

/-- `opcodeTuck` refines `OP_TUCK` for every flag word. -/
theorem refines_opcodeTuck [FuncUnfold txscript.v2.opcodeTuck [] txscript.v2.opcodeTuck.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeTuck (· = W8 0x7d) :=
  refines_of_stackHandler I X stackHandler_opcodeTuck
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact applyShuffle_eq_liftStack .tuck s)

end

end TxscriptEngine
end Perennial
