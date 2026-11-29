import TxscriptGooseProof
import Perennial.Golang.Theory

/-!
  # The btcd fork's data stack as a list of byte strings

  The Lean interpreter keeps the data stack as a `List (List UInt8)` with the
  top item first. The fork's `stack` struct keeps a Go slice `stk` of byte
  slices with the top item last, plus the `verifyMinimalData` flag. The
  representation predicate `ownStack s minimal items` relates the two:

  * the struct at `s` stores the slice `sl` in `stk` and `minimal` in
    `verifyMinimalData`, both owned in full;
  * `sl` holds the slot slices `slots`, owned in full together with its spare
    capacity, so `append` may grow it in place;
  * `slots.reverse` lines up with `items`: same length, and each slot points to
    its item's bytes.

  The item bytes are owned at the discarded fraction (`↦*□`): persistent and
  read-only. btcd pushes slices that alias the script buffer and other items
  (a data push keeps the script's bytes, `OP_DUP` pushes the same slice twice)
  and never writes through a stack item. Read-only persistent ownership makes
  that aliasing free; a proof that needed to mutate an item would have to
  copy it first, as btcd does. Words are `w8`; the interpreter's `UInt8` items
  are `bytes.map UInt8.ofBitVec`, as in the other Script triples.

  Checked claims:
  * `PushByteArray` on a represented stack and a read-only item `bs` leaves the
    stack representing `bs :: items`, with the flag unchanged.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]

-- As in Perennial's `slices.AppendSeq` proof: keep the one-element slice
-- literal folded so that `wp_slice_literal` applies.
attribute [-instance] go.SliceSemantics.composite_literal_slice

local notation "stackField" => structFieldRef txscript.v2.stack

/-- The Go `stack` at `s`, with `verifyMinimalData` equal to `minimal`, holds
`items`, top item first; each item's bytes are owned read-only. -/
noncomputable def ownStack (s : Loc) (minimal : Bool) (items : List (List w8)) : IProp GF :=
  iprop(∃ (sl : GoSlice) (slots : List GoSlice),
    stackField go!"stk" s ↦ sl ∗
    stackField go!"verifyMinimalData" s ↦ minimal ∗
    sl ↦* slots ∗ ownSliceCap GoSlice sl (DFrac.own 1) ∗
    ⌜slots.length = items.length⌝ ∗
    [∗list] slot ∈ slots.reverse.zip items, slot.1 ↦*{DFrac.discard} slot.2)

/-- Pushing a read-only byte slice holding `bs` onto a represented stack leaves
the stack representing `bs` followed by the old items, with the flag
unchanged. -/
theorem wpPushByteArray (s : Loc) (minimal : Bool) (items : List (List w8))
    (so : GoSlice) (bs : List w8) :
    {{ (ownStack s minimal items ∗ so ↦*{DFrac.discard} bs : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"PushByteArray"))
        (Val #so))
    {{ RET #(); ownStack s minimal (bs :: items) }} := by
  wp_start as ⟨Hstack, #Hso⟩
  unfold ownStack
  icases Hstack with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, Hitems⟩
  wp_auto
  wp_apply wp_slice_literal [so]
  isplitr
  · ipureintro; rfl
  iintro %single ⟨Hsingle, -⟩
  wp_auto
  wp_apply wp_slice_append (V := GoSlice) (t := go.byte.SliceType) sl slots _ [so] (DFrac.own 1)
    $$ [$Hsl $Hcap $Hsingle] as %grown ⟨Hgrown, Hcap, -⟩
  iapply HΦ
  iexists grown, slots ++ [so]
  iframe
  isplitr
  · ipureintro; simp [Hlen]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.zip_cons_cons]
  iframe
  iexact Hso

end
end Perennial
