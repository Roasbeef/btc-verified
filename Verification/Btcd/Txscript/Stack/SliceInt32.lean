import Perennial.Golang.Theory

/-!
  # Slice expressions with `int32` bounds

  Go lets a slice expression `a[low : high]` use indices of any integer type.
  The fork's `stack.nipN` slices `s.stk` with `int32` bounds (`s.stk[:sz-1]`,
  `s.stk[sz-idx : sz]`), and Goose passes those bounds to the `Slice`
  instruction unconverted, as `int32` words. (For an index expression it
  inserts a conversion to `int`; for a slice expression it does not.)
  Perennial's slice semantics, `go.SliceSemantics.slice_slice_step_pure`, only
  steps `Slice` on `int` (64-bit) bounds, so without more semantics the
  translated `nipN` is stuck after its bounds check.

  This module states the missing Go semantics as an explicit hypothesis,
  `SliceInt32Semantics`: a slice expression whose bounds are `int32` (or an
  `int` low bound and an `int32` high bound, Goose's `a[:high]`) behaves as
  the same expression on the bounds sign-extended to `int`. That is the Go
  specification's rule, which checks `0 ≤ low ≤ high ≤ cap(a)` on the
  integer values of the indices whatever their type. The hypothesis covers
  only argument shapes no Perennial rule covers, so it adds behaviour to stuck
  instructions and changes none.

  This module states a hypothesis class and its instances; it has no checked
  claims.
-/

namespace Perennial

/-- Go semantics of the slice expressions Goose emits with `int32` bounds: each
behaves as `slice_slice_step_pure` on the bounds sign-extended to `int`. -/
class SliceInt32Semantics [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `a[low : high]` with an `int` low bound and an `int32` high bound. -/
  slice_int_int32 (elem_type : go.GoType) (s : GoSlice) (low : w64) (high : w32) {V : Type}
    [ZeroVal V] [TypeRepr elem_type V] :
    ⟦Slice (go.SliceType elem_type), (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z (W64 (sint.Z high)) ∧
        sint.Z (W64 (sint.Z high)) ≤ sint.Z s.cap then
       #(slice.slice s V low (W64 (sint.Z high)))
     else Panic "slice bounds out of range")
  /-- `a[low : high]` with `int32` low and high bounds. -/
  slice_int32_int32 (elem_type : go.GoType) (s : GoSlice) (low high : w32) {V : Type}
    [ZeroVal V] [TypeRepr elem_type V] :
    ⟦Slice (go.SliceType elem_type), (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z (W64 (sint.Z low)) ∧ sint.Z (W64 (sint.Z low)) ≤ sint.Z (W64 (sint.Z high)) ∧
        sint.Z (W64 (sint.Z high)) ≤ sint.Z s.cap then
       #(slice.slice s V (W64 (sint.Z low)) (W64 (sint.Z high)))
     else Panic "slice bounds out of range")

attribute [instance high] SliceInt32Semantics.slice_int_int32
  SliceInt32Semantics.slice_int32_int32

end Perennial
