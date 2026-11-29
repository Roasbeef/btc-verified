import TxscriptStack

/-!
  # The fork's stack depth

  `Depth` returns `int32(len(s.stk))`. The representation keeps one slot per
  item, so the result is the item count as a 32-bit word. Go's conversion
  truncates, so the count is read back exactly only below `2 ^ 31` items; every
  other stack triple assumes that bound (consensus caps the stack at 1000
  items).

  Checked claims:
  * `Depth` on a represented stack returns `W32 items.length` and leaves the
    stack unchanged.
  * Below `2 ^ 31` items the returned word's signed value is the item count.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- A count below `2 ^ 31`, as a 32-bit word, has that count as its signed
value. -/
theorem sint_W32_of_lt (n : Nat) (h : n < 2 ^ 31) : sint.Z (W32 (n : Int)) = n := by
  word

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]

/-- `Depth` on a represented stack returns the item count as a 32-bit word and
leaves the stack unchanged. -/
theorem wpDepth (s : Loc) (minimal : Bool) (items : List (List w8)) :
    {{ (ownStack s minimal items : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType txscript.v2.stack.ty @!! go!"Depth")) (Val #()))
    {{ RET #(W32 items.length); ownStack s minimal items }} := by
  wp_start as Hstack
  unfold ownStack
  icases Hstack with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, Hitems⟩
  ihave %HslLen := ownSlice_len $$ Hsl
  wp_auto
  have : sint.Z sl.len = (items.length : Int) := by
    rw [← Hlen, HslLen.1, show sint.nat sl.len = (sint.Z sl.len).toNat from rfl]
    omega
  rw [this]
  iapply HΦ
  iexists sl, slots
  iframe
  ipureintro; exact Hlen
end
end Perennial
