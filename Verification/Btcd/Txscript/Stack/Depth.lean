import TxscriptStack

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]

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
