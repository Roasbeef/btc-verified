import Txscript.Engine.Sig.Go.Deps

/-!
  # `checkSignature` with and without a signature cache

  `checkSignature(sigCache, c)` (`sigvalidate.go`) calls `verifySigCheck(c)`
  when `sigCache` is `nil`, and otherwise the method
  `(*SigCache).checkSignature(c)`. The method is declared in `sigcache.go`,
  which the snapshot does not translate (only the `SigCache` type is
  declared), so its behaviour is a hypothesis, `SigCacheMethodContract`: on a
  non-nil cache the method returns what `verifySigCheck(c)` returns. The Go
  comment on the method states the reason this holds: entries are added only
  after a successful verification, keyed on the exact sighash, signature and
  public key bytes, and eviction only removes entries, so a hit implies an
  earlier successful check of the same bytes.

  The statements here are about calls whose result is a Go `bool`
  (`v = #b`); the continuation sees the Boolean. The `SigDeps.checkSignature`
  field quantifies over every postcondition on Go values, including ones
  about results that are not Booleans; `checkSignature` stores the result in
  a `bool` variable first, so that field is not derivable from these
  statements without a triple for `verifySigCheck` itself.

  Snapshot bodies unfolded: `checkSignature`.

  Checked claims:
  * `wpCheckSignature_nil`: with a `nil` cache, `checkSignature` refines
    `verifySigCheck` for every postcondition on the Boolean result.
  * `wpCheckSignature_of_cache`: given `SigCacheMethodContract`, the same for
    every cache pointer.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable [FuncUnfold txscript.v2.checkSignature [] txscript.v2.checkSignature.impl]

/-- With a `nil` cache, a weakest precondition of `verifySigCheck(c)` that
returns a Boolean and satisfies `Φ` on it is one of `checkSignature(nil, c)`. -/
theorem wpCheckSignature_nil (c : Loc) (Φ : Bool → IProp GF) :
    WP (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} ⊢
      WP (App (App (Val #(functions txscript.v2.checkSignature [])) (Val #null)) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} := by
  iintro Hwp
  wp_func_call
  wp_call
  wp_auto
  wp_bind
  ihave H := wp_wand $$ Hwp
  iapply H
  iintro %v ⟨%b, %hv, Hv⟩
  subst hv
  wp_auto
  iexists b
  iframe
  ipureintro; rfl

/-- The method `(*SigCache).checkSignature(c)` on a non-nil cache returns
what `verifySigCheck(c)` returns: every weakest precondition of the latter
with a Boolean result is one of the former. -/
def SigCacheMethodContract : Prop :=
  ∀ (sc c : Loc) (Φ : Bool → IProp GF), sc ≠ null →
    WP (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} ⊢
      WP (App (Val #(methods (go.GoType.PointerType txscript.v2.SigCache.ty) go!"checkSignature"
          #sc)) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }}

/-- Given `SigCacheMethodContract`, for every cache pointer `sc`, a weakest
precondition of `verifySigCheck(c)` that returns a Boolean and satisfies `Φ`
on it is one of `checkSignature(sc, c)`. -/
theorem wpCheckSignature_of_cache (hcache : SigCacheMethodContract (GF := GF))
    (sc c : Loc) (Φ : Bool → IProp GF) :
    WP (App (Val #(functions txscript.v2.verifySigCheck [])) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} ⊢
      WP (App (App (Val #(functions txscript.v2.checkSignature [])) (Val #sc)) (Val #c))
        {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ Φ b }} := by
  by_cases hsc : sc = null
  · subst hsc; exact wpCheckSignature_nil c Φ
  iintro Hwp
  wp_func_call
  wp_call
  wp_auto
  simp only [hsc, decide_false]
  wp_auto
  wp_bind
  ihave H := hcache sc c Φ hsc $$ Hwp
  ihave H2 := wp_wand $$ H
  iapply H2
  iintro %v ⟨%b, %hv, Hv⟩
  subst hv
  wp_auto
  iexists b
  iframe
  ipureintro; rfl

end
end Sig
end TxscriptEngine
end Perennial
