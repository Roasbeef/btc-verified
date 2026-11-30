import Txscript.Taproot.ContractsProved

/-!
  # `bytes.Compare`, from the standard library's body

  `BytesCompareContract` (`Contracts.lean`) states Go's `bytes.Compare`: it
  returns `compareResult` of the two slices' bytes and gives both back. The
  body is that of Perennial's translation of `bytes`
  (`Perennial.Code.bytes`, built): it compares `string(a)` and `string(b)`
  with `<` and `==`. Given the function's `FuncUnfold` instance (a field of
  Perennial's `bytes.Assumptions`), the contract is proved, following
  Perennial's `bytes.Compare.wp_proof` (`Perennial/Proof/bytes/Compare.lean`,
  a module not built here). `TaprootVerifyContracts.ofSnapshotStd` then builds
  the Taproot hypothesis structure from the tweak-error shape alone.

  Checked claims:
  * `bytesCompareContract_proved`: `BytesCompareContract` holds.
  * `TaprootVerifyContracts.ofSnapshotStd`: the structure, with `bytes.Compare`,
    the constants and the leaf-version encoding proved, from the shape of the
    two tweak errors.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptTaproot

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With `bytes.Compare` unfolding to its translated body, `bytes.Compare(a, b)`
returns `compareResult a b` and gives both slices back (`BytesCompareContract`). -/
theorem bytesCompareContract_proved [FuncUnfold bytes.Compare [] bytes.Compare.impl] :
    BytesCompareContract GF := by
  intro sl_a sl_b da db a b
  wp_start
  icases Hpre with ⟨Ha, Hb⟩
  wp_auto
  wp_apply wp_bytes_to_string $$ Ha with Ha
  wp_apply wp_bytes_to_string $$ Hb with Hb
  unfold compareResult
  by_cases hlt : go.GoStringLt a b
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
  · simp only [hlt, _root_.decide_false, ↓reduceIte]
    wp_auto
    by_cases heq : a = b
    · simp only [heq, _root_.decide_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      iframe
    · simp only [heq, _root_.decide_false, ↓reduceIte]
      wp_auto
      iapply HΦ
      iframe

/-- The hypotheses of the Taproot commitment triples with `bytes.Compare`, the
control-block constants and the leaf-version encoding proved, given only the
shape of the two tweak errors. -/
def TaprootVerifyContracts.ofSnapshotStd [FuncUnfold bytes.Compare [] bytes.Compare.impl]
    (tweakError infinityError : GoInterface)
    (tweakErrorShape : TweakErrorShape tweakError infinityError) :
    TaprootVerifyContracts GF :=
  TaprootVerifyContracts.ofSnapshot bytesCompareContract_proved tweakError infinityError
    tweakErrorShape

end
end TxscriptTaproot
end Perennial
