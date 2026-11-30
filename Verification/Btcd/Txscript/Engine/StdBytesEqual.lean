import Txscript.Engine.Compare

/-!
  # `bytes.Equal`, from the standard library's body

  `BytesEqualContract` (`Compare.lean`) states what the engine needs of Go's
  `bytes.Equal`: it returns whether the two slices hold the same bytes and
  gives both back. The body is that of Perennial's translation of `bytes`
  (`Perennial.Code.bytes`, built): `string(a) == string(b)`. Given the
  function's `FuncUnfold` instance (the same kind of link every snapshot
  function body has in these proofs, and a field of Perennial's
  `bytes.Assumptions`), the contract is proved, following Perennial's
  `bytes.Equal.wp_proof` (`Perennial/Proof/bytes/Equal.lean`, a module not
  built here). The body reads no package state, so no package-initialisation
  premise appears.

  Checked claims:
  * `bytesEqualContract_proved`: `BytesEqualContract` holds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- With `bytes.Equal` unfolding to its translated body, `bytes.Equal(a, b)`
returns whether the two slices hold the same bytes and gives both slices back
(`BytesEqualContract`). -/
theorem bytesEqualContract_proved [FuncUnfold bytes.Equal [] bytes.Equal.impl] :
    BytesEqualContract (GF := GF) := by
  intro sl_b0 sl_b1 d0 d1 b0 b1
  wp_start
  icases Hpre with ⟨Hb0, Hb1⟩
  wp_auto
  wp_apply wp_bytes_to_string $$ Hb0 with Hb0
  wp_apply wp_bytes_to_string $$ Hb1 with Hb1
  iapply HΦ
  iframe

end
end TxscriptEngine
end Perennial
