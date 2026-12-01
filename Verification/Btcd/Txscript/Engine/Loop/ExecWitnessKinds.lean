import Txscript.Engine.Loop.ExecTop
import Txscript.Engine.Loop.ExecWitnessLoop
import Txscript.Engine.Loop.SizeFits

/-!
  # The spend facts the top-level theorems take

  `SpendKinds` (`ExecWitnessLoop.lean`) bundles four facts about the spend:
  the index bound, the version 0 and version 1 input kinds, and the witness
  size bound. The top-level theorems take the two kind facts as
  `SpendVersions` and the transaction's size as `TxFits` (`SizeFits.lean`);
  `SpendVersions.kinds` rebuilds `SpendKinds` from them, since every index
  `(sint.Z idx).toNat` of a signed word is below `2 ^ 63` and `TxFits` bounds
  the witness.

  Checked claims:
  * `toNat_sint_lt`: the natural value of a signed word is below `2 ^ 63`.
  * `SpendVersions.kinds`: `SpendKinds` from `SpendVersions` and `TxFits`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open _root_.BtcLean.Script (SpendContext)

namespace TxscriptEngine
namespace Exec

/-- The kind facts of `SpendKinds`: for a version 0 program some input counts
as version 0, and for an unwrapped 32-byte version 1 program some input counts
as version 1. -/
structure SpendVersions [GooseExts] (P : SpendParams) : Prop where
  /-- A version 0 program: some input counts as version 0. -/
  v0 : ∀ v p, P.wp = some (v, p) → W64 (v : Int) = W64 0 →
    TxscriptSighash.hasV0Inputs P.sc.tx.body P.sc.spentOutputs = true
  /-- An unwrapped 32-byte version 1 program: some input counts as version 1. -/
  v1 : ∀ v p, P.wp = some (v, p) → W64 (v : Int) = W64 1 → p.length = 32 → P.bip16 = false →
    TxscriptSighash.hasV1Inputs P.sc.tx.body P.sc.spentOutputs = true

/-- The natural value of a signed 64-bit word is below `2 ^ 63`. -/
theorem toNat_sint_lt (idx : w64) : (sint.Z idx).toNat < 2 ^ 63 := by
  have h1 : sint.Z idx = idx.toInt := rfl
  have h2 : idx.toInt < 2 ^ 63 := by simpa using BitVec.toInt_lt (x := idx)
  omega

/-- `SpendKinds` of the spend at a signed index of a transaction meeting
`TxFits`, from its `SpendVersions`. -/
theorem SpendVersions.kinds [GooseExts] {flags : BitVec 32} {spent : List _root_.BtcLean.TxOut}
    {tx : _root_.BtcLean.Tx} {idx : w64} {sig pk : List UInt8}
    (h : SpendVersions (spendParamsOf flags ⟨spent, (sint.Z idx).toNat, tx⟩ sig pk))
    (hfits : TxFits tx) :
    SpendKinds (spendParamsOf flags ⟨spent, (sint.Z idx).toNat, tx⟩ sig pk) :=
  ⟨toNat_sint_lt idx, h.v0, h.v1, hfits.witness_lt _⟩

end Exec
end TxscriptEngine
end Perennial
