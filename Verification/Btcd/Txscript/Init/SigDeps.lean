import Txscript.Init.LittleEndian
import Txscript.Engine.Sig.Go.Deps

/-!
  # The `LittleEndian` specifications from `SigDeps`

  `SigDeps.globals` states the package variables of the signature handlers,
  `binary.LittleEndian` among them (`ownSigGlobals`). With the proofs of
  `Tokenizer/StdLittleEndian.lean`, that fact alone gives the tokenizer's
  two `LittleEndian` specifications, so a theorem that already takes a
  `SigDeps` value needs neither as a separate hypothesis.

  Checked claims:
  * `SigDeps.littleEndian_global`: a `SigDeps` value gives the read-only
    points-to of `LittleEndian`.
  * `SigDeps.littleEndianUint16Spec`, `SigDeps.littleEndianUint32Spec`: a
    `SigDeps` value gives `LittleEndianUint16Spec` and
    `LittleEndianUint32Spec`.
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
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- A `SigDeps` value gives the read-only points-to of `LittleEndian` at its
value `D.le`. -/
theorem SigDeps.littleEndian_global (D : SigDeps GF) :
    ⊢ (globalAddr encoding.binary.LittleEndian ↦□ D.le : IProp GF) := by
  iintro
  ihave #Hg := D.globals
  unfold ownSigGlobals
  icases Hg with ⟨-, -, #Hle, -⟩
  iexact Hle

/-- A `SigDeps` value gives `LittleEndianUint16Spec`. -/
theorem SigDeps.littleEndianUint16Spec (D : SigDeps GF) :
    TxscriptTokenizer.LittleEndianUint16Spec (GF := GF) :=
  TxscriptTokenizer.littleEndianUint16Spec_of_global D.le D.littleEndian_global

/-- A `SigDeps` value gives `LittleEndianUint32Spec`. -/
theorem SigDeps.littleEndianUint32Spec (D : SigDeps GF) :
    TxscriptTokenizer.LittleEndianUint32Spec (GF := GF) :=
  TxscriptTokenizer.littleEndianUint32Spec_of_global D.le D.littleEndian_global

end
end Sig
end TxscriptEngine
end Perennial
