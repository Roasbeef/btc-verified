import Txscript.Engine.Setup.WitnessProgramContracts
import Txscript.Engine.Setup.WitnessKeySpend
import Txscript.Engine.Setup.WitnessContractsProved

/-!
  # The hypotheses of the `verifyWitnessProgram` triple, bundled

  `WitnessProgramDeps T` collects what the triple of `WitnessProgram.lean`
  assumes beyond the existing bundles (`ScriptCryptoContracts`,
  `SighashContracts`, `TaprootVerifyContracts`, `SigDeps`, `TapSigDeps`):
  the tokenizer's two `binary.LittleEndian` contracts, the `standard.go`
  helpers of `WitnessContracts.lean`, `bytes.Equal`, the two contracts of
  `WitnessProgramContracts.lean`, and the key path's signature-parse checks
  (`ops`, with the two equalities `keySpendVerdict_eq` uses).
  `WitnessProgramDeps.ofSnapshot` builds it with the three `standard.go`
  contracts (`isAnnexedWitness`, `extractAnnex`, `payToPubKeyHashScript`)
  taken from their proofs against the translated bodies
  (`WitnessContractsProved.lean`).

  Checked claims:
  * `WitnessProgramDeps.ofSnapshot_isAnnexed`: the constructor uses the
    proved contract (by definition).
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions]

/-- The hypotheses of the `verifyWitnessProgram` triple (module header). -/
structure WitnessProgramDeps (T : TxscriptTaproot.TaprootVerifyContracts GF) where
  /-- `binary.LittleEndian.Uint16`. -/
  le16 : TxscriptTokenizer.LittleEndianUint16Spec (GF := GF)
  /-- `binary.LittleEndian.Uint32`. -/
  le32 : TxscriptTokenizer.LittleEndianUint32Spec (GF := GF)
  /-- `isAnnexedWitness`. -/
  isAnnexed : IsAnnexedWitnessContract (GF := GF)
  /-- `extractAnnex`. -/
  extractAnnex : ExtractAnnexContract (GF := GF)
  /-- `payToPubKeyHashScript`. -/
  payToPubKeyHash : PayToPubKeyHashScriptContract (GF := GF)
  /-- `bytes.Equal`. -/
  bytesEqual : BytesEqualContract (GF := GF)
  /-- `getStack`. -/
  getStack : GetStackContract (GF := GF)
  /-- `wire.VarIntSerializeSize`. -/
  varIntSize : VarIntSerializeSizeContract (GF := GF)
  /-- The key path's signature-parse checks. -/
  ops : Sig.SigOps
  /-- The x-only key parse check is the rule's. -/
  schnorrPubKey : ∀ pk, ops.schnorrPubKeyParses pk =
    (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome
  /-- The signature parse check is the rule's. -/
  schnorrSig : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses

variable [wire.v2.TxWitness.TypeAssumptions]
variable [FuncUnfold txscript.v2.isAnnexedWitness [] txscript.v2.isAnnexedWitness.impl]
variable [FuncUnfold txscript.v2.extractAnnex [] txscript.v2.extractAnnex.impl]
variable [FuncUnfold txscript.v2.payToPubKeyHashScript [] txscript.v2.payToPubKeyHashScript.impl]

/-- The hypotheses with the three `standard.go` helpers' contracts proved
from their translated bodies (`WitnessContractsProved.lean`). -/
def WitnessProgramDeps.ofSnapshot (T : TxscriptTaproot.TaprootVerifyContracts GF)
    (le16 : TxscriptTokenizer.LittleEndianUint16Spec (GF := GF))
    (le32 : TxscriptTokenizer.LittleEndianUint32Spec (GF := GF))
    (bytesEqual : BytesEqualContract (GF := GF)) (getStack : GetStackContract (GF := GF))
    (varIntSize : VarIntSerializeSizeContract (GF := GF)) (ops : Sig.SigOps)
    (schnorrPubKey : ∀ pk, ops.schnorrPubKeyParses pk =
      (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome)
    (schnorrSig : ops.schnorrSignatureParses =
      _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses) :
    WitnessProgramDeps T where
  le16 := le16
  le32 := le32
  isAnnexed := isAnnexedWitnessContract_holds
  extractAnnex := extractAnnexContract_holds
  payToPubKeyHash := payToPubKeyHashScriptContract_holds
  bytesEqual := bytesEqual
  getStack := getStack
  varIntSize := varIntSize
  ops := ops
  schnorrPubKey := schnorrPubKey
  schnorrSig := schnorrSig

/-- `WitnessProgramDeps.ofSnapshot` uses the proved `isAnnexedWitness`
contract. -/
theorem WitnessProgramDeps.ofSnapshot_isAnnexed (T : TxscriptTaproot.TaprootVerifyContracts GF)
    le16 le32 bytesEqual getStack varIntSize ops hP hS :
    (WitnessProgramDeps.ofSnapshot (GF := GF) T le16 le32 bytesEqual getStack varIntSize ops hP
      hS).isAnnexed = isAnnexedWitnessContract_holds := rfl

end

end Setup
end TxscriptEngine
end Perennial
