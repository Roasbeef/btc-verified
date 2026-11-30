import Txscript.Engine.Setup.WitnessProgramContracts
import Txscript.Engine.Setup.WitnessKeySpend

/-!
  # The hypotheses of the `verifyWitnessProgram` triple, bundled

  `WitnessProgramDeps T` collects what the triple of `WitnessProgram.lean`
  assumes beyond the existing bundles (`ScriptCryptoContracts`,
  `SighashContracts`, `TaprootVerifyContracts`, `SigDeps`, `TapSigDeps`):
  the tokenizer's two `binary.LittleEndian` contracts, the `standard.go`
  helpers of `WitnessContracts.lean`, `bytes.Equal`, the four contracts of
  `WitnessProgramContracts.lean`, and the key path's signature-parse checks
  (`ops`, with the two equalities `keySpendVerdict_eq` uses).

  Checked claims: none; this module fixes a type.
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
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.TapscriptLeafVersion.TypeAssumptions]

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
  /-- `BaseLeafVersion` is the byte `0xc0`. -/
  baseLeafVersion : BaseLeafVersionContract T
  /-- `==` on leaf versions compares bytes. -/
  leafVersionEquals : LeafVersionEqualsContract T
  /-- The key path's signature-parse checks. -/
  ops : Sig.SigOps
  /-- The x-only key parse check is the rule's. -/
  schnorrPubKey : ∀ pk, ops.schnorrPubKeyParses pk =
    (_root_.BtcVerified.Secp256k1.parseXOnly pk).isSome
  /-- The signature parse check is the rule's. -/
  schnorrSig : ops.schnorrSignatureParses = _root_.BtcVerified.Btcd.ScriptCrypto.schnorrSigParses

end

end Setup
end TxscriptEngine
end Perennial
