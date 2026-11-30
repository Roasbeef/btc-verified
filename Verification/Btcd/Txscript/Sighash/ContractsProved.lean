import Txscript.Engine.Setup.WitnessContractsProved

/-!
  # The `standard.go` fields of `SighashContracts`, from the snapshot

  The three script-template tests that the sighash code calls
  (`isWitnessPubKeyHashScript`, `extractWitnessPubKeyHash`,
  `isWitnessTaprootScript`) are translated, and their contracts are proved
  from the bodies in `Engine/Setup/WitnessContractsProved.lean`.
  `SighashContracts.ofSnapshot` builds the structure from its other fields
  (groups 1 to 3 of `Sighash/Contracts.lean`, which remain assumptions) and
  those three proofs.

  Checked claims:
  * `SighashContracts.ofSnapshot`: the structure, with its `standard.go`
    fields proved from the translated bodies.
-/

namespace Perennial
open Iris Iris.BI
open github_com.btcsuite.btcd

namespace TxscriptSighash

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]

/-- The contracts the sighash proofs assume, with the three `standard.go`
script-template tests proved from their translated bodies, given the digest
predicate and the contracts of groups 1 to 3. -/
def SighashContracts.ofSnapshot
    [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
      txscript.v2.isWitnessPubKeyHashScript.impl]
    [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
      txscript.v2.extractWitnessPubKeyHash.impl]
    [FuncUnfold txscript.v2.isWitnessTaprootScript []
      txscript.v2.isWitnessTaprootScript.impl]
    [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
      txscript.v2.extractWitnessV1KeyBytes.impl]
    (digest : GoInterfaceOk → List w8 → IProp GF)
    (bufferWrite : BufferWriteContract GF) (bufferWriteByte : BufferWriteByteContract GF)
    (bufferBytes : BufferBytesContract GF) (sha256New : Sha256NewContract GF digest)
    (digestSumNil : DigestSumNilContract GF digest) (binaryWrite : BinaryWriteContract GF)
    (doubleHashRaw : DoubleHashRawContract GF) (borrow : BorrowContract GF)
    (ret : ReturnContract GF) (writeTxOutBuf : WriteTxOutBufContract GF)
    (writeOutPointBuf : WriteOutPointBufContract GF)
    (writeVarBytesBuf : WriteVarBytesBufContract GF)
    (serializeNoWitness : SerializeNoWitnessContract GF) :
    SighashContracts GF where
  digest := digest
  bufferWrite := bufferWrite
  bufferWriteByte := bufferWriteByte
  bufferBytes := bufferBytes
  sha256New := sha256New
  digestSumNil := digestSumNil
  binaryWrite := binaryWrite
  doubleHashRaw := doubleHashRaw
  borrow := borrow
  ret := ret
  writeTxOutBuf := writeTxOutBuf
  writeOutPointBuf := writeOutPointBuf
  writeVarBytesBuf := writeVarBytesBuf
  serializeNoWitness := serializeNoWitness
  isWitnessPubKeyHashScript := TxscriptEngine.Setup.isWitnessPubKeyHashScriptContract_holds
  extractWitnessPubKeyHash := TxscriptEngine.Setup.extractWitnessPubKeyHashContract_holds
  isWitnessTaprootScript := TxscriptEngine.Setup.isWitnessTaprootScriptContract_holds

end TxscriptSighash
end Perennial
