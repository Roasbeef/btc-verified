import Txscript.Sighash.StdBuffer
import Txscript.Sighash.StdWire
import Txscript.Sighash.StdBinaryWrite
import Txscript.Sighash.StdSerialize
import Txscript.Sighash.StdDoubleHashRaw

/-!
  # The sighash contracts that have no proof

  `SighashContracts` (`Contracts.lean`) bundles seventeen fields. Nine of
  them are proved: the three `bytes.Buffer` methods from the standard
  library's bodies (`StdBuffer.lean`), the three `standard.go`
  script-template tests from the snapshot's bodies (`ContractsProved.lean`),
  and the three `wire/v2` workers from theirs (`StdWire.lean`), given that
  wire's package variable `littleEndian` is allocated; `binary.Write`
  (`StdBinaryWrite.lean`), and `MsgTx.SerializeNoWitness` from its
  translated body, given the free list (`StdSerialize.lean`).
  `SighashResidual` holds only the rest: the digest predicate, the SHA-256
  digest object's `New` and `Sum(nil)`, and the free list's `Borrow` and
  `Return`. `chainhash.DoubleHashRaw` is proved from the digest contracts
  and `Sum256` (`StdDoubleHashRaw.lean`), so `SighashResidual.contracts`
  takes `Sum256Contract`.
  `SighashResidual.contracts` builds the whole structure from them and the
  address of `wire.littleEndian`, so a theorem that takes a `SighashResidual`
  assumes nothing about the proved fields and cases.

  Checked claims:
  * `SighashResidual.contracts`: the full `SighashContracts` from the
    residual fields and the proofs of the nine others, with `binary.Write`
    (`binaryWriteContract_proved`) and
    `SerializeNoWitness` from the free list (`serializeNoWitnessContract_of`).
  * `SighashResidual.contracts_digest`: the built structure's digest
    predicate is the residual's.
-/

namespace Perennial
open Iris Iris.BI
open github_com.btcsuite.btcd

namespace TxscriptSighash

/-- The fields of `SighashContracts` with no proof in the repository: the
digest predicate, the digest object's contracts of group 2, and the free
list of group 3 (`Contracts.lean`). -/
structure SighashResidual [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics]
    [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
    [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
    [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
    [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions] where
  /-- What "the SHA-256 digest `ii` has absorbed `bs`" is; opaque. -/
  digest : GoInterfaceOk → List w8 → IProp GF
  /-- `crypto/sha256.New`. -/
  sha256New : Sha256NewContract GF digest
  /-- `hash.Hash.Sum(nil)` of a SHA-256 digest. -/
  digestSumNil : DigestSumNilContract GF digest
  /-- `wire.binaryFreeList.Borrow`. -/
  borrow : BorrowContract GF
  /-- `wire.binaryFreeList.Return`. -/
  ret : ReturnContract GF

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.MsgTx.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [FuncUnfold bytes.growSlice [] bytes.growSlice.impl]
variable [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
variable [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
variable [FuncUnfold wire.v2.writeOutPointBuf [] wire.v2.writeOutPointBuf.impl]
variable [FuncUnfold wire.v2.WriteTxOutBuf [] wire.v2.WriteTxOutBuf.impl]
variable [FuncUnfold wire.v2.writeTxInBuf [] wire.v2.writeTxInBuf.impl]
variable [wire.v2.MessageEncoding.TypeAssumptions]
variable [FuncUnfold encoding.binary.Write [] encoding.binary.Write.impl]
variable [FuncUnfold encoding.binary.intDataSize [] encoding.binary.intDataSize.impl]
variable [FuncUnfold encoding.binary.encodeFast [] encoding.binary.encodeFast.impl]
variable [hash.Hash.TypeAssumptions]
variable [FuncUnfold chainhash.v2.DoubleHashRaw [] chainhash.v2.DoubleHashRaw.impl]
variable [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
  txscript.v2.isWitnessPubKeyHashScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
  txscript.v2.extractWitnessPubKeyHash.impl]
variable [FuncUnfold txscript.v2.isWitnessTaprootScript []
  txscript.v2.isWitnessTaprootScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
  txscript.v2.extractWitnessV1KeyBytes.impl]

/-- The full sighash contracts from the residual fields, with the
`bytes.Buffer` methods and the `standard.go` tests proved
(`SighashContracts.ofStd`), `binary.Write` (`binaryWriteContract_proved`),
and `SerializeNoWitness` from the translated
bodies and the free list (`serializeNoWitnessContract_of`). -/
def SighashResidual.contracts (R : SighashResidual GF)
    (hS256 : TxscriptCrypto.Sum256Contract GF)
    (hwle : globalAddr wire.v2.littleEndian ≠ null) : SighashContracts GF :=
  SighashContracts.ofStd R.digest R.sha256New R.digestSumNil
    binaryWriteContract_proved (doubleHashRawContract_of R.sha256New R.digestSumNil hS256)
    R.borrow R.ret
    (writeTxOutBufContract_of _ (littleEndian_at _ (zero_val _) hwle))
    (writeOutPointBufContract_of _ (littleEndian_at _ (zero_val _) hwle))
    (writeVarBytesBufContract_of _ (littleEndian_at _ (zero_val _) hwle))
    (serializeNoWitnessContract_of _ (littleEndian_at _ (zero_val _) hwle) R.borrow R.ret)

/-- The digest predicate of the built structure is the residual's. -/
theorem SighashResidual.contracts_digest (R : SighashResidual GF)
    (hS256 : TxscriptCrypto.Sum256Contract GF)
    (hwle : globalAddr wire.v2.littleEndian ≠ null) :
    (R.contracts hS256 hwle).digest = R.digest := rfl

end

end TxscriptSighash
end Perennial
