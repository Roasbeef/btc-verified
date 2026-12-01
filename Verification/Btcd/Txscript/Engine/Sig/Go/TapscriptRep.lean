import Txscript.Engine.Sig.SigRep
import Txscript.Sighash.NewTxSigHashes

/-!
  # The hash cache of a tapscript engine

  `verifyTapscript` passes `vm.hashCache` to `calcTaprootSignatureHashRaw`
  as is; the signature view `SigRep` names the pointer but says nothing
  about what it points to. `TapSigRep S` is the extra interface the tapscript
  triples assume of the engine extras, with a taproot context:

  * `hashCache_own`: when `vm.hashCache` is not `nil`, the extras hold,
    read-only, the cache that `newTxSigHashes` builds for the represented
    transaction and spent outputs (`ownTxSigHashes`);
  * `hasV1`: the extras record, without being consumed, that some input of
    the represented transaction spends a version 1 output (`hasV1Inputs`),
    so that the cache holds the BIP341 spent-output sub-hashes
    (`ownTxSigHashes_sigHashesV1`). It is a fact about the represented spend,
    read off the ownership of a state with a taproot context.

  It states no triple; the `NewEngine` proof has to provide it.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [bytes.Buffer.TypeAssumptions] [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions] [io.Writer.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- **The hash cache of a tapscript engine** (module header). -/
structure TapSigRep {X : ExtrasRep GF} (S : SigRep X) : Prop where
  /-- With a taproot context and a hash cache that is not `nil`, the extras
  hold the cache `newTxSigHashes` builds for the represented transaction and
  spent outputs. -/
  hashCache_own : ∀ (vm : Loc) (m : EngineMode) (st : X.State), m.taprootCtx ≠ null →
    (S.view st).hashCache ≠ null →
    X.own vm m st ⊢ X.own vm m st ∗
      TxscriptSighash.ownTxSigHashes (S.view st).hashCache (S.tx st) (S.spentOutputs st)
  /-- With a taproot context, the extras record that some input of the
  represented spend spends a version 1 output. -/
  hasV1 : ∀ (vm : Loc) (m : EngineMode) (st : X.State), m.taprootCtx ≠ null →
    X.own vm m st ⊢ X.own vm m st ∗
      ⌜TxscriptSighash.hasV1Inputs (S.tx st).body (S.spentOutputs st) = true⌝

end

end TxscriptEngine
end Perennial
