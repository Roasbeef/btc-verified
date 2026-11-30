import Txscript.Engine.Sig.Go.VerifySegwitV0
import Txscript.Engine.Sig.SigRep

/-!
  # The hash cache view of the engine extras

  The witness v0 verifier reads `vm.hashCache` (`SigView.hashCache`) and, when
  it is `nil`, builds a cache from `vm.tx` and `vm.prevOuts`. `SigRep` exposes
  the field but says nothing about the cache it points to. `HashCacheRep S`
  adds that: the extras hold, read-only, `ownHashCache` of the field for the
  represented transaction and spent outputs, that is, the cache is `nil` or
  is the one `newTxSigHashes` builds for them (`ownTxSigHashes`). It states
  no triple.

  What an instantiation must provide: at `NewEngine`, a caller-supplied
  cache is either absent or computed by `NewTxSigHashes` for the same
  transaction and previous outputs, and nothing writes it afterwards.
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
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]

/-- **The hash cache interface over a signature view** (module header): the
extras hold, without being consumed, `ownHashCache` of the view's
`hashCache` for the represented transaction and spent outputs. -/
structure HashCacheRep {X : ExtrasRep GF} (S : SigRep X) : Prop where
  /-- The extras hold the hash cache read-only. -/
  view_hashCache : ∀ (vm : Loc) (m : EngineMode) (st : X.State),
    X.own vm m st ⊢ X.own vm m st ∗ ownHashCache (S.view st).hashCache (S.tx st) (S.spentOutputs st)

end

end Sig
end TxscriptEngine
end Perennial
