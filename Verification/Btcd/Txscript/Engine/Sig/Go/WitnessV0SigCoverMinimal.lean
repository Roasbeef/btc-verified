import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0
import Txscript.Engine.FlagsMinimal

/-!
  # The witness v0 cover of the signature handlers with MINIMALDATA free

  `WitnessV0SigCover` asks for `PolicyOff`, which also clears the MINIMALDATA bit,
  and for every previous output resolved when there is no hash cache.
  `WitnessV0SigCoverMinimal` has the same fields with `PolicyOffMinimal`
  (`FlagsMinimal.lean`) in place of `PolicyOff`, and, without a hash cache,
  only one previous-output entry per spent output: the handlers it covers
  are stated with `ErrMissingPrevOut` where an entry they read is
  unresolved.

  Checked claims:
  * `WitnessV0SigCover.toMinimal`: the original cover implies this one.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open TxscriptSighash (hasV0Inputs)
open _root_.BtcLean.Script (Context)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions] [wire.v2.OutPoint.TypeAssumptions]
variable [chainhash.v2.Hash.TypeAssumptions] [wire.v2.TxWitness.TypeAssumptions]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- `WitnessV0SigCover` with every policy bit but MINIMALDATA clear in place of
`PolicyOff`, and one previous-output entry per spent output in place of
their resolution. -/
structure WitnessV0SigCoverMinimal (S : SigRep X) (F : EngineFrame I.State X.State)
    (ctx : Context) :
    Prop where
  /-- No taproot context. -/
  taproot : F.mode.taprootCtx = null
  /-- A witness program is recorded. -/
  program : F.mode.witnessProgram ≠ slice.nil
  /-- Its version is 0. -/
  version : F.mode.witnessVersion = W64 0
  /-- The running script is the witness script. -/
  scriptIdxWitness : F.mode.scriptIdx = (if F.mode.bip16 then W64 3 else W64 2)
  /-- No policy bit other than MINIMALDATA is set. -/
  policy : PolicyOffMinimal F.mode.flags
  /-- The running script is the context's. -/
  script : toU8 (S.view F.extra).scriptBytes = ctx.script
  /-- Some input counts as version 0 for the hash cache. -/
  v0Inputs : hasV0Inputs (S.tx F.extra).body (S.spentOutputs F.extra) = true
  /-- Without a hash cache, there is one previous-output entry per spent
  output (resolved or not; the verifier builds a cache from them). -/
  entries : (S.view F.extra).hashCache = null →
    (S.prevOutEntries F.extra).length = (S.spentOutputs F.extra).length

variable {I}

/-- `WitnessV0SigCover` implies `WitnessV0SigCoverMinimal`. -/
theorem WitnessV0SigCover.toMinimal {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} (h : WitnessV0SigCover I S F ctx) : WitnessV0SigCoverMinimal I S F ctx :=
  ⟨h.taproot, h.program, h.version, h.scriptIdxWitness, h.policy.toMinimal, h.script, h.v0Inputs,
      fun hn => by rw [h.prevOuts hn]; simp [TxscriptSighash.allPrevOuts]⟩

end

end Sig
end TxscriptEngine
end Perennial
