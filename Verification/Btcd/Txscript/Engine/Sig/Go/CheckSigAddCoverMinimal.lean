import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Txscript.Engine.FlagsMinimal

/-!
  # The cover of `OP_CHECKSIGADD` with MINIMALDATA free

  `CheckSigAddCover` (`CheckSigAddRefines.lean`) asks for a taproot context,
  `PolicyOff`, the data stack's minimal flag clear, the signed input's
  previous-output entry resolved and a hash cache that is not `nil`.
  `CheckSigAddCoverMinimal` drops the minimal flag and the last two, and
  weakens `PolicyOff` to `PolicyOffMinimal`.

  Checked claims:
  * `CheckSigAddCover.toMinimal`: the original cover implies this one.
-/

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open _root_.BtcLean.Script (Context)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- The cover of `OP_CHECKSIGADD` with MINIMALDATA free: a taproot context
and every policy bit but MINIMALDATA clear. -/
structure CheckSigAddCoverMinimal (S : SigRep X) (F : EngineFrame I.State X.State)
    (_ctx : Context) : Prop where
  /-- A taproot context. -/
  taproot : F.mode.taprootCtx ≠ null
  /-- No policy bit other than MINIMALDATA is set. -/
  policy : PolicyOffMinimal F.mode.flags

variable {I}

/-- `CheckSigAddCover` implies `CheckSigAddCoverMinimal`. -/
theorem CheckSigAddCover.toMinimal {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} (h : CheckSigAddCover I S F ctx) : CheckSigAddCoverMinimal I S F ctx :=
  ⟨h.taproot, h.policy.toMinimal⟩

end

end Sig
end TxscriptEngine
end Perennial
