import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Txscript.Engine.FlagsMinimal

/-!
  # The cover of `OP_CHECKSIGADD` with MINIMALDATA free

  `CheckSigAddCover` (`CheckSigAddRefines.lean`) asks for a taproot context,
  `PolicyOff`, the data stack's minimal flag clear, and the signed input's
  previous-output entry resolved. `CheckSigAddCoverMinimal` drops the
  minimal flag and weakens `PolicyOff` to `PolicyOffMinimal`.

  Checked claims:
  * `CheckSigAddCover.toMinimal`: the original cover implies this one.
-/

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open _root_.BtcVerified.Script (Context)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- The cover of `OP_CHECKSIGADD` with MINIMALDATA free: a taproot context,
every policy bit but MINIMALDATA clear, and the signed input's
previous-output entry resolved. -/
structure CheckSigAddCoverMinimal (S : SigRep X) (F : EngineFrame I.State X.State)
    (_ctx : Context) : Prop where
  /-- A taproot context. -/
  taproot : F.mode.taprootCtx ≠ null
  /-- No policy bit other than MINIMALDATA is set. -/
  policy : PolicyOffMinimal F.mode.flags
  /-- The signed input's previous-output entry is resolved to its spent
  output. -/
  prevOut : ∀ o, (S.spentOutputs F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some o →
    (S.prevOutEntries F.extra)[(sint.Z (S.view F.extra).txIdx).toNat]? = some (some o)

variable {I}

/-- `CheckSigAddCover` implies `CheckSigAddCoverMinimal`. -/
theorem CheckSigAddCover.toMinimal {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} (h : CheckSigAddCover I S F ctx) : CheckSigAddCoverMinimal I S F ctx :=
  ⟨h.taproot, h.policy.toMinimal, h.prevOut⟩

end

end Sig
end TxscriptEngine
end Perennial
