import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.FlagsMinimal

/-!
  # The legacy-script cover of the signature handlers with MINIMALDATA free

  `LegacySigCover` asks for `PolicyOff`, which also clears the MINIMALDATA bit.
  `LegacySigCoverMinimal` has the same fields with `PolicyOffMinimal`
  (`FlagsMinimal.lean`) in place of `PolicyOff`.

  Checked claims:
  * `LegacySigCover.toMinimal`: the original cover implies this one.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (Context)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) {X : ExtrasRep GF}

/-- `LegacySigCover` with every policy bit but MINIMALDATA clear in place of
`PolicyOff`. -/
structure LegacySigCoverMinimal (S : SigRep X) (F : EngineFrame I.State X.State) (ctx : Context) :
    Prop where
  /-- No taproot context. -/
  taproot : F.mode.taprootCtx = null
  /-- No witness program. -/
  noWitness : F.mode.witnessProgram = slice.nil
  /-- No policy bit other than MINIMALDATA is set. -/
  policy : PolicyOffMinimal F.mode.flags
  /-- The running script is the context's. -/
  script : toU8 (S.view F.extra).scriptBytes = ctx.script
  /-- The running script's index is non-negative. -/
  scriptIdx : 0 ≤ sint.Z F.mode.scriptIdx

variable {I}

/-- `LegacySigCover` implies `LegacySigCoverMinimal`. -/
theorem LegacySigCover.toMinimal {S : SigRep X} {F : EngineFrame I.State X.State}
    {ctx : Context} (h : LegacySigCover I S F ctx) : LegacySigCoverMinimal I S F ctx :=
  ⟨h.taproot, h.noWitness, h.policy.toMinimal, h.script, h.scriptIdx⟩

end

end Sig
end TxscriptEngine
end Perennial
