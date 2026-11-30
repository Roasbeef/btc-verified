import Txscript.Engine.State

/-!
  # The policy cover of `executeOpcode`

  `executeOpcode` applies two policy rules the Lean rule does not model:
  the MINIMALDATA push rule and CONST_SCRIPTCODE. `ExecCover` states that
  both are off for the engine's frame; `PolicyOff` implies it (with
  `FrameRel.dstackMinimal`). This module states no theorem.
-/

namespace Perennial
open Iris
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (ExecState)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

variable (I : TokenizerRep GF) (X : ExtrasRep GF)

/-- The policy cover of `executeOpcode`. -/
structure ExecCover (F : EngineFrame I.State X.State) : Prop where
  /-- MINIMALDATA is off on the data stack. -/
  minimal : F.mode.dstackMinimal = false
  /-- CONST_SCRIPTCODE is off. -/
  constScriptCode : hasFlagBit F.mode.flags flagConstScriptCode = false

end

end TxscriptEngine
end Perennial
