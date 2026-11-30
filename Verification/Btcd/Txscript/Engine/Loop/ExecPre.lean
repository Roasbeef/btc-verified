import Txscript.Engine.Loop.CheckOrder

/-!
  # The state preconditions of `executeOpcode`

  `ExecPre` collects what `refines_executeOpcode` assumes of the state and
  the token beyond the engine representation: the tokenizer's position and
  the size bounds of `HandlerPre`, an opcode count below `2 ^ 62` (so
  `numOps++` does not overflow), and `CountedNoData` (an opcode above
  `OP_16` carries no data, as the tokenizer produces it). This module states
  no theorem.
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

/-- The state preconditions of `executeOpcode`. -/
structure ExecPre (F : EngineFrame I.State X.State) (s : ExecState) (v : w8) (data : List w8) :
    Prop where
  /-- The tokenizer's position is the Lean opcode position. -/
  opcodePos : I.opcodePos F.tok = (s.opcodePosition : Int)
  /-- Both stacks together hold fewer than `2 ^ 30` items. -/
  small : s.stack.length + s.altStack.length < 2 ^ 30
  /-- The byte offset fits an `int32`. -/
  offsetSmall : I.offset F.tok < 2 ^ 31
  /-- The opcode position fits an `int32`. -/
  positionSmall : s.opcodePosition < 2 ^ 31
  /-- The opcode count is far below the `int` limit. -/
  opCountSmall : s.opCount < 2 ^ 62
  /-- An opcode above `OP_16` carries no data. -/
  countedNoData : CountedNoData v (toU8 data)

end

end TxscriptEngine
end Perennial
