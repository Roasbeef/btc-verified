import Txscript.Tokenizer.Accessors
import Txscript.Engine.State

/-!
  # The concrete tokenizer interface

  `TokenizerRep GF` (`Engine/State.lean`) is what the opcode handlers need of
  the engine's `tokenizer` field. `tokenizerRep` instantiates it with the
  tokenizer worker's `ownTokenizer` (`Tokenizer/State.lean`) on every state,
  including the one `MakeScriptTokenizer` leaves, whose ordinal is `-1`:
  `TokenizerRep.opcodePos` is an integer, the tokenizer's `position`. The
  two getter triples are `wpByteIndex` and `wpOpcodePosition`
  (`Tokenizer/Accessors.lean`).

  Checked claims:
  * `tokenizerRep`: `ownTokenizer` is a `TokenizerRep`, whose script, offset
    and opcode position are the Lean tokenizer state's.
  * `ownTokenizerRep_of`: every represented tokenizer, the freshly made one
    included, is owned by `tokenizerRep`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptTokenizer (TokenizerState ownTokenizer)

namespace TxscriptEngine
namespace Setup

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} (GF : BundledGFunctors) [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]

/-- **The concrete tokenizer interface** (module header): `ownTokenizer` on
every state. -/
noncomputable def tokenizerRep : TokenizerRep GF where
  State := TokenizerState
  own t st := ownTokenizer t st
  script st := st.script
  offset st := st.offset
  opcodePos st := st.position
  byteIndex t st := TxscriptTokenizer.wpByteIndex t st
  opcodePosition t st := TxscriptTokenizer.wpOpcodePosition t st

variable {GF}

/-- Every represented tokenizer, the freshly made one included, is owned by
`tokenizerRep`. -/
theorem ownTokenizerRep_of (t : Loc) (st : TokenizerState) :
    ownTokenizer (GF := GF) t st ⊢ (tokenizerRep GF).own t st := .rfl

end

end Setup
end TxscriptEngine
end Perennial
