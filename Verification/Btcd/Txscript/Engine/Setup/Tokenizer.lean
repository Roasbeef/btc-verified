import Txscript.Tokenizer.Accessors
import Txscript.Engine.State

/-!
  # The concrete tokenizer interface

  `TokenizerRep GF` (`Engine/State.lean`) is what the opcode handlers need of
  the engine's `tokenizer` field. `tokenizerRep` instantiates it with the
  tokenizer worker's `ownTokenizer` (`Tokenizer/State.lean`), on states whose
  opcode ordinal is non-negative: `TokenizerRep.opcodePos` is a natural
  number, and the ordinal is `-1` only before the first `Next`, when no
  opcode handler runs. The two getter triples are `wpByteIndex` and
  `wpOpcodePosition` (`Tokenizer/Accessors.lean`).

  Checked claims:
  * `tokenizerRep`: `ownTokenizer` with a non-negative ordinal is a
    `TokenizerRep`, whose script, offset and opcode position are the Lean
    tokenizer state's.
  * `ownTokenizerRep_of`: a represented tokenizer that has read a token
    (non-negative ordinal) is owned by `tokenizerRep`.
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
states with a non-negative ordinal. -/
noncomputable def tokenizerRep : TokenizerRep GF where
  State := TokenizerState
  own t st := iprop(ownTokenizer t st ∗ ⌜0 ≤ st.position⌝)
  script st := st.script
  offset st := st.offset
  opcodePos st := st.position.toNat
  byteIndex t st := by
    iintro %Φ ⟨Ht, %Hpos⟩ HΦ
    wp_apply TxscriptTokenizer.wpByteIndex t st $$ [Ht] as Ht
    · iexact Ht
    iapply HΦ
    iframe
    ipureintro; exact Hpos
  opcodePosition t st := by
    iintro %Φ ⟨Ht, %Hpos⟩ HΦ
    wp_apply TxscriptTokenizer.wpOpcodePosition t st $$ [Ht] as Ht
    · iexact Ht
    rw [show W32 st.position = W32 ((st.position.toNat : Nat) : Int) by
      rw [Int.toNat_of_nonneg Hpos]]
    iapply HΦ
    iframe
    ipureintro; omega

variable {GF}

/-- A represented tokenizer with a non-negative ordinal is owned by
`tokenizerRep`. -/
theorem ownTokenizerRep_of (t : Loc) (st : TokenizerState) (h : 0 ≤ st.position) :
    ownTokenizer (GF := GF) t st ⊢ (tokenizerRep GF).own t st := by
  change ownTokenizer t st ⊢ iprop(ownTokenizer t st ∗ ⌜0 ≤ st.position⌝)
  iintro Ht
  iframe
  ipureintro; exact h

end

end Setup
end TxscriptEngine
end Perennial
