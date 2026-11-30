import Txscript.Tokenizer.StdLittleEndian

/-!
  # The package variable `binary.LittleEndian`

  The snapshot holds no package initialiser for txscript, scriptcrypto, wire
  or chainhash: Goose's `initialize'` declarations of those packages are
  listed in `TxscriptGoose/Dropped.txt`, because each calls the initialiser
  of a package with no Lean model here (`bufio`, `encoding/base32`,
  `encoding/json`, `btcec/v2/ecdsa`). The facts the Script proofs take about
  package state (`isOpcodeTable`, `isSuccessTable`, `ownSigGlobals`,
  `ownTapGlobals`, `ownParseGlobals`, `ownWitnessGlobals`, and the values of
  the error variables) are therefore hypotheses with no program to prove
  them against; this directory proves what holds without one.

  `binary.LittleEndian` is a variable of a struct type with no fields
  (`littleEndian struct{}`). Its typed points-to is the empty conjunction
  together with the address being non-null, so the read-only points-to at
  any value follows from the address of the variable alone. Together with
  `TxscriptTokenizer.littleEndianUint16Spec_of_global` and
  `littleEndianUint32Spec_of_global`, the tokenizer's two `LittleEndian`
  specifications reduce to that one address fact.

  Checked claims:
  * `littleEndian_global`: if the address of `LittleEndian` is non-null, the
    variable holds any `littleEndian` value read-only.
  * `littleEndianUint16Spec_of_ne_null`, `littleEndianUint32Spec_of_ne_null`:
    if the address of `LittleEndian` is non-null, `LittleEndianUint16Spec`
    and `LittleEndianUint32Spec` hold.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace TxscriptInit
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- If the address of the package variable `LittleEndian` is non-null, the
variable holds any `littleEndian` value `le` read-only. -/
theorem littleEndian_global (le : encoding.binary.littleEndian)
    (hnn : globalAddr encoding.binary.LittleEndian ≠ null) :
    ⊢ (globalAddr encoding.binary.LittleEndian ↦□ le : IProp GF) := by
  rw [typedPointsto_unseal_eq]
  iintro
  isplitl
  · change iprop(emp) ⊢ iprop("_" ∷ True)
    iintro _; unfold named; itrivial
  · ipureintro; exact hnn

variable [GooseSemantics] [encoding.binary.littleEndian.TypeAssumptions]

/-- If the address of `LittleEndian` is non-null, `LittleEndian.Uint16` on two
bytes returns their little-endian value (`LittleEndianUint16Spec`). -/
theorem littleEndianUint16Spec_of_ne_null
    (hnn : globalAddr encoding.binary.LittleEndian ≠ null) :
    TxscriptTokenizer.LittleEndianUint16Spec (GF := GF) :=
  TxscriptTokenizer.littleEndianUint16Spec_of_global (zero_val encoding.binary.littleEndian)
    (littleEndian_global _ hnn)

/-- If the address of `LittleEndian` is non-null, `LittleEndian.Uint32` on four
bytes returns their little-endian value (`LittleEndianUint32Spec`). -/
theorem littleEndianUint32Spec_of_ne_null
    (hnn : globalAddr encoding.binary.LittleEndian ≠ null) :
    TxscriptTokenizer.LittleEndianUint32Spec (GF := GF) :=
  TxscriptTokenizer.littleEndianUint32Spec_of_global (zero_val encoding.binary.littleEndian)
    (littleEndian_global _ hnn)

end
end TxscriptInit
end Perennial
