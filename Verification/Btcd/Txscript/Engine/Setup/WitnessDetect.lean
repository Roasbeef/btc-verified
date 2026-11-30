import Txscript.Engine.Setup.WitnessContracts

/-!
  # Recognising witness programs: `IsWitnessProgram`, `ExtractWitnessProgramInfo`

  The exported wrappers of `script.go` that `buildWitnessProgram` calls:
  `IsWitnessProgram(s)` returns `isWitnessProgramScript(s)`, and
  `ExtractWitnessProgramInfo(s)` returns the version and program
  `extractWitnessProgramInfo(s)` finds, with a `nil` error when the script is
  a witness program. Both are proved from the contracts of
  `WitnessContracts.lean` and stated with the Lean rule's `witnessProgram?`
  (through `goWitnessProgramInfo_eq`).

  Snapshot bodies unfolded: `IsWitnessProgram`, `ExtractWitnessProgramInfo`
  (`Script.lean`).

  Checked claims:
  * `wpIsWitnessProgram`: `IsWitnessProgram(s)` returns whether the rule's
    `witnessProgram?` reads the bytes.
  * `wpExtractWitnessProgramInfo`: on a read-only script the rule reads as
    version `v` and program `p`, `ExtractWitnessProgramInfo(s)` returns `v`,
    a read-only slice holding `p`, and the `nil` error.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcVerified.Script (witnessProgram?)

namespace TxscriptEngine
namespace Setup
noncomputable section

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- `IsWitnessProgram(s)` returns whether the rule's `witnessProgram?` reads
the slice's bytes, and leaves the slice unchanged. -/
theorem wpIsWitnessProgram [FuncUnfold txscript.v2.IsWitnessProgram []
      txscript.v2.IsWitnessProgram.impl]
    (hc : IsWitnessProgramScriptContract (GF := GF)) (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.IsWitnessProgram [])) (Val #s))
    {{ RET #((witnessProgram? (toU8 d)).isSome); s ↦*{dq} d }} := by
  wp_start as Hs
  wp_auto
  wp_apply hc s d dq $$ [$Hs] as Hs
  rw [goWitnessProgramInfo_eq]
  iapply HΦ
  iframe

/-- On a read-only script that the rule's `witnessProgram?` reads as version
`v` and program `p`, `ExtractWitnessProgramInfo(s)` returns `v`, a read-only
slice holding `p`, and the `nil` error. -/
theorem wpExtractWitnessProgramInfo [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
      txscript.v2.ExtractWitnessProgramInfo.impl]
    (hc : ExtractWitnessProgramInfoContract (GF := GF)) (s : GoSlice) (d : List w8)
    (v : Nat) (p : List UInt8) (h : witnessProgram? (toU8 d) = some (v, p)) :
    {{ (s ↦*□ d : IProp GF) }}
      (App (Val #(functions txscript.v2.ExtractWitnessProgramInfo [])) (Val #s))
    {{ (r : GoSlice), RET (PairV (PairV #(W64 v) #r) #interface.nil); r ↦*□ ofU8 p }} := by
  wp_start as #Hs
  wp_auto
  wp_apply hc s d v p (by rw [goWitnessProgramInfo_eq]; exact h) $$ [$Hs] as %r #Hr
  iapply HΦ
  iexact Hr

end

end
end Setup
end TxscriptEngine
end Perennial
