import Txscript.Engine.Setup.WitnessContracts
import Txscript.Sighash.Contracts
import TxscriptGooseProof
import Perennial.Golang.Theory

/-!
  # The witness helpers of `standard.go`, proved from their bodies

  The snapshot translates the `standard.go` helpers that the engine and the
  sighash code call (`generate_txscript.py`, `SPEND_PATH_DECLS`). Each
  contract of `WitnessContracts.lean`, and the three `standard.go` contracts
  of `Sighash/Contracts.lean`, is proved here as a theorem from the
  translated bodies, under the `FuncUnfold` instances of the functions it
  steps through. The helpers are byte comparisons at fixed indices
  (`extractScriptHash`, `extractWitnessPubKeyHash`,
  `extractWitnessV1KeyBytes`), the byte-wise witness-program parser
  (`extractWitnessProgramInfo`), the annex test on the last witness element,
  and the fixed P2PKH template.

  `ScriptBuilderContract` describes the script builder of `scriptbuilder.go`,
  which the snapshot does not translate; `NewEngine` now calls
  `canonicalDataPushScript` instead (`CanonicalPush.lean`), so no proof
  uses it.

  Checked claims:
  * `toU8_getElem?`, `ofBitVec_eq_iff`, `slice_ne_nil`: byte and slice
    facts the triples use.
  * `wpExtractScriptHash`, `wpExtractWitnessPubKeyHash`,
    `wpExtractWitnessV1KeyBytes`: each matcher returns `nil` exactly when the
    bytes are not its template, and otherwise the subslice after the two
    leading opcodes.
  * `wpIsSmallInt`, `wpAsSmallIntSmall`: `IsSmallInt` and `AsSmallInt`
    compute `goIsSmallInt` and `goAsSmallInt`.
  * `wpExtractWitnessProgramInfoBody`: `extractWitnessProgramInfo` returns
    the rule's `witnessProgram?` of the bytes.
  * `isScriptHashScriptContract_holds`, `isWitnessProgramScriptContract_holds`,
    `extractWitnessProgramInfoContract_holds`,
    `isAnnexedWitnessContract_holds`, `extractAnnexContract_holds`,
    `payToPubKeyHashScriptContract_holds`: the contracts of
    `WitnessContracts.lean` other than `ScriptBuilderContract` hold.
  * `isWitnessPubKeyHashScriptContract_holds`,
    `extractWitnessPubKeyHashContract_holds`,
    `isWitnessTaprootScriptContract_holds`: the `standard.go` contracts of
    `SighashContracts` hold.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)

namespace TxscriptEngine
namespace Setup
noncomputable section

/-- A byte of the Lean bytes of a Go byte list is the Lean byte of the Go byte
at that index. -/
theorem toU8_getElem? [GooseExts] (d : List w8) (i : Nat) :
    (toU8 d)[i]? = d[i]?.map UInt8.ofBitVec := by
  simp [TxscriptCrypto.toU8]

/-- A Lean byte built from a word is `n` exactly when the word is `n`'s. -/
theorem ofBitVec_eq_iff (b : BitVec 8) (n : UInt8) :
    UInt8.ofBitVec b = n ↔ b = n.toBitVec := by
  constructor
  · rintro rfl; rfl
  · rintro rfl; rfl

/-- A subslice `s[lo:hi]` with `lo ≠ hi` is not the nil slice. -/
theorem slice_ne_nil [GooseExts] [GoSemanticsFunctions] (s : GoSlice) (lo hi : w64)
    (h : lo ≠ hi) :
    slice.slice s w8 lo hi ≠ slice.nil := by
  intro e
  have := congrArg GoSlice.len e
  simp only [slice.slice, slice.nil] at this
  exact h (by bv_omega)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

set_option hygiene false in
/-- The end of a byte-template matcher whose test failed: it returns `nil`. -/
local macro "finish_nil" : tactic => `(tactic| (
  iapply HΦ
  iframe
  ipureintro
  simp only [true_iff]))

/-- `extractScriptHash(s)` returns `nil` exactly when the slice's bytes are not
a P2SH script (`goIsScriptHash` is false), and leaves the slice unchanged. -/
theorem wpExtractScriptHash
    [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl]
    (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractScriptHash [])) (Val #s))
    {{ (r : GoSlice), RET #r;
        ⌜r = slice.nil ↔ goIsScriptHash (toU8 d) = false⌝ ∗ s ↦*{dq} d }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hl : sint.Z s.len = (d.length : Int) := by rw [Hlen.1]; word
  have c0 : sint.Z (W64 0) = 0 := rfl
  have c1 : sint.Z (W64 1) = 1 := rfl
  have c22 : sint.Z (W64 22) = 22 := rfl
  have c23 : sint.Z (W64 23) = 23 := rfl
  wp_auto
  wp_if_destruct
  swap
  · finish_nil
    have : d.length ≠ 23 := by
      intro h; apply Hif; apply BitVec.eq_of_toInt_eq
      change sint.Z s.len = sint.Z (W64 23); rw [hl, c23, h]; rfl
    simp [goIsScriptHash, this]
  have h23 : d.length = 23 := by rw [Hif, c23] at hl; omega
  obtain ⟨b0, hb0⟩ : ∃ b, d[0]? = some b := ⟨d[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b1, hb1⟩ : ∃ b, d[1]? = some b := ⟨d[1], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b22, hb22⟩ : ∃ b, d[22]? = some b :=
    ⟨d[22], List.getElem?_eq_getElem (by omega)⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 0)) d dq b0 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb0
  wp_if_destruct
  swap
  · finish_nil
    simp only [goIsScriptHash, toU8_getElem?, hb0, hb1, hb22, Option.map_some,
      TxscriptCrypto.length_toU8, h23]
    simp [show ({ toBitVec := b0 } : UInt8) ≠ 169 from fun h => Hif (congrArg UInt8.toBitVec h)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c1]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 1)) d dq b1 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb1
  wp_if_destruct
  swap
  · finish_nil
    simp only [goIsScriptHash, toU8_getElem?, hb0, hb1, hb22, Option.map_some,
      TxscriptCrypto.length_toU8, h23]
    simp [show ({ toBitVec := b1 } : UInt8) ≠ 20 from fun h => Hif (congrArg UInt8.toBitVec h)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c22]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 22)) d dq b22 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb22
  wp_if_destruct
  swap
  · finish_nil
    simp only [goIsScriptHash, toU8_getElem?, hb0, hb1, hb22, Option.map_some,
      TxscriptCrypto.length_toU8, h23]
    simp [show ({ toBitVec := b22 } : UInt8) ≠ 135 from fun h => Hif (congrArg UInt8.toBitVec h)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
    rw [c22]; rw [hl] at Hwf; omega⟩)]
  wp_auto
  iapply HΦ
  iframe
  ipureintro
  constructor
  · intro h; exact absurd h (slice_ne_nil _ _ _ (by decide))
  · intro h
    exfalso
    revert h
    simp only [goIsScriptHash, toU8_getElem?, hb0, hb1, hb22, Option.map_some,
      TxscriptCrypto.length_toU8, h23]
    decide

/-- `extractWitnessPubKeyHash(s)` returns `nil` when the slice's bytes are not
a P2WPKH program, and otherwise the non-`nil` subslice `s[2:22]` holding the
20-byte key hash, lent out of the input with a wand that returns it. -/
theorem wpExtractWitnessPubKeyHash
    [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
      txscript.v2.extractWitnessPubKeyHash.impl]
    (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractWitnessPubKeyHash [])) (Val #s))
    {{ (r : GoSlice), RET #r;
        if TxscriptSighash.isP2WPKHProgram d then
          ⌜r ≠ slice.nil⌝ ∗ r ↦*{dq} d.drop 2 ∗ (r ↦*{dq} d.drop 2 -∗ s ↦*{dq} d)
        else ⌜r = slice.nil⌝ ∗ s ↦*{dq} d }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hl : sint.Z s.len = (d.length : Int) := by rw [Hlen.1]; word
  have c0 : sint.Z (W64 0) = 0 := rfl
  have c1 : sint.Z (W64 1) = 1 := rfl
  have c2 : sint.Z (W64 2) = 2 := rfl
  have c22 : sint.Z (W64 22) = 22 := rfl
  wp_auto
  wp_if_destruct
  swap
  · have : d.length ≠ 22 := by
      intro h; apply Hif; apply BitVec.eq_of_toInt_eq
      change sint.Z s.len = sint.Z (W64 22); rw [hl, c22, h]; rfl
    have hp : TxscriptSighash.isP2WPKHProgram d = false := by
      simp [TxscriptSighash.isP2WPKHProgram, this]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  have h22 : d.length = 22 := by rw [Hif, c22] at hl; omega
  obtain ⟨b0, hb0⟩ : ∃ b, d[0]? = some b := ⟨d[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b1, hb1⟩ : ∃ b, d[1]? = some b := ⟨d[1], List.getElem?_eq_getElem (by omega)⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 0)) d dq b0 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb0
  wp_if_destruct
  swap
  · have hp : TxscriptSighash.isP2WPKHProgram d = false := by
      simp only [TxscriptSighash.isP2WPKHProgram, hb0, hb1, h22]
      simp [show b0 ≠ 0#8 from Hif]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c1]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 1)) d dq b1 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb1
  wp_if_destruct
  swap
  · have hp : TxscriptSighash.isP2WPKHProgram d = false := by
      simp only [TxscriptSighash.isP2WPKHProgram, hb0, hb1, h22]
      simp [show b1 ≠ 20#8 from Hif]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  have hp : TxscriptSighash.isP2WPKHProgram d = true := by
    simp only [TxscriptSighash.isP2WPKHProgram, hb0, hb1, h22]
    decide
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
    rw [c22]; rw [hl] at Hwf; omega⟩)]
  icases (ownSlice_slice (W64 2) (W64 22) s dq d
    ⟨by decide, by decide, by rw [c22, hl]; omega⟩).1 $$ Hs with ⟨H0, Hsub, Hrest⟩
  wp_auto
  have hsub : subslice (sint.nat (W64 2)) (sint.nat (W64 22)) d = d.drop 2 := by
    have n2 : sint.nat (W64 2) = 2 := rfl
    have n22 : sint.nat (W64 22) = 22 := rfl
    rw [n2, n22, subslice, List.take_of_length_le (by omega)]
  rw [hsub]
  iapply HΦ
  rw [hp, ite_eq_left rfl]
  iframe Hsub
  isplitr
  · ipureintro; exact slice_ne_nil _ _ _ (by decide)
  iintro Hsub
  iapply (ownSlice_slice (W64 2) (W64 22) s dq d
    ⟨by decide, by decide, by rw [c22, hl]; omega⟩).2
  rw [hsub]
  iframe

/-- `extractWitnessV1KeyBytes(s)` returns `nil` when the slice's bytes are not
a P2TR program, and otherwise the non-`nil` subslice `s[2:34]` holding the
32-byte output key, lent out of the input with a wand that returns it. -/
theorem wpExtractWitnessV1KeyBytes
    [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
      txscript.v2.extractWitnessV1KeyBytes.impl]
    (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractWitnessV1KeyBytes [])) (Val #s))
    {{ (r : GoSlice), RET #r;
        if TxscriptSighash.isP2TRProgram d then
          ⌜r ≠ slice.nil⌝ ∗ r ↦*{dq} d.drop 2 ∗ (r ↦*{dq} d.drop 2 -∗ s ↦*{dq} d)
        else ⌜r = slice.nil⌝ ∗ s ↦*{dq} d }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hl : sint.Z s.len = (d.length : Int) := by rw [Hlen.1]; word
  have c0 : sint.Z (W64 0) = 0 := rfl
  have c1 : sint.Z (W64 1) = 1 := rfl
  have c2 : sint.Z (W64 2) = 2 := rfl
  have c34 : sint.Z (W64 34) = 34 := rfl
  wp_auto
  wp_if_destruct
  swap
  · have : d.length ≠ 34 := by
      intro h; apply Hif; apply BitVec.eq_of_toInt_eq
      change sint.Z s.len = sint.Z (W64 34); rw [hl, c34, h]; rfl
    have hp : TxscriptSighash.isP2TRProgram d = false := by
      simp [TxscriptSighash.isP2TRProgram, this]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  have h34 : d.length = 34 := by rw [Hif, c34] at hl; omega
  obtain ⟨b0, hb0⟩ : ∃ b, d[0]? = some b := ⟨d[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b1, hb1⟩ : ∃ b, d[1]? = some b := ⟨d[1], List.getElem?_eq_getElem (by omega)⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 0)) d dq b0 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb0
  wp_if_destruct
  swap
  · have hp : TxscriptSighash.isP2TRProgram d = false := by
      simp only [TxscriptSighash.isP2TRProgram, hb0, hb1, h34]
      simp [show b0 ≠ 81#8 from Hif]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c1]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 1)) d dq b1 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; exact hb1
  wp_if_destruct
  swap
  · have hp : TxscriptSighash.isP2TRProgram d = false := by
      simp only [TxscriptSighash.isP2TRProgram, hb0, hb1, h34]
      simp [show b1 ≠ 32#8 from Hif]
    iapply HΦ
    rw [hp, ite_eq_right Bool.false_ne_true]
    iframe
    ipureintro; rfl
  have hp : TxscriptSighash.isP2TRProgram d = true := by
    simp only [TxscriptSighash.isP2TRProgram, hb0, hb1, h34]
    decide
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
    rw [c34]; rw [hl] at Hwf; omega⟩)]
  icases (ownSlice_slice (W64 2) (W64 34) s dq d
    ⟨by decide, by decide, by rw [c34, hl]; omega⟩).1 $$ Hs with ⟨H0, Hsub, Hrest⟩
  wp_auto
  have hsub : subslice (sint.nat (W64 2)) (sint.nat (W64 34)) d = d.drop 2 := by
    have n2 : sint.nat (W64 2) = 2 := rfl
    have n34 : sint.nat (W64 34) = 34 := rfl
    rw [n2, n34, subslice, List.take_of_length_le (by omega)]
  rw [hsub]
  iapply HΦ
  rw [hp, ite_eq_left rfl]
  iframe Hsub
  isplitr
  · ipureintro; exact slice_ne_nil _ _ _ (by decide)
  iintro Hsub
  iapply (ownSlice_slice (W64 2) (W64 34) s dq d
    ⟨by decide, by decide, by rw [c34, hl]; omega⟩).2
  rw [hsub]
  iframe

/-- `isScriptHashScript(s)` returns `goIsScriptHash` of the slice's bytes and
leaves the slice unchanged: the contract `IsScriptHashScriptContract` holds of
the translated body. -/
theorem isScriptHashScriptContract_holds
    [FuncUnfold txscript.v2.isScriptHashScript [] txscript.v2.isScriptHashScript.impl]
    [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl] :
    IsScriptHashScriptContract (GF := GF) := by
  intro s d dq
  wp_start as Hs
  wp_auto
  wp_apply wpExtractScriptHash s d dq $$ [$Hs] as %r ⟨%Hr, Hs⟩
  have e : (!decide (r = slice.nil)) = goIsScriptHash (toU8 d) := by
    cases h : goIsScriptHash (toU8 d) <;> simp_all
  rw [e]
  iapply HΦ $$ Hs

/-- `isWitnessPubKeyHashScript(s)` returns `isP2WPKHProgram` of the slice's
bytes and leaves the slice unchanged: the sighash contract
`IsWitnessPubKeyHashScriptContract` holds of the translated body. -/
theorem isWitnessPubKeyHashScriptContract_holds
    [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
      txscript.v2.isWitnessPubKeyHashScript.impl]
    [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
      txscript.v2.extractWitnessPubKeyHash.impl] :
    TxscriptSighash.IsWitnessPubKeyHashScriptContract GF := by
  intro s d dq
  wp_start as Hs
  wp_auto
  wp_apply wpExtractWitnessPubKeyHash s d dq $$ [$Hs] as %r Hr
  cases h : TxscriptSighash.isP2WPKHProgram d
  · rw [ite_eq_right Bool.false_ne_true]
    icases Hr with ⟨%Hr, Hs⟩
    rw [Hr]
    simp only [decide_true, Bool.not_true]
    iapply HΦ $$ Hs
  · rw [ite_eq_left rfl]
    icases Hr with ⟨%Hr, Hsub, Hw⟩
    rw [decide_eq_false Hr, Bool.not_false]
    iapply HΦ
    iapply Hw $$ Hsub

/-- `isWitnessTaprootScript(s)` returns `isP2TRProgram` of the slice's bytes
and leaves the slice unchanged: the sighash contract
`IsWitnessTaprootScriptContract` holds of the translated body. -/
theorem isWitnessTaprootScriptContract_holds
    [FuncUnfold txscript.v2.isWitnessTaprootScript []
      txscript.v2.isWitnessTaprootScript.impl]
    [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
      txscript.v2.extractWitnessV1KeyBytes.impl] :
    TxscriptSighash.IsWitnessTaprootScriptContract GF := by
  intro s d dq
  wp_start as Hs
  wp_auto
  wp_apply wpExtractWitnessV1KeyBytes s d dq $$ [$Hs] as %r Hr
  cases h : TxscriptSighash.isP2TRProgram d
  · rw [ite_eq_right Bool.false_ne_true]
    icases Hr with ⟨%Hr, Hs⟩
    rw [Hr]
    simp only [decide_true, Bool.not_true]
    iapply HΦ $$ Hs
  · rw [ite_eq_left rfl]
    icases Hr with ⟨%Hr, Hsub, Hw⟩
    rw [decide_eq_false Hr, Bool.not_false]
    iapply HΦ
    iapply Hw $$ Hsub

/-- `extractWitnessPubKeyHash(s)` of a read-only P2WPKH program returns its
20-byte key hash as a read-only subslice: the sighash contract
`ExtractWitnessPubKeyHashContract` holds of the translated body. -/
theorem extractWitnessPubKeyHashContract_holds
    [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
      txscript.v2.extractWitnessPubKeyHash.impl] :
    TxscriptSighash.ExtractWitnessPubKeyHashContract GF := by
  intro s d hp
  iintro %Φ #Hs HΦ
  wp_apply wpExtractWitnessPubKeyHash s d DFrac.discard $$ [$Hs] as %r Hr
  rw [hp, ite_eq_left rfl]
  icases Hr with ⟨-, #Hsub, -⟩
  iapply HΦ $$ Hsub

/-- `IsSmallInt(op)` returns `goIsSmallInt` of the opcode. -/
theorem wpIsSmallInt [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
    (op : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.IsSmallInt [])) (Val #op))
    {{ RET #(goIsSmallInt (UInt8.ofBitVec op)); True }} := by
  wp_start as Ht
  wp_auto
  wp_if_destruct
  · rw [show goIsSmallInt (UInt8.ofBitVec (W8 0)) = true by decide]
    iapply HΦ $$ Ht
  have hne : UInt8.ofBitVec op ≠ 0 := fun e => Hif (congrArg UInt8.toBitVec e)
  have hz : uint.Z op = op.toNat := by simp [uint.Z]
  have c81 : uint.Z (W8 81) = 81 := rfl
  have c96 : uint.Z (W8 96) = 96 := rfl
  wp_if_destruct
  · rw [c81, hz] at Hif
    have : decide (uint.Z op ≤ uint.Z (W8 96)) = goIsSmallInt (UInt8.ofBitVec op) := by
      rw [hz, c96]
      simp only [goIsSmallInt, hne, false_or]
      simp only [UInt8.toNat_ofBitVec, decide_eq_decide]
      omega
    rw [this]
    iapply HΦ $$ Ht
  · rw [c81, hz] at Hif
    have : goIsSmallInt (UInt8.ofBitVec op) = false := by
      simp only [goIsSmallInt, hne, false_or, UInt8.toNat_ofBitVec, decide_eq_false_iff_not]
      omega
    rw [this]
    iapply HΦ $$ Ht

/-- For a small-integer opcode, `AsSmallInt(op)` returns the word of
`goAsSmallInt` of the opcode. -/
theorem wpAsSmallIntSmall [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]
    (op : w8) (h : goIsSmallInt (UInt8.ofBitVec op) = true) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.AsSmallInt [])) (Val #op))
    {{ RET #(W64 (goAsSmallInt (UInt8.ofBitVec op))); True }} := by
  wp_start as Ht
  wp_auto
  wp_if_destruct
  · rw [show goAsSmallInt (UInt8.ofBitVec (W8 0)) = 0 by decide]
    iapply HΦ $$ Ht
  · have hop : 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60 := by
      have h0 : op.toNat ≠ 0 := fun e => Hif (BitVec.eq_of_toNat_eq (by simpa using e))
      simp only [goIsSmallInt, decide_eq_true_eq] at h
      rcases h with h | h
      · exact absurd (congrArg UInt8.toNat h) (by simpa using h0)
      · simpa using h
    have : W64 (uint.Z (op - W8 80)) = W64 (goAsSmallInt (UInt8.ofBitVec op) : Int) := by
      have hne : UInt8.ofBitVec op ≠ 0 := fun e => Hif (congrArg UInt8.toBitVec e)
      simp only [goAsSmallInt, hne, ite_false]
      congr 1
      simp only [uint.Z, W8, BitVec.toNat_sub]
      simp; omega
    rw [this]
    iapply HΦ $$ Ht

/-- `extractWitnessProgramInfo(s)` returns a flag that is whether the rule's
`witnessProgram?` reads the slice's bytes; when it reads version `v` and
program `p`, the returned version is `v` and the returned slice holds `p`, lent
out of the input with a wand that returns it, and otherwise the input is given
back. -/
theorem wpExtractWitnessProgramInfoBody
    [FuncUnfold txscript.v2.extractWitnessProgramInfo []
      txscript.v2.extractWitnessProgramInfo.impl]
    [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
    [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]
    (s : GoSlice) (d : List w8) (dq : DFrac) :
    {{ (s ↦*{dq} d : IProp GF) }}
      (App (Val #(functions txscript.v2.extractWitnessProgramInfo [])) (Val #s))
    {{ (w : w64) (r : GoSlice) (ok : Bool), RET (PairV (PairV #w #r) #ok);
        ⌜ok = (_root_.BtcVerified.Script.witnessProgram? (toU8 d)).isSome⌝ ∗
        match _root_.BtcVerified.Script.witnessProgram? (toU8 d) with
        | none => s ↦*{dq} d
        | some (v, p) =>
          ⌜w = W64 v⌝ ∗ r ↦*{dq} ofU8 p ∗ (r ↦*{dq} ofU8 p -∗ s ↦*{dq} d) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  have hl : sint.Z s.len = (d.length : Int) := by rw [Hlen.1]; word
  have c0 : sint.Z (W64 0) = 0 := rfl
  have c1 : sint.Z (W64 1) = 1 := rfl
  have c2 : sint.Z (W64 2) = 2 := rfl
  have c4 : sint.Z (W64 4) = 4 := rfl
  have c42 : sint.Z (W64 42) = 42 := rfl
  have hshort : ∀ (bs : List UInt8), bs.length < 4 ∨ 42 < bs.length →
      _root_.BtcVerified.Script.witnessProgram? bs = none := by
    intro bs hb
    unfold _root_.BtcVerified.Script.witnessProgram?
    split
    · rw [ite_eq_right (by omega)]
    · rfl
  wp_auto
  wp_if_destruct
  · have hnone := hshort (toU8 d) (Or.inl (by rw [TxscriptCrypto.length_toU8]; omega))
    iapply HΦ
    rw [hnone]
    iframe
    ipureintro; rfl
  wp_if_destruct
  · have hnone := hshort (toU8 d) (Or.inr (by rw [TxscriptCrypto.length_toU8]; omega))
    iapply HΦ
    rw [hnone]
    iframe
    ipureintro; rfl
  obtain ⟨b0, b1, rest, rfl⟩ : ∃ b0 b1 rest, d = b0 :: b1 :: rest := by
    rcases d with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hl; omega
    · simp at hl; omega
    · exact ⟨b0, b1, rest, rfl⟩
  simp only [List.length_cons] at hl
  have hwp : _root_.BtcVerified.Script.witnessProgram? (toU8 (b0 :: b1 :: rest)) =
      if 4 ≤ rest.length + 2 ∧ rest.length + 2 ≤ 42 ∧
        goIsSmallInt (UInt8.ofBitVec b0) = true ∧ b1.toNat + 2 = rest.length + 2 then
        some (goAsSmallInt (UInt8.ofBitVec b0), toU8 rest) else none := by
    simp only [TxscriptCrypto.toU8, List.map_cons, _root_.BtcVerified.Script.witnessProgram?,
      List.length_cons, List.length_map, goIsSmallInt, goAsSmallInt, decide_eq_true_eq,
      UInt8.toNat_ofBitVec]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 0)) _ dq b0 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  wp_apply wpIsSmallInt b0
  by_cases hsm : goIsSmallInt (UInt8.ofBitVec b0) = true
  swap
  · rw [Bool.not_eq_true] at hsm
    rw [hsm]
    wp_auto
    have hnone : _root_.BtcVerified.Script.witnessProgram? (toU8 (b0 :: b1 :: rest)) = none := by
      rw [hwp, ite_eq_right (by simp [hsm])]
    iapply HΦ
    rw [hnone]
    iframe
    ipureintro; rfl
  rw [hsm]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c1]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 1)) _ dq b1 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  have key : (W64 (uint.Z b1) = s.len - W64 2) ↔ b1.toNat = rest.length := by
    have e1 : sint.Z (s.len - W64 2) = (rest.length : Int) := by word
    have e2 : sint.Z (W64 (uint.Z b1)) = (b1.toNat : Int) := by
      have := b1.isLt; simp only [uint.Z]; word
    constructor
    · intro h; have := congrArg sint.Z h; rw [e1, e2] at this; omega
    · intro h; apply BitVec.eq_of_toInt_eq
      change sint.Z (W64 (uint.Z b1)) = sint.Z (s.len - W64 2)
      rw [e1, e2, h]
  by_cases hb1 : b1.toNat = rest.length
  swap
  · rw [decide_eq_false (fun h => hb1 (key.mp h))]
    wp_auto
    have hnone : _root_.BtcVerified.Script.witnessProgram? (toU8 (b0 :: b1 :: rest)) = none := by
      rw [hwp, ite_eq_right (by omega)]
    iapply HΦ
    rw [hnone]
    iframe
    ipureintro; rfl
  rw [decide_eq_true (key.mpr hb1)]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hl, c0]; omega⟩)]
  wp_apply (wp_load_slice_index s (sint.Z (W64 0)) _ dq b0 (by decide)) $$ [Hs] as Hs
  · iframe Hs; ipureintro; rfl
  wp_apply wpAsSmallIntSmall b0 hsm
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [c2, hl]; omega, Hwf.2⟩)]
  icases (ownSlice_slice (W64 2) s.len s dq _
    ⟨by decide, by rw [c2, hl]; omega, le_refl _⟩).1 $$ Hs with ⟨H0, Hsub, Hrest⟩
  wp_auto
  have hsub : subslice (sint.nat (W64 2)) (sint.nat s.len) (b0 :: b1 :: rest) = rest := by
    have n2 : sint.nat (W64 2) = 2 := rfl
    rw [n2, subslice, List.take_of_length_le (by rw [← Hlen.1])]
    rfl
  have hsome : _root_.BtcVerified.Script.witnessProgram? (toU8 (b0 :: b1 :: rest)) =
      some (goAsSmallInt (UInt8.ofBitVec b0), toU8 rest) := by
    rw [hwp, ite_eq_left ⟨by omega, by omega, hsm, by omega⟩]
  rw [hsub]
  iapply HΦ
  rw [hsome]
  dsimp only
  rw [TxscriptCrypto.ofU8_toU8]
  iframe Hsub
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  iintro Hsub
  iapply (ownSlice_slice (W64 2) s.len s dq _
    ⟨by decide, by rw [c2, hl]; omega, le_refl _⟩).2
  rw [hsub]
  iframe

/-- `isWitnessProgramScript(s)` returns whether `goWitnessProgramInfo` reads
the slice's bytes and leaves the slice unchanged: the contract
`IsWitnessProgramScriptContract` holds of the translated bodies. -/
theorem isWitnessProgramScriptContract_holds
    [FuncUnfold txscript.v2.isWitnessProgramScript []
      txscript.v2.isWitnessProgramScript.impl]
    [FuncUnfold txscript.v2.extractWitnessProgramInfo []
      txscript.v2.extractWitnessProgramInfo.impl]
    [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
    [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl] :
    IsWitnessProgramScriptContract (GF := GF) := by
  intro s d dq
  wp_start as Hs
  wp_auto
  wp_apply wpExtractWitnessProgramInfoBody s d dq $$ [$Hs] as %w %r %ok ⟨%Hok, Hr⟩
  rw [goWitnessProgramInfo_eq, ← Hok]
  iapply HΦ
  rcases h : _root_.BtcVerified.Script.witnessProgram? (toU8 d) with _ | ⟨v, p⟩
  · iexact Hr
  · icases Hr with ⟨-, Hp, Hw⟩
    iapply Hw $$ Hp

/-- On a read-only script that `goWitnessProgramInfo` reads as version `v` and
program `p`, `extractWitnessProgramInfo(s)` returns `v`, a read-only slice
holding `p`, and `true`: the contract `ExtractWitnessProgramInfoContract` holds
of the translated bodies. -/
theorem extractWitnessProgramInfoContract_holds
    [FuncUnfold txscript.v2.extractWitnessProgramInfo []
      txscript.v2.extractWitnessProgramInfo.impl]
    [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
    [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl] :
    ExtractWitnessProgramInfoContract (GF := GF) := by
  intro s d v p h
  rw [goWitnessProgramInfo_eq] at h
  iintro %Φ #Hs HΦ
  wp_apply wpExtractWitnessProgramInfoBody s d DFrac.discard $$ [$Hs] as %w %r %ok ⟨%Hok, Hr⟩
  rw [h] at Hok ⊢
  simp only [Option.isSome_some] at Hok
  subst Hok
  icases Hr with ⟨%Hw, #Hp, -⟩
  subst Hw
  iapply HΦ $$ Hp

attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- On a 20-byte hash, `payToPubKeyHashScript(h)` returns a fresh slice holding
`goPayToPubKeyHash h` and `nil`, and leaves the hash unchanged: the contract
`PayToPubKeyHashScriptContract` holds of the translated body. -/
theorem payToPubKeyHashScriptContract_holds
    [FuncUnfold txscript.v2.payToPubKeyHashScript []
      txscript.v2.payToPubKeyHashScript.impl] :
    PayToPubKeyHashScriptContract (GF := GF) := by
  intro s d dq h20
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  have hl : s.len = W64 20 := by
    apply BitVec.eq_of_toInt_eq
    change sint.Z s.len = sint.Z (W64 20)
    have : sint.nat s.len = 20 := by rw [← Hlen.1, h20]
    rw [show sint.Z (W64 20) = 20 from rfl]
    have e : sint.nat s.len = (sint.Z s.len).toNat := rfl
    omega
  wp_auto
  rw [decide_eq_true hl]
  wp_auto
  wp_apply wp_slice_literal [W8 118, W8 169, W8 20]
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨H1, Hc1⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) (t := go.byte) _ _ s d dq
    $$ [$H1 $Hc1 $Hs] as %o ⟨Ho, Hco, Hs⟩
  try wp_auto
  wp_apply wp_slice_literal [W8 136, W8 172]
  isplitr
  · ipureintro; rfl
  iintro %l2 ⟨H2, -⟩
  try wp_auto
  wp_apply wp_slice_append (V := w8) (t := go.byte) _ _ _ _ (DFrac.own 1)
    $$ [$Ho $Hco $H2] as %o2 ⟨Ho2, -, -⟩
  try wp_auto
  iapply HΦ
  have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := by funext x; rfl
  simp only [goPayToPubKeyHash, TxscriptCrypto.ofU8, TxscriptCrypto.toU8, List.map_append,
    List.map_map, hid, List.map_id]
  iframe

variable [wire.v2.TxWitness.TypeAssumptions]

/-- `isAnnexedWitness(w)` returns `goIsAnnexed` of the witness elements: the
contract `IsAnnexedWitnessContract` holds of the translated body. -/
theorem isAnnexedWitnessContract_holds
    [FuncUnfold txscript.v2.isAnnexedWitness [] txscript.v2.isAnnexedWitness.impl] :
    IsAnnexedWitnessContract (GF := GF) := by
  intro sl ws
  wp_start as #Hw
  unfold ownWitnessItems
  icases Hw with ⟨%items, #Hsl, %Hlen, #Hall⟩
  ihave %Hl := ownSlice_len $$ Hsl
  have hn : sint.Z sl.len = (ws.length : Int) := by rw [← Hlen, Hl.1]; word
  have c2 : sint.Z (W64 2) = 2 := rfl
  wp_auto
  wp_if_destruct
  · have : goIsAnnexed ws = false := by
      simp only [goIsAnnexed, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; rw [hn, c2] at Hif; omega
    rw [this]
    iapply HΦ
    ipureintro; trivial
  have h2 : 2 ≤ ws.length := by rw [hn, c2] at Hif; omega
  have hm : sint.Z (sl.len - W64 1) = ((ws.length - 1 : Nat) : Int) := by
    have := sl.len.toInt_lt; simp only [sint.Z] at hn; word
  obtain ⟨it, hit⟩ : ∃ it, items[ws.length - 1]? = some it :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, ha⟩ : ∃ a, ws[ws.length - 1]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hlast : ws.getLast? = some a := by
    rw [List.getLast?_eq_getElem?]; exact ha
  ihave #Hit := BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF))
    (i := ws.length - 1) (x := (it, a)) (by simp [List.getElem?_zip_eq_some, hit, ha]) $$ Hall
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hm]; omega, by rw [hm, hn]; omega⟩)]
  wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) items DFrac.discard it
    (by rw [hm]; omega) $$ [] as -
  · iframe Hsl; ipureintro; rw [hm]; exact hit
  ihave %Hitl := ownSlice_len $$ Hit
  have hil : sint.Z it.len = (a.length : Int) := by
    rw [show a.length = (ofU8 a).length by simp [TxscriptCrypto.ofU8], Hitl.1]; word
  have c0 : sint.Z (W64 0) = 0 := rfl
  rcases a with _ | ⟨b, rest⟩
  · rw [decide_eq_false (by rw [hil, c0]; simp)]
    wp_auto
    have : goIsAnnexed ws = false := by simp [goIsAnnexed, hlast]
    rw [this]
    iapply HΦ
    ipureintro; trivial
  rw [decide_eq_true (by rw [hil, c0]; simp)]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hil, c0]; simp⟩)]
  wp_apply (wp_load_slice_index it (sint.Z (W64 0)) _ DFrac.discard b.toBitVec (by decide))
    $$ [] as -
  · iframe Hit; ipureintro; rfl
  have e : decide (b.toBitVec = W8 80) = goIsAnnexed ws := by
    simp only [goIsAnnexed, hlast, decide_eq_true h2, Bool.true_and]
    apply decide_eq_decide.mpr
    constructor
    · intro h; apply UInt8.toBitVec_inj.mp; rw [h]; rfl
    · rintro rfl; rfl
  rw [e]
  iapply HΦ
  ipureintro; trivial

/-- On an annexed witness, `extractAnnex(w)` returns its last element (a
read-only slice holding it) and `nil`: the contract `ExtractAnnexContract`
holds of the translated bodies. -/
theorem extractAnnexContract_holds
    [FuncUnfold txscript.v2.extractAnnex [] txscript.v2.extractAnnex.impl]
    [FuncUnfold txscript.v2.isAnnexedWitness [] txscript.v2.isAnnexedWitness.impl] :
    ExtractAnnexContract (GF := GF) := by
  intro sl ws a hann hlast
  wp_start as #Hw
  wp_auto
  wp_apply isAnnexedWitnessContract_holds sl ws $$ [$Hw]
  rw [hann]
  unfold ownWitnessItems
  icases Hw with ⟨%items, #Hsl, %Hlen, #Hall⟩
  ihave %Hl := ownSlice_len $$ Hsl
  have hn : sint.Z sl.len = (ws.length : Int) := by rw [← Hlen, Hl.1]; word
  have h2 : 2 ≤ ws.length := by
    simp only [goIsAnnexed, Bool.and_eq_true, decide_eq_true_eq] at hann; exact hann.1
  wp_auto
  have hm : sint.Z (sl.len - W64 1) = ((ws.length - 1 : Nat) : Int) := by
    have := sl.len.toInt_lt; simp only [sint.Z] at hn; word
  obtain ⟨it, hit⟩ : ∃ it, items[ws.length - 1]? = some it :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ha : ws[ws.length - 1]? = some a := by
    rw [← List.getLast?_eq_getElem?]; exact hlast
  ihave #Hit := BigSepL.bigSepL_lookup (Φ := fun _ x => (x.1 ↦*□ ofU8 x.2 : IProp GF))
    (i := ws.length - 1) (x := (it, a)) (by simp [List.getElem?_zip_eq_some, hit, ha]) $$ Hall
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hm]; omega, by rw [hm, hn]; omega⟩)]
  wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) items DFrac.discard it
    (by rw [hm]; omega) $$ [] as -
  · iframe Hsl; ipureintro; rw [hm]; exact hit
  iapply HΦ $$ Hit

end

end
end Setup
end TxscriptEngine
end Perennial
