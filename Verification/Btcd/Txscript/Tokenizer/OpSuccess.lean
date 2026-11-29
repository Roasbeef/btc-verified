import Txscript.Tokenizer.Iterate
import Txscript.Tokenizer.Accessors

/-!
  # `ScriptHasOpSuccess` decides whether the BIP342 scan finds OP_SUCCESSx

  `ScriptHasOpSuccess` (`txscript/script.go:555`) tokenizes a version-0
  script and returns true at the first token whose opcode is marked in the
  fork's `successOpcodes` table; when `Next` returns false it returns false.
  The Lean rule `OpSuccessScan.scan` has three outcomes: `found`, `exhausted`
  (parsed to the end) and `malformed` (a truncated push came first). The Go
  function returns true exactly for `found`, and false for both `exhausted`
  and `malformed`; telling those two apart is `checkScriptParses`' job
  (`Parses.lean`), as the BIP342 caller does.

  Go tokenizes before it looks at the opcode, while `scan` tests the opcode
  first. They agree because every OP_SUCCESSx opcode is a one-byte token
  (`read_of_isOpSuccess`), so a truncated push is never an OP_SUCCESSx.

  The `successOpcodes` table is, like the opcode table, a package global whose
  initialiser the snapshot lacks; `isSuccessTable` states that it holds the
  table transcribed in `Table.lean`, which `successOpcodeTable_eq` checks
  against `isOpSuccess` for all 256 bytes.

  Checked claims:
  * `scan` of a nonempty script tests the first byte, then reads one token.
  * Entry `b` of the transcribed table value is `isOpSuccess b`.
  * `ScriptHasOpSuccess` returns `decide (scan script = found)`.
-/

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- `scan` of a nonempty script: an OP_SUCCESSx first byte is `found`; otherwise
one token is read and the scan continues on what `Token.read` left, or is
`malformed` when that read fails. -/
theorem scan_cons (op : UInt8) (tail : List UInt8) :
    OpSuccessScan.scan (op :: tail) = if isOpSuccess op then .found else
      match Token.read op tail with
      | none => .malformed
      | some (_, rest) => OpSuccessScan.scan rest := by
  rw [OpSuccessScan.scan]
  split
  · rfl
  · split <;> simp_all

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The fork's `successOpcodes` table as a Go array. -/
def successTableVal : GoArray Bool 256 := array.mk 256 successOpcodeTable

/-- The package-initialised `successOpcodes` global holds the fork's table,
read-only. -/
noncomputable def isSuccessTable : IProp GF :=
  typedPointsto (globalAddr txscript.v2.successOpcodes) successTableVal DFrac.discard

/-- The success table assertion is persistent. -/
instance instPersistentIsSuccessTable : Persistent (isSuccessTable (GF := GF)) := by
  unfold isSuccessTable; infer_instance

/-- An `if` on the value `true` compared with `true` takes its first branch. -/
theorem if_decide_true {A : Type _} (x y : A) :
    (if decide ((#true : val) = #true) then x else y) = x := by simp

/-- An `if` on the value `false` compared with `false` takes its first branch. -/
theorem if_decide_false_eq_false {A : Type _} (x y : A) :
    (if decide ((#false : val) = #false) then x else y) = x := by simp

/-- Entry `b` of the transcribed `successOpcodes` value is `isOpSuccess b`. -/
theorem successTableVal_lookup (b : w8) :
    successTableVal.arr[(uint.Z b).toNat]? = some (isOpSuccess (UInt8.ofBitVec b)) := by
  have hb := b.isLt
  have hz : (uint.Z b).toNat = b.toNat := by simp [uint.Z]
  rw [hz]
  have h := successOpcodeTable_eq b.toNat hb
  have hl := opcodeLengths_length.2
  simp only [successTableVal]
  rw [List.getElem?_eq_getElem (by omega)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  rw [h]
  congr 1
  apply UInt8.toBitVec_inj.mp
  simp

variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [SliceInt32Semantics] [SliceInt32LowSemantics]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]

/-- Given the fork's opcode and OP_SUCCESS tables and a read-only script `bs`
shorter than `2 ^ 31` bytes, `ScriptHasOpSuccess(bs)` returns true exactly
when `OpSuccessScan.scan` of the script is `found`. -/
theorem wpScriptHasOpSuccess (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (sl : GoSlice)
    (bs : List w8) (hlen : bs.length < 2 ^ 31) :
    {{ (isOpcodeTable tbl ∗ isSuccessTable ∗ sl ↦*□ bs : IProp GF) }}
      (App (Val txscript.v2.ScriptHasOpSuccess.impl) (Val #sl))
    {{ RET #(decide (OpSuccessScan.scan (bs.map UInt8.ofBitVec) = .found)); True }} := by
  wp_start as ⟨#Htbl, #Hsucc, #Hsl⟩
  wp_auto
  wp_apply wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := ownTokenizer_init tokenizer_ptr tbl sl bs (W16 0) err0 Herr0 hlen
    $$ [$Htbl $Hsl $tokenizer]
  ihave IH : iprop(∃ st : TokenizerState,
      "Htok" ∷ ownTokenizer tokenizer_ptr st ∗
      "%Hinv" ∷ ⌜st.script = bs ∧ st.failed = false ∧
        OpSuccessScan.scan (bs.map UInt8.ofBitVec) = OpSuccessScan.scan st.rest⌝) $$ [Htok]
  · iexists _
    iframe
    ipureintro
    refine ⟨rfl, by simp [TokenizerState.init], ?_⟩
    simp [TokenizerState.init, TokenizerState.rest, TokenizerState.remaining]
  wp_for IH
  obtain ⟨Hscript, hf, Hscan⟩ := Hinv
  have hw := wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases next_cases st with ⟨hf', hn⟩ | ⟨-, hr, hn⟩ | ⟨-, op, tail, tok, hr, hread, h1, hf2, hs2,
      -, hlast, -⟩ |
      ⟨-, op, tail, hr, hread, hn⟩
  · rw [hf] at hf'; cases hf'
  · -- The whole script was read without an OP_SUCCESSx.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    rw [Hscan, hr, show decide (OpSuccessScan.scan [] = .found) = false by
      rw [OpSuccessScan.scan]; decide]
    iapply HΦ
    ipureintro; trivial
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_true]
    wp_auto
    wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
    have Hb256 : sint.Z (W64 (uint.Z op.toBitVec)) = uint.Z op.toBitVec := by word
    have Hbr : 0 ≤ uint.Z op.toBitVec ∧ uint.Z op.toBitVec < 256 := ⟨by word, by word⟩
    simp only [Hb256, Hbr, _root_.and_self, ↓reduceIte]
    unfold isSuccessTable
    icases array_acc (globalAddr txscript.v2.successOpcodes) (uint.Z op.toBitVec) DFrac.discard 256
      successTableVal _ Hbr.1 (successTableVal_lookup op.toBitVec) $$ Hsucc with ⟨#Hel, -⟩
    wp_auto
    simp only [UInt8.ofBitVec_toBitVec]
    cases Hif : isOpSuccess op
    swap
    · -- An OP_SUCCESSx: the scan is `found`.
      wp_auto
      wp_for_post
      rw [Hscan, hr, scan_cons, Hif]
      simp only [↓reduceIte, decide_true]
      iapply HΦ
      ipureintro; trivial
    · wp_auto
      wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
      rw [Hscan, hr, scan_cons]
      simp only [Hif, Bool.false_eq_true, ↓reduceIte, hread]
  · -- A truncated push: the scan is malformed, not found.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    have hnot : isOpSuccess op = false := by
      cases h : isOpSuccess op
      · rfl
      · rw [read_of_isOpSuccess h] at hread; cases hread
    rw [Hscan, hr, scan_cons, hnot]
    simp only [Bool.false_eq_true, ↓reduceIte, hread,
      show decide (OpSuccessScan.malformed = .found) = false by decide]
    iapply HΦ
    ipureintro; trivial

end

end Perennial.TxscriptTokenizer
