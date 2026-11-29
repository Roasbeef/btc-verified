import Txscript.Tokenizer.Iterate
import Txscript.Tokenizer.Accessors

/-!
  # `checkScriptParses` returns nil iff the script tokenizes

  `checkScriptParses` (`txscript/script.go:522`) makes a tokenizer, calls
  `Next` until it returns false, and returns `Err`. The loop invariant: the
  tokenizer represents a state over the same script whose error is clear and
  whose suffix tokenizes exactly when the version is zero and the whole script
  tokenizes. A non-zero version sets the error before the loop, so `Next`
  returns false at once and `Err` is the version error.

  Checked claims:
  * `checkScriptParses` returns nil iff the version is zero and
    `Token.tokenize` succeeds on the script.
-/

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [SliceInt32Semantics] [SliceInt32LowSemantics]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]

/-- Given the fork's opcode table and a read-only script `bs` shorter than
`2 ^ 31` bytes, `checkScriptParses(version, bs)` returns the nil error exactly
when the version is zero and `Token.tokenize` reads the whole script. -/
theorem wpCheckScriptParses (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (ver : w16) (sl : GoSlice)
    (bs : List w8) (hlen : bs.length < 2 ^ 31) :
    {{ (isOpcodeTable tbl ∗ sl ↦*□ bs : IProp GF) }}
      (App (App (Val txscript.v2.checkScriptParses.impl) (Val #ver)) (Val #sl))
    {{ (err : GoInterface), RET #err;
       ⌜err = interface.nil ↔ ver = W16 0 ∧
           (Token.tokenize (bs.map UInt8.ofBitVec)).isSome⌝ }} := by
  wp_start as ⟨#Htbl, #Hsl⟩
  wp_auto
  wp_apply wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := ownTokenizer_init tokenizer_ptr tbl sl bs ver err0 Herr0 hlen $$
      [$Htbl $Hsl $tokenizer]
  ihave IH : iprop(∃ st : TokenizerState,
      "Htok" ∷ ownTokenizer tokenizer_ptr st ∗
      "%Hinv" ∷ ⌜st.script = bs ∧ ((ver = W16 0 ∧ (Token.tokenize (bs.map UInt8.ofBitVec)).isSome) ↔
        (st.failed = false ∧ (Token.tokenize st.rest).isSome))⌝) $$ [Htok]
  · iexists _
    iframe
    ipureintro
    refine ⟨rfl, ?_⟩
    simp [TokenizerState.init, TokenizerState.rest, TokenizerState.remaining]
  wp_for IH
  obtain ⟨Hscript, Hiff⟩ := Hinv
  have hw := wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases next_cases st with ⟨hf, hn⟩ | ⟨hf, hr, hn⟩ | ⟨hf, op, tail, tok, hr, hread, h1, hf2, hs2,
      -, -, -⟩ |
      ⟨hf, op, tail, hr, hread, hn⟩
  · -- Sticky error: the loop stops and `Err` returns it.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    wp_apply wpErr tokenizer_ptr st $$ [$Htok] as %err ⟨Htok, %Herr⟩
    iapply HΦ
    ipureintro
    rw [Herr, Hiff, hf]; simp
  · rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    wp_apply wpErr tokenizer_ptr st $$ [$Htok] as %err ⟨Htok, %Herr⟩
    iapply HΦ
    ipureintro
    rw [Herr, Hiff, hf, hr]; simp [Token.tokenize]
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    wp_for_post
    iframe
    iexists _
    iframe
    ipureintro
    refine ⟨by rw [hs2, Hscript], ?_⟩
    rw [Hiff, hf, hf2, hr, Token.tokenize_cons, hread]
    simp
  · rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    iapply HΦ
    ipureintro
    rw [Herr, Hiff, hf, hr, Token.tokenize_cons, hread]
    simp
end

end Perennial.TxscriptTokenizer
