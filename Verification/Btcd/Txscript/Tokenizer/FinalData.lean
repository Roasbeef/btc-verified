import Txscript.Tokenizer.OpSuccess

/-!
  # `finalOpcodeData` returns the last token's payload

  `finalOpcodeData` (`txscript/script.go:396`) returns nil for the empty
  script; otherwise it tokenizes the script, keeping the `Data` of each token,
  and returns the last one, or nil when `Err` is set (a non-zero version or a
  truncated push). `Token.finalData` is the Lean side: the payload of the last
  token of a script that tokenizes (`[]` when it has none), `none` when it does
  not. The returned slice aliases the script and is owned read-only. The loop
  invariant pairs the payload kept so far with `Token.finalDataFrom` of the
  suffix.

  Checked claims:
  * Reading one token makes its payload the fallback for the rest.
  * `finalOpcodeData` returns a read-only slice holding `Token.finalData` of
    the script when the version is zero and the script tokenizes, and nil
    otherwise.
-/

namespace BtcVerified.Script

/-- The payload of the last token of a script that tokenizes, `acc` when it
has no tokens; `none` when tokenizing fails. -/
def Token.finalDataFrom (acc : List UInt8) (bytes : List UInt8) : Option (List UInt8) :=
  (Token.tokenize bytes).map fun toks => (toks.getLast?.map (·.data)).getD acc

/-- The payload of a script's last token, `[]` for the empty script; `none`
when the script does not tokenize. -/
def Token.finalData (bytes : List UInt8) : Option (List UInt8) := Token.finalDataFrom [] bytes

end BtcVerified.Script

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- When the first token reads, the final payload with fallback `acc` is the
final payload of the rest with that token's payload as the fallback. -/
theorem finalDataFrom_cons (acc : List UInt8) (op : UInt8) (tail rest : List UInt8) (tok : Token)
    (h : Token.read op tail = some (tok, rest)) :
    Token.finalDataFrom acc (op :: tail) = Token.finalDataFrom tok.data rest := by
  unfold Token.finalDataFrom
  rw [Token.tokenize_cons, h]
  dsimp only
  cases ht : Token.tokenize rest with
  | none => simp
  | some toks =>
    cases toks with
    | nil => simp
    | cons t ts =>
      simp only [Option.map_some, List.getLast?_cons_cons]
      rw [List.getLast?_eq_getLast (List.cons_ne_nil t ts)]
      rfl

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
`2 ^ 31` bytes, `finalOpcodeData(version, bs)` returns a read-only slice:
holding `Token.finalData` of the script when the version is zero and the
script tokenizes, and nil otherwise. -/
theorem wpFinalOpcodeData (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (ver : w16) (sl : GoSlice)
    (bs : List w8) (hlen : bs.length < 2 ^ 31) :
    {{ (isOpcodeTable tbl ∗ sl ↦*□ bs : IProp GF) }}
      (App (App (Val txscript.v2.finalOpcodeData.impl) (Val #ver)) (Val #sl))
    {{ (d : GoSlice) (out : List w8), RET #d; d ↦*□ out ∗
       ⌜match (if ver = W16 0 then Token.finalData (bs.map UInt8.ofBitVec) else none) with
         | some data => out.map UInt8.ofBitVec = data
         | none => d = slice.nil⌝ }} := by
  wp_start as ⟨#Htbl, #Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  wp_if_destruct
  · -- The empty script.
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen.1, Hif]; rfl)
    subst hbs
    iapply HΦ
    isplitl
    · iapply ownSlice_nil
    · ipureintro
      by_cases hv : ver = W16 0
      · simp [hv, Token.finalData, Token.finalDataFrom, Token.tokenize]
      · simp [show ver ≠ 0#16 from hv]
  wp_apply wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := ownTokenizer_init tokenizer_ptr tbl sl bs ver err0 Herr0 hlen
    $$ [$Htbl $Hsl $tokenizer]
  ihave IH : iprop(∃ (st : TokenizerState) (dsl : GoSlice) (acc : List w8),
      "Htok" ∷ ownTokenizer tokenizer_ptr st ∗
      "data" ∷ data_ptr ↦ dsl ∗
      "#Hacc" ∷ dsl ↦*□ acc ∗
      "%Hinv" ∷ ⌜st.script = bs ∧
        (st.failed = true → (if ver = W16 0 then Token.finalData (bs.map UInt8.ofBitVec) else none)
          = none) ∧
        (st.failed = false → (if ver = W16 0 then Token.finalData (bs.map UInt8.ofBitVec) else none)
          = Token.finalDataFrom (acc.map UInt8.ofBitVec) st.rest)⌝) $$ [Htok data]
  · iexists _, slice.nil, []
    iframe
    isplitl []
    · iapply ownSlice_nil
    ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · intro h
      have hv : ¬ ver = W16 0 := by simpa [TokenizerState.init] using h
      rw [if_neg hv]
    · intro h
      have hv : ver = W16 0 := by simpa [TokenizerState.init] using h
      simp [hv, Token.finalData, TokenizerState.init, TokenizerState.rest, TokenizerState.remaining]
  wp_for IH
  obtain ⟨Hscript, Hfail, Hok⟩ := Hinv
  have hw := wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases next_cases st with ⟨hf, hn⟩ | ⟨hf, hr, hn⟩ | ⟨hf, op, tail, tok, hr, hread, h1, hf2, hs2,
      -, hlast, -⟩ |
      ⟨hf, op, tail, hr, hread, hn⟩
  · -- The error is set: nil.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    have hne : err ≠ interface.nil := fun h => by rw [Herr, hf] at h; cases h
    cases err
    · wp_auto
      iapply HΦ
      isplitl []
      · iapply ownSlice_nil
      · ipureintro; rw [Hfail hf]
    · exact absurd rfl hne
  · -- Read to the end: the last payload.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    have he : err = interface.nil := Herr.mpr hf
    subst he
    wp_auto
    iapply HΦ
    isplitl []
    · iexact Hacc
    · ipureintro
      rw [Hok hf, hr]
      simp [Token.finalDataFrom, Token.tokenize]
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_true]
    wp_auto
    wp_apply wpData _ _ $$ [$Htok] as %d ⟨Htok, #Hd⟩
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    iframe Hd
    ipureintro
    refine ⟨by rw [hs2, Hscript], fun h => (by rw [hf2] at h; cases h), fun _ => ?_⟩
    rw [Hok hf, hr, finalDataFrom_cons _ _ _ _ _ hread]
    simp [TokenizerState.lastData, hlast, List.map_map, Function.comp_def]
  · -- A truncated push: nil.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    have hne : err ≠ interface.nil := fun h => by simp at Herr; exact Herr h
    cases err
    · wp_auto
      iapply HΦ
      isplitl []
      · iapply ownSlice_nil
      · ipureintro
        rw [Hok hf, hr]
        simp [Token.finalDataFrom, Token.tokenize_cons, hread]
    · exact absurd rfl hne

end

end Perennial.TxscriptTokenizer
