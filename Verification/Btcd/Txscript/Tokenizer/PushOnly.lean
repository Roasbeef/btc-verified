import Txscript.Tokenizer.OpSuccess

/-!
  # `IsPushOnlyScript` decides `Token.isPushOnly`

  `IsPushOnlyScript` (`txscript/script.go:137`) tokenizes a version-0 script,
  returns false at the first opcode above `OP_16`, and otherwise returns
  whether `Err` is nil. `Token.isPushOnly` is the Lean side: the script
  tokenizes and every token's opcode is at most `OP_16`. On a script whose
  parse fails after a non-push opcode, Go returns false at that opcode and the
  Lean rule is false because tokenizing fails; on a parse failure before any
  non-push opcode both are false too. The loop invariant keeps the error clear
  and says the whole script is push-only exactly when the suffix is.

  Checked claims:
  * `Token.isPushOnly` of a nonempty script reads one token and requires its
    opcode to be at most `OP_16` and the rest to be push-only.
  * `IsPushOnlyScript` returns `Token.isPushOnly` of the script.
-/

namespace BtcVerified.Script

/-- A script is push-only when it tokenizes and every token's opcode is at most
`OP_16` (`0x60`); `OP_RESERVED` counts, as in Bitcoin Core's `IsPushOnly`. -/
def Token.isPushOnly (bytes : List UInt8) : Bool :=
  match Token.tokenize bytes with
  | some toks => toks.all (·.opcode.toNat ≤ 0x60)
  | none => false

end BtcVerified.Script

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- On a nonempty script, push-only means the first token reads, its opcode is
at most `OP_16`, and the rest is push-only. -/
theorem isPushOnly_cons (op : UInt8) (tail : List UInt8) :
    Token.isPushOnly (op :: tail) = match Token.read op tail with
      | none => false
      | some (_, rest) => decide (op.toNat ≤ 0x60) && Token.isPushOnly rest := by
  unfold Token.isPushOnly
  rw [Token.tokenize_cons]
  cases h : Token.read op tail with
  | none => rfl
  | some p =>
    obtain ⟨t, rest⟩ := p
    have hop := (Token.read_consumes h).1
    cases ht : Token.tokenize rest <;> simp [ht, hop]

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
`2 ^ 31` bytes, `IsPushOnlyScript(bs)` returns `Token.isPushOnly` of the
script. -/
theorem wpIsPushOnlyScript (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (sl : GoSlice)
    (bs : List w8) (hlen : bs.length < 2 ^ 31) :
    {{ (isOpcodeTable tbl ∗ sl ↦*□ bs : IProp GF) }}
      (App (Val txscript.v2.IsPushOnlyScript.impl) (Val #sl))
    {{ RET #(Token.isPushOnly (bs.map UInt8.ofBitVec)); True }} := by
  wp_start as ⟨#Htbl, #Hsl⟩
  wp_auto
  wp_apply wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := ownTokenizer_init tokenizer_ptr tbl sl bs (W16 0) err0 Herr0 hlen
    $$ [$Htbl $Hsl $tokenizer]
  ihave IH : iprop(∃ st : TokenizerState,
      "Htok" ∷ ownTokenizer tokenizer_ptr st ∗
      "%Hinv" ∷ ⌜st.script = bs ∧ st.failed = false ∧
        Token.isPushOnly (bs.map UInt8.ofBitVec) = Token.isPushOnly st.rest⌝) $$ [Htok]
  · iexists _
    iframe
    ipureintro
    refine ⟨rfl, by simp [TokenizerState.init], ?_⟩
    simp [TokenizerState.init, TokenizerState.rest, TokenizerState.remaining]
  wp_for IH
  obtain ⟨Hscript, hf, Hpush⟩ := Hinv
  have hw := wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases next_cases st with ⟨hf', hn⟩ | ⟨-, hr, hn⟩ | ⟨-, op, tail, tok, hr, hread, h1, hf2, hs2,
      -, hlast, -⟩ |
      ⟨-, op, tail, hr, hread, hn⟩
  · rw [hf] at hf'; cases hf'
  · -- The whole script was read, every opcode a push: `Err` is nil.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    cleanup_bool_decide
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    have : err = interface.nil := Herr.mpr hf
    subst this
    wp_auto
    rw [Hpush, hr, show Token.isPushOnly [] = true by simp [Token.isPushOnly, Token.tokenize]]
    iapply HΦ
    ipureintro; trivial
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_true]
    wp_auto
    wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
    have h96 : uint.Z (W8 96) = 96 := rfl
    have hop : uint.Z op.toBitVec = op.toNat := by simp [uint.Z]
    simp only [h96, hop]
    wp_if_destruct
    · -- A non-push opcode: false.
      wp_for_post
      rw [Hpush, hr, isPushOnly_cons, hread]
      simp only [show decide (op.toNat ≤ 0x60) = false by simp; omega, Bool.false_and]
      iapply HΦ
      ipureintro; trivial
    · wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
      rw [Hpush, hr, isPushOnly_cons, hread]
      simp only [show decide (op.toNat ≤ 0x60) = true by simp; omega, Bool.true_and]
  · -- A truncated push: `Err` is set.
    rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    wp_apply wpErr _ _ $$ [$Htok] as %err ⟨Htok, %Herr⟩
    have hne : err ≠ interface.nil := fun h => by simp at Herr; exact Herr h
    cases err
    · wp_auto
      rw [Hpush, hr, isPushOnly_cons, hread]
      iapply HΦ
      ipureintro; trivial
    · exact absurd rfl hne

end

end Perennial.TxscriptTokenizer
