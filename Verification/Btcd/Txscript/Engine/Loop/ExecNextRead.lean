import Txscript.Engine.Loop.ExecRun

/-!
  # The token `next` reads, as the rule reads it

  `read_of_next` states the token the tokenizer's `next` reads as a
  `Token.read` of the remaining bytes: they start with the token's opcode,
  `Token.read` gives the token and leaves the bytes the tokenizer has left,
  and the tokenizer's offset after it is the script length minus those bytes.
  `CodeInv.step` and the opcode facts of `Tame` are stated over that read.

  Checked claims:
  * `read_of_next`: the statement above.
-/

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcVerified.Script (Context ExecState Token)

namespace TxscriptEngine
namespace Exec

/-- **The token `next` reads** (module header). For a tokenizer over the bytes
of the rule's script, when `next` reads a token, the remaining bytes start
with its opcode, `Token.read` of the rest gives the token and leaves the bytes
left after it, and the offset after it is the script length minus those
bytes. -/
theorem read_of_next (ctx : Context) (st : TokenizerState)
    (hscript : ctx.script = toU8 st.script) (hn : st.next.1 = true) :
    ∃ tail, toU8 st.remaining = UInt8.ofBitVec (Setup.lastByteOf st.next.2) :: tail ∧
      Token.read (UInt8.ofBitVec (Setup.lastByteOf st.next.2)) tail =
        some (⟨UInt8.ofBitVec (Setup.lastByteOf st.next.2), toU8 st.next.2.lastData⟩,
          toU8 st.next.2.remaining) ∧
      st.next.2.offset = ctx.script.length - (toU8 st.next.2.remaining).length := by
  unfold TokenizerState.next at hn ⊢
  cases hf : st.failed
  swap
  · simp [hf] at hn
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hn ⊢
  cases hr : st.remaining with
  | nil => simp [hr] at hn
  | cons op rest =>
    simp only [hr] at hn ⊢
    cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
    | none => simp [hread] at hn
    | some p =>
      obtain ⟨tok, rest'⟩ := p
      simp only
      have hc := Token.read_consumes hread
      have hrem : (st.script.drop st.offset) = op :: rest := hr
      have hslen : st.script.length = st.offset + rest.length + 1 := by
        have := congrArg List.length hrem
        simp only [List.length_drop, List.length_cons] at this
        omega
      have h4 : tok.byteSize + rest'.length = rest.length + 1 := by
        have := hc.2.2.2
        simp only [List.length_cons, List.length_map] at this
        exact this
      have hsuffix : toU8 (st.script.drop (st.script.length - rest'.length)) = rest' := by
        have h3 : rest' = (UInt8.ofBitVec op :: rest.map UInt8.ofBitVec).drop tok.byteSize :=
          hc.2.2.1
        have h5 : st.script.length - rest'.length = st.offset + tok.byteSize := by omega
        rw [h5, ← List.drop_drop, hrem]
        rw [h3]
        simp [toU8, List.map_drop]
      have htok : tok = ⟨UInt8.ofBitVec op, toU8 (tok.data.map UInt8.toBitVec)⟩ := by
        obtain ⟨o, d⟩ := tok
        simp only at hc
        simp [hc.1, toU8, List.map_map, Function.comp_def]
      simp only [Setup.lastByteOf, TokenizerState.lastData, TokenizerState.remaining,
        Option.map_some, Option.getD_some]
      refine ⟨rest.map UInt8.ofBitVec, rfl, ?_, ?_⟩
      · rw [hread, hsuffix, ← htok]
      · rw [hsuffix, hscript, TxscriptCrypto.length_toU8]

end Exec
end TxscriptEngine
end Perennial
