import Txscript.Engine.Loop.StepOfInv

/-!
  # The rule's run along the tokenizer

  The Go loop reads one token per `Step` with the tokenizer's `Next()`; the
  rule's `Interpreter.run` reads one per iteration with `Token.read`. For a
  tokenizer over the bytes of the rule's script, a successful `next` reads the
  token `run` reads, at the offset `run` passes to `step`, and leaves the
  bytes `run` continues on.

  Checked claims:
  * `run_of_next`: when `next` reads a token, `run` on the tokenizer's
    remaining bytes is `step` on that token followed by `run` on the bytes
    left after it.
  * `remaining_of_done`: a tokenizer that is done after a successful `next`
    has no bytes left.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open TxscriptCrypto (toU8 ofU8)
open TxscriptTokenizer (TokenizerState)
open _root_.BtcVerified.Script (Context ExecState Token)
open _root_.BtcVerified.Script.Interpreter (run step)

namespace TxscriptEngine
namespace Exec

/-- **`run` along the tokenizer.** For a tokenizer over the bytes of the
rule's script, when `next` reads a token, `run` on the remaining bytes is
`step` on that token at the offset after it, followed by `run` on the bytes
left. -/
theorem run_of_next (ctx : Context) (st : TokenizerState) (s : ExecState)
    (hscript : ctx.script = toU8 st.script) (hn : st.next.1 = true) :
    run ctx (toU8 st.remaining) s =
      match step ctx ⟨UInt8.ofBitVec (Setup.lastByteOf st.next.2), toU8 st.next.2.lastData⟩
          st.next.2.offset s with
      | .error e => .error e
      | .ok n => run ctx (toU8 st.next.2.remaining) n := by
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
      have hlen : rest'.length ≤ rest.length := by
        have := hc.2.1
        have h2 : (rest.map UInt8.ofBitVec).drop (Token.lengthFieldSize (UInt8.ofBitVec op)) =
            tok.data ++ rest' := this.symm
        have := congrArg List.length h2
        simp only [List.length_drop, List.length_map, List.length_append] at this
        omega
      have hslen : st.script.length = st.offset + rest.length + 1 := by
        have := congrArg List.length hrem
        simp only [List.length_drop, List.length_cons] at this
        omega
      have hsuffix : toU8 (st.script.drop (st.script.length - rest'.length)) = rest' := by
        have h3 : rest' = (UInt8.ofBitVec op :: rest.map UInt8.ofBitVec).drop tok.byteSize :=
          hc.2.2.1
        have h4 : tok.byteSize + rest'.length = rest.length + 1 := by
          have := hc.2.2.2
          simp only [List.length_cons, List.length_map] at this
          exact this
        have h5 : st.script.length - rest'.length = st.offset + tok.byteSize := by omega
        rw [h5, ← List.drop_drop, hrem]
        rw [h3]
        simp [toU8, List.map_drop]
      have htoU8 : toU8 (op :: rest) = UInt8.ofBitVec op :: rest.map UInt8.ofBitVec := rfl
      rw [htoU8, _root_.BtcVerified.Script.Interpreter.run_cons_of_read s hread]
      have htok : tok = ⟨UInt8.ofBitVec op, toU8 (tok.data.map UInt8.toBitVec)⟩ := by
        obtain ⟨o, d⟩ := tok
        simp only at hc
        simp [hc.1, toU8, List.map_map, Function.comp_def]
      have hoff : ctx.script.length - rest'.length = st.script.length - rest'.length := by
        rw [hscript, TxscriptCrypto.length_toU8]
      simp only [Setup.lastByteOf, TokenizerState.lastData, TokenizerState.remaining,
        Option.map_some, Option.getD_some]
      rw [← htok, hoff, hsuffix]
      cases step ctx tok (st.script.length - rest'.length) s <;> rfl

/-- A tokenizer that is done after a successful `next` has no bytes left. -/
theorem remaining_of_done (st : TokenizerState) (hn : st.next.1 = true)
    (hdone : (st.next.2.failed || decide (st.next.2.script.length ≤ st.next.2.offset)) = true) :
    st.next.2.remaining = [] := by
  have hf : st.next.2.failed = false := by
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
      | some p => simp
  rw [hf, Bool.false_or, decide_eq_true_iff] at hdone
  unfold TokenizerState.remaining
  exact List.drop_eq_nil_of_le hdone

end Exec
end TxscriptEngine
end Perennial
