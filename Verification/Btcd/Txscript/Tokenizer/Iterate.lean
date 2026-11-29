import Txscript.Tokenizer.Next

/-!
  # Iterating `TokenizerState.next`

  The loop clients of the tokenizer (`checkScriptParses`, `ScriptHasOpSuccess`,
  `IsPushOnlyScript`, ...) call `Next` until it returns false. Their loop
  invariants relate the unconsumed suffix to a fold of `Token.read` over it.
  This module gives the Lean side: `Token.tokenize` reads a whole script as
  tokens (failing at the first truncated push), and `next_cases` splits one
  `next` into its four outcomes, with the new suffix exactly what `Token.read`
  left. `Token.tokenize` terminates by `Token.read_progress`, the measure the
  Go loops decrease (the suffix length); the Go loops themselves are verified
  for partial correctness, as Perennial's `wp_for` is.

  Checked claims:
  * `Token.tokenize` of a nonempty script reads one token and continues on
    what `Token.read` left.
  * One `next` either keeps a failed or exhausted state, consumes one token
    leaving the suffix `Token.read` returns, or sets the sticky error at a
    truncated push.
-/

namespace BtcVerified.Script

/-- Read a whole script as tokens, or `none` at the first truncated push. -/
def Token.tokenize : List UInt8 → Option (List Token)
  | [] => some []
  | op :: tail =>
    match _h : Token.read op tail with
    | none => none
    | some (t, rest) => (Token.tokenize rest).map (t :: ·)
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- On a nonempty script, `tokenize` reads one token and continues on the
rest `Token.read` leaves; it fails when that read fails. -/
theorem Token.tokenize_cons (op : UInt8) (tail : List UInt8) :
    Token.tokenize (op :: tail) = match Token.read op tail with
      | none => none
      | some (t, rest) => (Token.tokenize rest).map (t :: ·) := by
  rw [Token.tokenize]
  split <;> simp_all

end BtcVerified.Script

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script

/-- The tokenizer's unconsumed suffix as Lean bytes. -/
def TokenizerState.rest (st : TokenizerState) : List UInt8 := st.remaining.map UInt8.ofBitVec

/-- One `next` is one of four outcomes: the error is already set and nothing
changes; nothing remains and nothing changes; the suffix is `op :: tail`,
`Token.read` returns `tok` and the new suffix, and `next` returns true with the
error still clear, the script and version kept, `op` and the payload recorded
and the offset advanced by `tok.byteSize`; or the read fails and `next` sets
the error and counts the opcode. -/
theorem next_cases (st : TokenizerState) :
    (st.failed = true ∧ st.next = (false, st)) ∨
    (st.failed = false ∧ st.rest = [] ∧ st.next = (false, st)) ∨
    (st.failed = false ∧ ∃ op tail tok, st.rest = op :: tail ∧
      Token.read op tail = some (tok, st.next.2.rest) ∧ st.next.1 = true ∧
      st.next.2.failed = false ∧ st.next.2.script = st.script ∧ st.next.2.version = st.version ∧
      st.next.2.last = some (op.toBitVec, tok.data.map UInt8.toBitVec) ∧
      st.next.2.offset = st.offset + tok.byteSize) ∨
    (st.failed = false ∧ ∃ op tail, st.rest = op :: tail ∧ Token.read op tail = none ∧
      st.next = (false, { st with position := st.position + 1, failed := true })) := by
  cases hf : st.failed
  · cases hr : st.remaining with
    | nil =>
      right; left
      exact ⟨rfl, by simp [TokenizerState.rest, hr], next_of_remaining_nil st hr⟩
    | cons op rest =>
      cases hread : Token.read (UInt8.ofBitVec op) (rest.map UInt8.ofBitVec) with
      | none =>
        right; right; right
        exact ⟨rfl, _, _, by simp [TokenizerState.rest, hr], hread,
          next_of_cons_none st op rest hf hr hread⟩
      | some p =>
        obtain ⟨tok, rest'⟩ := p
        have hn := next_of_cons_some st op rest tok rest' hf hr hread
        right; right; left
        refine ⟨rfl, UInt8.ofBitVec op, rest.map UInt8.ofBitVec, tok,
          by simp [TokenizerState.rest, hr], ?_, by rw [hn], by rw [hn]; exact hf,
          by rw [hn], by rw [hn], by rw [hn], by rw [hn]⟩
        rw [hread, hn]
        congr 2
        -- the new suffix is what `Token.read` left
        obtain ⟨-, -, hdrop, hsize⟩ := Token.read_consumes hread
        simp only [TokenizerState.rest, TokenizerState.remaining]
        have : (UInt8.ofBitVec op :: rest.map UInt8.ofBitVec) = (st.script.drop st.offset).map
            UInt8.ofBitVec := by
          simp only [TokenizerState.remaining] at hr; rw [hr]; simp
        rw [this, ← List.map_drop, List.drop_drop] at hdrop
        rw [hdrop]
  · left; exact ⟨rfl, next_of_failed st hf⟩

end Perennial.TxscriptTokenizer
