import BtcLean.Script.Interpreter.FindAndDelete
import Txscript.Engine.Loop.RuleBounds
import Txscript.Tokenizer.Iterate
import Mathlib.Logic.Relation

/-!
  # Token boundaries of the script code

  Pure facts about where the script code signatures commit to (the script
  from the byte after the last executed code separator) starts, for the
  signature handlers' preconditions.

  `ReadStep x y` says that `y` is what `Token.read` leaves after reading one
  token from `x`; `Reaches x y` (its reflexive-transitive closure) says that
  `y` is the suffix of `x` after some whole tokens. A suffix reached from a
  script that tokenizes to its end tokenizes too (`tokenize_of_reaches`).

  `CodeInv ctx rest s` relates the remaining bytes `rest` of `Interpreter.run`
  to the code separator of `s`: `rest` and the script code are reached from
  the whole script, and `rest` from the script code. It holds at the start
  (`CodeInv.initial`) and every successful rule step on the next token of
  `rest` preserves it (`CodeInv.step`).

  Consequences for the signature handlers:

  * signature removal (`findAndDelete` of the canonical push of a signature
    of at most `0xffff` bytes) keeps a tokenizing script tokenizing
    (`tokenize_findAndDelete`, `pushEncoding_token`);
  * a script code from which an opcode other than `OP_0` and `OP_DATA_20`
    is reached is not of the P2WPKH program shape `00 14 <20 bytes>`
    (`not_p2wpkhShape_of_reaches`).

  Checked claims:
  * `readStep_suffix`, `reaches_suffix`: reached bytes are suffixes.
  * `tokenize_of_readStep`, `tokenize_of_reaches`: reached suffixes of a
    tokenizing script tokenize.
  * `CodeInv.initial`, `CodeInv.step`: the invariant above.
  * `Token.read_truncate`, `Token.read_replace`: a read depends only on the
    bytes it consumes.
  * `tokenize_dropRepeatedPrefix`, `tokenize_findAndDeleteFrom`,
    `tokenize_findAndDelete`: deleting a pattern that is one whole token
    keeps a tokenizing script tokenizing.
  * `pushEncoding_token`: the canonical push of at most `0xffff` bytes is
    one whole token.
  * `tokenize_foldl_findAndDelete`: removing such pushes one after the other
    keeps a tokenizing script tokenizing and does not lengthen it.
  * `reaches_p2wpkhShape`, `not_p2wpkhShape_of_reaches`: the statements
    above.
-/

namespace Perennial.TxscriptEngine
open BtcLean.Script
open BtcLean.Script.Interpreter
open BtcLean.Serialize

/-- `y` is what `Token.read` leaves after one token of `x`. -/
def ReadStep (x y : List UInt8) : Prop :=
  ∃ (op : UInt8) (tail : List UInt8) (t : Token),
    x = op :: tail ∧ Token.read op tail = some (t, y)

/-- `y` is the suffix of `x` after some whole tokens. -/
abbrev Reaches : List UInt8 → List UInt8 → Prop := Relation.ReflTransGen ReadStep

/-- What one read leaves is a suffix of the bytes read. -/
theorem readStep_suffix {x y : List UInt8} (h : ReadStep x y) : y <:+ x := by
  obtain ⟨op, tail, t, rfl, hr⟩ := h
  rw [(Token.read_consumes hr).2.2.1]
  exact List.drop_suffix _ _

/-- Reached bytes are suffixes. -/
theorem reaches_suffix {x y : List UInt8} (h : Reaches x y) : y <:+ x := by
  induction h with
  | refl => exact List.suffix_refl _
  | tail _ hs ih => exact (readStep_suffix hs).trans ih

/-- What one read leaves of a tokenizing script tokenizes. -/
theorem tokenize_of_readStep {x y : List UInt8} (ht : (Token.tokenize x).isSome)
    (h : ReadStep x y) : (Token.tokenize y).isSome := by
  obtain ⟨op, tail, t, rfl, hr⟩ := h
  rw [Token.tokenize_cons, hr] at ht
  simpa using ht

/-- Every suffix reached from a tokenizing script tokenizes. -/
theorem tokenize_of_reaches {x y : List UInt8} (ht : (Token.tokenize x).isSome)
    (h : Reaches x y) : (Token.tokenize y).isSome := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact tokenize_of_readStep ih hs

/-- The run-level invariant relating the remaining bytes to the code
separator (module header). -/
def CodeInv (ctx : Context) (rest : List UInt8) (s : ExecState) : Prop :=
  Reaches ctx.script rest ∧ Reaches ctx.script (ctx.script.drop (codeSepEnd s)) ∧
    Reaches (ctx.script.drop (codeSepEnd s)) rest

/-- At the start of a script, with no code separator executed, `CodeInv`
holds of the whole script. -/
theorem CodeInv.initial (ctx : Context) {s : ExecState} (hs : s.codeSeparator = none) :
    CodeInv ctx ctx.script s := by
  have h0 : codeSepEnd s = 0 := by simp [codeSepEnd, hs]
  rw [CodeInv, h0, List.drop_zero]
  exact ⟨.refl, .refl, .refl⟩

/-- A successful rule step on the next token of the remaining bytes preserves
`CodeInv`, for the bytes after that token. -/
theorem CodeInv.step {ctx : Context} {op : UInt8} {tail after : List UInt8} {tok : Token}
    {s s' : ExecState} (h : CodeInv ctx (op :: tail) s)
    (hr : Token.read op tail = some (tok, after))
    (hs : Interpreter.step ctx tok (ctx.script.length - after.length) s = .ok s') :
    CodeInv ctx after s' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hrs : ReadStep (op :: tail) after := ⟨op, tail, tok, rfl, hr⟩
  have hcs : codeSepEnd s' = codeSepEnd s ∨ codeSepEnd s' = ctx.script.length - after.length := by
    unfold Interpreter.step at hs
    cases hd : dispatch ctx tok (ctx.script.length - after.length) s with
    | error e => simp [hd, bind, Except.bind] at hs
    | ok s1 =>
      have hc := (dispatch_bound hd).2.2.1
      simp only [hd, bind, Except.bind] at hs
      unfold checkStackSize at hs
      split at hs
      · cases hs
      · cases hs; exact hc
  have hsuf : after <:+ ctx.script := (reaches_suffix (h1.tail hrs))
  refine ⟨h1.tail hrs, ?_, ?_⟩
  · rcases hcs with hcs | hcs <;> rw [hcs]
    · exact h2
    · rw [← List.suffix_iff_eq_drop.mp hsuf]; exact h1.tail hrs
  · rcases hcs with hcs | hcs <;> rw [hcs]
    · exact h3.tail hrs
    · rw [← List.suffix_iff_eq_drop.mp hsuf]

/-- A read that leaves `r` of `p ++ r` reads the same token from `p` alone,
leaving nothing. -/
theorem Token.read_truncate {op : UInt8} {p r : List UInt8} {t : Token}
    (h : Token.read op (p ++ r) = some (t, r)) : Token.read op p = some (t, []) := by
  unfold Token.read at h ⊢
  cases hf : decodeBitVecLE (Token.lengthFieldSize op) (p ++ r) with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨field, body⟩ := pair
    have input := decodeBitVecLE_canonical _ _ _ _ hf
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    generalize hn : (Token.directPushLength op).getD field.toNat = n at h ⊢
    by_cases hlen : (body.take n).length = n
    · rw [ite_eq_left hlen] at h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      have hbody : body = body.take n ++ r := by rw [← hrest, List.take_append_drop]
      have hp : p = encodeBitVecLE _ field ++ body.take n := by
        rw [hbody, ← List.append_assoc] at input
        exact List.append_cancel_right input
      rw [hp, decodeBitVecLE_encodeBitVecLE]
      simp only [Option.bind_some, hn, List.take_take, Nat.min_self, hlen, ↓reduceIte,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [← hlen, List.drop_take]
      simp
    · rw [ite_eq_right hlen] at h
      cases h

/-- A read that leaves `r` of `p ++ r` leaves `r'` of `p ++ r'`, with the
same token. -/
theorem Token.read_replace {op : UInt8} {p r r' : List UInt8} {t : Token}
    (h : Token.read op (p ++ r) = some (t, r)) : Token.read op (p ++ r') = some (t, r') := by
  have := Interpreter.Token.read_append (extra := r') (Token.read_truncate h)
  simpa using this

/-- Dropping the leading copies of a pattern that is one whole token keeps a
tokenizing script tokenizing. -/
theorem tokenize_dropRepeatedPrefix {pattern : List UInt8}
    (hp : ∃ (q : UInt8) (qs : List UInt8) (t : Token), pattern = q :: qs ∧
      Token.read q qs = some (t, []))
    (bytes : List UInt8) (ht : (Token.tokenize bytes).isSome) :
    (Token.tokenize (dropRepeatedPrefix pattern bytes)).isSome := by
  obtain ⟨q, qs, t, rfl, hq⟩ := hp
  induction bytes using dropRepeatedPrefix.induct (q :: qs) with
  | case1 bytes h ih =>
    rw [dropRepeatedPrefix, dite_eq_left h]
    apply ih
    obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.mp h.2
    have hd : bytes.drop (q :: qs).length = rest := by
      rw [← hrest, List.drop_left]
    rw [hd]
    rw [← hrest, List.cons_append, Token.tokenize_cons,
      Interpreter.Token.read_append (extra := rest) hq] at ht
    simpa using ht
  | case2 bytes h =>
    rw [dropRepeatedPrefix, dite_eq_right h]
    exact ht

/-- Token-aligned deletion of a pattern that is one whole token keeps a
tokenizing script tokenizing. -/
theorem tokenize_findAndDeleteFrom {pattern : List UInt8}
    (hp : ∃ (q : UInt8) (qs : List UInt8) (t : Token), pattern = q :: qs ∧
      Token.read q qs = some (t, []))
    (bytes : List UInt8) (ht : (Token.tokenize bytes).isSome) :
    (Token.tokenize (findAndDeleteFrom pattern bytes)).isSome := by
  induction h : bytes.length using Nat.strongRecOn generalizing bytes with
  | _ n ih =>
    have hd := tokenize_dropRepeatedPrefix hp bytes ht
    have hdl := dropRepeatedPrefix_length_le pattern bytes
    rw [findAndDeleteFrom]
    split
    · simp [Token.tokenize]
    · rename_i op tail hdrop
      rw [hdrop] at hd hdl
      split
      · rename_i hread
        rw [Token.tokenize_cons, hread] at hd
        simp at hd
      · rename_i t rest hread
        have hprog := Token.read_progress hread
        have hrt : (Token.tokenize rest).isSome := by
          rw [Token.tokenize_cons, hread] at hd
          simpa using hd
        have ihr := ih rest.length (by simp only [List.length_cons] at hprog hdl; omega) rest
          hrt rfl
        have hsuf : rest <:+ tail := by
          have := (Token.read_consumes hread).2.1
          exact (List.suffix_append _ _).trans (this ▸ List.drop_suffix _ _)
        have htail : tail = tail.take (tail.length - rest.length) ++ rest := by
          conv_lhs => rw [← List.take_append_drop (tail.length - rest.length) tail]
          rw [← List.suffix_iff_eq_drop.mp hsuf]
        have htake : (op :: tail).take ((op :: tail).length - rest.length) =
            op :: tail.take (tail.length - rest.length) := by
          have hle : rest.length ≤ tail.length := hsuf.length_le
          rw [show (op :: tail).length - rest.length = (tail.length - rest.length) + 1 by
            simp only [List.length_cons]; omega]
          rfl
        rw [htake, List.cons_append, Token.tokenize_cons]
        have hread' : Token.read op (tail.take (tail.length - rest.length) ++ rest) =
            some (t, rest) := by rw [← htail]; exact hread
        rw [Token.read_replace hread']
        simpa using ihr

/-- Deleting a pattern that is one whole token keeps a tokenizing script
tokenizing. -/
theorem tokenize_findAndDelete {script pattern : List UInt8}
    (hp : ∃ (q : UInt8) (qs : List UInt8) (t : Token), pattern = q :: qs ∧
      Token.read q qs = some (t, []))
    (ht : (Token.tokenize script).isSome) :
    (Token.tokenize (findAndDelete script pattern)).isSome := by
  unfold findAndDelete
  split
  · exact ht
  · exact tokenize_findAndDeleteFrom hp script ht

/-- The canonical push of at most `0xffff` bytes is one whole token. -/
theorem pushEncoding_token {data : List UInt8} (hlen : data.length ≤ 0xffff) :
    ∃ (q : UInt8) (qs : List UInt8) (t : Token), pushEncoding data = q :: qs ∧
      Token.read q qs = some (t, []) := by
  unfold pushEncoding
  by_cases h1 : data.length < 0x4c
  · simp only [h1, ↓reduceIte]
    refine ⟨_, _, ⟨UInt8.ofNat data.length, data⟩, rfl, ?_⟩
    have hop : (UInt8.ofNat data.length).toNat = data.length := by simp; omega
    have hfield : Token.lengthFieldSize (UInt8.ofNat data.length) = 0 := by
      have ne (x : UInt8) (hx : 75 < x.toNat) : UInt8.ofNat data.length ≠ x := by
        intro h; rw [← h, hop] at hx; omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)]
    obtain ⟨v, hv⟩ := decodeBitVecLE_of_le_length
      (Token.lengthFieldSize (UInt8.ofNat data.length)) data (by rw [hfield]; omega)
    unfold Token.read
    rw [hv]
    simp [hfield, Token.directPushLength, hop, show data.length ≤ 75 by omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : data.length ≤ 0xff
    · simp only [h2, ↓reduceIte]
      refine ⟨_, _, ⟨0x4c, data⟩, rfl, ?_⟩
      have hv : (0#0 ++ (UInt8.ofNat data.length).toBitVec).toNat = data.length := by
        rw [BitVec.toNat_append]; simp; omega
      simp [Token.read, Token.lengthFieldSize, decodeBitVecLE, decodeByte,
        Token.directPushLength, hv]
    · simp only [h2, hlen, ↓reduceIte]
      refine ⟨_, _, ⟨0x4d, data⟩, rfl, ?_⟩
      have hv : (0#0 ++ (UInt8.ofNat (data.length / 256)).toBitVec ++
          (UInt8.ofNat data.length).toBitVec).toNat = data.length := by
        have hlo : (UInt8.ofNat data.length).toNat = data.length % 256 := by simp
        have hhi : (UInt8.ofNat (data.length / 256)).toNat = data.length / 256 % 256 := by
          simp
        rw [BitVec.toNat_append, BitVec.toNat_append]
        simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec, hlo, hhi]
        rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
        simp [Nat.shiftLeft_eq]
        omega
      simp [Token.read, Token.lengthFieldSize, decodeBitVecLE, decodeByte,
        Token.directPushLength, hv]

/-- Removing the canonical pushes of signatures of at most `0xffff` bytes one
after the other keeps a tokenizing script tokenizing and does not lengthen
it. -/
theorem tokenize_foldl_findAndDelete {sigs : List (List UInt8)}
    (hs : ∀ x ∈ sigs, x.length ≤ 0xffff) {code : List UInt8}
    (ht : (Token.tokenize code).isSome) :
    (Token.tokenize (sigs.foldl (fun c sig => findAndDelete c (pushEncoding sig)) code)).isSome ∧
      (sigs.foldl (fun c sig => findAndDelete c (pushEncoding sig)) code).length ≤
        code.length := by
  induction sigs generalizing code with
  | nil => exact ⟨ht, le_refl _⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (fun y hy => hs y (by simp [hy]))
      (tokenize_findAndDelete (pushEncoding_token (hs x (by simp))) ht)
    exact ⟨h1, h2.trans (findAndDelete_length_le _ _)⟩

/-- From bytes of the P2WPKH program shape (22 bytes, `0x00` then `0x14`),
only the bytes themselves, the bytes after `OP_0`, and the empty suffix are
reached. -/
theorem reaches_p2wpkhShape {b r : List UInt8} (hl : b.length = 22) (h0 : b[0]? = some 0)
    (h1 : b[1]? = some 0x14) (h : Reaches b r) : r = b ∨ r = b.drop 1 ∨ r = [] := by
  obtain ⟨x, y, prog, rfl⟩ : ∃ x y prog, b = x :: y :: prog := by
    match b, hl with
    | x :: y :: prog, _ => exact ⟨x, y, prog, rfl⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h0 h1
  subst h0 h1
  have hprog : prog.length = 20 := by simp only [List.length_cons] at hl; omega
  have hr0 : Token.read 0 (0x14 :: prog) = some (⟨0, []⟩, 0x14 :: prog) := by
    simp [Token.read, Token.lengthFieldSize, decodeBitVecLE, Token.directPushLength]
  have hr1 : Token.read 0x14 prog = some (⟨0x14, prog⟩, []) := by
    simp [Token.read, Token.lengthFieldSize, decodeBitVecLE, Token.directPushLength, hprog,
      List.take_of_length_le (show prog.length ≤ 20 by omega)]
  have step0 : ∀ z, ReadStep (0 :: 0x14 :: prog) z → z = 0x14 :: prog := by
    rintro z ⟨op, tail, t, he, hr⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hr0, Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.2.symm
  have step1 : ∀ z, ReadStep (0x14 :: prog) z → z = [] := by
    rintro z ⟨op, tail, t, he, hr⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.2.symm
  have step2 : ∀ z, ¬ ReadStep [] z := by
    rintro z ⟨op, tail, t, he, -⟩
    cases he
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, h'⟩
  · exact Or.inl rfl
  rw [step0 c hc] at h'
  rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨d, hd, h''⟩
  · exact Or.inr (Or.inl rfl)
  rw [step1 d hd] at h''
  rcases Relation.ReflTransGen.cases_head h'' with rfl | ⟨e, he, -⟩
  · exact Or.inr (Or.inr rfl)
  exact absurd he (step2 e)

/-- Bytes from which an opcode other than `OP_0` and `OP_DATA_20` is reached
are not of the P2WPKH program shape. -/
theorem not_p2wpkhShape_of_reaches {b tail : List UInt8} {op : UInt8}
    (h : Reaches b (op :: tail)) (hop : op ≠ 0 ∧ op ≠ 0x14) :
    ¬ (b.length = 22 ∧ b[0]? = some 0 ∧ b[1]? = some 0x14) := by
  rintro ⟨hl, h0, h1⟩
  rcases reaches_p2wpkhShape hl h0 h1 h with he | he | he
  · rw [← he] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    exact hop.1 h0
  · have : b[1]? = (b.drop 1)[0]? := by simp
    rw [this, ← he] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    exact hop.2 h1
  · cases he

end Perennial.TxscriptEngine
