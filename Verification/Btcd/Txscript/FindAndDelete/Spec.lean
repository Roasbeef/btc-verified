import BtcVerified.Script.Interpreter.FindAndDelete
import Txscript.Tokenizer.Table
import Txscript.Crypto.Contracts

/-!
  # The Lean `FindAndDelete` restated over the fork's indices

  The fork's `findAndDelete` (`txscript/findanddelete.go`) walks the script
  with two integer indices, `pc` and `pc2`, and asks `scriptOpEnd(script, pc)`
  for the end of the token at `pc`. The Lean rule
  (`BtcVerified/Script/Interpreter/FindAndDelete.lean`) is a recursion on the
  unconsumed suffix. This module restates the rule at a suffix `S.drop pc`:

  * `opEnd S pc` is the offset just past the token at `pc` that `Token.read`
    returns, or `none` where the suffix is empty or the read fails; the
    `opEnd_*` lemmas compute it by the opcode byte, branch for branch as
    `scriptOpEnd` does;
  * `afterDrop P d` is what `findAndDeleteFrom` does once the repetitions of
    the pattern have been dropped, and `findAndDeleteFrom_eq_afterDrop`
    splits the rule into the two phases;
  * `afterDrop_drop` gives the second phase at `S.drop pc` in terms of
    `opEnd`, which is the shape of one iteration of the Go loop.

  Checked claims:
  * `dropRepeatedPrefix_of_isPrefixOf`, `dropRepeatedPrefix_of_not_isPrefixOf`:
    one more copy is dropped when the pattern is a prefix, none otherwise.
  * `findAndDeleteFrom_eq_afterDrop`: the rule drops the repetitions, then
    copies one token and recurses.
  * `afterDrop_drop`: at the suffix after `pc`, the second phase keeps the
    suffix when `opEnd` fails and copies the token up to `opEnd` otherwise.
  * `opEnd_of_length_le`, `opEnd_of_gt`, `opEnd_of_direct`, `opEnd_of_pushData`:
    `opEnd` computed by the opcode byte.
  * `opEnd_bounds`: a token ends strictly after it starts and within the script.
  * `isPrefixOf_drop_iff`: the pattern is a prefix of the suffix exactly when
    enough bytes remain and the window of the pattern's length equals it.
  * `findAndDelete_eq_self_of_length_eq`: deletion that keeps the length keeps
    the script.
-/

namespace Perennial.TxscriptFindAndDelete

open BtcVerified.Script BtcVerified.Serialize TxscriptCrypto

/-- One more copy of a nonempty pattern is dropped when it is a prefix. -/
theorem dropRepeatedPrefix_of_isPrefixOf (P b : List UInt8) (hP : P ≠ [])
    (h : P.isPrefixOf b = true) :
    dropRepeatedPrefix P b = dropRepeatedPrefix P (b.drop P.length) := by
  rw [dropRepeatedPrefix, dite_eq_left_of_eq_true (eq_true ⟨hP, h⟩)]

/-- Nothing is dropped when the pattern is not a prefix. -/
theorem dropRepeatedPrefix_of_not_isPrefixOf (P b : List UInt8)
    (h : P.isPrefixOf b = false) : dropRepeatedPrefix P b = b := by
  rw [dropRepeatedPrefix, dite_eq_right_of_eq_false (eq_false (by simp [h]))]

/-- `findAndDeleteFrom` once the repetitions of the pattern are dropped: on
nothing, nothing; on a token that fails to read, the bytes unchanged;
otherwise the token followed by the recursion after it. -/
def afterDrop (P : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | op :: tail =>
    match Token.read op tail with
    | none => op :: tail
    | some (_, rest) =>
      (op :: tail).take ((op :: tail).length - rest.length) ++ findAndDeleteFrom P rest

/-- The rule drops the repetitions of the pattern, then copies one token and
recurses: `findAndDeleteFrom P b` is `afterDrop P` of what
`dropRepeatedPrefix P b` leaves. -/
theorem findAndDeleteFrom_eq_afterDrop (P b : List UInt8) :
    findAndDeleteFrom P b = afterDrop P (dropRepeatedPrefix P b) := by
  rw [findAndDeleteFrom]
  split
  · rename_i h; rw [h]; rfl
  · rename_i op tail h
    rw [h]
    split
    · rename_i hr; simp [afterDrop, hr]
    · rename_i t rest hr; simp [afterDrop, hr]

/-- The offset just past the token at `pc` that `Token.read` reads, or `none`
when nothing is left at `pc` or the read fails. -/
def opEnd (S : List UInt8) (pc : Nat) : Option Nat :=
  match S.drop pc with
  | [] => none
  | op :: tail => (Token.read op tail).map fun r => S.length - r.2.length

/-- A token ends strictly after it starts and within the script, and the bytes
after it are the script's suffix there. -/
theorem opEnd_spec {S : List UInt8} {pc k : Nat} (h : opEnd S pc = some k) :
    pc < k ∧ k ≤ S.length ∧ ∃ op tail t,
      S.drop pc = op :: tail ∧ Token.read op tail = some (t, S.drop k) := by
  unfold opEnd at h
  split at h
  · cases h
  · rename_i op tail hd
    cases hr : Token.read op tail with
    | none => rw [hr] at h; cases h
    | some r =>
      obtain ⟨t, rest⟩ := r
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨-, -, hdrop, hsize⟩ := Token.read_consumes hr
      have hlen : (S.drop pc).length = S.length - pc := List.length_drop
      rw [hd] at hlen
      simp only [List.length_cons] at hlen hsize
      have hpos : 1 ≤ t.byteSize := by unfold Token.byteSize; omega
      have hrest : rest = S.drop k := by
        rw [hdrop, ← hd, List.drop_drop]
        congr 1
        omega
      refine ⟨by omega, by omega, op, tail, t, hd, ?_⟩
      rw [hr, hrest]

/-- A token ends strictly after it starts and within the script. -/
theorem opEnd_bounds {S : List UInt8} {pc k : Nat} (h : opEnd S pc = some k) :
    pc < k ∧ k ≤ S.length :=
  ⟨(opEnd_spec h).1, (opEnd_spec h).2.1⟩

/-- At the suffix after `pc`, the second phase of the rule keeps the suffix
when no token ends there, and otherwise copies the bytes up to the token's end
and recurses after it. -/
theorem afterDrop_drop (P S : List UInt8) (pc : Nat) :
    afterDrop P (S.drop pc) = match opEnd S pc with
      | none => S.drop pc
      | some k => (S.drop pc).take (k - pc) ++ findAndDeleteFrom P (S.drop k) := by
  cases ho : opEnd S pc with
  | none =>
    unfold opEnd at ho
    split at ho
    · rename_i hd; rw [hd]; rfl
    · rename_i op tail hd
      rw [hd]
      cases hr : Token.read op tail with
      | none => simp [afterDrop, hr]
      | some r => rw [hr] at ho; cases ho
  | some k =>
    obtain ⟨hlt, hle, op, tail, t, hd, hr⟩ := opEnd_spec ho
    have hlen : (S.drop pc).length = S.length - pc := List.length_drop
    simp only [hd, afterDrop, hr, List.length_drop]
    rw [hd] at hlen
    rw [hlen]
    congr 2
    omega

/-- With nothing left at `pc`, no token ends there. -/
theorem opEnd_of_length_le (S : List UInt8) (pc : Nat) (h : S.length ≤ pc) :
    opEnd S pc = none := by
  simp [opEnd, List.drop_eq_nil_of_le h]

/-- The suffix at an in-range `pc`, in Go bytes. -/
theorem toU8_drop_cons (S : List w8) (pc : Nat) (b : w8) (hb : S[pc]? = some b) :
    (toU8 S).drop pc = UInt8.ofBitVec b :: toU8 (S.drop (pc + 1)) := by
  have hlt : pc < S.length := (List.getElem?_eq_some_iff.mp hb).1
  rw [← List.map_drop, List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hb).2]
  rfl

/-- An opcode above `OP_PUSHDATA4` is a token of one byte. -/
theorem opEnd_of_gt (S : List w8) (pc : Nat) (b : w8) (hb : S[pc]? = some b)
    (hgt : 0x4e < b.toNat) : opEnd (toU8 S) pc = some (pc + 1) := by
  have hlt : pc < S.length := (List.getElem?_eq_some_iff.mp hb).1
  have hf : Token.lengthFieldSize (UInt8.ofBitVec b) = 0 := by
    have ne : ∀ x : UInt8, x.toNat ≤ 0x4e → UInt8.ofBitVec b ≠ x := fun x hx e => by
      rw [← e, UInt8.toNat_ofBitVec] at hx; omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have hd : Token.directPushLength (UInt8.ofBitVec b) = none := by
    simp only [Token.directPushLength, UInt8.toNat_ofBitVec]
    split_ifs <;> first | rfl | omega
  unfold opEnd
  rw [toU8_drop_cons S pc b hb]
  dsimp only
  rw [TxscriptTokenizer.read_eq_of_lengthFieldSize _ _ _ hf]
  simp [decodeBitVecLE, hd]
  omega

/-- An opcode below `OP_PUSHDATA1` pushes the next `b` bytes: the token ends
`b` bytes after the opcode, or there is none when fewer remain. -/
theorem opEnd_of_direct (S : List w8) (pc : Nat) (b : w8) (hb : S[pc]? = some b)
    (hlt76 : b.toNat < 0x4c) :
    opEnd (toU8 S) pc =
      if S.length - (pc + 1) < b.toNat then none else some (pc + 1 + b.toNat) := by
  have hlt : pc < S.length := (List.getElem?_eq_some_iff.mp hb).1
  have hf : Token.lengthFieldSize (UInt8.ofBitVec b) = 0 := by
    have ne : ∀ x : UInt8, 0x4c ≤ x.toNat → UInt8.ofBitVec b ≠ x := fun x hx e => by
      rw [← e, UInt8.toNat_ofBitVec] at hx; omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have hd : Token.directPushLength (UInt8.ofBitVec b) = some b.toNat := by
    simp only [Token.directPushLength, UInt8.toNat_ofBitVec]
    split_ifs <;> first | rfl | omega
  unfold opEnd
  rw [toU8_drop_cons S pc b hb]
  dsimp only
  rw [TxscriptTokenizer.read_eq_of_lengthFieldSize _ _ _ hf]
  simp only [decodeBitVecLE, Option.bind_some, hd, Option.getD_some, List.length_take,
    List.length_map, List.length_drop]
  split_ifs <;> first | rfl | omega | (simp; omega)

/-- An `OP_PUSHDATA` opcode whose length field is `k > 0` bytes: there is no
token when fewer than `k` bytes follow the opcode, or when fewer than the
field's little-endian value `size` follow the field; otherwise the token ends
`size` bytes after the field. -/
theorem opEnd_of_pushData (S : List w8) (pc : Nat) (b : w8) (hb : S[pc]? = some b) (k : Nat)
    (hk : Token.lengthFieldSize (UInt8.ofBitVec b) = k) (hk0 : 0 < k) :
    opEnd (toU8 S) pc =
      if S.length - (pc + 1) < k then none
      else if S.length - (pc + 1 + k) < LittleEndian.combine ((S.drop (pc + 1)).take k) then none
      else some (pc + 1 + k + LittleEndian.combine ((S.drop (pc + 1)).take k)) := by
  have hlt : pc < S.length := (List.getElem?_eq_some_iff.mp hb).1
  have hd : Token.directPushLength (UInt8.ofBitVec b) = none := by
    have : 0x4c ≤ b.toNat := by
      by_contra hc
      have ne : ∀ x : UInt8, 0x4c ≤ x.toNat → UInt8.ofBitVec b ≠ x := fun x hx e => by
        rw [← e, UInt8.toNat_ofBitVec] at hx; omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)] at hk
      omega
    simp only [Token.directPushLength, UInt8.toNat_ofBitVec]
    split_ifs <;> first | rfl | omega
  unfold opEnd
  rw [toU8_drop_cons S pc b hb]
  dsimp only
  rw [TxscriptTokenizer.read_eq_of_lengthFieldSize _ _ _ hk, TxscriptTokenizer.decodeBitVecLE_map]
  have hdl : (S.drop (pc + 1)).length = S.length - (pc + 1) := List.length_drop
  by_cases h1 : S.length - (pc + 1) < k
  · simp only [hdl, h1, ↓reduceIte]; rfl
  · have hc := LittleEndian.combine_bound ((S.drop (pc + 1)).take k)
    have hlen : ((S.drop (pc + 1)).take k).length = k := by simp; omega
    rw [hlen] at hc
    simp only [hdl, h1, ↓reduceIte, Option.bind_some, hd, Option.getD_none, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc]
    generalize LittleEndian.combine ((S.drop (pc + 1)).take k) = size
    simp only [List.length_take, List.length_map, List.length_drop, List.drop_drop]
    split_ifs <;> first | rfl | omega | (simp; omega)


/-- The pattern is a prefix of the suffix at `pc` exactly when at least its
length remains there and the window of that length equals it. -/
theorem isPrefixOf_drop_iff (S pattern : List w8) (pc : Nat) :
    (toU8 pattern).isPrefixOf ((toU8 S).drop pc) = true ↔
      pattern.length ≤ S.length - pc ∧ (S.drop pc).take pattern.length = pattern := by
  rw [List.isPrefixOf_iff_prefix, ← List.map_drop, List.prefix_iff_eq_take]
  simp only [List.length_map, ← List.map_take]
  constructor
  · intro h
    have hl := congrArg List.length h
    have hinj :=
      List.map_injective_iff.mpr (fun _ _ e => by simpa using congrArg UInt8.toBitVec e) h
    simp only [List.length_map, List.length_take, List.length_drop] at hl
    exact ⟨by omega, hinj.symm⟩
  · rintro ⟨-, h⟩
    rw [h]

/-- Dropping repetitions either drops nothing or shortens the bytes. -/
theorem dropRepeatedPrefix_eq_or_lt (P b : List UInt8) :
    dropRepeatedPrefix P b = b ∨ (dropRepeatedPrefix P b).length < b.length := by
  induction b using dropRepeatedPrefix.induct P with
  | case1 bytes h _ =>
    right
    rw [dropRepeatedPrefix, dite_eq_left_of_eq_true (eq_true h)]
    have hl := (List.isPrefixOf_iff_prefix.mp h.2).length_le
    have hp : 0 < P.length := List.length_pos_iff.mpr h.1
    have := dropRepeatedPrefix_length_le P (bytes.drop P.length)
    simp only [List.length_drop] at this
    omega
  | case2 bytes h =>
    left
    rw [dropRepeatedPrefix, dite_eq_right_of_eq_false (eq_false h)]

/-- The second phase never lengthens the bytes. -/
theorem afterDrop_length_le (P d : List UInt8) : (afterDrop P d).length ≤ d.length := by
  cases d with
  | nil => simp [afterDrop]
  | cons op tail =>
    unfold afterDrop
    cases hr : Token.read op tail with
    | none => simp [hr]
    | some r =>
      obtain ⟨t, rest⟩ := r
      have hp := Token.read_progress hr
      have := findAndDeleteFrom_length_le P rest
      simp only [hr, List.length_append, List.length_take, List.length_cons] at hp ⊢
      omega

/-- Token-aligned deletion that keeps the length of the bytes keeps the bytes. -/
theorem findAndDeleteFrom_eq_self_of_length_eq (P b : List UInt8)
    (h : (findAndDeleteFrom P b).length = b.length) : findAndDeleteFrom P b = b := by
  induction hn : b.length using Nat.strongRecOn generalizing b with
  | _ n ih =>
    rw [findAndDeleteFrom_eq_afterDrop] at h ⊢
    rcases dropRepeatedPrefix_eq_or_lt P b with hd | hd
    · rw [hd] at h ⊢
      cases b with
      | nil => rfl
      | cons op tail =>
        unfold afterDrop at h ⊢
        cases hr : Token.read op tail with
        | none => simp only [hr]
        | some r =>
          obtain ⟨t, rest⟩ := r
          simp only [hr] at h ⊢
          obtain ⟨-, -, hdrop, hsize⟩ := Token.read_consumes hr
          have hle := findAndDeleteFrom_length_le P rest
          simp only [List.length_append, List.length_take, List.length_cons] at h hsize hn
          have hFr : (findAndDeleteFrom P rest).length = rest.length := by omega
          have hp := Token.read_progress hr
          simp only [List.length_cons] at hp
          have hrest := ih rest.length (by omega) rest hFr rfl
          rw [hrest, hdrop, show (op :: tail).length - ((op :: tail).drop t.byteSize).length =
            t.byteSize by simp; omega, List.take_append_drop]
    · have := afterDrop_length_le P (dropRepeatedPrefix P b)
      omega

/-- Deletion that keeps the length of the script keeps the script. -/
theorem findAndDelete_eq_self_of_length_eq (script pattern : List UInt8)
    (h : (findAndDelete script pattern).length = script.length) :
    findAndDelete script pattern = script := by
  unfold findAndDelete at h ⊢
  split
  · rfl
  · rename_i hne
    simp only [hne, ↓reduceIte] at h
    exact findAndDeleteFrom_eq_self_of_length_eq _ _ h

end Perennial.TxscriptFindAndDelete
