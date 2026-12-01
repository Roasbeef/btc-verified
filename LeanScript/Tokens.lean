import BtcLean.Script.Num
import BtcLean.Script.OpSuccess
import BtcLean.Script.Interpreter.Opcode

/-!
  # Script tokens as the compiler emits them

  The compiler emits a list of `Token`s and writes each as its opcode byte
  followed by its payload. Only two token forms are emitted: a direct push
  (opcode `0x00..0x4b` equal to the payload length) and an opcode above
  `OP_PUSHDATA4` with no payload. Both read back as themselves
  (`read_of_tokenIsDirect`), so a compiled script tokenizes to the end.

  `pushNum` pushes a natural number the way MINIMALDATA demands: `OP_0`,
  `OP_1..OP_16`, or a direct push of the minimal `ScriptNum` encoding.

  Checked claims:
  * `read_of_tokenIsDirect`: a direct token reads back from its bytes,
    leaving whatever follows.
  * `scan_encodeTokens`: a list of direct tokens with no `OP_SUCCESSx` opcode
    passes the BIP342 pre-scan.
  * `encodeTokens_length`: the encoded size is the sum of the token sizes.
-/

namespace LeanScript

open BtcLean.Script

/-- A token's bytes: its opcode, then its payload. -/
def encodeToken (t : Token) : List UInt8 := t.opcode :: t.data

/-- A token list's bytes. -/
def encodeTokens (ts : List Token) : List UInt8 := ts.flatMap encodeToken

/-- A token in one of the two forms the compiler emits: a direct push whose
opcode is its payload length (at most 75), or an opcode above
`OP_PUSHDATA4` with no payload. -/
def tokenIsDirect (t : Token) : Bool :=
  (decide (t.opcode.toNat ≤ 75) && t.data.length == t.opcode.toNat) ||
    (decide (0x4e < t.opcode.toNat) && t.data.isEmpty)

/-- A token with no payload. -/
abbrev opToken (byte : UInt8) : Token := ⟨byte, []⟩

/-- A direct push of at most 75 bytes. -/
def pushToken (data : List UInt8) : Token := ⟨UInt8.ofNat data.length, data⟩

/-- Push a natural number minimally: `OP_0`, `OP_1..OP_16`, or a direct push
of its minimal `ScriptNum` encoding. -/
def pushNum (n : Nat) : Token :=
  if n = 0 then opToken 0 else if n ≤ 16 then opToken (UInt8.ofNat (0x50 + n))
  else pushToken (ScriptNum.encode n)

/-- A direct token reads back as itself, leaving the bytes after it. -/
theorem read_of_tokenIsDirect {t : Token} (h : tokenIsDirect t = true) (rest : List UInt8) :
    Token.read t.opcode (t.data ++ rest) = some (t, rest) := by
  obtain ⟨op, data⟩ := t
  simp only [tokenIsDirect, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨hop, hlen⟩ | ⟨hop, rfl⟩
  · have hfield : Token.lengthFieldSize op = 0 := by
      have ne (x : UInt8) (hx : 75 < x.toNat) : op ≠ x := by rintro rfl; omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)]
    have field : BtcLean.Serialize.decodeBitVecLE (Token.lengthFieldSize op) (data ++ rest) =
        some (0, data ++ rest) := by rw [hfield]; rfl
    simp [Token.read, field, Token.directPushLength, ← hlen, show data.length ≤ 75 by omega]
  · have hfield : Token.lengthFieldSize op = 0 := by
      have ne (x : UInt8) (hx : x.toNat ≤ 0x4e) : op ≠ x := by rintro rfl; omega
      simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
        ne 0x4e (by decide)]
    have field : BtcLean.Serialize.decodeBitVecLE (Token.lengthFieldSize op) rest =
        some (0, rest) := by rw [hfield]; rfl
    simp [Token.read, field, Token.directPushLength, show ¬ op.toNat ≤ 75 by omega]

/-- The encoding of a token list is the encoding of its head followed by the
rest. -/
theorem encodeTokens_cons (t : Token) (ts : List Token) :
    encodeTokens (t :: ts) = t.opcode :: (t.data ++ encodeTokens ts) := by
  simp [encodeTokens, encodeToken]

/-- Encoding distributes over concatenation of token lists. -/
theorem encodeTokens_append (ts us : List Token) :
    encodeTokens (ts ++ us) = encodeTokens ts ++ encodeTokens us := by
  simp [encodeTokens]

/-- The encoded length of a token list is the sum of one plus the payload
length of each token. -/
theorem encodeTokens_length (ts : List Token) :
    (encodeTokens ts).length = (ts.map fun t => 1 + t.data.length).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [encodeTokens_cons, ih]; omega

/-- A list of direct tokens with no `OP_SUCCESSx` opcode passes the BIP342
pre-scan: decoding reaches the end of the script without a hit. -/
theorem scan_encodeTokens {ts : List Token}
    (h : ∀ t ∈ ts, tokenIsDirect t = true ∧ isOpSuccess t.opcode = false) :
    OpSuccessScan.scan (encodeTokens ts) = .exhausted := by
  induction ts with
  | nil => simp [encodeTokens, OpSuccessScan.scan]
  | cons t ts ih =>
    obtain ⟨hd, hs⟩ := h t (by simp)
    rw [encodeTokens_cons, OpSuccessScan.scan]
    simp only [hs, Bool.false_eq_true, ite_false]
    split
    · rename_i hr; rw [read_of_tokenIsDirect hd] at hr; cases hr
    · rename_i t' rest hr
      rw [read_of_tokenIsDirect hd] at hr
      cases hr
      exact ih fun u hu => h u (by simp [hu])

/-- Every byte of an encoded direct token list is reached by whole-token
reads: reading the encoding consumes the tokens in order. -/
theorem read_encodeTokens_cons {t : Token} (h : tokenIsDirect t = true) (ts : List Token)
    (rest : List UInt8) :
    Token.read t.opcode (t.data ++ (encodeTokens ts ++ rest)) =
      some (t, encodeTokens ts ++ rest) :=
  read_of_tokenIsDirect h _

/-- `pushNum` emits a direct token. -/
theorem pushNum_isDirect {n : Nat} (h : n < 2 ^ 31) : tokenIsDirect (pushNum n) = true := by
  unfold pushNum
  by_cases h0 : n = 0
  · simp [h0, opToken, tokenIsDirect]
  · by_cases h16 : n ≤ 16
    · simp only [h0, h16, ite_false, ite_true, opToken, tokenIsDirect]
      have : (UInt8.ofNat (0x50 + n)).toNat = 0x50 + n := by
        simp; omega
      simp; omega
    · have hl : (ScriptNum.encode n).length ≤ 4 :=
        ScriptNum.encode_length_le (by simp; omega)
      simp only [h0, h16, ite_false, pushToken, tokenIsDirect]
      have : (UInt8.ofNat (ScriptNum.encode n).length).toNat =
          (ScriptNum.encode n).length := by simp; omega
      simp [this]; omega

end LeanScript
