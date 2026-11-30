import Txscript.Tokenizer.PushOnly
import BtcVerified.Script.Spend.VerifyScript
import BtcVerified.Script.Interpreter.Skip
import BtcVerified.Script.Spend.Properties

/-!
  # The script-template tests of `NewEngine`, as Lean functions

  `NewEngine` and `buildWitnessProgram` recognise scripts with helpers of
  `standard.go` and `script.go`. This module transcribes the ones whose
  bodies the snapshot does not translate (`standard.go`) as Lean functions
  over bytes, following the Go source of fork commit `520cb47` line by line,
  and proves each equal to the Lean rule's test.

  * `goIsScriptHash` is `isScriptHashScript` (`extractScriptHash(s) != nil`:
    `len(s) == 23 && s[0] == OP_HASH160 && s[1] == OP_DATA_20 &&
    s[22] == OP_EQUAL`).
  * `goWitnessProgramInfo` is `extractWitnessProgramInfo`: a script of 4 to
    42 bytes whose first token is a small integer (`IsSmallInt`), whose
    second token is a canonical push (`isCanonicalPush`), and which then ends.
    The version is `AsSmallInt` of the first opcode, the program the second
    token's data.
  * `goIsAnnexed` is `isAnnexedWitness`: at least two elements, the last
    non-empty and starting with `TaprootAnnexTag` (`0x50`).
  * `goPayToPubKeyHash` is the script `payToPubKeyHashScript(h)` builds for a
    20-byte hash: `OP_DUP OP_HASH160 OP_DATA_20 <h> OP_EQUALVERIFY
    OP_CHECKSIG`.
  * `goCanonicalPush` is the script `NewScriptBuilder().AddData(d).Script()`
    builds for data of 2 to 75 bytes: the length byte, then the data.

  Checked claims:
  * `goIsScriptHash_eq`: `goIsScriptHash` is the rule's `isPayToScriptHash`.
  * `goWitnessProgramInfo_eq`: `goWitnessProgramInfo` is the rule's
    `witnessProgram?`.
  * `goIsAnnexed_eq`: `goIsAnnexed` holds exactly when the rule's
    `Taproot.annex?` finds an annex, and then the annex is the last element.
  * `goPayToPubKeyHash_eq`: for a 20-byte program, `goPayToPubKeyHash` is the
    rule's `payToWitnessKeyHashScript`.
  * `goCanonicalPush_eq`: for data of at most 75 bytes, `goCanonicalPush` is
    the rule's `pushEncoding`.
  * `isPushOnly_eq_token`: the tokenizer client's `Token.isPushOnly` is the
    rule's `isPushOnly`.
  * `read_of_le_75`, `read_zero`, `read_of_goIsSmallInt`: how `Token.read`
    reads a direct push and a small integer.
-/

namespace Perennial
namespace TxscriptEngine
namespace Setup

open _root_.BtcVerified.Script

/-- `IsSmallInt(op)`: `OP_0`, or `OP_1` (`0x51`) through `OP_16` (`0x60`). -/
def goIsSmallInt (op : UInt8) : Bool :=
  decide (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60))

/-- `AsSmallInt(op)`: `0` for `OP_0`, otherwise the opcode minus
`OP_1 - 1`. -/
def goAsSmallInt (op : UInt8) : Nat :=
  if op = 0 then 0 else op.toNat - 0x50

/-- `isCanonicalPush(op, data)`: false for a one-byte direct push of a value
at most 16, and for a `PUSHDATA1`, `PUSHDATA2` or `PUSHDATA4` of data short
enough for a smaller push; true otherwise (including every opcode above
`OP_16`). -/
def goIsCanonicalPush (op : UInt8) (data : List UInt8) : Bool :=
  if 0x60 < op.toNat then true
  else if op.toNat < 0x4c ∧ 0 < op.toNat ∧ data.length = 1 ∧
      (data.head?.getD 0).toNat ≤ 16 then false
  else if op = 0x4c ∧ data.length < 0x4c then false
  else if op = 0x4d ∧ data.length ≤ 0xff then false
  else if op = 0x4e ∧ data.length ≤ 0xffff then false
  else true

/-- `extractWitnessProgramInfo(s)`: the version and program of a 4 to 42 byte
script whose first token is a small integer and whose second and last token
is a canonical push. -/
def goWitnessProgramInfo (bs : List UInt8) : Option (Nat × List UInt8) :=
  if bs.length < 4 ∨ 42 < bs.length then none else
  match bs with
  | [] => none
  | op :: tail =>
    match Token.read op tail with
    | some (_, op2 :: tail2) =>
      if goIsSmallInt op then
        match Token.read op2 tail2 with
        | some (t2, []) =>
          if goIsCanonicalPush op2 t2.data then some (goAsSmallInt op, t2.data) else none
        | _ => none
      else none
    | _ => none

/-- `isScriptHashScript(s)`: 23 bytes, `OP_HASH160 OP_DATA_20 … OP_EQUAL`. -/
def goIsScriptHash (bs : List UInt8) : Bool :=
  bs.length == 23 && bs[0]? == some 0xa9 && bs[1]? == some 0x14 && bs[22]? == some 0x87

/-- `isAnnexedWitness(w)`: at least two elements, the last one non-empty and
starting with `0x50`. -/
def goIsAnnexed (witness : List (List UInt8)) : Bool :=
  2 ≤ witness.length &&
    match witness.getLast? with
    | some (b :: _) => b = 0x50
    | _ => false

/-- The script `payToPubKeyHashScript(h)` builds for a 20-byte hash `h`. -/
def goPayToPubKeyHash (hash : List UInt8) : List UInt8 :=
  [0x76, 0xa9, 0x14] ++ hash ++ [0x88, 0xac]

/-- The script `NewScriptBuilder().AddData(d).Script()` builds for data of 2
to 75 bytes: the direct-push length byte, then the data. -/
def goCanonicalPush (data : List UInt8) : List UInt8 :=
  UInt8.ofNat data.length :: data

/-- `goIsScriptHash` is the rule's `isPayToScriptHash`. -/
theorem goIsScriptHash_eq (bs : List UInt8) : goIsScriptHash bs = isPayToScriptHash bs := by
  rfl

/-- `goPayToPubKeyHash` of a 20-byte program is the rule's
`payToWitnessKeyHashScript` of it. -/
theorem goPayToPubKeyHash_eq {program : List UInt8} (h : program.length = 20) :
    goPayToPubKeyHash program = payToWitnessKeyHashScript program := by
  simp [goPayToPubKeyHash, payToWitnessKeyHashScript, pushEncoding, h]

/-- For data of at most 75 bytes, `goCanonicalPush` is the rule's
`pushEncoding`. -/
theorem goCanonicalPush_eq {data : List UInt8} (h : data.length ≤ 75) :
    goCanonicalPush data = pushEncoding data := by
  simp [goCanonicalPush, pushEncoding, show data.length < 0x4c by omega]

/-- `goIsAnnexed` holds of a witness exactly when the rule's `Taproot.annex?`
finds an annex; the annex found is then the last element. -/
theorem goIsAnnexed_eq (witness : List (List UInt8)) :
    goIsAnnexed witness = (Taproot.annex? witness).isSome := by
  unfold goIsAnnexed Taproot.annex?
  by_cases h : 2 ≤ witness.length
  · simp only [h, decide_true, Bool.true_and, ite_true]
    rcases witness.getLast? with _ | ⟨_ | ⟨b, rest⟩⟩
    · rfl
    · rfl
    · by_cases hb : b = Taproot.annexTag
      · simp [hb, Taproot.annexTag]
      · simp [hb, show ¬ b = 0x50 from hb]
  · simp [h]

/-- A direct-push opcode (at most `75`) reads the next `op` bytes as its data
when there are that many, and fails otherwise. -/
theorem read_of_le_75 {op : UInt8} (h : op.toNat ≤ 75) (bytes : List UInt8) :
    Token.read op bytes = if op.toNat ≤ bytes.length then
      some (⟨op, bytes.take op.toNat⟩, bytes.drop op.toNat) else none := by
  have hfield : Token.lengthFieldSize op = 0 := by
    have outside (x : UInt8) (hx : 75 < x.toNat) : op ≠ x := by
      rintro rfl
      omega
    simp [Token.lengthFieldSize, outside 0x4c (by decide), outside 0x4d (by decide),
      outside 0x4e (by decide)]
  have field : _root_.BtcVerified.Serialize.decodeBitVecLE (Token.lengthFieldSize op) bytes =
      some (0, bytes) := by
    rw [hfield]
    rfl
  by_cases hle : op.toNat ≤ bytes.length
  · unfold Token.read
    rw [field]
    simp [Token.directPushLength, h, hle]
  · unfold Token.read
    rw [field]
    simp [Token.directPushLength, h, hle]

/-- `OP_0` reads as a token with no data and consumes nothing else. -/
theorem read_zero (bytes : List UInt8) : Token.read 0 bytes = some (⟨0, []⟩, bytes) := by
  rw [read_of_le_75 (by decide)]
  simp

/-- A small-integer opcode reads as a token with no data and consumes nothing
else. -/
theorem read_of_goIsSmallInt {op : UInt8} (h : goIsSmallInt op = true) (bytes : List UInt8) :
    Token.read op bytes = some (⟨op, []⟩, bytes) := by
  simp only [goIsSmallInt, decide_eq_true_eq] at h
  rcases h with rfl | ⟨hlo, -⟩
  · exact read_zero bytes
  · exact Interpreter.Token.read_of_lt (by omega) bytes

/-- `goWitnessProgramInfo` is the rule's `witnessProgram?`. -/
theorem goWitnessProgramInfo_eq (bs : List UInt8) :
    goWitnessProgramInfo bs = witnessProgram? bs := by
  unfold goWitnessProgramInfo
  by_cases hlen : bs.length < 4 ∨ 42 < bs.length
  · rw [ite_eq_left hlen]
    rcases bs with _ | ⟨op, _ | ⟨size, program⟩⟩
    · rfl
    · rfl
    · simp only [witnessProgram?]
      rw [ite_eq_right (by omega)]
  rw [ite_eq_right hlen]
  rcases bs with _ | ⟨op, _ | ⟨size, program⟩⟩
  · simp at hlen
  · simp at hlen
  simp only [List.length_cons] at hlen
  dsimp only
  by_cases hsmall : goIsSmallInt op = true
  · rw [read_of_goIsSmallInt hsmall]
    simp only [hsmall, ite_true]
    have hop : op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) := by
      simpa [goIsSmallInt] using hsmall
    by_cases hlean : size.toNat + 2 = (op :: size :: program).length
    · simp only [List.length_cons] at hlean
      have hsz : size = UInt8.ofNat program.length := by
        apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_ofNat']
        omega
      have hread := read_directPush (data := program) (by omega)
      rw [← hsz] at hread
      rw [hread]
      have hcanon : goIsCanonicalPush size program = true := by
        unfold goIsCanonicalPush
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have h4c : size ≠ 0x4c := by rintro rfl; simp at hlean; omega
        have h4d : size ≠ 0x4d := by rintro rfl; simp at hlean; omega
        have h4e : size ≠ 0x4e := by rintro rfl; simp at hlean; omega
        simp [h4c, h4d, h4e]
      simp only [hcanon, ite_true, witnessProgram?, List.length_cons]
      rw [ite_eq_left ⟨by omega, by omega, hop, by omega⟩]
      rfl
    · have hnone : witnessProgram? (op :: size :: program) = none := by
        simp only [witnessProgram?]
        rw [ite_eq_right (by tauto)]
      rw [hnone]
      rcases hr : Token.read size program with _ | ⟨t2, _ | ⟨b, rest⟩⟩
      · rfl
      · simp only
        have hc := Token.read_consumes hr
        simp only [Token.byteSize, List.length_nil, Nat.add_zero, List.length_cons] at hc
        obtain ⟨hto, -, -, hsum⟩ := hc
        by_cases h75 : size.toNat ≤ 75
        · rw [read_of_le_75 h75] at hr
          split_ifs at hr with hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, hdrop⟩ := hr
          have : program.length ≤ size.toNat := by
            have := congrArg List.length hdrop
            simp at this
            omega
          exact absurd (by simp; omega) hlean
        · by_cases hpd : size = 0x4c ∨ size = 0x4d ∨ size = 0x4e
          · have hcanon : goIsCanonicalPush size t2.data = false := by
              unfold goIsCanonicalPush
              rcases hpd with rfl | rfl | rfl <;>
                simp [Token.lengthFieldSize] at hsum <;> simp <;> omega
            simp [hcanon]
          · rw [Interpreter.Token.read_of_lt (by
              have : size.toNat ≠ 0x4c ∧ size.toNat ≠ 0x4d ∧ size.toNat ≠ 0x4e := by
                refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> apply hpd <;>
                  simp [← UInt8.toNat_inj, hx]
              omega)] at hr
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, hp⟩ := hr
            subst hp
            simp at hlen
      · rfl
  · have hop : ¬ (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) := by
      simpa [goIsSmallInt] using hsmall
    have hnone : witnessProgram? (op :: size :: program) = none := by
      simp only [witnessProgram?]
      rw [ite_eq_right (by tauto)]
    rw [hnone]
    rcases Token.read op (size :: program) with _ | ⟨t, _ | ⟨op2, tail2⟩⟩
    · rfl
    · rfl
    · simp only [Bool.not_eq_true] at hsmall
      simp only [hsmall, Bool.false_eq_true, ite_false]

/-- The rule's `isPushOnly` is the tokenizer client's `Token.isPushOnly`. -/
theorem isPushOnly_eq_token (bytes : List UInt8) :
    isPushOnly bytes = Token.isPushOnly bytes := by
  induction bytes using isPushOnly.induct with
  | case1 => simp [isPushOnly, Token.isPushOnly, Token.tokenize]
  | case2 op tail h =>
    rw [isPushOnly, TxscriptTokenizer.isPushOnly_cons]
    split <;> simp_all
  | case3 op tail tok rest h ih =>
    rw [isPushOnly, TxscriptTokenizer.isPushOnly_cons]
    split
    · simp_all
    · simp_all

end Setup
end TxscriptEngine
end Perennial
