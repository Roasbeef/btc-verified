import Txscript.Tokenizer.OpSuccess

/-!
  # `countSigOpsV0` computes the legacy signature-operation count

  `countSigOpsV0` (`txscript/script.go:338`) tokenizes a version-0 script and
  adds, per token, one for `OP_CHECKSIG(VERIFY)` and, for
  `OP_CHECKMULTISIG(VERIFY)`, the key count of a preceding `OP_1`..`OP_16`
  when counting precisely and 20 otherwise; it stops at the first truncated
  push and returns the total. `Token.sigOpCount` is the same rule in Lean
  (Bitcoin Core's `GetSigOpCount`), with `OP_INVALIDOPCODE` as the opcode
  before the first. The Go total is an `int`; the triple returns the word of
  the Lean count, which is exact (the count is at most 20 per script byte, so
  far below `2 ^ 63`), and needs no bound because word addition of words of
  naturals is the word of the sum.

  Checked claims:
  * `AsSmallInt` of `OP_1`..`OP_16` returns its value.
  * `countSigOpsV0(script, precise)` returns `Token.sigOpCount precise` of the
    script.
-/

namespace BtcVerified.Script

/-- The signature operations one opcode counts, given the opcode before it:
one for `OP_CHECKSIG(VERIFY)`; for `OP_CHECKMULTISIG(VERIFY)` the key count of
a preceding `OP_1`..`OP_16` when counting precisely, and 20 otherwise. -/
def Token.sigOpWeight (precise : Bool) (prev op : UInt8) : Nat :=
  if op.toNat = 0xac ∨ op.toNat = 0xad then 1
  else if op.toNat = 0xae ∨ op.toNat = 0xaf then
    (if precise ∧ 0x51 ≤ prev.toNat ∧ prev.toNat ≤ 0x60 then prev.toNat - 0x50 else 20)
  else 0

/-- Bitcoin Core's legacy signature-operation count (`GetSigOpCount`), from a
running total `acc` and the previous opcode `prev`: the weights of the tokens
read before the first truncated push. -/
def Token.sigOpsFrom (precise : Bool) (prev : UInt8) (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | op :: tail =>
    match _h : Token.read op tail with
    | none => acc
    | some (_, rest) => Token.sigOpsFrom precise op (acc + Token.sigOpWeight precise prev op) rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

/-- The signature-operation count of a script, starting after `OP_INVALIDOPCODE`. -/
def Token.sigOpCount (precise : Bool) (bytes : List UInt8) : Nat :=
  Token.sigOpsFrom precise 0xff 0 bytes

/-- On a nonempty script the count reads one token, adds its weight and
continues with it as the previous opcode; a failed read ends the count. -/
theorem Token.sigOpsFrom_cons (precise : Bool) (prev : UInt8) (acc : Nat) (op : UInt8)
    (tail : List UInt8) :
    Token.sigOpsFrom precise prev acc (op :: tail) = match Token.read op tail with
      | none => acc
      | some (_, rest) => Token.sigOpsFrom precise op (acc +
          Token.sigOpWeight precise prev op) rest := by
  rw [Token.sigOpsFrom]
  split <;> simp_all

end BtcVerified.Script

namespace Perennial.TxscriptTokenizer
open BtcVerified.Script
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

/-- Machine-word addition of words built from integers is the word of the sum. -/
theorem W64_add (a b : Int) : W64 a + W64 b = W64 (a + b) := by simp [W64, BitVec.ofInt_add]

/-- One token of the count: its weight joins the total and it becomes the
previous opcode. -/
theorem sigOpsFrom_step (precise : Bool) (prev : UInt8) (n : Nat) (op : UInt8)
    (tail rest : List UInt8) (tok : Token) (h : Token.read op tail = some (tok, rest)) :
    Token.sigOpsFrom precise prev n (op :: tail) =
      Token.sigOpsFrom precise op (n + Token.sigOpWeight precise prev op) rest := by
  rw [Token.sigOpsFrom_cons, h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.opcode.TypeAssumptions] [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [SliceInt32Semantics] [SliceInt32LowSemantics]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]

/-- For an opcode from `OP_1` to `OP_16`, `AsSmallInt` returns its small-integer
value, the byte minus `0x50`. -/
theorem wpAsSmallInt (op : w8) (h : 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) :
    {{ (True : IProp GF) }}
      (App (Val #(functions txscript.v2.AsSmallInt [])) (Val #op))
    {{ RET #(W64 ((op.toNat : Int) - 0x50)); True }} := by
  wp_start as Ht
  wp_auto
  wp_if_destruct
  · exfalso; simp at h
  · have : W64 (uint.Z (op - W8 80)) = W64 ((op.toNat : Int) - 0x50) := by
      congr 1
      simp only [uint.Z, W8, BitVec.toNat_sub]
      simp; omega
    rw [this]
    iapply HΦ $$ Ht

/-- Given the fork's opcode table and a read-only script `bs` shorter than
`2 ^ 31` bytes, `countSigOpsV0(bs, precise)` returns the word of
`Token.sigOpCount precise` of the script. -/
theorem wpCountSigOpsV0 (le16 : LittleEndianUint16Spec (GF := GF))
    (le32 : LittleEndianUint32Spec (GF := GF)) (tbl : Loc) (sl : GoSlice)
    (bs : List w8) (hlen : bs.length < 2 ^ 31) (precise : Bool) :
    {{ (isOpcodeTable tbl ∗ sl ↦*□ bs : IProp GF) }}
      (App (App (Val txscript.v2.countSigOpsV0.impl) (Val #sl)) (Val #precise))
    {{ RET #(W64 (Token.sigOpCount precise (bs.map UInt8.ofBitVec) : Int)); True }} := by
  wp_start as ⟨#Htbl, #Hsl⟩
  wp_auto
  wp_apply wpMakeScriptTokenizer as %err0 %Herr0
  ihave Htok := ownTokenizer_init tokenizer_ptr tbl sl bs (W16 0) err0 Herr0 hlen
    $$ [$Htbl $Hsl $tokenizer]
  ihave IH : iprop(∃ (st : TokenizerState) (n : Nat) (prev : w8),
      "Htok" ∷ ownTokenizer tokenizer_ptr st ∗
      "numSigOps" ∷ numSigOps_ptr ↦ W64 (n : Int) ∗
      "prevOp" ∷ prevOp_ptr ↦ prev ∗
      "%Hinv" ∷ ⌜st.script = bs ∧ st.failed = false ∧
        Token.sigOpCount precise (bs.map UInt8.ofBitVec) =
          Token.sigOpsFrom precise (UInt8.ofBitVec prev) n st.rest⌝) $$ [Htok numSigOps prevOp]
  · iexists _, 0, _
    iframe
    ipureintro
    refine ⟨rfl, by simp [TokenizerState.init], ?_⟩
    simp [TokenizerState.init, TokenizerState.rest, TokenizerState.remaining, Token.sigOpCount]
  wp_for IH
  obtain ⟨Hscript, hf, Hcount⟩ := Hinv
  have hw := wpNext (GF := GF) le16 le32 tokenizer_ptr st
  rcases next_cases st with ⟨hf', hn⟩ | ⟨-, hr, hn⟩ | ⟨-, op, tail, tok, hr, hread, h1, hf2, hs2,
      -, hlast, -⟩ |
      ⟨-, op, tail, hr, hread, hn⟩
  · rw [hf] at hf'; cases hf'
  · rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    rw [Hcount, hr, show Token.sigOpsFrom precise (UInt8.ofBitVec prev) n [] = n by
      rw [Token.sigOpsFrom]]
    iapply HΦ
    ipureintro; trivial
  · rw [h1] at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_true]
    wp_auto
    wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
    simp only [txscript.v2.OP_CHECKSIG, txscript.v2.OP_CHECKMULTISIG,
      txscript.v2.OP_CHECKMULTISIGVERIFY, txscript.v2.OP_1, txscript.v2.OP_16,
      txscript.v2.MaxPubKeysPerMultiSig]
    have hbn : ∀ k : Nat, k < 256 → (op.toBitVec = W8 (k : Int) ↔ op.toNat = k) := by
      intro k hk
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp [W8] at this; simp [this]; omega
      · intro h; apply BitVec.eq_of_toNat_eq; simp [W8, ← h]
    have hw1 : W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) := by rw [W64_add]; push_cast; rfl
    have hw20 : W64 (n : Int) + W64 20 = W64 ((n + 20 : Nat) : Int) :=
        by rw [W64_add]; push_cast; rfl
    wp_if_destruct
    · have hv := (hbn 173 (by norm_num)).mp Hif
      have HW : Token.sigOpWeight precise (UInt8.ofBitVec prev) op = 1 := by
        simp [Token.sigOpWeight, hv]
      rw [hw1]
      wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
      wp_for_post
      iframe
      iexists _, _, op.toBitVec
      iframe
      ipureintro
      refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
      rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
    have hn173 : op.toNat ≠ 173 := fun h => Hif ((hbn 173 (by norm_num)).mpr h)
    wp_if_destruct
    · have hv := (hbn 172 (by norm_num)).mp Hif
      have HW : Token.sigOpWeight precise (UInt8.ofBitVec prev) op = 1 := by
        simp [Token.sigOpWeight, hv]
      rw [hw1]
      wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
      wp_for_post
      iframe
      iexists _, _, op.toBitVec
      iframe
      ipureintro
      refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
      rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
    have hn172 : op.toNat ≠ 172 := fun h => Hif ((hbn 172 (by norm_num)).mpr h)
    wp_if_destruct
    · have hv := (hbn 175 (by norm_num)).mp Hif
      have h81 : uint.Z (W8 81) = 81 := rfl
      have h96 : uint.Z (W8 96) = 96 := rfl
      have hp : uint.Z prev = prev.toNat := by simp [uint.Z]
      cases precise
      · -- Not precise: the maximum key count.
        have HW : Token.sigOpWeight false (UInt8.ofBitVec prev) op = 20 := by
          simp [Token.sigOpWeight, hv]
        wp_auto
        rw [hw20]
        wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
        wp_for_post
        iframe
        iexists _, _, op.toBitVec
        iframe
        ipureintro
        refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
        rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
      · wp_auto
        wp_if_destruct
        · wp_if_destruct
          · -- A small integer before it gives the key count.
            have hrange : 0x51 ≤ prev.toNat ∧ prev.toNat ≤ 0x60 := ⟨by omega, by omega⟩
            have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = prev.toNat - 0x50 := by
              simp [Token.sigOpWeight, hv]; omega
            wp_apply wpAsSmallInt prev hrange
            rw [W64_add, show (n : Int) + ((prev.toNat : Int) - 0x50) =
              ((n + (prev.toNat - 0x50) : Nat) : Int) by omega]
            wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
            wp_for_post
            iframe
            iexists _, _, op.toBitVec
            iframe
            ipureintro
            refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
            rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
          · have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = 20 := by
              simp [Token.sigOpWeight, hv]; omega
            rw [hw20]
            wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
            wp_for_post
            iframe
            iexists _, _, op.toBitVec
            iframe
            ipureintro
            refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
            rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
        · have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = 20 := by
            simp [Token.sigOpWeight, hv]; omega
          rw [hw20]
          wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
          wp_for_post
          iframe
          iexists _, _, op.toBitVec
          iframe
          ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
          rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
    have hn175 : op.toNat ≠ 175 := fun h => Hif ((hbn 175 (by norm_num)).mpr h)
    wp_if_destruct
    · have hv := (hbn 174 (by norm_num)).mp Hif
      have h81 : uint.Z (W8 81) = 81 := rfl
      have h96 : uint.Z (W8 96) = 96 := rfl
      have hp : uint.Z prev = prev.toNat := by simp [uint.Z]
      cases precise
      · -- Not precise: the maximum key count.
        have HW : Token.sigOpWeight false (UInt8.ofBitVec prev) op = 20 := by
          simp [Token.sigOpWeight, hv]
        wp_auto
        rw [hw20]
        wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
        wp_for_post
        iframe
        iexists _, _, op.toBitVec
        iframe
        ipureintro
        refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
        rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
      · wp_auto
        wp_if_destruct
        · wp_if_destruct
          · -- A small integer before it gives the key count.
            have hrange : 0x51 ≤ prev.toNat ∧ prev.toNat ≤ 0x60 := ⟨by omega, by omega⟩
            have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = prev.toNat - 0x50 := by
              simp [Token.sigOpWeight, hv]; omega
            wp_apply wpAsSmallInt prev hrange
            rw [W64_add, show (n : Int) + ((prev.toNat : Int) - 0x50) =
              ((n + (prev.toNat - 0x50) : Nat) : Int) by omega]
            wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
            wp_for_post
            iframe
            iexists _, _, op.toBitVec
            iframe
            ipureintro
            refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
            rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
          · have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = 20 := by
              simp [Token.sigOpWeight, hv]; omega
            rw [hw20]
            wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
            wp_for_post
            iframe
            iexists _, _, op.toBitVec
            iframe
            ipureintro
            refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
            rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
        · have HW : Token.sigOpWeight true (UInt8.ofBitVec prev) op = 20 := by
            simp [Token.sigOpWeight, hv]; omega
          rw [hw20]
          wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
          wp_for_post
          iframe
          iexists _, _, op.toBitVec
          iframe
          ipureintro
          refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
          rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
    -- Not a signature operation.
    have hn174 : op.toNat ≠ 174 := fun h => Hif ((hbn 174 (by norm_num)).mpr h)
    have HW : Token.sigOpWeight precise (UInt8.ofBitVec prev) op = 0 := by
      unfold Token.sigOpWeight
      simp only [show ¬ (op.toNat = 0xac ∨ op.toNat = 0xad) by omega,
        show ¬ (op.toNat = 0xae ∨ op.toNat = 0xaf) by omega, ↓reduceIte]
    rw [show W64 (n : Int) = W64 ((n + 0 : Nat) : Int) by simp]
    wp_apply wpOpcode _ _ _ _ hlast $$ [$Htok] as Htok
    wp_for_post
    iframe
    iexists _, _, op.toBitVec
    iframe
    ipureintro
    refine ⟨by rw [hs2, Hscript], hf2, ?_⟩
    rw [Hcount, hr, sigOpsFrom_step _ _ _ _ _ _ _ hread, UInt8.ofBitVec_toBitVec, HW]
  · rw [hn] at hw
    dsimp only at hw
    wp_apply hw $$ [$Htok] as Htok
    rw [if_decide_false_eq_true, if_decide_false_eq_false]
    wp_auto
    rw [Hcount, hr, Token.sigOpsFrom_cons, hread]
    iapply HΦ
    ipureintro; trivial

end

end Perennial.TxscriptTokenizer
