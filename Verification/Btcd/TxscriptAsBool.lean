import TxscriptGoose
import Perennial.Golang.Theory
import BtcVerified.Script.Bool

/-!
  # btcd's `asBool` computes the Script Boolean value

  The fork's `asBool` scans a stack item from its first byte. The first
  nonzero byte decides the result: it is false only when that byte is the last
  one and equals the sign byte `0x80` (negative zero). A scan that reaches the
  end without a nonzero byte returns false. The Lean rule `castToBool` reads
  the same bytes recursively from the front.

  The proof follows the translated range loop. Its invariant says every byte
  before the loop counter is zero. The counter starts at zero, is guarded by
  the signed comparison with the slice length, and is incremented by one, so
  the measure `(len - i).toNat` strictly decreases on each backedge
  (`BtcVerified.Impl.Btcd.rangeIndex_wellFounded`, which the finality proof
  uses for the same loop shape).

  Checked claims:
  * Zero bytes before a nonzero byte do not change `castToBool`; the nonzero
    byte decides it, false exactly for a final `0x80`.
  * Given ownership of a byte slice holding `bs`, the translated `asBool`
    returns `castToBool` of those bytes and returns the ownership unchanged.
-/

namespace BtcVerified.Script

/-- When every byte before position `i` is zero and the byte at `i` is
nonzero, `castToBool` is false exactly when `i` is the last position and that
byte is `0x80`. -/
theorem castToBool_of_zero_prefix (bytes : List UInt8) (i : Nat) (bound : i < bytes.length)
    (zeros : ∀ j (h : j < i), bytes[j]'(by omega) = 0) (nonzero : bytes[i] ≠ 0) :
    castToBool bytes = !(i + 1 == bytes.length && bytes[i] == 0x80) := by
  induction bytes generalizing i with
  | nil => simp at bound
  | cons byte rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at nonzero
      cases rest with
      | nil => simp [castToBool, nonzero]; rfl
      | cons => simp [castToBool, nonzero]
    | succ i =>
      have head : byte = 0 := zeros 0 (by omega)
      subst head
      rw [castToBool_zero_cons]
      simp only [List.length_cons, List.getElem_cons_succ] at bound nonzero ⊢
      rw [ih i (by omega) (fun j h => zeros (j + 1) (by omega)) nonzero]
      simp

/-- A stack item whose bytes are all zero is false. -/
theorem castToBool_of_all_zero (bytes : List UInt8) (zeros : ∀ byte ∈ bytes, byte = 0) :
    castToBool bytes = false := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    rw [zeros byte (by simp), castToBool_zero_cons]
    exact ih fun b h => zeros b (by simp [h])

/-- For machine bytes whose prefix before position `i` is zero and whose byte
`b` at `i` is nonzero, `castToBool` of the bytes is false exactly when `i` is
the last position and `b` is `0x80`. -/
theorem castToBool_ofBitVec_of_zero_prefix (bytes : List (BitVec 8)) (i : Nat) (b : BitVec 8)
    (zeros : ∀ j, j < i → bytes[j]? = some 0) (at_i : bytes[i]? = some b) (nonzero : b ≠ 0) :
    castToBool (bytes.map UInt8.ofBitVec) = !decide (i + 1 = bytes.length ∧ b = 0x80) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at_i
  have mapped : ∀ j (h : j < (bytes.map UInt8.ofBitVec).length),
      (bytes.map UInt8.ofBitVec)[j] = UInt8.ofBitVec (bytes[j]'(by simpa using h)) := by
    intro j h
    simp
  rw [castToBool_of_zero_prefix _ i (by simpa using bound) (fun j h => by
      rw [mapped]
      have := zeros j h
      rw [List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this]
      rfl)
    (by rw [mapped]; exact fun h => nonzero (congrArg UInt8.toBitVec h))]
  rw [mapped]
  simp only [List.length_map]
  by_cases last : i + 1 = bytes.length
  · by_cases sign : bytes[i] = 0x80
    · simp [last, sign]
    · have : (UInt8.ofBitVec bytes[i] == 0x80) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => sign (congrArg UInt8.toBitVec h)
      rw [decide_eq_false (fun h => sign h.2), this]
      simp
  · simp [last]

end BtcVerified.Script

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

-- `irename` below names an inaccessible Iris hypothesis; the unused-tactic
-- linter cannot see that change and reports it as doing nothing.
set_option linter.unusedTactic false in
/-- Given ownership at any fraction of a byte slice holding `bs`, the
translated `asBool` returns the Script Boolean value `castToBool` of those
bytes and gives the ownership back unchanged. -/
theorem wpAsBool (sl : GoSlice) (bs : List w8) (dq : DFrac) :
    {{ (sl ↦*{dq} bs : IProp GF) }}
      (App (Val txscript.v2.asBool.impl) (Val #sl))
    {{ RET #(_root_.BtcVerified.Script.castToBool (bs.map UInt8.ofBitVec)); sl ↦*{dq} bs }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  -- `i_ptr` is the range counter that `slice.forRange` allocates; `key_ptr`
  -- is the Go variable `i`, which each iteration overwrites with the key.
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  -- Loop invariant: the counter `n` lies in `[0, len]` and every byte before
  -- it is zero. The counter is the termination measure's argument: each
  -- backedge goes from `n < len` to `n + 1`, so `(len - n).toNat` decreases.
  ihave IH : iprop(∃ (n k : w64),
      "i" ∷ i_ptr ↦ n ∗
      "key" ∷ key_ptr ↦ k ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝ ∗
      "%Hzero" ∷ ⌜∀ (j : Nat), j < (sint.Z n).toNat → bs[j]? = some (W8 0)⌝) $$ [i key]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    intro j hj
    simp at hj
  wp_for IH
  wp_if_destruct
  · have Hlt : (sint.Z n).toNat < bs.length := by word
    obtain ⟨b, Hb⟩ : ∃ b, bs[(sint.Z n).toNat]? = some b :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbound : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) bs dq b Hn.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hb
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) bs dq b Hn.1 $$ [Hs] with Hs
    · iframe; ipureintro; exact Hb
    wp_if_destruct
    · -- A zero byte continues the scan with one more zero in the prefix.
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ?_⟩
      intro j hj
      by_cases earlier : j < (sint.Z n).toNat
      · exact Hzero j earlier
      · have : j = (sint.Z n).toNat := by word
        subst this
        exact Hb
    · -- The first nonzero byte decides the result.
      have Hvalue := _root_.BtcVerified.Script.castToBool_ofBitVec_of_zero_prefix bs
        (sint.Z n).toNat b (fun j hj => Hzero j hj) Hb (by simpa using Hif)
      have last_iff : n = sl.len - W64 1 ↔ (sint.Z n).toNat + 1 = bs.length := by
        constructor <;> intro h <;> word
      wp_if_destruct
      · simp only [Hbound, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) bs dq b Hn.1 $$ [Hs] with Hs
        · iframe; ipureintro; exact Hb
        wp_if_destruct
        · wp_for_post
          rw [Hvalue, decide_eq_true ⟨last_iff.mp rfl, by decide⟩, Bool.not_true]
          iapply HΦ $$ Hs
        · wp_for_post
          rw [Hvalue, decide_eq_false (fun h => Hif (h.2.trans (by decide))), Bool.not_false]
          iapply HΦ $$ Hs
      · wp_for_post
        rw [Hvalue, decide_eq_false (fun h => Hif (last_iff.mpr h.1)), Bool.not_false]
        iapply HΦ $$ Hs
  · have Hend : (sint.Z n).toNat = bs.length := by word
    have Hfalse : _root_.BtcVerified.Script.castToBool (bs.map UInt8.ofBitVec) = false := by
      apply _root_.BtcVerified.Script.castToBool_of_all_zero
      intro byte hbyte
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbyte
      rw [List.length_map] at hj
      have := Hzero j (by omega)
      rw [List.getElem?_eq_getElem hj] at this
      simp [Option.some.inj this]
    rw [Hfalse]
    iapply HΦ $$ Hs

end
end Perennial
