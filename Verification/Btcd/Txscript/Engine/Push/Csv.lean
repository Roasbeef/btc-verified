import Txscript.Engine.Push.LockTime

/-!
  # `OP_CHECKSEQUENCEVERIFY`

  `opcodeCheckSequenceVerify` (`opcode.go:1113`), in order:

  1. without `ScriptVerifyCheckSequenceVerify` it is `OP_NOP3`: nil, or an
     error when the policy bit `ScriptDiscourageUpgradableNops` is set; the
     theorem assumes that bit clear in this case, as `refines_opcodeNop`
     does;
  2. `PeekByteArray(0)`: an empty stack fails;
  3. `MakeScriptNum(top, verifyMinimalData, 5)`: an operand longer than
     five bytes fails; the theorem assumes the data stack's MINIMALDATA
     flag clear in this case;
  4. a negative operand fails;
  5. the operand's bit 31 (`SequenceLockTimeDisabled`, the `int64` mask
     `2147483648`) set: nil;
  6. `uint32(tx.Version) < 2` fails;
  7. the input's sequence, zero-extended to `int64`, with bit 31 set fails;
  8. `verifyLockTime(txSequence & 0x40FFFF, 0x400000, operand & 0x40FFFF)`:
     after masking with the type flag and the low 16 bits, both on the same
     side of the type flag `1 <<< 22`, the operand not larger.

  The Lean `checkSequenceVerify` (`Interpreter/Step.lean`) does steps 1–5
  itself (the disable bit as `n.toNat.testBit 31`) and asks
  `ctx.checker.checkSequence n` for 6–8; through `LockTimeRep` that is
  `SpendContext.checkSequence` (`Spend/Checker.lean`), the conjunction of
  steps 6, 7 and 8 over the same masks. The `int64` masks are exact on the
  operand range `[0, 2 ^ 39)` and on zero-extended `uint32` values
  (`sint_and_of_nonneg`, `and_bit31_eq_zero_iff`). The stack is left
  unchanged on success.

  Snapshot bodies unfolded: `opcodeCheckSequenceVerify`, `verifyLockTime`
  (`Opcode.lean`), `Engine.hasFlag`; through the stack and number triples
  `stack.PeekByteArray`, `MakeScriptNum`, `checkMinimalDataEncoding`,
  `scriptError`.

  Checked claims:
  * `sint_eq_toNat_of_nonneg`, `sint_and_of_nonneg`,
    `nat_and_two_pow_31_eq_zero`, `and_bit31_eq_zero_iff`: the `int64` mask
    arithmetic on non-negative values is natural-number masking.
  * `refines_opcodeCheckSequenceVerify`: `OP_CHECKSEQUENCEVERIFY` (`0xb2`)
    with the flag on and off, given a `LockTimeRep` of the extras, under the
    cover "the discourage-NOPs bit is clear when the flag is off, and the
    data stack's MINIMALDATA flag is clear when it is on".
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8 ofU8_toU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError SignatureChecker SpendContext)
open _root_.BtcVerified.Script.Interpreter (execute checkSequenceVerify)

namespace TxscriptEngine

/-- A word with a non-negative signed value has its unsigned value. -/
theorem sint_eq_toNat_of_nonneg (x : w64) (hx : 0 ≤ sint.Z x) : sint.Z x = (x.toNat : Int) := by
  simp only [sint.Z] at *
  rw [BitVec.toInt_eq_toNat_cond] at *
  split_ifs at * <;> omega

/-- Masking a word with a non-negative signed value by a non-negative mask
below `2 ^ 63` is the natural-number mask of its value. -/
theorem sint_and_of_nonneg (x : w64) (m : Int) (hm0 : 0 ≤ m) (hm : m < 2 ^ 63)
    (hx : 0 ≤ sint.Z x) :
    sint.Z (x &&& W64 m) = (((sint.Z x).toNat &&& m.toNat : Nat) : Int) := by
  have h1 := sint_eq_toNat_of_nonneg x hx
  have hW : (W64 m).toNat = m.toNat := by
    simp only [W64, BitVec.toNat_ofInt]; omega
  have hand : (x &&& W64 m).toNat = x.toNat &&& m.toNat := by rw [BitVec.toNat_and, hW]
  have hle : x.toNat &&& m.toNat ≤ m.toNat := Nat.and_le_right
  have hsx : (sint.Z x).toNat = x.toNat := by omega
  have hmn : m.toNat < 2 ^ 63 := by omega
  rw [hsx]
  simp only [sint.Z]
  rw [BitVec.toInt_eq_toNat_cond, hand]
  split_ifs <;> omega

/-- A natural number masked by `2 ^ 31` is zero exactly when bit 31 is
clear. -/
theorem nat_and_two_pow_31_eq_zero (a : Nat) : a &&& 2 ^ 31 = 0 ↔ a.testBit 31 = false := by
  constructor
  · intro h
    have := congrArg (fun x => x.testBit 31) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit,
      Bool.and_true] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 31 = i
    · subst hi; simp only [h, Bool.false_and]
    · simp only [hi, decide_false, Bool.and_false]

/-- A word with a non-negative signed value masked by `2 ^ 31` is zero exactly
when bit 31 of its value is clear. -/
theorem and_bit31_eq_zero_iff (x : w64) (hx : 0 ≤ sint.Z x) :
    x &&& W64 2147483648 = W64 0 ↔ (sint.Z x).toNat.testBit 31 = false := by
  have h := sint_and_of_nonneg x 2147483648 (by norm_num) (by norm_num) hx
  rw [show (2147483648 : Int).toNat = 2147483648 from rfl] at h
  rw [← nat_and_two_pow_31_eq_zero, show (2 : Nat) ^ 31 = 2147483648 from rfl]
  constructor
  · intro he
    rw [he] at h
    have h0 : sint.Z (W64 0) = 0 := rfl
    omega
  · intro he
    rw [he] at h
    apply BitVec.eq_of_toInt_eq
    change sint.Z _ = sint.Z _
    rw [h]; rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions] [wire.v2.TxIn.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.verifyLockTime [] txscript.v2.verifyLockTime.impl]

/-- `opcodeCheckSequenceVerify` refines `OP_CHECKSEQUENCEVERIFY` (`0xb2`) for
every flag word, given a lock-time view of the extras, when the
discourage-NOPs bit is clear if the flag is off and the data stack's minimal
flag is clear if the flag is on. -/
theorem refines_opcodeCheckSequenceVerify
    [FuncUnfold txscript.v2.opcodeCheckSequenceVerify []
      txscript.v2.opcodeCheckSequenceVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) (L : LockTimeRep X) :
    HandlerRefines I X
      (fun F _ => (hasFlagBit F.mode.flags flagCheckSequenceVerify = false →
          hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false) ∧
        (hasFlagBit F.mode.flags flagCheckSequenceVerify = true →
          F.mode.dstackMinimal = false))
      txscript.v2.opcodeCheckSequenceVerify (· = W8 0xb2) := by
  intro vm opp dataSl F ctx s value name data hcov hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xb2)) = .checkSequenceVerify by decide]
  simp only [execute]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_lockTimeView I X L vm F ctx s $$ Heng with ⟨Heng, #Hview, %Hlink⟩
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hm⟩
  wp_auto
  simp only [txscript.v2.ScriptVerifyCheckSequenceVerify]
  wp_apply wpHasFlag vm F.mode.flags (W32 16) $$ [$Hf] as Hf
  have hflag : ctx.flags.checkSequenceVerify = hasFlagBit F.mode.flags (W32 16) := by
    rw [Hrel.flags]; rfl
  unfold checkSequenceVerify
  rw [hflag]
  cases hc : hasFlagBit F.mode.flags (W32 16)
  · -- The flag is off: `OP_NOP3`.
    wp_auto
    simp only [txscript.v2.ScriptDiscourageUpgradableNops]
    wp_apply wpHasFlag vm F.mode.flags (W32 4) $$ [$Hf] as Hf
    rw [show hasFlagBit F.mode.flags (W32 4) = false from hcov.1 hc]
    wp_auto
    iapply HΦ
    simp only [Bool.not_false, ↓reduceIte]
    rw [handlerPost_ok]
    isplitr
    · ipureintro; rfl
    · iapply Hclose; iframe
  · have hmin : F.mode.dstackMinimal = false := hcov.2 hc
    wp_auto
    ispecialize Hclose $$ [Hf Hm]
    · iframe
    icases ownEngine_dstack I X vm F ctx s $$ Hclose with ⟨Hd, -, Hclose⟩
    unfold ownDStack
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    wp_apply wpPeekByteArray (dstackRef vm) F.mode.dstackMinimal (s.stack.map ofU8) (W32 0)
      (by simp only [List.length_map]; have := hpre.small; omega) $$ [$Hd] as %so %err ⟨Hd, Hpost⟩
    rcases hst : s.stack with _ | ⟨top, rest⟩
    · simp only [List.map_nil, stackItem, show sint.Z (W32 0) = 0 from rfl, le_refl, ↓reduceIte,
        List.getElem?_nil]
      icases Hpost with %Hpost
      obtain ⟨rfl, rfl⟩ := Hpost
      simp only [stackError]
      wp_auto
      iapply HΦ
      rw [handlerPost_error]
      isplitr
      · ipureintro; exact stackError_ne_nil _
      · iexists { s with stack := [] }
        iapply Hclose; iExactEq Hd; rfl
    · simp only [List.map_cons, stackItem, show sint.Z (W32 0) = 0 from rfl, le_refl, ↓reduceIte,
        Int.toNat_zero, List.getElem?_cons_zero]
      icases Hpost with ⟨%Herr, #Hso⟩
      subst Herr
      unfold ownStack
      icases Hd with ⟨%sl, %slots, Hstk, Hmin, Hsl, Hcap, %Hlen, #Hitems⟩
      wp_auto
      ihave Hd : ownStack (dstackRef vm) F.mode.dstackMinimal (List.map ofU8 (top :: rest))
        $$ [Hstk Hmin Hsl Hcap]
      · unfold ownStack
        iexists sl, slots
        iframe
        isplitr
        · ipureintro; simpa using Hlen
        · iExactEq Hitems; rfl
      ispecialize Hclose $$ %(top :: rest)
      have hs : s = { s with stack := top :: rest } := by
        cases s; cases hst; rfl
      rw [FuncUnfold.func_unfold (f := txscript.v2.MakeScriptNum) (type_args := [])]
      wp_apply wpMakeScriptNum so (ofU8 top) DFrac.discard F.mode.dstackMinimal (W64 5)
        (by decide) $$ [$Hso] as %n %err2 ⟨-, %Hn⟩
      rw [hmin, show (sint.Z (W64 5)).toNat = 5 from rfl,
        show List.map UInt8.ofBitVec (ofU8 top) = top from toU8_ofU8 top] at Hn
      unfold ownLockTimeView
      icases Hview with ⟨#Hlt, #Hver, #Hidx, #Htxin, #Hins, #Hseq, %Hvalid⟩
      rcases hread : _root_.BtcVerified.Script.ScriptNum.read false 5 top with _ | k
      · rw [hread] at Hn
        obtain ⟨rfl, Herr⟩ := Hn
        cases err2
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        rw [handlerPost_error]
        isplitr
        · ipureintro; exact Herr
        · iexists _; iapply Hclose; iExactEq Hd; rfl
      · rw [hread] at Hn
        obtain ⟨rfl, Hnk⟩ := Hn
        have hk := _root_.BtcVerified.Script.ScriptNum.abs_lt_of_read_eq_some hread
        rw [show (8 * 5 - 1 : Nat) = 39 from rfl] at hk
        wp_auto
        wp_if_destruct
        · -- A negative operand.
          have hneg : k < 0 := by rw [← Hnk]; exact Hif
          wp_apply wpScriptError
          iapply HΦ
          simp only [hneg, ↓reduceIte]
          rw [handlerPost_error]
          isplitr
          · ipureintro; exact scriptErrorValue_ne_nil _ _
          · iexists _; iapply Hclose; iExactEq Hd; rfl
        · have hnn : 0 ≤ k := by rw [← Hnk]; have : sint.Z (W64 0) = 0 := rfl; omega
          simp only [show ¬ k < 0 by omega, ↓reduceIte]
          have hn0 : 0 ≤ sint.Z n := by omega
          have hbit := and_bit31_eq_zero_iff n hn0
          rw [Hnk] at hbit
          wp_if_destruct
          · -- The operand's disable bit is clear: the transaction must satisfy it.
            have htb : k.toNat.testBit 31 = false := hbit.mp Hif
            simp only [htb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨sc, inp, hinp, hseqv, -, hverv, -, hcs⟩ := Hlink
            have hck : ctx.checker.checkSequence k =
                (decide (2 ≤ sc.tx.body.version) && !inp.sequence.toNat.testBit 31 &&
                  lockTimeSatisfied
                    ((inp.sequence.toNat &&& SpendContext.sequenceLockTimeMask : Nat) : Int)
                    (SpendContext.sequenceLockTimeTypeFlag : Int)
                    ((k.toNat &&& SpendContext.sequenceLockTimeMask : Nat) : Int)) := by
              rw [hcs k hnn (by have := (abs_lt.mp hk).2; omega)]
              simp only [SpendContext.checkSequence, hinp, lockTimeSatisfied, Nat.cast_lt,
                Nat.cast_le, Bool.and_assoc]
            rw [hck]
            wp_if_destruct
            · -- Version below 2.
              have hv : ¬ (2 ≤ sc.tx.body.version) := by
                rw [← hverv] at Hif
                rw [UInt32.le_iff_toNat_le]
                have : uint.Z sc.tx.body.version.toBitVec = (sc.tx.body.version.toNat : Int) := rfl
                rw [this, show uint.Z (W32 2) = 2 from rfl] at Hif
                simp only [UInt32.reduceToNat]
                omega
              wp_apply wpScriptError
              iapply HΦ
              simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [handlerPost_error]
              isplitr
              · ipureintro; exact scriptErrorValue_ne_nil _ _
              · iexists _; iapply Hclose; iExactEq Hd; rfl
            · have hv : 2 ≤ sc.tx.body.version := by
                rw [← hverv] at Hif
                rw [UInt32.le_iff_toNat_le]
                have : uint.Z sc.tx.body.version.toBitVec = (sc.tx.body.version.toNat : Int) := rfl
                rw [this, show uint.Z (W32 2) = 2 from rfl] at Hif
                simp only [UInt32.reduceToNat]
                omega
              simp only [hv, decide_true, Bool.true_and]
              ihave %HinsLen := ownSlice_len $$ Hins
              obtain ⟨hidx, -⟩ := List.getElem?_eq_some_iff.mp Hvalid.2
              have Hb : 0 ≤ sint.Z (L.view F.extra).txIdx ∧
                  sint.Z (L.view F.extra).txIdx < sint.Z (L.view F.extra).txIns.len := by
                refine ⟨Hvalid.1, ?_⟩
                rw [HinsLen.1, show sint.nat (L.view F.extra).txIns.len =
                  (sint.Z (L.view F.extra).txIns.len).toNat from rfl] at hidx
                omega
              simp only [Hb, _root_.and_self, ↓reduceIte]
              wp_apply wp_load_slice_index (L.view F.extra).txIns _ (L.view F.extra).txInPtrs
                DFrac.discard _ Hvalid.1 $$ [Hins] with Hins
              · isplitr
                · iexact Hins
                · ipureintro; exact Hvalid.2
              try wp_auto
              have hsq : sint.Z (W64 (uint.Z (L.view F.extra).sequence)) =
                  (inp.sequence.toNat : Int) := by
                rw [← hseqv, sint_W64_uint_toBitVec]
              have hsq0 : 0 ≤ sint.Z (W64 (uint.Z (L.view F.extra).sequence)) := by
                rw [hsq]; omega
              have hsbit := and_bit31_eq_zero_iff _ hsq0
              rw [hsq, Int.toNat_natCast] at hsbit
              wp_if_destruct
              · -- The input's disable bit is clear: compare the masked values.
                have htxb : inp.sequence.toNat.testBit 31 = false := hsbit.mp Hif
                simp only [htxb, Bool.not_false, Bool.true_and]
                try wp_auto
                wp_apply wpVerifyLockTime
                  (W64 (uint.Z (L.view F.extra).sequence) &&& W64 4259839) (W64 4194304)
                  (n &&& W64 4259839) as %verr %Hverr
                rw [sint_and_of_nonneg _ 4259839 (by norm_num) (by norm_num) hsq0,
                  sint_and_of_nonneg n 4259839 (by norm_num) (by norm_num) hn0, hsq, Hnk,
                  Int.toNat_natCast,
                  show (4259839 : Int).toNat = SpendContext.sequenceLockTimeMask from rfl,
                  show sint.Z (W64 4194304) = (SpendContext.sequenceLockTimeTypeFlag : Int)
                    from rfl] at Hverr
                iapply HΦ
                cases hsat : lockTimeSatisfied
                    ((inp.sequence.toNat &&& SpendContext.sequenceLockTimeMask : Nat) : Int)
                    (SpendContext.sequenceLockTimeTypeFlag : Int)
                    ((k.toNat &&& SpendContext.sequenceLockTimeMask : Nat) : Int)
                · rw [hsat] at Hverr
                  have hne : verr ≠ interface.nil := fun h => absurd (Hverr.mp h) (by simp)
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [handlerPost_error]
                  isplitr
                  · ipureintro; exact hne
                  · iexists _; iapply Hclose; iExactEq Hd; rfl
                · rw [hsat] at Hverr
                  simp only [↓reduceIte]
                  rw [handlerPost_ok]
                  isplitr
                  · ipureintro; exact Hverr.mpr rfl
                  · unfold ownStack
                    ispecialize Hclose $$ Hd
                    iExactEq Hclose; rw [← hs]
              · -- The input's disable bit is set.
                have htxb : inp.sequence.toNat.testBit 31 = true := by
                  cases h : inp.sequence.toNat.testBit 31
                  · exact absurd (hsbit.mpr h) Hif
                  · rfl
                wp_apply wpScriptError
                iapply HΦ
                simp only [htxb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [handlerPost_error]
                isplitr
                · ipureintro; exact scriptErrorValue_ne_nil _ _
                · iexists _; iapply Hclose; iExactEq Hd; rfl
          · -- The operand's disable bit is set: a no-op.
            have htb : k.toNat.testBit 31 = true := by
              cases h : k.toNat.testBit 31
              · exact absurd (hbit.mpr h) Hif
              · rfl
            iapply HΦ
            simp only [htb, ↓reduceIte]
            rw [handlerPost_ok]
            isplitr
            · ipureintro; rfl
            · unfold ownStack
              ispecialize Hclose $$ Hd
              iExactEq Hclose; rw [← hs]

end

end TxscriptEngine
end Perennial
