import Txscript.Engine.Push.Cltv
import Txscript.Engine.LiftMinimal

/-!
  # `OP_CHECKLOCKTIMEVERIFY` with MINIMALDATA on

  `Cltv.lean` proves `opcodeCheckLockTimeVerify` under the cover "the
  discourage-NOPs bit is clear when the flag is off, and the data stack's
  minimal flag is clear when it is on". With the minimal flag set,
  `MakeScriptNum(top, true, 5)` reads the operand with
  `ScriptNum.read true 5` (`wpMakeScriptNum` holds for either flag), and the
  rule reads it with `ScriptNum.read false 5`. A successful minimal read is a
  successful plain read of the same value (`read_false_of_read`), after which
  both sides run the same checks; a failed minimal read returns a non-nil
  error. The proof is that of `Cltv.lean` with the read under the engine's
  own flag, stated with the accept-only template `HandlerRefinesStrict`
  (`HandlerMinimal.lean`).

  Snapshot bodies unfolded: those of `Cltv.lean`.

  Checked claims:
  * `refines_opcodeCheckLockTimeVerify_strict`: `OP_CHECKLOCKTIMEVERIFY`
    (`0xb1`) is accept-only for every flag word and either value of the data
    stack's minimal flag, given a `LockTimeRep`; with the flag off and the
    discourage-NOPs bit set it returns `ErrDiscourageUpgradableNOPs` where
    the rule's NOP succeeds.
  * `refines_opcodeCheckLockTimeVerify_minimal`: the same under the cover
    of `refines_opcodeCheckLockTimeVerify` with the minimal flag set when
    the flag is on.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8 ofU8_toU8)
open _root_.BtcLean.Script (Context ExecState Opcode ScriptError SignatureChecker SpendContext)
open _root_.BtcLean.Script.Interpreter (execute checkLockTimeVerify)

namespace TxscriptEngine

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

/-- `opcodeCheckLockTimeVerify` is accept-only for `OP_CHECKLOCKTIMEVERIFY`
(`0xb1`) for every flag word and either value of the data stack's minimal
flag, given a lock-time view of the extras, with the discourage-NOPs bit
either value. -/
theorem refines_opcodeCheckLockTimeVerify_strict
    [FuncUnfold txscript.v2.opcodeCheckLockTimeVerify []
      txscript.v2.opcodeCheckLockTimeVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) (L : LockTimeRep X) :
    HandlerRefinesStrict I X (fun _ _ => True)
      txscript.v2.opcodeCheckLockTimeVerify (· = W8 0xb1) := by
  intro vm opp dataSl F ctx s value name data _ hv hpre
  subst hv
  have hexecuting := runOpcode_of_not_conditional hpre.reachable (by decide)
  rw [runOpcode_of_executing hexecuting,
    show Opcode.ofByte (UInt8.ofBitVec (W8 0xb1)) = .checkLockTimeVerify by decide]
  simp only [execute]
  wp_start as ⟨Heng, #Hop, #Hdata⟩
  icases ownEngine_lockTimeView I X L vm F ctx s $$ Heng with ⟨Heng, #Hview, %Hlink⟩
  icases ownEngine_mode I X vm F ctx s $$ Heng with ⟨Hm, %Hrel, Hclose⟩
  unfold ownMode
  icases Hm with ⟨Hf, Hm⟩
  wp_auto
  simp only [txscript.v2.ScriptVerifyCheckLockTimeVerify]
  wp_apply wpHasFlag vm F.mode.flags (W32 8) $$ [$Hf] as Hf
  have hflag : ctx.flags.checkLockTimeVerify = hasFlagBit F.mode.flags (W32 8) := by
    rw [Hrel.flags]; rfl
  unfold checkLockTimeVerify
  rw [hflag]
  cases hc : hasFlagBit F.mode.flags (W32 8)
  · -- The flag is off: `OP_NOP2`.
    wp_auto
    simp only [txscript.v2.ScriptDiscourageUpgradableNops]
    wp_apply wpHasFlag vm F.mode.flags (W32 4) $$ [$Hf] as Hf
    cases hd : hasFlagBit F.mode.flags (W32 4)
    · wp_auto
      iapply HΦ
      simp only [Bool.not_false, ↓reduceIte]
      rw [handlerPostStrict_ok]
      ileft
      isplitr
      · ipureintro; rfl
      · iapply Hclose; iframe
    · -- DISCOURAGE_UPGRADABLE_NOPS: an error where the rule's NOP succeeds.
      wp_auto
      wp_apply wpScriptError
      iapply HΦ
      simp only [Bool.not_false, ↓reduceIte]
      rw [handlerPostStrict_ok]
      iright
      isplitr
      · ipureintro; exact scriptErrorValue_ne_nil _ _
      · iexists s
        iapply Hclose
        iframe
  · wp_auto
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
      rw [handlerPostStrict_error]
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
      rw [show (sint.Z (W64 5)).toNat = 5 from rfl,
        show List.map UInt8.ofBitVec (ofU8 top) = top from toU8_ofU8 top] at Hn
      unfold ownLockTimeView
      icases Hview with ⟨#Hlt, #Hver, #Hidx, #Htxin, #Hins, #Hseq, %Hvalid⟩
      rcases hread : _root_.BtcLean.Script.ScriptNum.read F.mode.dstackMinimal 5 top
        with _ | k
      · rw [hread] at Hn
        obtain ⟨rfl, Herr⟩ := Hn
        cases err2
        all_goals first | exact absurd rfl Herr | skip
        wp_auto
        iapply HΦ
        iapply handlerPostStrict_of_error
        isplitr
        · ipureintro; exact Herr
        · iexists _; iapply Hclose; iExactEq Hd; rfl
      · rw [hread] at Hn
        obtain ⟨rfl, Hnk⟩ := Hn
        rw [read_false_of_read hread]
        have hk := _root_.BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some hread
        rw [show (8 * 5 - 1 : Nat) = 39 from rfl] at hk
        simp only [txscript.v2.LockTimeThreshold]
        wp_auto
        wp_if_destruct
        · -- A negative operand.
          have hneg : k < 0 := by rw [← Hnk]; exact Hif
          wp_apply wpScriptError
          iapply HΦ
          simp only [hneg, ↓reduceIte]
          rw [handlerPostStrict_error]
          isplitr
          · ipureintro; exact scriptErrorValue_ne_nil _ _
          · iexists _; iapply Hclose; iExactEq Hd; rfl
        · have hnn : 0 ≤ k := by rw [← Hnk]; have : sint.Z (W64 0) = 0 := rfl; omega
          simp only [show ¬ k < 0 by omega, ↓reduceIte]
          obtain ⟨sc, inp, hinp, hseqv, hltv, -, hcl, -⟩ := Hlink
          have hck : ctx.checker.checkLockTime k =
              (lockTimeSatisfied (sc.tx.body.lockTime.toNat) SpendContext.lockTimeThreshold k &&
                inp.sequence != 0xffffffff) := by
            rw [hcl k hnn (by have := (abs_lt.mp hk).2; omega)]
            simp only [SpendContext.checkLockTime, hinp]
            rfl
          rw [hck]
          wp_apply wpVerifyLockTime (W64 (uint.Z (L.view F.extra).lockTime)) (W64 500000000) n
            as %verr %Hverr
          rw [← hltv, sint_W64_uint_toBitVec, Hnk,
            show sint.Z (W64 500000000) = SpendContext.lockTimeThreshold from rfl] at Hverr
          cases hsat :
              lockTimeSatisfied (sc.tx.body.lockTime.toNat) SpendContext.lockTimeThreshold k
          · rw [hsat] at Hverr
            have hne : verr ≠ interface.nil := fun h => absurd (Hverr.mp h) (by simp)
            cases verr
            all_goals first | exact absurd rfl hne | skip
            wp_auto
            iapply HΦ
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [handlerPostStrict_error]
            isplitr
            · ipureintro; exact hne
            · iexists _; iapply Hclose; iExactEq Hd; rfl
          · rw [hsat] at Hverr
            have heq : verr = interface.nil := Hverr.mpr rfl
            subst heq
            wp_auto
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
            unfold ownStack
            ispecialize Hclose $$ Hd
            wp_if_destruct
            · -- The input is final.
              have hfin : inp.sequence = 4294967295 := by
                apply UInt32.toBitVec_inj.mp; rw [hseqv, Hif]; rfl
              wp_apply wpScriptError
              iapply HΦ
              simp only [hfin, bne_self_eq_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              rw [handlerPostStrict_error]
              isplitr
              · ipureintro; exact scriptErrorValue_ne_nil _ _
              · iexists _; iexact Hclose
            · have hnf : inp.sequence ≠ 4294967295 := by
                intro h; apply Hif; rw [← hseqv, h]; rfl
              iapply HΦ
              simp only [hnf, bne_iff_ne, ne_eq, not_false_eq_true, Bool.true_and, ↓reduceIte]
              rw [handlerPostStrict_ok]
              ileft
              isplitr
              · ipureintro; rfl
              · iExactEq Hclose; rw [← hs]


/-- `opcodeCheckLockTimeVerify` is accept-only for `OP_CHECKLOCKTIMEVERIFY`
(`0xb1`), given a lock-time view of the extras, when the discourage-NOPs
bit is clear if the flag is off and the data stack's minimal flag is set if
the flag is on. -/
theorem refines_opcodeCheckLockTimeVerify_minimal
    [FuncUnfold txscript.v2.opcodeCheckLockTimeVerify []
      txscript.v2.opcodeCheckLockTimeVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) (L : LockTimeRep X) :
    HandlerRefinesStrict I X
      (fun F _ => (hasFlagBit F.mode.flags flagCheckLockTimeVerify = false →
          hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false) ∧
        (hasFlagBit F.mode.flags flagCheckLockTimeVerify = true →
          F.mode.dstackMinimal = true))
      txscript.v2.opcodeCheckLockTimeVerify (· = W8 0xb1) :=
  (refines_opcodeCheckLockTimeVerify_strict I X L).mono (fun _ _ _ => trivial)

end

end TxscriptEngine
end Perennial
