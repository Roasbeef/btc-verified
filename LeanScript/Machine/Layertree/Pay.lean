import LeanScript.Machine.Layertree.Macros

/-!
  # `EXIT_1`'s payout check, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `ccv0Pay 1` on the stack `wa za an seq nonce ea evk ok ek a8 …` with
  `ie` on top of the altstack: output 1 must exist, pay to the key `ek`
  names (`OP_CHECKCONTRACTVERIFY` in deduct mode, no data, no taptree),
  carry at most the residual, and its amount's eight bytes must be `a8`.
  The stack is kept; `ie` is dropped from the altstack; the residual loses
  the amount and the log gains the deduction.

  Checked claims:
  * `pay_sound`, `pay_complete`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- Under layertree's table, byte `0xbf` is `OP_TX` in tapscript. -/
theorem active_tx (hv : ctx.sigVersion = .tapscript) :
    ExtOpcodes.layertree.active ctx.sigVersion 0xbf = some .tx := by rw [hv]; decide

/-- Under layertree's table, byte `0xc1` is `OP_CHECKCONTRACTVERIFY` in tapscript. -/
theorem active_ccv (hv : ctx.sigVersion = .tapscript) :
    ExtOpcodes.layertree.active ctx.sigVersion 0xc1 = some .ccv := by rw [hv]; decide

/-- The selector `0x4300` is encoded as `00 43`. -/
theorem encode_selOut : ScriptNum.encode selOutputSingle = [0, 0x43] := by decide +kernel

/-- The selector `0x10800` is encoded as `00 08 01`. -/
theorem encode_selIn : ScriptNum.encode selInputAmount = [0, 0x08, 0x01] := by decide +kernel

/-- `ccv0Pay 1`, token by token. -/
theorem pay_eq : pay 1 =
    [⟨0x51, []⟩, ⟨2, [0, 0x43]⟩, ⟨0xbf, []⟩, ⟨0x75, []⟩, ⟨0x6b, []⟩, ⟨0, []⟩, ⟨0x51, []⟩,
     ⟨0x5a, []⟩, ⟨0x79, []⟩, ⟨0, []⟩, ⟨0x52, []⟩, ⟨0xc1, []⟩, ⟨0x6c, []⟩, ⟨0x5a, []⟩,
     ⟨0x79, []⟩, ⟨0x88, []⟩, ⟨0x6c, []⟩, ⟨0x75, []⟩] := by
  decide +kernel

/-- The index operand `[0x01]` names output 1. -/
theorem ccvIndex_one : ccvIndex v (ScriptNum.encode 1) = some 1 := by
  unfold ccvIndex
  rw [show ScriptNum.read true 4 (ScriptNum.encode 1) = some 1 by decide +kernel]
  simp

/-- `[0x02]` reads as the deduct mode `2`. -/
theorem read_deduct : ScriptNum.read true 4 (ScriptNum.encode 2) = some CcvMode.deduct.toInt := by
  decide +kernel

/-- The empty taptree operand is no taptree. -/
theorem ccvTaptree_nil : ccvTaptree v [] = [] := by simp [ccvTaptree]

/-- With no data and no taptree, the checked key is the naked key. -/
theorem ccvKey_nil_nil (k : List UInt8) : ccvKey k [] [] = some k := by
  simp [ccvKey, tweakEmbedData]

/-- The state after the deduction of an amount from the residual. -/
def deducted (s : XState) (o : TxOut) : XState :=
  xlog s (s.residual - o.value) (s.log ++ [⟨.deduct, 1, o.value⟩])

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0Pay 1`, soundness.** A successful run through the macro: the stack
continued `ok ek a8 …` below `evk`; output 1 exists, pays to the key `ek`
names, is at most the residual, and its amount's eight bytes are `a8`; the
run went on with the stack kept, `ie` dropped from the altstack and the
deduction applied. -/
theorem pay_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {ie wa za an seq nonce ea evk : List UInt8}
    {R A : List (List UInt8)} (hs : s.core.stack = wa :: za :: an :: seq :: nonce :: ea :: evk :: R)
    (ha : s.core.altStack = ie :: A) (h : xrunTokens L v ctx (pay 1 ++ ts) s = .ok sf) :
    ∃ ok ek a8 R' o1 naked, R = ok :: ek :: a8 :: R' ∧ v.outputs[1]? = some o1 ∧
      ccvNakedKey v ek = some naked ∧ o1.scriptPubKey.code.val = p2trScript naked ∧
      o1.value ≤ s.residual ∧ Ext.le64 o1.value = a8 ∧
      xrunTokens L v ctx ts
        (xmk (deducted s o1) (wa :: za :: an :: seq :: nonce :: ea :: evk :: R) A
          s.core.conditions 18) = .ok sf := by
  rw [pay_eq] at h
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (by rw [xstep_pushNumber 0x51 (m := 1) rfl rfl hv hexec, hs, ha])
    hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by exact hexec)) hh
  obtain ⟨o1, ho1, h⟩ := xrun_txOutput_inv (active_tx hv) h (by exact hexec) hh
    (by rw [encode_selOut]; rfl) (j := 1) (by decide +kernel)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x51 (m := 1) rfl rfl hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5a (m := 10) rfl rfl hv (by exact hexec)) hh
  obtain ⟨x, hx, -, h⟩ := xrun_pickAt_inv hv h (by exact hexec) (k := 10) (by norm_num) rfl hh
  rcases R with _ | ⟨ok, _ | ⟨ek, R⟩⟩ <;> simp only [List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq, reduceCtorEq, xadv_stack,
          ] at hx
  subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x52 (m := 2) rfl rfl hv (by exact hexec)) hh
  obtain ⟨s₁, hp, h⟩ := xrun_ccv_inv (active_ccv hv) h (by exact hexec) hh rfl
    (mode := .deduct) read_deduct
  obtain ⟨i, target, naked, key, hi, ht, hn, hk, hspk, hamt⟩ := hp
  rw [ccvIndex_one] at hi
  cases hi
  simp only [ccvTarget, reduceCtorEq, ↓reduceIte] at ht
  rw [ho1] at ht
  cases ht
  rw [ccvTaptree_nil, ccvKey_nil_nil] at hk
  cases hk
  unfold ccvAmount at hamt
  split_ifs at hamt with hlt
  cases hamt
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5a (m := 10) rfl rfl hv (by exact hexec)) hh
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by exact hexec) (k := 10) (by norm_num) rfl hh
  rcases R with _ | ⟨a8, R⟩ <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      
      List.getElem?_nil, Option.some.injEq, reduceCtorEq, xadv_stack,
          ccvNext_stack, withStack_stack] at hy
  subst hy
  obtain ⟨heq, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by exact hexec) (by simp only [xadv_stack,
      xadv_altStack, Nat.reducePow, withStack_residual, xadv_residual, withStack_log, xadv_log,
      withStack_halted, xadv_halted, ccvNext_stack, withStack_stack, List.cons.injEq]; exact ⟨rfl,
      rfl⟩)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by exact hexec) rfl) hh
  refine ⟨ok, ek, a8, R, o1, naked, rfl, ho1, hn, hspk, by simpa using hlt, heq, ?_⟩
  exact h

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0Pay 1`, completeness.** With output 1 paying to the key `ek` names,
at most the residual, and `a8` its amount's eight bytes, the run goes on
with the stack kept, `ie` dropped and the deduction applied. -/
theorem pay_complete (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {ie wa za an seq nonce ea evk ok ek : List UInt8}
    {R A : List (List UInt8)} {o1 : TxOut} {naked : List UInt8}
    (hs : s.core.stack =
      wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: ek :: Ext.le64 o1.value :: R)
    (ha : s.core.altStack = ie :: A) (ho1 : v.outputs[1]? = some o1)
    (hn : ccvNakedKey v ek = some naked) (hspk : o1.scriptPubKey.code.val = p2trScript naked)
    (hle : o1.value ≤ s.residual) (hroom : R.length + A.length + 20 ≤ 1000) :
    xrunTokens L v ctx (pay 1 ++ ts) s =
      xrunTokens L v ctx ts
        (xmk (deducted s o1)
          (wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: ek :: Ext.le64 o1.value :: R) A
          s.core.conditions 18) := by
  rw [pay_eq]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq
    (by rw [xstep_pushNumber 0x51 (m := 1) rfl rfl hv hexec, hs, ha]) hh
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_txOutput_eq (active_tx hv) (by exact hexec) (by exact hh)
    (by rw [encode_selOut]; rfl) (j := 1) (by decide +kernel) ho1 (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5a (m := 10) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by exact hexec) (k := 10) (by norm_num) rfl (x := ek)
    (by simp) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x52 (m := 2) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_ccv_eq (active_ccv hv) (by exact hexec) (by exact hh) rfl
    (mode := .deduct) read_deduct
    ⟨1, o1, naked, naked, ccvIndex_one, by simpa [ccvTarget] using ho1, hn,
      by rw [ccvTaptree_nil, ccvKey_nil_nil], hspk,
      ccvAmount_deduct 1 (by simpa [XState.withStack] using hle)⟩ (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by exact hexec)
      (by simp only [xadv_stack, xadv_altStack, Nat.reducePow, withStack_residual, xadv_residual,
      withStack_log, xadv_log, withStack_halted, xadv_halted, ccvNext_altStack, withStack_altStack,
      List.cons.injEq]; exact ⟨rfl,
      rfl⟩))
    (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5a (m := 10) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by exact hexec) (k := 10) (by norm_num) rfl
    (x := Ext.le64 o1.value) (by simp) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by exact hexec)) rfl (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by exact hexec)
    (by simp only [xadv_stack, xadv_altStack, Nat.reducePow, withStack_residual, xadv_residual,
        withStack_log, xadv_log, withStack_halted, xadv_halted, ccvNext_stack, withStack_stack,
        List.cons.injEq]; exact ⟨rfl, rfl⟩)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  rfl

end LeanScript.Layertree
