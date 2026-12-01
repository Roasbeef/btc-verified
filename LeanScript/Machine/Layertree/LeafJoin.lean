import LeanScript.Machine.Layertree.Macros

/-!
  # `EXIT_1`'s leaf reassembly, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `midLeafJoin` on `wa za an seq nonce ea evk ok ek a8 …` (top first): the
  amount `an` must be the encoding of a natural number below `2 ^ 31`
  (`NONNEG`), padded by `za`, `wa` and four zero bytes it must be the
  eight-byte field `a8`; the other fields must have their sizes (4, 4, 4,
  32, 32, 32, 8); the macro leaves the record `a8 ‖ ek ‖ ok ‖ evk ‖ ea ‖
  nonce ‖ seq` and parks `an` on the altstack.

  Checked claims:
  * `leafJoin_sound`, `leafJoin_complete`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- `midLeafJoin`, token by token, with `NONNEG` and `LE64` folded. -/
theorem leafJoin_eq : leafJoin =
    [⟨0x52, []⟩, ⟨0x79, []⟩] ++ nonneg ++ [⟨0x6b, []⟩] ++ le64 ++
      [⟨0x57, []⟩, ⟨0x79, []⟩, ⟨0x88, []⟩,
       ⟨0x76, []⟩, ⟨0x82, []⟩, ⟨0x54, []⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x51, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨0x54, []⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x52, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨0x54, []⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x53, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨1, [0x20]⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x54, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨1, [0x20]⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x55, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨1, [0x20]⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x56, []⟩, ⟨0x79, []⟩, ⟨0x82, []⟩, ⟨0x58, []⟩, ⟨0x88, []⟩, ⟨0x75, []⟩,
       ⟨0x7e, []⟩, ⟨0x7e, []⟩, ⟨0x7e, []⟩, ⟨0x7e, []⟩, ⟨0x7e, []⟩, ⟨0x7e, []⟩] := by
  decide +kernel

/-- The leaf fields' sizes and the amount's padding, as `midLeafJoin`
checks them. -/
def LeafFields (wa za an seq nonce ea evk ok ek a8 : List UInt8) : Prop :=
  (∃ m : Nat, m < 2 ^ 31 ∧ an = ScriptNum.encode (m : Int)) ∧ an.length ≤ 4 ∧
    za = List.replicate (4 - an.length) 0 ∧ wa = List.replicate an.length 0 ∧
    pad4 an ++ [0, 0, 0, 0] = a8 ∧ seq.length = 4 ∧ nonce.length = 4 ∧ ea.length = 4 ∧
    evk.length = 32 ∧ ok.length = 32 ∧ ek.length = 32

/-- The record `midLeafJoin` rebuilds. -/
def joinRecord (seq nonce ea evk ok ek a8 : List UInt8) : List UInt8 :=
  a8 ++ (ek ++ (ok ++ (evk ++ (ea ++ (nonce ++ seq)))))

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`midLeafJoin`, soundness.** A successful run through the macro: the
fields pass `LeafFields`, and the run went on with the joined record on the
stack and `an` on the altstack. -/
theorem leafJoin_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {wa za an seq nonce ea evk ok ek a8 : List UInt8}
    {R : List (List UInt8)}
    (hs : s.core.stack = wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: ek :: a8 :: R)
    (h : xrunTokens L v ctx (leafJoin ++ ts) s = .ok sf) :
    LeafFields wa za an seq nonce ea evk ok ek a8 ∧
      xrunTokens L v ctx ts
        (xmk s (joinRecord seq nonce ea evk ok ek a8 :: R) (an :: s.core.altStack)
          s.core.conditions 73) = .ok sf := by
  rw [leafJoin_eq] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x52 (m := 2) rfl rfl hv hexec) hh
  obtain ⟨x, hx, -, h⟩ := xrun_pickAt_inv hv h (by exact hexec) (k := 2) (by norm_num)
    (by rw [hs]; rfl) hh
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq,
          ] at hx
  subst hx
  obtain ⟨⟨m, hm, rfl⟩, h⟩ := nonneg_sound hv (by simp [hexec]) (by simpa using hh) rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by exact hexec) rfl) (by simpa using hh)
  have hl4 : (ScriptNum.encode (m : Int)).length ≤ 4 :=
    ScriptNum.encode_length_le (k := 4) (by rw [abs_of_nonneg (by omega)]; norm_num; omega)
  obtain ⟨hpad, h⟩ := le64_sound hv (by simp [hexec]) (by simpa using hh) rfl (by omega) h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x57 (m := 7) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 7) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy
  subst hy
  obtain ⟨ha8, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by simp [hexec]))
    (by simpa using hh)
  -- seq
  obtain ⟨-, h⟩ := xrun_xok h (xstep_dup hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨h1, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h
  -- nonce, ea
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x51 (m := 1) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 1) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h2, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x52 (m := 2) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 2) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h3, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h
  -- evk, ok, ek
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x53 (m := 3) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 3) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h4, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv)
    rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 4) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h5, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv)
    rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x55 (m := 5) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 5) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h6, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv)
    rfl h
  -- a8
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x56 (m := 6) rfl rfl hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 6) (by norm_num) rfl
    (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xmk_stack,
          ] at hy; subst hy
  obtain ⟨h7, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x58) (k := (8 : Nat)) rfl rfl) rfl h
  -- six OP_CATs
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simpa using hh)
  refine ⟨⟨⟨m, hm, rfl⟩, hpad.1, hpad.2.1, hpad.2.2, ha8, h1, h2, h3, h4, h5, h6⟩, ?_⟩
  exact h

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`midLeafJoin`, completeness.** Fields passing `LeafFields` make the run go
on with the joined record on the stack and `an` on the altstack. -/
theorem leafJoin_complete (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {wa za an seq nonce ea evk ok ek a8 : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack = wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: ek :: a8 :: R)
    (hf : LeafFields wa za an seq nonce ea evk ok ek a8)
    (hroom : R.length + s.core.altStack.length + 16 ≤ 1000) :
    xrunTokens L v ctx (leafJoin ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s (joinRecord seq nonce ea evk ok ek a8 :: R) (an :: s.core.altStack)
          s.core.conditions 73) := by
  obtain ⟨⟨m, hm, rfl⟩, hl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩ := hf
  have hp : (pad4 (ScriptNum.encode (m : Int))).length = 4 := by simp [pad4]; omega
  rw [leafJoin_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_pushNumber 0x52 (m := 2) rfl rfl hv
    hexec, hs]) hh (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by exact hexec) (k := 2) (by norm_num) rfl
    (x := ScriptNum.encode (m : Int)) (by simp) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (nonneg_complete hv (by simp [hexec]) (by simpa using hh) hm rfl
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (le64_complete hv (by simp [hexec]) (by simpa using hh) rfl hl
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x57 (m := 7) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 7) (by norm_num) rfl
    (x := pad4 (ScriptNum.encode (m : Int)) ++ [0, 0, 0, 0]) (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by simp [hexec])) rfl
    (by simpa using hh) (by simp; omega)) ?_
  -- seq
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_dup hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h1 (by simp; omega)) ?_
  -- nonce, ea
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 1) (by norm_num) rfl (x := nonce)
    (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h2 (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x52 (m := 2) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 2) (by norm_num) rfl (x := ea)
    (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x54) (k := (4 : Nat)) rfl rfl) rfl h3 (by simp; omega)) ?_
  -- evk, ok, ek
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 3) (by norm_num) rfl (x := evk)
    (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv) rfl
    h4 (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 4) (by norm_num) rfl (x := ok)
    (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv) rfl
    h5 (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x55 (m := 5) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 5) (by norm_num) rfl (x := ek)
    (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv) rfl
    h6 (by simp; omega)) ?_
  -- a8
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 6) (by norm_num) rfl
    (x := pad4 (ScriptNum.encode (m : Int)) ++ [0, 0, 0, 0]) (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh)
    (pushesNum_op hv (b := 0x58) (k := (8 : Nat)) rfl rfl) rfl (by simp [hp]) (by simp; omega)) ?_
  -- six OP_CATs
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2, h3]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2, h3, h4]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2, h3, h4, h5]) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2, h3, h4, h5, h6]) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
    (by simpa using hh) rfl) (by simp [h1, h2, h3, h4, h5, h6, hp]) (by simpa using hh)
    (by simp; omega)) ?_
  rfl

end LeanScript.Layertree
