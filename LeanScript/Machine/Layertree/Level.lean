import LeanScript.Machine.Layertree.Macros

/-!
  # One level of `EXIT_1`'s path fold, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `midLevel` (dense) folds one level of the old and the new path at once.
  On `ns nh os oh np` (the new and old accumulators' sums and hashes, as
  script numbers and hashes, and the node tag prefix) followed by the
  level's nine witness items `ws zs ss sh dir wn zn wo zo`, it checks the
  sibling sum `ss` (`NONNEG`), encodes the sibling `sh ‖ enc64 ss`, both
  accumulators' nodes `nh ‖ enc64 ns` and `oh ‖ enc64 os`, orders each
  pair by `dir` (`[]`: the accumulator is the left child, `[0x01]`: the
  right child), and leaves the parents' sums and hashes over `np`.

  Checked claims:
  * `level_sound`, `level_complete`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- `midLevel` (dense), token by token, with `NONNEG` and `ENC64` folded. -/
theorem level_eq : level =
    [⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩,
     ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x5d, []⟩, ⟨0x7a, []⟩,
     ⟨0x5d, []⟩, ⟨0x7a, []⟩, ⟨0x52, []⟩, ⟨0x79, []⟩] ++
    nonneg ++
    [⟨0x6b, []⟩] ++
    enc64 ++
    [⟨0x7e, []⟩, ⟨0x6c, []⟩, ⟨0x57, []⟩, ⟨0x79, []⟩, ⟨0x78, []⟩, ⟨0x93, []⟩, ⟨0x6b, []⟩, ⟨0x57, []⟩,
     ⟨0x7a, []⟩, ⟨0x55, []⟩, ⟨0x7a, []⟩, ⟨0x55, []⟩, ⟨0x7a, []⟩] ++
    enc64 ++
    [⟨0x56, []⟩, ⟨0x7a, []⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩, ⟨0x52, []⟩, ⟨0x79, []⟩, ⟨0x7c, []⟩, ⟨0x54, []⟩,
     ⟨0x79, []⟩, ⟨0x64, []⟩, ⟨0x7c, []⟩, ⟨0x68, []⟩, ⟨0x7e, []⟩, ⟨0x58, []⟩, ⟨0x79, []⟩, ⟨0x7c, []⟩,
     ⟨0x7e, []⟩, ⟨0xa8, []⟩, ⟨0x6b, []⟩, ⟨0x55, []⟩, ⟨0x79, []⟩, ⟨0x78, []⟩, ⟨0x93, []⟩, ⟨0x6b, []⟩,
     ⟨0x75, []⟩, ⟨0x54, []⟩, ⟨0x7a, []⟩, ⟨0x54, []⟩, ⟨0x7a, []⟩, ⟨0x54, []⟩, ⟨0x7a, []⟩] ++
    enc64 ++
    [⟨0x53, []⟩, ⟨0x7a, []⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩, ⟨0x7b, []⟩, ⟨0x64, []⟩, ⟨0x7c, []⟩, ⟨0x68, []⟩,
     ⟨0x7e, []⟩, ⟨0x78, []⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩, ⟨0xa8, []⟩, ⟨0x6c, []⟩, ⟨0x6c, []⟩, ⟨0x6c,
         []⟩] := by
  decide +kernel

/-- The parent hash of an accumulator node and a sibling node under the
tag prefix `np`, ordered by `dir`. -/
def levelHash (np dir node sib : List UInt8) : List UInt8 :=
  Sha256.sha256 (np ++ ((if dir = [] then node else sib) ++ (if dir = [] then sib else node)))

/-- The checks of one level on its witness items, for accumulator sums `a`
(new) and `b` (old). -/
def LevelChecks (a b : Nat) (ws zs ss dir wn zn wo zo : List UInt8) (c : Nat) : Prop :=
  c < 2 ^ 31 ∧ ss = ScriptNum.encode (c : Int) ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 ∧
    PadOf ss zs ws ∧ PadOf (ScriptNum.encode (a : Int)) zn wn ∧
    PadOf (ScriptNum.encode (b : Int)) zo wo ∧ (dir = [] ∨ dir = [1])

/-- The stack one level leaves. -/
def levelOut (a b c : Nat) (nh oh np sh dir : List UInt8) (R : List (List UInt8)) :
    List (List UInt8) :=
  ScriptNum.encode ((a + c : Nat) : Int) ::
    levelHash np dir (nh ++ enc9 (ScriptNum.encode (a : Int))) (sh ++ enc9 (ScriptNum.encode c)) ::
    ScriptNum.encode ((b + c : Nat) : Int) ::
    levelHash np dir (oh ++ enc9 (ScriptNum.encode (b : Int))) (sh ++ enc9 (ScriptNum.encode c)) ::
    np :: R

set_option maxHeartbeats 8000000 in
-- The macro is followed token by token.
/-- **`midLevel` (dense), soundness.** A successful run through the macro on
accumulator sums `a`, `b`: nine witness items follow, they pass
`LevelChecks` with some sibling sum `c`, and the run went on with
`levelOut`. -/
theorem level_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {nh oh np : List UInt8} {a b : Nat} {R : List (List UInt8)}
    (hs : s.core.stack =
      ScriptNum.encode (a : Int) :: nh :: ScriptNum.encode (b : Int) :: oh :: np :: R)
    (h : xrunTokens L v ctx (level ++ ts) s = .ok sf) :
    ∃ ws zs ss sh dir wn zn wo zo R',
        R = ws :: zs :: ss :: sh :: dir :: wn :: zn :: wo :: zo :: R' ∧
      ∃ c, LevelChecks a b ws zs ss dir wn zn wo zo c ∧
        xrunTokens L v ctx ts
          (xmk s (levelOut a b c nh oh np sh dir R') s.core.altStack s.core.conditions 133) =
          .ok sf := by
  rw [level_eq] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  -- 9 × (13 OP_ROLL)
  obtain ⟨-, h⟩ := xrun_xok h (by rw [xstep_pushNumber 0x5d (m := 13) rfl rfl hv hexec, hs]) hh
  obtain ⟨x, hx, -, h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl
    (by simpa using hh)
  rcases R with _ | ⟨ws, _ | ⟨zs, _ | ⟨ss, _ | ⟨sh, _ | ⟨dir, _ | ⟨wn, _ | ⟨zn, _ | ⟨wo,
    _ | ⟨zo, R⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        
      
        List.getElem?_nil, Option.some.injEq, reduceCtorEq,
            ] at hx
  subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5d (m := 13) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 13) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  -- sibling
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x52 (m := 2) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 2) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  obtain ⟨⟨c, hc, rfl⟩, h⟩ := nonneg_sound hv (by simp [hexec]) (by simpa using hh) rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  have hcl : (ScriptNum.encode (c : Int)).length ≤ 4 :=
    ScriptNum.encode_length_le (k := 4) (by rw [abs_of_nonneg (by omega)]; norm_num; omega)
  obtain ⟨hps, h⟩ := enc64_sound hv (by simp [hexec]) (by simpa using hh) rfl (by omega) h
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  -- new sum
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x57 (m := 7) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 7) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨ha, -, h⟩ := xrun_addEnc_inv hv h (by simp [hexec]) (by simpa using hh) rfl
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x57 (m := 7) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 7) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x55 (m := 5) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 5) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x55 (m := 5) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 5) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx; subst hx
  have hal : (ScriptNum.encode (a : Int)).length ≤ 4 :=
    ScriptNum.encode_length_le (k := 4) (by simpa using ha)
  obtain ⟨hpn, h⟩ := enc64_sound hv (by simp [hexec]) (by simpa using hh) rfl (by omega) h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x56 (m := 6) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 6) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x52 (m := 2) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 2) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 4) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨hdir, h⟩ := condSwap_sound hv (by simp [hexec]) (by simpa using hh) rfl h
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x58 (m := 8) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 8) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_sha256 hv (by simp [hexec])) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  -- old sum
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x55 (m := 5) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 5) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨hb, -, h⟩ := xrun_addEnc_inv hv h (by simp [hexec]) (by simpa using hh) rfl
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 4) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 4) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 4) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  have hbl : (ScriptNum.encode (b : Int)).length ≤ 4 :=
    ScriptNum.encode_length_le (k := 4) (by simpa using hb)
  obtain ⟨hpo, h⟩ := enc64_sound hv (by simp [hexec]) (by simpa using hh) rfl (by omega) h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x53 (m := 3) rfl rfl hv (by simp [hexec]))
      (by simpa using hh)
  obtain ⟨x, hx, -,
      h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 3) (by norm_num) rfl (by simpa using hh)
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack, xmk_stack,
          ] at hx; subst hx
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := condSwap_sound hv (by simp [hexec]) (by simpa using hh) rfl h
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by simp [hexec]) (by simpa using hh) rfl)
      (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_sha256 hv (by simp [hexec])) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by simp [hexec]) rfl) (by simpa using hh)
  refine ⟨ws, zs, ScriptNum.encode (c : Int), sh, dir, wn, zn, wo, zo, R, rfl, c,
    ⟨hc, rfl, by simpa using ha, by simpa using hb, hps, hpn, hpo, hdir⟩, ?_⟩
  exact h

/-- A natural number below `2 ^ 31` has magnitude below `2 ^ 31` as an integer. -/
theorem small_cast {a : Nat} (h : a < 2 ^ 31) : |(a : Int)| < 2 ^ 31 := by
  rw [abs_of_nonneg (by omega)]; exact_mod_cast h

set_option maxHeartbeats 8000000 in
-- The macro is followed token by token.
/-- **`midLevel` (dense), completeness.** Witness items passing `LevelChecks`,
with 32-byte hashes and a 64-byte tag prefix, make the run go on with
`levelOut`. -/
theorem level_complete (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {nh oh np ws zs ss sh dir wn zn wo zo : List UInt8} {a b c : Nat} {R : List (List UInt8)}
    (hs : s.core.stack =
      ScriptNum.encode (a : Int) :: nh :: ScriptNum.encode (b : Int) :: oh :: np ::
        ws :: zs :: ss :: sh :: dir :: wn :: zn :: wo :: zo :: R)
    (hk : LevelChecks a b ws zs ss dir wn zn wo zo c) (hnh : nh.length = 32)
    (hoh : oh.length = 32) (hsh : sh.length = 32) (hnp : np.length = 64)
    (hroom : R.length + s.core.altStack.length + 24 ≤ 1000) :
    xrunTokens L v ctx (level ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s (levelOut a b c nh oh np sh dir R) s.core.altStack s.core.conditions 133) := by
  obtain ⟨hc, rfl, ha, hb, ⟨hsl, rfl, rfl⟩, ⟨hal, rfl, rfl⟩, ⟨hbl, rfl, rfl⟩, hdir⟩ := hk
  have hp4 : ∀ x : List UInt8, x.length ≤ 4 → (pad4 x).length = 4 := by
    intro x hx; simp [pad4]; omega
  have hsc := hp4 _ hsl
  have hac := hp4 _ hal
  have hbc := hp4 _ hbl
  rw [level_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    hexec, hs]) hh (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (4 - (ScriptNum.encode (b : Int)).length) 0)) (by simp)
        (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (ScriptNum.encode (b : Int)).length 0)) (by simp) (by simpa using hh)
        (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (4 - (ScriptNum.encode (a : Int)).length) 0)) (by simp)
        (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (ScriptNum.encode (a : Int)).length 0)) (by simp) (by simpa using hh)
        (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := dir) (by simp) (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := sh) (by simp) (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := ScriptNum.encode (c : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (4 - (ScriptNum.encode (c : Int)).length) 0)) (by simp)
        (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5d (m := 13) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 13) (by norm_num) rfl
    (x := (List.replicate (ScriptNum.encode (c : Int)).length 0)) (by simp) (by simpa using hh)
        (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x52 (m := 2) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 2) (by norm_num) rfl
    (x := ScriptNum.encode (c : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (nonneg_complete hv (by simp [hexec]) (by simpa using hh) hc rfl
      (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (enc64_complete hv (by simp [hexec]) (by simpa using hh) rfl hsl
      (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by simp [hexec]) rfl)
      (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x57 (m := 7) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 7) (by norm_num) rfl
    (x := ScriptNum.encode (a : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_addEnc hv (by simp [hexec]) (small_cast ha)
      (small_cast hc) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x57 (m := 7) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 7) (by norm_num) rfl
    (x := ScriptNum.encode (a : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x55 (m := 5) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 5) (by norm_num) rfl
    (x := (List.replicate (4 - (ScriptNum.encode (a : Int)).length) 0)) (by simp)
        (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x55 (m := 5) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 5) (by norm_num) rfl
    (x := (List.replicate (ScriptNum.encode (a : Int)).length 0)) (by simp) (by simpa using hh)
        (by simp; omega)) ?_
  refine Eq.trans (enc64_complete hv (by simp [hexec]) (by simpa using hh) rfl hal
      (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 6) (by norm_num) rfl
    (x := nh) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x52 (m := 2) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 2) (by norm_num) rfl
    (x := (sh ++ (pad4 (ScriptNum.encode (c : Int)) ++ [0, 0, 0, 0,
        1]))) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 4) (by norm_num) rfl
    (x := dir) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (condSwap_eq hv (by simp [hexec]) (by simpa using hh) rfl hdir
      (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x58 (m := 8) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 8) (by norm_num) rfl
    (x := np) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_sha256 hv (by simp [hexec])) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x55 (m := 5) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 5) (by norm_num) rfl
    (x := ScriptNum.encode (b : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_addEnc hv (by simp [hexec]) (small_cast hb)
      (small_cast hc) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 4) (by norm_num) rfl
    (x := ScriptNum.encode (b : Int)) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 4) (by norm_num) rfl
    (x := (List.replicate (4 - (ScriptNum.encode (b : Int)).length) 0)) (by simp)
        (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 4) (by norm_num) rfl
    (x := (List.replicate (ScriptNum.encode (b : Int)).length 0)) (by simp) (by simpa using hh)
        (by simp; omega)) ?_
  refine Eq.trans (enc64_complete hv (by simp [hexec]) (by simpa using hh) rfl hbl
      (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 3) (by norm_num) rfl
    (x := oh) (by simp) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (condSwap_eq hv (by simp [hexec]) (by simpa using hh) rfl hdir
      (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by simp [hexec])
      (by simpa using hh) rfl)
    (by rcases hdir with rfl | rfl <;> simp [*]) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_sha256 hv (by simp [hexec])) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by simp [hexec]) rfl)
      (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by simp [hexec]) rfl)
      (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by simp [hexec]) rfl)
      (by simpa using hh)
    (by simp; omega)) ?_
  rfl

end LeanScript.Layertree
