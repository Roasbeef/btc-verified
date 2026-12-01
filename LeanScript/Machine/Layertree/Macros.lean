import LeanScript.XMacro
import LeanScript.Machine.Layertree.Script

/-!
  # layertree's small macros, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  Checked claims:
  * `padz_sound`, `padz_complete`: `PADZ` on `[x z w]` succeeds exactly
    when `z ‖ w` is four zero bytes and `x` and `z` together are four
    bytes, leaving `x ‖ z`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

/-- The table the macros run under. -/
local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- Under layertree's table, byte `0x7e` is `OP_CAT` in tapscript. -/
theorem active_cat (hv : ctx.sigVersion = .tapscript) :
    ExtOpcodes.layertree.active ctx.sigVersion 0x7e = some .cat := by rw [hv]; decide

/-- `PADZ`, token by token. -/
theorem padz_eq : padz =
    [⟨0x78, []⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩, ⟨4, [0, 0, 0, 0]⟩, ⟨0x88, []⟩, ⟨0x82, []⟩, ⟨0x7b, []⟩,
     ⟨0x82, []⟩, ⟨0x7b, []⟩, ⟨0x93, []⟩, ⟨0x54, []⟩, ⟨0x9d, []⟩, ⟨0x7c, []⟩, ⟨0x7e, []⟩] := by
  decide +kernel


/-- `[0x01]` is true. -/
theorem castToBool_oneByte : castToBool [1] = true := by decide
/-- The empty string is false. -/
theorem castToBool_empty : castToBool [] = false := by decide

/-- The length of a string of at most 520 bytes has magnitude below `2 ^ 31`. -/
theorem len_small {x : List UInt8} (hx : x.length ≤ 520) : |(x.length : Int)| < 2 ^ 31 := by
  rw [abs_of_nonneg (by omega)]; omega


/-- `x` padded with zero bytes to four bytes. -/
def pad4 (x : List UInt8) : List UInt8 := x ++ List.replicate (4 - x.length) 0

/-- `ENC64`'s output on a small number's bytes. -/
def enc9 (x : List UInt8) : List UInt8 := pad4 x ++ [0, 0, 0, 0, 1]

/-- The padding `PADZ` requires of `x`: at most four bytes, `z` the zero
bytes up to four and `w` as many zero bytes as `x` has. -/
def PadOf (x z w : List UInt8) : Prop :=
  x.length ≤ 4 ∧ z = List.replicate (4 - x.length) 0 ∧ w = List.replicate x.length 0

/-- `PADZ`'s padding condition in closed form. -/
theorem padz_cond_iff {x z w : List UInt8} :
    (z ++ w = [0, 0, 0, 0] ∧ x.length + z.length = 4) ↔
      (x.length ≤ 4 ∧ z = List.replicate (4 - x.length) 0 ∧ w = List.replicate x.length 0) := by
  constructor
  · rintro ⟨hzw, hl⟩
    have hall : ∀ b ∈ z ++ w, b = 0 := by rw [hzw]; simp
    have hlen := congrArg List.length hzw
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    refine ⟨by omega, ?_, ?_⟩
    · exact List.eq_replicate_iff.mpr ⟨by omega, fun b hb => hall b (List.mem_append_left _ hb)⟩
    · exact List.eq_replicate_iff.mpr ⟨by omega, fun b hb => hall b (List.mem_append_right _ hb)⟩
  · rintro ⟨hx, rfl, rfl⟩
    refine ⟨?_, by simp; omega⟩
    rw [← List.replicate_add, show 4 - x.length + x.length = 4 by omega]
    rfl

set_option maxHeartbeats 1000000 in
-- The macro is followed token by token.
/-- `PADZ` on `[x z w]` with `x` of at most 520 bytes, soundness in raw form: a
successful run had `z ‖ w` four zero bytes and `x`, `z` four bytes together,
and continued with `x ‖ z`. -/
theorem padz_sound_raw (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {w z x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = w :: z :: x :: rest) (hx : x.length ≤ 520)
    (h : xrunTokens L v ctx (padz ++ ts) s = .ok sf) :
    z ++ w = [0, 0, 0, 0] ∧ x.length + z.length = 4 ∧
      xrunTokens L v ctx ts (xmk s ((x ++ z) :: rest) s.core.altStack s.core.conditions 14) =
        .ok sf := by
  rw [padz_eq] at h
  simp only [List.cons_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by exact hexec) hs) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by exact hexec) rfl) hh
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by exact hexec)) hh
  obtain ⟨hzw, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by exact hexec)) hh
  have hz : z.length ≤ 4 := by
    have := congrArg List.length hzw; simp at this; omega
  obtain ⟨-, h⟩ := xrun_xok h (xstep_size hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_size hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_addEnc hv (by exact hexec) (len_small hx) (len_small
      (by omega)) rfl)
    hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x54 (m := 4) rfl rfl hv (by exact hexec)) hh
  obtain ⟨hsum, -, h⟩ := xrun_iteOk_inv h (xstep_numEqualVerifyEnc hv (by exact hexec)
    (a := (x.length : Int) + z.length) (b := 4) (by rw [abs_of_nonneg (by omega)]; omega)
    (by norm_num) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_swap hv (by exact hexec) rfl) hh
  obtain ⟨-, -,
      h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl) hh
  exact ⟨hzw, by omega, h⟩

set_option maxHeartbeats 1000000 in
-- The macro is followed token by token.
/-- `PADZ` on `[x z w]` in raw form: with `z ‖ w` four zero bytes, `x`, `z` four
bytes together and room, the run continues with `x ‖ z`. -/
theorem padz_complete_raw (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {w z x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = w :: z :: x :: rest) (hzw : z ++ w = [0, 0, 0, 0])
    (hlen : x.length + z.length = 4) (hroom : rest.length + s.core.altStack.length + 4 ≤ 1000) :
    xrunTokens L v ctx (padz ++ ts) s =
      xrunTokens L v ctx ts (xmk s ((x ++ z) :: rest) s.core.altStack s.core.conditions 14) := by
  have hz : z.length + w.length = 4 := by
    have := congrArg List.length hzw; simpa using this
  rw [padz_eq]
  simp only [List.cons_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl)
    (by simp; omega) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by exact hexec)) hzw (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_size hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_size hv (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_addEnc hv (by exact hexec)
    (len_small (by omega)) (len_small (by omega)) rfl) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x54 (m := 4) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_numEqualVerifyEnc hv (by exact hexec)
    (a := (x.length : Int) + z.length) (b := 4) (by rw [abs_of_nonneg (by omega)]; omega)
    (by norm_num) rfl) (by omega) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_swap hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl)
    (by simp; omega) (by exact hh) (by simp; omega)) ?_
  rfl

/-- `PADZ` in closed form, soundness: `[x z w]` with `x` of at most 520
bytes leaves `pad4 x`, `x` has at most four bytes and `z`, `w` are the
zero bytes that pad it. -/
theorem padz_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {w z x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = w :: z :: x :: rest) (hx : x.length ≤ 520)
    (h : xrunTokens L v ctx (padz ++ ts) s = .ok sf) :
    (x.length ≤ 4 ∧ z = List.replicate (4 - x.length) 0 ∧ w = List.replicate x.length 0) ∧
      xrunTokens L v ctx ts (xmk s (pad4 x :: rest) s.core.altStack s.core.conditions 14) =
        .ok sf := by
  obtain ⟨hzw, hl, h⟩ := padz_sound_raw hv hexec hh hs hx h
  obtain ⟨h1, rfl, rfl⟩ := padz_cond_iff.mp ⟨hzw, hl⟩
  exact ⟨⟨h1, rfl, rfl⟩, h⟩

/-- `PADZ` in closed form, completeness. -/
theorem padz_complete (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = List.replicate x.length 0 :: List.replicate (4 - x.length) 0 :: x :: rest)
    (hx : x.length ≤ 4) (hroom : rest.length + s.core.altStack.length + 4 ≤ 1000) :
    xrunTokens L v ctx (padz ++ ts) s =
      xrunTokens L v ctx ts (xmk s (pad4 x :: rest) s.core.altStack s.core.conditions 14) := by
  have := padz_cond_iff.mpr ⟨hx, rfl, rfl⟩
  exact padz_complete_raw hv hexec hh hs this.1 this.2 hroom

/-- `NONNEG`, token by token. -/
theorem nonneg_eq : nonneg = [⟨0x76, []⟩, ⟨0x76, []⟩, ⟨0x90, []⟩, ⟨0x88, []⟩] := rfl

/-- `NONNEG`, soundness: `[x]` stays, and `x` is the encoding of a natural
number below `2 ^ 31`. -/
theorem nonneg_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = x :: rest) (h : xrunTokens L v ctx (nonneg ++ ts) s = .ok sf) :
    (∃ m : Nat, m < 2 ^ 31 ∧ x = ScriptNum.encode (m : Int)) ∧
      xrunTokens L v ctx ts (xmk s (x :: rest) s.core.altStack s.core.conditions 4) = .ok sf := by
  rw [nonneg_eq] at h
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_dup hv hexec hs) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_dup hv (by exact hexec) rfl) hh
  obtain ⟨m, hm, -, h⟩ := xrun_exc_inv h (xstep_abs hv (by exact hexec)) hh
  obtain ⟨hx, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by exact hexec)) hh
  have hlt := abs_lt_of_readNumber hm
  refine ⟨⟨|m|.toNat, by omega, ?_⟩, h⟩
  rw [hx, Int.toNat_of_nonneg (abs_nonneg m)]

/-- `NONNEG`, completeness. -/
theorem nonneg_complete (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {m : Nat}
    (hm : m < 2 ^ 31) {rest : List (List UInt8)}
    (hs : s.core.stack = ScriptNum.encode (m : Int) :: rest)
    (hroom : rest.length + s.core.altStack.length + 3 ≤ 1000) :
    xrunTokens L v ctx (nonneg ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s (ScriptNum.encode (m : Int) :: rest) s.core.altStack s.core.conditions 4) := by
  rw [nonneg_eq]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_dup hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_dup hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_exc_eq (xstep_abs hv (by exact hexec)) (readNumber_encode_nat hm)
    (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by exact hexec))
    (by rw [abs_of_nonneg (by omega)]) (by exact hh) (by simp; omega)) ?_
  rfl

/-- `LE64` is `PADZ` followed by four zero bytes and `OP_CAT`. -/
theorem le64_eq : le64 = padz ++ [⟨4, [0, 0, 0, 0]⟩, ⟨0x7e, []⟩] := by decide +kernel

/-- `ENC64` is `PADZ` followed by `0000 01` and `OP_CAT`. -/
theorem enc64_eq : enc64 = padz ++ [⟨5, [0, 0, 0, 0, 1]⟩, ⟨0x7e, []⟩] := by decide +kernel

/-- `[x z w] → [pad4 x ‖ 0000]`, soundness. -/
theorem le64_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {w z x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = w :: z :: x :: rest) (hx : x.length ≤ 520)
    (h : xrunTokens L v ctx (le64 ++ ts) s = .ok sf) :
    (x.length ≤ 4 ∧ z = List.replicate (4 - x.length) 0 ∧ w = List.replicate x.length 0) ∧
      xrunTokens L v ctx ts
        (xmk s ((pad4 x ++ [0, 0, 0, 0]) :: rest) s.core.altStack s.core.conditions 16) =
        .ok sf := by
  rw [le64_eq, List.append_assoc] at h
  obtain ⟨hc, h⟩ := padz_sound hv hexec hh hs hx h
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by exact hexec)) hh
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by exact hexec) (by exact hh)
    rfl) hh
  exact ⟨hc, h⟩

/-- `[x z w] → [pad4 x ‖ 0000]`, completeness. -/
theorem le64_complete (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = List.replicate x.length 0 :: List.replicate (4 - x.length) 0 :: x :: rest)
    (hx : x.length ≤ 4) (hroom : rest.length + s.core.altStack.length + 4 ≤ 1000) :
    xrunTokens L v ctx (le64 ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s ((pad4 x ++ [0, 0, 0, 0]) :: rest) s.core.altStack s.core.conditions 16) := by
  have hp : (pad4 x).length = 4 := by simp [pad4]; omega
  rw [le64_eq, List.append_assoc, padz_complete hv hexec hh hs hx hroom]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl)
    (by simp [hp]) (by exact hh) (by simp; omega)) ?_
  rfl

/-- `[x z w] → [pad4 x ‖ 0000 ‖ 01]`, soundness. -/
theorem enc64_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {w z x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = w :: z :: x :: rest) (hx : x.length ≤ 520)
    (h : xrunTokens L v ctx (enc64 ++ ts) s = .ok sf) :
    (x.length ≤ 4 ∧ z = List.replicate (4 - x.length) 0 ∧ w = List.replicate x.length 0) ∧
      xrunTokens L v ctx ts
        (xmk s ((pad4 x ++ [0, 0, 0, 0, 1]) :: rest) s.core.altStack s.core.conditions 16) =
        .ok sf := by
  rw [enc64_eq, List.append_assoc] at h
  obtain ⟨hc, h⟩ := padz_sound hv hexec hh hs hx h
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by exact hexec)) hh
  obtain ⟨-, -, h⟩ := xrun_iteErr_inv h (xstep_cat (active_cat hv) (by exact hexec) (by exact hh)
    rfl) hh
  exact ⟨hc, h⟩

/-- `[x z w] → [pad4 x ‖ 0000 ‖ 01]`, completeness. -/
theorem enc64_complete (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = List.replicate x.length 0 :: List.replicate (4 - x.length) 0 :: x :: rest)
    (hx : x.length ≤ 4) (hroom : rest.length + s.core.altStack.length + 4 ≤ 1000) :
    xrunTokens L v ctx (enc64 ++ ts) s =
      xrunTokens L v ctx ts
        (xmk s ((pad4 x ++ [0, 0, 0, 0, 1]) :: rest) s.core.altStack s.core.conditions 16) := by
  have hp : (pad4 x).length = 4 := by simp [pad4]; omega
  rw [enc64_eq, List.append_assoc, padz_complete hv hexec hh hs hx hroom]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteErr_eq (xstep_cat (active_cat hv) (by exact hexec) (by exact hh) rfl)
    (by simp [hp]) (by exact hh) (by simp; omega)) ?_
  rfl

/-- A token pushing the encoding of `k`, at any executing state. -/
def PushesNum (v : TxView) (ctx : Context) (t : Token) (k : Int) : Prop :=
  ∀ s : XState, s.core.conditions.all id = true →
    xstep L v ctx t 0 s = xok s (ScriptNum.encode k :: s.core.stack) s.core.altStack

/-- A number-push opcode pushes its number's encoding. -/
theorem pushesNum_op (hv : ctx.sigVersion = .tapscript) {b : UInt8} {k : Int}
    (hb : Opcode.ofByte b = .pushNumber k) (hns : isOpSuccess b = false) :
    PushesNum v ctx ⟨b, []⟩ k :=
  fun _ hx => xstep_pushNumber b hb hns hv hx

/-- The direct push of `[0x20]` pushes the encoding of 32. -/
theorem pushesNum_32 (hv : ctx.sigVersion = .tapscript) : PushesNum v ctx ⟨1, [0x20]⟩ 32 := by
  intro s hx
  rw [xstep_pushData (t := ⟨1, [0x20]⟩) (by decide) (by decide) hv hx,
    show ([0x20] : List UInt8) = ScriptNum.encode 32 by decide +kernel]

/-- `OP_SIZE <n> OP_EQUALVERIFY OP_DROP` on `[x …]`, soundness: `x` has `n`
bytes, and `x` is dropped. -/
theorem sizeCheck_sound (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {t : Token} {n : Nat}
    (ht : PushesNum v ctx t n) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = x :: rest)
    (h : xrunTokens L v ctx (⟨0x82, []⟩ :: t :: ⟨0x88, []⟩ :: ⟨0x75, []⟩ :: ts) s = .ok sf) :
    x.length = n ∧
      xrunTokens L v ctx ts (xmk s rest s.core.altStack s.core.conditions 4) = .ok sf := by
  obtain ⟨-, h⟩ := xrun_xok h (by rw [xstep_size hv hexec, hs]) hh
  obtain ⟨-, h⟩ := xrun_xok h (ht _ (by exact hexec)) hh
  obtain ⟨he, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by exact hexec) rfl) hh
  exact ⟨by exact_mod_cast ScriptNum.encode_injective he, h⟩

/-- `OP_SIZE <n> OP_EQUALVERIFY OP_DROP` on `[x …]`, completeness. -/
theorem sizeCheck_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {t : Token} {n : Nat}
    (ht : PushesNum v ctx t n) {x : List UInt8} {rest : List (List UInt8)}
    (hs : s.core.stack = x :: rest) (hx : x.length = n)
    (hroom : rest.length + s.core.altStack.length + 3 ≤ 1000) :
    xrunTokens L v ctx (⟨0x82, []⟩ :: t :: ⟨0x88, []⟩ :: ⟨0x75, []⟩ :: ts) s =
      xrunTokens L v ctx ts (xmk s rest s.core.altStack s.core.conditions 4) := by
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_size hv hexec, hs]) hh
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (ht _ (by exact hexec)) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by exact hexec)) (by rw [hx])
    (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  rfl

/-- `OP_NOTIF OP_SWAP OP_ENDIF` on `[dir a b …]`, soundness: `dir` is `[]`
or `[0x01]`, and `a`, `b` are swapped exactly when it is `[]`. -/
theorem condSwap_sound (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {dir a b : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = dir :: a :: b :: rest)
    (h : xrunTokens L v ctx (⟨0x64, []⟩ :: ⟨0x7c, []⟩ :: ⟨0x68, []⟩ :: ts) s = .ok sf) :
    (dir = [] ∨ dir = [1]) ∧
      xrunTokens L v ctx ts
        (xmk s ((if dir = [] then b else a) :: (if dir = [] then a else b) :: rest)
          s.core.altStack s.core.conditions 3) = .ok sf := by
  obtain ⟨hsel, hroom, h⟩ := xrun_opIf_inv 0x64 true rfl rfl hv h hexec hs hh
  refine ⟨hsel, ?_⟩
  rcases hsel with rfl | rfl
  · simp only [↓reduceIte, castToBool_empty, Bool.not_false] at h
    obtain ⟨hroom', h⟩ := xrun_xok h (xstep_swap hv (by simp [hexec]) rfl) hh
    rw [xrun_endif_eq hv rfl (by simpa using hh) hroom'] at h
    simpa using h
  · simp only [↓reduceIte, castToBool_oneByte, Bool.not_true] at h
    rw [show (⟨0x7c, []⟩ :: ⟨0x68, []⟩ :: ts : List Token) = [⟨0x7c, []⟩] ++ (⟨0x68, []⟩ :: ts)
      from rfl, xrunTokens_skip hv (by rw [hv]; decide) _ (by simp) (by simpa using hh)
      (by simpa using hroom)] at h
    rw [xrun_endif_eq hv rfl (by simpa using hh) (by simpa using hroom)] at h
    simpa using h

/-- `OP_NOTIF OP_SWAP OP_ENDIF` on `[dir a b …]`, completeness. -/
theorem condSwap_eq (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {dir a b : List UInt8} {rest : List (List UInt8)} (hs : s.core.stack = dir :: a :: b :: rest)
    (hsel : dir = [] ∨ dir = [1]) (hroom : rest.length + s.core.altStack.length + 2 ≤ 1000) :
    xrunTokens L v ctx (⟨0x64, []⟩ :: ⟨0x7c, []⟩ :: ⟨0x68, []⟩ :: ts) s =
      xrunTokens L v ctx ts
        (xmk s ((if dir = [] then b else a) :: (if dir = [] then a else b) :: rest)
          s.core.altStack s.core.conditions 3) := by
  rw [xrun_opIf_eq 0x64 true rfl rfl hv hexec hs hsel hh (by simp; omega)]
  rcases hsel with rfl | rfl
  · simp only [↓reduceIte, castToBool_empty, Bool.not_false]
    rw [xrunTokens_cons_xok_eq (xstep_swap hv (by simp [hexec]) rfl) (by simpa using hh)
      (by simp; omega), xrun_endif_eq hv rfl (by simpa using hh) (by simp; omega)]
    simp
  · simp only [↓reduceIte, castToBool_oneByte, Bool.not_true]
    rw [show (⟨0x7c, []⟩ :: ⟨0x68, []⟩ :: ts : List Token) = [⟨0x7c, []⟩] ++ (⟨0x68, []⟩ :: ts)
      from rfl, xrunTokens_skip hv (by rw [hv]; decide) _ (by simp) (by simpa using hh)
      (by simp; omega), xrun_endif_eq hv rfl (by simpa using hh) (by simp; omega)]
    simp

end LeanScript.Layertree
