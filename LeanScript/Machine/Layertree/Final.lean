import LeanScript.Machine.Layertree.Pay

/-!
  # `EXIT_1`'s input check and final output check, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `ccv0CheckOld` (dense) on `ns nh os oh np w z …`: the old sum `os`
  padded by `z`, `w` to eight bytes must be the input's amount, and the
  input must be `ccvSpk oh m` for the input's Merkle root `m`
  (`OP_CHECKCONTRACTVERIFY`, input mode); it leaves `ns nh np …`.

  `ccv0FinalMode` (default mode) on `ns nh np w z …`: if the new root `nh`
  is the empty tree's `E`, the items are dropped and the script succeeds;
  otherwise output 0 must be `ccvSpk nh m` (default mode, which assigns
  the residual to output 0) and its amount's eight bytes must be `ns`
  padded by `z`, `w` and four zero bytes. Either way `[0x01]` is left on
  the stack.

  Checked claims:
  * `checkOld_sound`, `checkOld_complete`.
  * `final_sound`, `final_complete_empty`, `final_complete_output`.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- `ccv0CheckOld` (dense), token by token, with `LE64` folded. -/
theorem checkOld_eq : checkOld =
    [⟨0x72, []⟩, ⟨0x56, []⟩, ⟨0x7a, []⟩, ⟨0x56, []⟩, ⟨0x7a, []⟩] ++ le64 ++
      [⟨3, [0, 8, 1]⟩, ⟨0xbf, []⟩, ⟨0x88, []⟩, ⟨1, [0x81]⟩, ⟨0, []⟩, ⟨1, [0x81]⟩, ⟨1, [0x81]⟩,
       ⟨0xc1, []⟩] := by
  decide +kernel

/-- `[0x81]` reads as the input-check mode `-1`. -/
theorem read_checkInput :
    ScriptNum.read true 4 [0x81] = some CcvMode.checkInput.toInt := by decide +kernel

/-- The empty string reads as the default mode `0`. -/
theorem read_default : ScriptNum.read true 4 [] = some CcvMode.default.toInt := by decide +kernel

/-- The index operand `[0x81]` names the current input. -/
theorem ccvIndex_current : ccvIndex v [0x81] = some v.index := by
  unfold ccvIndex
  rw [show ScriptNum.read true 4 [0x81] = some (-1) by decide +kernel]
  simp

/-- The empty index operand names output 0. -/
theorem ccvIndex_zero' : ccvIndex v [] = some 0 := by
  unfold ccvIndex
  rw [show ScriptNum.read true 4 [] = some 0 by decide +kernel]
  simp

/-- The taptree operand `[0x81]` names the input's Merkle root. -/
theorem ccvTaptree_current : ccvTaptree v [0x81] = v.merkleRoot := by simp [ccvTaptree]

/-- The empty key operand names the NUMS key. -/
theorem ccvNakedKey_nil : ccvNakedKey v [] = some numsKey := by simp [ccvNakedKey]

/-- The checks of a NUMS-keyed `OP_CHECKCONTRACTVERIFY` with data `r` and the
current taptree pass exactly when the target pays to `ccvSpk r m`. -/
theorem ccvPasses_nums_iff {mode : CcvMode} {index r : List UInt8} {i : Nat}
    (hi : ccvIndex v index = some i) {s₀ s₁ : XState} :
    CcvPasses v mode [0x81] [] index r s₀ s₁ ↔
      ∃ target, ccvTarget v mode i = some target ∧
        ccvSpk r v.merkleRoot = some target.scriptPubKey.code.val ∧
        ccvAmount mode i target s₀ = .ok s₁ := by
  unfold CcvPasses
  rw [hi]
  simp only [Option.some.injEq, ccvNakedKey_nil, ccvTaptree_current, ccvSpk, exists_and_left,
    exists_eq_left']
  constructor
  · rintro ⟨target, ht, key, hk, hspk, ha⟩
    exact ⟨target, ht, by rw [hk, hspk]; rfl, ha⟩
  · rintro ⟨target, ht, hspk, ha⟩
    cases hk : ccvKey numsKey r v.merkleRoot with
    | none => rw [hk] at hspk; cases hspk
    | some key =>
      rw [hk] at hspk
      simp only [Option.map_some, Option.some.injEq] at hspk
      exact ⟨target, ht, key, rfl, hspk.symm, ha⟩

/-- The state after the input check of the current input. -/
def inputChecked (s : XState) (v : TxView) : XState :=
  xlog s s.residual (s.log ++ [⟨.checkInput, v.index, 0⟩])

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0CheckOld` (dense), soundness.** A successful run through the macro:
two padding items follow, `os` padded to eight bytes is the input's amount,
the input is `ccvSpk oh m`, and the run went on with `ns nh np …` and the
input check logged. -/
theorem checkOld_sound (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {ns nh os oh np : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack = ns :: nh :: os :: oh :: np :: R) (hos : os.length ≤ 520)
    (h : xrunTokens L v ctx (checkOld ++ ts) s = .ok sf) :
    ∃ w z R', R = w :: z :: R' ∧ PadOf os z w ∧ pad4 os ++ [0, 0, 0, 0] = Ext.le64 v.amount ∧
      ∃ coin, v.spentOutputs[v.index]? = some coin ∧
        ccvSpk oh v.merkleRoot = some coin.scriptPubKey.code.val ∧
        xrunTokens L v ctx ts
          (xmk (inputChecked s v) (ns :: nh :: np :: R') s.core.altStack s.core.conditions 29) =
          .ok sf := by
  rw [checkOld_eq] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_twoSwap hv hexec hs) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x56 (m := 6) rfl rfl hv (by exact hexec)) hh
  obtain ⟨x, hx, -, h⟩ := xrun_rollAt_inv hv h (by exact hexec) (k := 6) (by norm_num) rfl hh
  rcases R with _ | ⟨w, _ | ⟨z, R⟩⟩ <;> simp only [List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq, reduceCtorEq, xadv_stack,
          ] at hx
  subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x56 (m := 6) rfl rfl hv (by exact hexec)) hh
  obtain ⟨x, hx, -, h⟩ := xrun_rollAt_inv hv h (by exact hexec) (k := 6) (by norm_num) rfl hh
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
      Option.some.injEq, xadv_stack,
          ] at hx
  subst hx
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
  obtain ⟨hpad, h⟩ := le64_sound hv (by simp [hexec]) (by simpa using hh) rfl hos h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_txInputAmount (b := 0xbf) (active_tx hv) (by simp [hexec])
    (by simpa using hh) (by rw [encode_selIn]; rfl)) (by simpa using hh)
  obtain ⟨hamt, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
    (by simpa using hh)
  obtain ⟨s₁, hp, h⟩ := xrun_ccv_inv (active_ccv hv) h (by simp [hexec]) (by simpa using hh) rfl
    (mode := .checkInput) read_checkInput
  obtain ⟨coin, hcoin, hspk, ha⟩ := (ccvPasses_nums_iff ccvIndex_current).mp hp
  simp only [ccvTarget, ↓reduceIte] at hcoin
  rw [ccvAmount_checkInput] at ha
  cases ha
  exact ⟨w, z, R, rfl, hpad, hamt, coin, hcoin, hspk, h⟩

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0CheckOld` (dense), completeness.** With `os` padded to eight bytes
the input's amount and the input `ccvSpk oh m`, the run goes on with
`ns nh np …` and the input check logged. -/
theorem checkOld_complete (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {ns nh os oh np : List UInt8} {R : List (List UInt8)} {coin : TxOut}
    (hs : s.core.stack = ns :: nh :: os :: oh :: np ::
      List.replicate os.length 0 :: List.replicate (4 - os.length) 0 :: R)
    (hos : os.length ≤ 4) (hamt : pad4 os ++ [0, 0, 0, 0] = Ext.le64 v.amount)
    (hcoin : v.spentOutputs[v.index]? = some coin)
    (hspk : ccvSpk oh v.merkleRoot = some coin.scriptPubKey.code.val)
    (hroom : R.length + s.core.altStack.length + 12 ≤ 1000) :
    xrunTokens L v ctx (checkOld ++ ts) s =
      xrunTokens L v ctx ts
        (xmk (inputChecked s v) (ns :: nh :: np :: R) s.core.altStack s.core.conditions 29) := by
  rw [checkOld_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_twoSwap hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by exact hexec) (k := 6) (by norm_num) rfl
    (x := List.replicate (4 - os.length) 0) (by simp) (by exact hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
    (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by exact hexec) (k := 6) (by norm_num) rfl
    (x := List.replicate os.length 0) (by simp) (by exact hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (le64_complete hv (by simp [hexec]) (by simpa using hh) rfl hos
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_txInputAmount (b := 0xbf) (active_tx hv)
    (by simp [hexec]) (by simpa using hh) (by rw [encode_selIn]; rfl)) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by simp [hexec])) hamt
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_ccv_eq (active_ccv hv) (by simp [hexec]) (by simpa using hh) rfl
    (mode := .checkInput) read_checkInput ((ccvPasses_nums_iff ccvIndex_current).mpr
      ⟨coin, by simpa [ccvTarget] using hcoin, hspk, ccvAmount_checkInput _ _ _⟩)
    (by simp; omega)) ?_
  rfl

/-- The terminal branch of `ccv0FinalMode`. -/
def finalTerm : List Token := [⟨0x6d, []⟩, ⟨0x6d, []⟩, ⟨0x51, []⟩]

/-- The output branch of `ccv0FinalMode` (default mode). -/
def finalCont : List Token :=
  [⟨0x53, []⟩, ⟨0x7a, []⟩, ⟨0x53, []⟩, ⟨0x7a, []⟩] ++ le64 ++
    [⟨0x6b, []⟩, ⟨0, []⟩, ⟨0, []⟩, ⟨1, [0x81]⟩, ⟨0, []⟩, ⟨0xc1, []⟩, ⟨0x6c, []⟩, ⟨0, []⟩,
     ⟨2, [0, 0x43]⟩, ⟨0xbf, []⟩, ⟨0x75, []⟩, ⟨0x88, []⟩, ⟨0x51, []⟩]

/-- A 32-byte string is pushed directly. -/
theorem ltPush_32 {E : List UInt8} (hE : E.length = 32) : ltPush E = ⟨32, E⟩ := by
  match E, hE with
  | a :: b :: c, h =>
    simp only [List.length_cons] at h
    simp only [ltPush, List.length_cons, h]
    rfl

/-- `ccv0FinalMode` (default mode), token by token: the test of the new root
against `E`, `OP_IF`, the terminal branch, `OP_ELSE`, the output branch and
`OP_ENDIF`. -/
theorem final_eq {E : List UInt8} (hE : E.length = 32) : final E =
    [⟨0x7b, []⟩, ⟨0x75, []⟩, ⟨0x78, []⟩, ⟨32, E⟩, ⟨0x87, []⟩, ⟨0x63, []⟩] ++
      (finalTerm ++ (⟨0x67, []⟩ :: (finalCont ++ [⟨0x68, []⟩]))) := by
  rw [← ltPush_32 hE]
  have h1 : roll 3 2 = [⟨0x53, []⟩, ⟨0x7a, []⟩, ⟨0x53, []⟩, ⟨0x7a, []⟩] := by decide +kernel
  have h2 : ltNum 0 = ⟨0, []⟩ := by decide +kernel
  have h3 : ltNum selOutSingle = ⟨2, [0, 0x43]⟩ := by decide +kernel
  have h4 : ltPush [0x81] = ⟨1, [0x81]⟩ := by decide +kernel
  have h5 : ltPush [] = ⟨0, []⟩ := rfl
  simp only [final, h1, h2, h3, h4, h5, finalTerm, finalCont, List.cons_append, List.nil_append,
    List.append_assoc]

/-- Every token of the terminal branch can be passed over in a skipped branch. -/
theorem finalTerm_skip (hv : ctx.sigVersion = .tapscript) :
    finalTerm.all (Skippable L ctx.sigVersion) = true := by
  rw [hv]; decide +kernel

/-- Every token of the output branch can be passed over in a skipped branch. -/
theorem finalCont_skip (hv : ctx.sigVersion = .tapscript) :
    finalCont.all (Skippable L ctx.sigVersion) = true := by
  rw [hv]; decide +kernel

/-- The terminal branch has 3 tokens. -/
theorem finalTerm_length : finalTerm.length = 3 := rfl

/-- The output branch has 33 tokens. -/
theorem finalCont_length : finalCont.length = 33 := by decide +kernel

/-- The number 1 is encoded as `[0x01]`. -/
theorem encode_one : ScriptNum.encode 1 = [1] := by decide +kernel

/-- True is pushed as `[0x01]`. -/
theorem encodeBool_true : encodeBool true = [1] := rfl
/-- False is pushed as the empty string. -/
theorem encodeBool_false : encodeBool false = [] := rfl

/-- The state after the default-mode check of output 0: the residual is
assigned to it. -/
def outputAssigned (s : XState) : XState :=
  xlog s 0 (s.log ++ [⟨.default, 0, s.residual⟩])

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token in both branches.
/-- **`ccv0FinalMode` (default mode), soundness.** A successful run through
the macro: two items follow, and either `nh = E` and the run went on with
`[0x01]`, or `nh ≠ E`, output 0 is `ccvSpk nh m` with `ns`'s amount, and
the run went on with `[0x01]` and the residual assigned to output 0. -/
theorem final_sound (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {E : List UInt8} (hE : E.length = 32) {ns nh np : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack = ns :: nh :: np :: R) (hns : ns.length ≤ 520)
    (h : xrunTokens L v ctx (final E ++ ts) s = .ok sf) :
    ∃ w z R', R = w :: z :: R' ∧
      ((nh = E ∧
          xrunTokens L v ctx ts (xmk s ([1] :: R') s.core.altStack s.core.conditions 44) = .ok sf) ∨
        (nh ≠ E ∧ PadOf ns z w ∧ ∃ out0, v.outputs[0]? = some out0 ∧
          ccvSpk nh v.merkleRoot = some out0.scriptPubKey.code.val ∧
          pad4 ns ++ [0, 0, 0, 0] = Ext.le64 out0.value ∧
          xrunTokens L v ctx ts
            (xmk (outputAssigned s)
                ([1] :: R') s.core.altStack s.core.conditions 44) = .ok sf)) := by
  rw [final_eq hE] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv hexec hs) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by exact hexec) rfl) hh
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by decide)
      (by simp [hE]) hv
    (by exact hexec)) hh
  obtain ⟨-, h⟩ := xrun_xok h (by rw [xstep_equal hv (by exact hexec)]; rfl) hh
  obtain ⟨-, hroom, h⟩ := xrun_opIf_inv 0x63 false rfl rfl hv h (by exact hexec) rfl hh
  by_cases hne : nh = E
  · -- the tree is empty
    subst hne
    simp only [decide_true, encodeBool_true, castToBool_oneByte, Bool.false_eq_true,
      ↓reduceIte] at h
    rw [finalTerm] at h
    simp only [List.cons_append, List.nil_append] at h
    obtain ⟨-, h⟩ := xrun_xok h (xstep_twoDrop hv (by simp [hexec]) rfl) hh
    rcases R with _ | ⟨w, _ | ⟨z, R⟩⟩
    · obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv h
      rw [xstep_shuffle 0x6d (op := .twoDrop) rfl rfl (by simp) hv (by simp [hexec])] at h1
      cases h1
    · obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv h
      rw [xstep_shuffle 0x6d (op := .twoDrop) rfl rfl (by simp) hv (by simp [hexec])] at h1
      cases h1
    obtain ⟨-, h⟩ := xrun_xok h (xstep_twoDrop hv (by simp [hexec]) rfl) hh
    obtain ⟨hroom', h⟩ := xrun_xok h (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
      (by simp [hexec])) hh
    rw [xrun_else_eq hv rfl (by simpa using hh) hroom'] at h
    simp only [Bool.not_true] at h
    rw [xrunTokens_skip hv (finalCont_skip hv) _ (by simp) (by simpa using hh) hroom'] at h
    rw [xrun_endif_eq hv rfl (by simpa using hh) hroom', finalCont_length] at h
    simp only [encode_one] at h
    exact ⟨w, z, R, rfl, .inl ⟨rfl, h⟩⟩
  · -- output 0 carries the new tree
    simp only [hne, decide_false, encodeBool_false, castToBool_empty, Bool.false_eq_true,
      ↓reduceIte] at h
    rw [xrunTokens_skip hv (finalTerm_skip hv) _ (by simp) (by simpa using hh)
      (by simpa using hroom), finalTerm_length] at h
    rw [xrun_else_eq hv rfl (by simpa using hh) (by simpa using hroom)] at h
    simp only [Bool.not_false] at h
    rw [finalCont] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x53 (m := 3) rfl rfl hv (by simp [hexec])) hh
    obtain ⟨x, hx, -, h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 3) (by norm_num) rfl hh
    rcases R with _ | ⟨w, _ | ⟨z, R⟩⟩ <;> simp only [List.getElem?_cons_succ,
        List.getElem?_cons_zero, List.getElem?_nil, Option.some.injEq, reduceCtorEq, xadv_stack,
            xmk_stack] at hx
    subst hx
    try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x53 (m := 3) rfl rfl hv (by simp [hexec])) hh
    obtain ⟨x, hx, -, h⟩ := xrun_rollAt_inv hv h (by simp [hexec]) (k := 3) (by norm_num) rfl hh
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero,
        Option.some.injEq, xadv_stack, xmk_stack,
            ] at hx
    subst hx
    try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h
    obtain ⟨hpad, h⟩ := le64_sound hv (by simp [hexec]) (by simpa using hh) rfl hns h
    obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by simp [hexec]) rfl) (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by simp [hexec])) (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by simp [hexec])) (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
      (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by simp [hexec])) (by simpa using hh)
    obtain ⟨s₁, hp, h⟩ := xrun_ccv_inv (active_ccv hv) h (by simp [hexec]) (by simpa using hh)
      rfl (mode := .default) read_default
    obtain ⟨out0, hout, hspk, ha⟩ := (ccvPasses_nums_iff ccvIndex_zero').mp hp
    simp only [ccvTarget, reduceCtorEq, ↓reduceIte] at hout
    rw [ccvAmount_default] at ha
    cases ha
    obtain ⟨-, h⟩ := xrun_xok h (xstep_fromAlt hv (by simp [hexec]) (by simp only [xadv_altStack,
        xadv_stack, xadv_conditions, xmk_xadv, Nat.reduceAdd, xmk_stack, xmk_altStack,
        xmk_conditions, xmk_xmk, xadv_xmk, List.eraseIdx_cons_succ, List.eraseIdx_zero,
        List.tail_cons, withStack_log, xmk_log, withStack_residual, xmk_residual, withStack_halted,
        xmk_halted, ccvNext_altStack, withStack_altStack, List.cons.injEq]; exact ⟨rfl, rfl⟩))
      (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by simp [hexec])) (by simpa using hh)
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by decide) hv (by simp [hexec]))
      (by simpa using hh)
    simp only [xadv_altStack, xmk_altStack,
      xadv_stack, xmk_stack, ccvNext_stack, withStack_stack] at h
    obtain ⟨o, ho, h⟩ := xrun_txOutput_inv (active_tx hv) h (by simp [hexec]) (by simpa using hh)
      (by rw [encode_selOut]; rfl) (j := 0) (by decide +kernel)
    rw [hout] at ho
    cases ho
    obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by simp [hexec]) rfl) (by simpa using hh)
    obtain ⟨heq, -, h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by simp [hexec]))
      (by simpa using hh)
    obtain ⟨hroom', h⟩ := xrun_xok h (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
      (by simp [hexec])) (by simpa using hh)
    rw [xrun_endif_eq hv rfl (by simpa using hh) hroom'] at h
    simp only [encode_one] at h
    exact ⟨w, z, R, rfl, .inr ⟨hne, hpad, out0, hout, hspk, heq, h⟩⟩

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0FinalMode`, completeness when the tree becomes empty.** With
`nh = E` the run goes on with `[0x01]`. -/
theorem final_complete_empty (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {E : List UInt8} (hE : E.length = 32) {ns nh np w z : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack = ns :: nh :: np :: w :: z :: R) (hnh : nh = E)
    (hroom : R.length + s.core.altStack.length + 8 ≤ 1000) :
    xrunTokens L v ctx (final E ++ ts) s =
      xrunTokens L v ctx ts (xmk s ([1] :: R) s.core.altStack s.core.conditions 44) := by
  subst hnh
  rw [final_eq hE]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by
    decide) (by simp [hE]) hv (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_equal hv (by exact hexec)]; rfl)
    (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_opIf_eq 0x63 false rfl rfl hv (by exact hexec) rfl (.inr
      (by simp [encodeBool]))
    (by exact hh) (by simp; omega)) ?_
  simp only [decide_true, encodeBool_true, castToBool_oneByte, Bool.false_eq_true, ↓reduceIte]
  rw [finalTerm]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_twoDrop hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_twoDrop hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_else_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  simp only [Bool.not_true]
  refine Eq.trans (xrunTokens_skip hv (finalCont_skip hv) _ (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_endif_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  simp only [finalCont_length, encode_one]
  rfl

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`ccv0FinalMode` (default mode), completeness when output 0 carries the
new tree.** With `nh ≠ E`, output 0 `ccvSpk nh m` and `ns`'s amount, the
run goes on with `[0x01]` and the residual assigned to output 0. -/
theorem final_complete_output (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    {E : List UInt8} (hE : E.length = 32) {ns nh np : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack = ns :: nh :: np ::
      List.replicate ns.length 0 :: List.replicate (4 - ns.length) 0 :: R)
    (hne : nh ≠ E) (hns : ns.length ≤ 4) {out0 : TxOut} (hout : v.outputs[0]? = some out0)
    (hspk : ccvSpk nh v.merkleRoot = some out0.scriptPubKey.code.val)
    (hamt : pad4 ns ++ [0, 0, 0, 0] = Ext.le64 out0.value)
    (hroom : R.length + s.core.altStack.length + 12 ≤ 1000) :
    xrunTokens L v ctx (final E ++ ts) s =
      xrunTokens L v ctx ts
        (xmk (outputAssigned s) ([1] :: R) s.core.altStack s.core.conditions 44) := by
  have hp : (pad4 ns).length = 4 := by simp [pad4]; omega
  rw [final_eq hE]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by
    decide) (by simp [hE]) hv (by exact hexec)) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (by rw [xstep_equal hv (by exact hexec)]; rfl)
    (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_opIf_eq 0x63 false rfl rfl hv (by exact hexec) rfl (.inl (by simp [hne,
      encodeBool]))
    (by exact hh) (by simp; omega)) ?_
  simp only [hne, decide_false, encodeBool_false, castToBool_empty, Bool.false_eq_true,
    ↓reduceIte]
  refine Eq.trans (xrunTokens_skip hv (finalTerm_skip hv) _ (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_else_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  simp only [Bool.not_false]
  rw [finalCont]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 3) (by norm_num) rfl
    (x := List.replicate (4 - ns.length) 0) (by simp) (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_rollAt_eq hv (by simp [hexec]) (k := 3) (by norm_num) rfl
    (x := List.replicate ns.length 0) (by simp) (by simpa using hh) (by simp; omega)) ?_
  try simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
  refine Eq.trans (le64_complete hv (by simp [hexec]) (by simpa using hh) rfl hns
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by simp [hexec]))
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by simp [hexec]))
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by simp [hexec]))
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_ccv_eq (active_ccv hv) (by simp [hexec]) (by simpa using hh) rfl
    (mode := .default) read_default ((ccvPasses_nums_iff ccvIndex_zero').mpr
      ⟨out0, by simpa [ccvTarget] using hout, hspk, ccvAmount_default _ _ _⟩)
    (by simp; omega)) ?_
  simp only [xadv_altStack, xmk_altStack,
    xadv_stack, xmk_stack]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_fromAlt hv (by simp [hexec])
    (by simp only [xadv_conditions, xmk_xadv, Nat.reduceAdd, xmk_conditions, xmk_xmk, xadv_xmk,
        List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons, withStack_log, xmk_log,
        withStack_residual, xmk_residual, withStack_halted, xmk_halted, ccvNext_altStack,
        withStack_altStack, xmk_altStack, List.cons.injEq]; exact ⟨rfl, rfl⟩)) (by simpa using hh)
    (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by simp [hexec]))
    (by simpa using hh) (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide) (by decide) hv
    (by simp [hexec])) (by simpa using hh) (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrun_txOutput_eq (active_tx hv) (by simp [hexec]) (by simpa using hh)
    (by rw [encode_selOut]; rfl) (j := 0) (by decide +kernel) hout
    (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by simp [hexec])) hamt
    (by simpa using hh) (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x51 (m := 1) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp [ccvNext, XState.withStack]; omega)) ?_
  refine Eq.trans (xrun_endif_eq hv rfl (by simpa using hh)
    (by simp [ccvNext, XState.withStack]; omega)) ?_
  simp only [finalTerm_length, encode_one]
  rfl

end LeanScript.Layertree
