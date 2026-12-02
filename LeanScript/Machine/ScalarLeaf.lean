import Mathlib.Tactic.IntervalCases
import LeanScript.XMacro
import LeanScript.Machine.ScalarSpec

/-!
  # The scalar-state compiler, proved once

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`).

  For every well-formed clause list `sp : ScalarSpec`, the compiled leaf
  `sp.script` is proved against the extended interpreter in both
  directions: an accepting run satisfies `sp.Accepts` with the log it
  returns (`ScalarSpec.sound`), and `sp.Accepts` makes the run return the
  log (`ScalarSpec.complete`). `ScalarSpec.leaf sp hwf` packages them as an
  `XLeafSpec`. Nothing here depends on a particular machine: the counter
  and every other transition written with these clauses are instances.

  Checked claims:
  * `xstep_pushNum`: a minimal number push pushes the number's encoding.
  * `ScalarSpec.tokens_direct`, `ScalarSpec.scan`: the compiled script is
    its tokens' bytes and passes the extended pre-scan.
  * `ScalarSpec.sound`, `ScalarSpec.complete`: the compiled leaf against
    `ScalarSpec.Accepts`.
-/

namespace LeanScript

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext

section pushNum

variable {ops : ExtOpcodes} {v : TxView} {ctx : Context} {n : Nat} {s : XState}

/-- A number below `2 ^ 31` encodes in at most four bytes. -/
theorem encode_nat_length {k : Nat} (hk : k < 2 ^ 31) : (ScriptNum.encode (k : Int)).length ≤ 4 :=
  ScriptNum.encode_length_le (by rw [abs_of_nonneg (by omega)]; push_cast; omega)

/-- `pushNum` of a number below `2 ^ 31` pushes the number's encoding. -/
theorem xstep_pushNum {k : Nat} (hk : k < 2 ^ 31) (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) :
    xstep ops v ctx (pushNum k) n s =
      xok s (ScriptNum.encode (k : Int) :: s.core.stack) s.core.altStack := by
  unfold pushNum
  split_ifs with h0 h16
  · subst h0
    have he : ScriptNum.encode ((0 : Nat) : Int) = [] := by simp
    rw [he]
    exact xstep_zero hv hexec
  · have h1 : 1 ≤ k := by omega
    interval_cases k <;> exact xstep_pushNumber _ rfl rfl hv hexec
  · have hl := encode_nat_length hk
    exact xstep_pushData (t := pushToken (ScriptNum.encode (k : Int)))
      (by
        have : (UInt8.ofNat (ScriptNum.encode (k : Int)).length).toNat =
            (ScriptNum.encode (k : Int)).length := by simp; omega
        simp only [pushToken, this]; omega)
      (by simp only [pushToken]; omega) hv hexec

/-- `pushNum` of a number below `2 ^ 31` is a direct token, no
`OP_CODESEPARATOR`, and no `OP_SUCCESSx` byte the table leaves undefined. -/
theorem pushNum_ok {k : Nat} (hk : k < 2 ^ 31) (ops : ExtOpcodes) :
    tokenIsDirect (pushNum k) = true ∧ (pushNum k).opcode ≠ 0xab ∧
      stillOpSuccess ops (pushNum k).opcode = false := by
  refine ⟨pushNum_isDirect hk, ?_⟩
  unfold pushNum
  split_ifs with h0 h16
  · exact ⟨by decide, by simp [stillOpSuccess, isOpSuccess]⟩
  · have h1 : 1 ≤ k := by omega
    interval_cases k <;> exact ⟨by decide, by simp [stillOpSuccess, isOpSuccess]⟩
  · have hl := encode_nat_length hk
    have hop : (pushToken (ScriptNum.encode (k : Int))).opcode.toNat ≤ 4 := by
      have : (UInt8.ofNat (ScriptNum.encode (k : Int)).length).toNat =
          (ScriptNum.encode (k : Int)).length := by simp; omega
      simp only [pushToken, this]; omega
    refine ⟨fun h => by rw [h] at hop; simp at hop, ?_⟩
    have hns : isOpSuccess (pushToken (ScriptNum.encode (k : Int))).opcode = false := by
      simp only [isOpSuccess, decide_eq_false_iff_not]; omega
    simp [stillOpSuccess, hns]

end pushNum

namespace ScalarSpec

private theorem active_ccv : ExtOpcodes.layertree.active .tapscript 0xc1 = some .ccv := by
  decide
private theorem active_tx : ExtOpcodes.layertree.active .tapscript 0xbf = some .tx := by decide
private theorem read_neg1 : ScriptNum.read true 4 [0x81] = some (-1) := by decide
private theorem read_zero : ScriptNum.read true 4 [] = some 0 := by decide
private theorem encode_selInputAmount : ScriptNum.encode selInputAmount = [0x00, 0x08, 0x01] := by
  decide +kernel
private theorem encode_selOutputSingle : ScriptNum.encode selOutputSingle = [0x00, 0x43] := by
  decide +kernel
private theorem ccvIndex_neg1 (v : TxView) : ccvIndex v [0x81] = some v.index := by
  simp [ccvIndex, read_neg1]
private theorem ccvIndex_zero (v : TxView) : ccvIndex v [] = some 0 := by
  simp [ccvIndex, read_zero]

variable {sp : ScalarSpec}

/-- Every token of a well-formed transition's body and tail is direct, no
`OP_CODESEPARATOR` and no undefined `OP_SUCCESSx` byte. -/
theorem tokens_ok (hwf : sp.WellFormed) :
    ∀ t ∈ sp.tokens, tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧
      stillOpSuccess ExtOpcodes.layertree t.opcode = false := by
  obtain ⟨hk, hstep, hlock⟩ := hwf
  have hp : tokenIsDirect (pushToken sp.key) = true ∧ (pushToken sp.key).opcode ≠ 0xab ∧
      stillOpSuccess ExtOpcodes.layertree (pushToken sp.key).opcode = false := by
    refine ⟨by simp [pushToken, tokenIsDirect, hk], by simp [pushToken, hk], ?_⟩
    simp only [pushToken, hk]
    decide
  have hn := pushNum_ok hstep ExtOpcodes.layertree
  intro t ht
  simp only [tokens, List.mem_append] at ht
  rcases ht with ht | ht
  · simp only [bodyTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hp | exact hn | decide
  · cases hl : sp.lock with
    | none =>
      rw [hl] at ht
      simp only [tailTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; decide
    | some t' =>
      rw [hl] at ht
      have ht' := pushNum_ok (hlock t' hl) ExtOpcodes.layertree
      simp only [tailTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ht' | decide

/-- A well-formed transition's script is its tokens' bytes. -/
theorem tokens_direct (hwf : sp.WellFormed) :
    ∀ t ∈ sp.tokens, tokenIsDirect t = true ∧ t.opcode ≠ 0xab :=
  fun t ht => ⟨(tokens_ok hwf t ht).1, (tokens_ok hwf t ht).2.1⟩

/-- A well-formed transition's script passes the extended pre-scan under
layertree's table. -/
theorem scan (hwf : sp.WellFormed) : xscan ExtOpcodes.layertree sp.script = .exhausted :=
  xscan_encodeTokens fun t ht => ⟨(tokens_ok hwf t ht).1, (tokens_ok hwf t ht).2.2⟩

set_option maxHeartbeats 8000000 in
-- The run is followed token by token, and each step's state is a large term.
/-- **Soundness of the compiled leaf.** For a well-formed clause list, with
BIP65 active, an accepting run of the compiled leaf under layertree's table
satisfies `Accepts` with the log it returns. -/
theorem sound (hwf : sp.WellFormed) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    {ctx : SpendContext} {annex : Option (List UInt8)} {weight : Int}
    {internalKey merkleRoot : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (h : xLeafRun ExtOpcodes.layertree flags ctx annex weight internalKey merkleRoot
      sp.script stack = .ok log) :
    sp.Accepts ctx annex weight merkleRoot stack log := by
  have hwf' := hwf
  obtain ⟨hk, hstep, hlock⟩ := hwf'
  unfold xLeafRun at h
  rw [script, xExecuteWitnessScript_eq_ok_iff (tokens_direct hwf) (scan hwf)] at h
  obtain ⟨-, hsize, sf, hrun, rfl, hfin⟩ := h
  simp only [tokens, bodyTokens, List.cons_append, List.nil_append] at hrun
  have hop : (pushToken sp.key).opcode.toNat ≤ 0x4e := by simp [pushToken, hk]
  have hsz : (pushToken sp.key).data.length ≤ 520 := by simp [pushToken, hk]
  -- <key>
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushData hop hsz rfl rfl) rfl
  -- OP_CHECKSIGVERIFY
  obtain ⟨s₂, h₂, hrun⟩ := xrunTokens_cons_inv hrun
  rw [xstep_checkSigVerify rfl rfl] at h₂
  rcases stack with _ | ⟨sig, rest⟩
  · simp [checkSig, xadv, XState.initial, ExecState.initial, xfinish] at h₂
  rw [checkSig_verify_eq rfl rfl rfl hk] at h₂
  split_ifs at h₂ with hsig hw
  all_goals first | (simp at h₂; done) | skip
  split at h₂
  rotate_left
  · simp at h₂
  rename_i hsch
  rw [xfinish_ok_eq_ok_iff] at h₂
  obtain ⟨-, rfl⟩ := h₂
  have hrun := hrun rfl
  -- OP_DUP -1 0 -1 -1
  obtain ⟨s₃, h₃, -⟩ := xrunTokens_cons_inv hrun
  rcases rest with _ | ⟨x, rest⟩
  · rw [xstep_shuffle 0x76 (op := .dup) rfl rfl (by simp) rfl rfl] at h₃
    simp [shuffle] at h₃
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_dup rfl rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_oneNegate rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_zero rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_oneNegate rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_oneNegate rfl rfl) rfl
  -- OP_CHECKCONTRACTVERIFY (input)
  obtain ⟨s₈, h₈, hrun⟩ := xrunTokens_cons_inv hrun
  rw [xstep_ccv_nums_eq_ok (b := 0xc1) active_ccv rfl rfl rfl (mode := .checkInput) read_neg1
    (ccvIndex_neg1 _)] at h₈
  obtain ⟨coin, hcoin, hspkIn, s₁, ha, -, rfl⟩ := h₈
  rw [ccvAmount_checkInput] at ha
  cases ha
  have hrun := hrun rfl
  -- <step> OP_ADD
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushNum hstep rfl rfl) rfl
  obtain ⟨s₉, h₉, hrun⟩ := xrunTokens_cons_inv hrun
  rw [xstep_add rfl rfl] at h₉
  dsimp only [XState.withStack, xadv] at h₉
  rw [readNumber_encode_nat hstep] at h₉
  cases hn : readNumber x with
  | error e => rw [hn] at h₉; cases h₉
  | ok m =>
  rw [hn] at h₉
  dsimp only at h₉
  rw [xok_eq_ok_iff] at h₉
  obtain ⟨-, rfl⟩ := h₉
  have hrun := hrun rfl
  -- 0 0 -1 0
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_zero rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_zero rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_oneNegate rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_zero rfl rfl) rfl
  -- OP_CHECKCONTRACTVERIFY (output 0, default)
  obtain ⟨s₁₄, h₁₄, hrun⟩ := xrunTokens_cons_inv hrun
  rw [xstep_ccv_nums_eq_ok (b := 0xc1) active_ccv rfl rfl rfl (mode := .default) read_zero
    (ccvIndex_zero _)] at h₁₄
  obtain ⟨out, hout, hspkOut, s₁, ha, -, rfl⟩ := h₁₄
  rw [ccvAmount_default] at ha
  cases ha
  have hrun := hrun rfl
  -- 0x010800 OP_TX
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushData (by decide) (by decide) rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun
    (xstep_txInputAmount (b := 0xbf) active_tx rfl rfl
      (by rw [encode_selInputAmount]; rfl)) rfl
  -- 0 0x4300 OP_TX OP_DROP
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_zero rfl rfl) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushData (by decide) (by decide) rfl rfl) rfl
  have hout' : (TxView.ofSpend ctx internalKey merkleRoot).outputs[0]? = some out := by
    simpa [ccvTarget] using hout
  obtain ⟨-, hrun⟩ := xrun_xok hrun (by
    refine (xstep_txOutput (b := 0xbf) (j := 0)
      (rest := le64 (TxView.ofSpend ctx internalKey merkleRoot).amount :: rest) active_tx ?_ ?_ ?_
      read_zero).trans ?_
    · rfl
    · rfl
    · rw [encode_selOutputSingle]; rfl
    · rw [hout']) rfl
  obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_drop rfl rfl rfl) rfl
  have hcoin' : ctx.spentOutputs[ctx.index]? = some coin := by
    simpa [ccvTarget, TxView.ofSpend] using hcoin
  have hw' : ¬ weight - 50 < 0 := by simpa [xadv, XState.initial, ExecState.initial] using hw
  have hread : ScriptNum.read false 4 x = some m := by
    revert hn; unfold readNumber; split <;> simp_all
  have hamtIn : (TxView.ofSpend ctx internalKey merkleRoot).amount = coin.value := by
    simp [TxView.amount, TxView.ofSpend, hcoin']
  cases hl : sp.lock with
  | none =>
    rw [hl] at hrun
    simp only [tailTokens] at hrun
    -- OP_EQUAL
    obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_equal rfl rfl) rfl
    rw [xrunTokens_nil, Except.ok.injEq] at hrun
    subst hrun
    rcases hfin with hh | ⟨-, -, top, hst, htop⟩
    · simp [xadv, XState.withStack, XState.initial] at hh
    simp only [xadv_stack, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    have heq : le64 (TxView.ofSpend ctx internalKey merkleRoot).amount = le64 out.value := by
      by_contra hne
      simp [encodeBool, hne, castToBool] at htop
    have hamt := le64_injective heq
    refine ⟨sig, x, m, coin, out, rfl, hsig, hsize sig (by simp), hsize x (by simp), by omega,
      hsch, (fun t ht => by rw [hl] at ht; cases ht), hread, hcoin', hspkIn,
      by simpa [ccvTarget, TxView.ofSpend] using hout, hspkOut, ?_, ?_⟩
    · rw [← hamt, hamtIn]
    · simp [ScalarSpec.log, xadv, XState.withStack, XState.initial, TxView.ofSpend_amount]
      rfl
  | some t =>
    rw [hl] at hrun
    simp only [tailTokens] at hrun
    have ht := hlock t hl
    -- OP_EQUALVERIFY
    obtain ⟨s₂₂, h₂₂, hrun⟩ := xrunTokens_cons_inv hrun
    rw [xstep_equalVerify rfl rfl] at h₂₂
    simp only [xadv_stack] at h₂₂
    split_ifs at h₂₂ with heq
    · rw [xok_eq_ok_iff] at h₂₂
      obtain ⟨-, rfl⟩ := h₂₂
      have hrun := hrun rfl
      -- <t> OP_CHECKLOCKTIMEVERIFY
      obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushNum ht rfl rfl) rfl
      obtain ⟨hcl, hrun⟩ := xrun_cltv_inv rfl hrun rfl rfl rfl
      obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_drop rfl rfl rfl) rfl
      obtain ⟨-, hrun⟩ := xrun_xok hrun (xstep_pushNumber 0x51 (m := 1) rfl rfl rfl rfl) rfl
      rw [xrunTokens_nil, Except.ok.injEq] at hrun
      subst hrun
      rcases hfin with hh | ⟨-, -, top, hst, -⟩
      · simp [xadv, XState.withStack, XState.initial] at hh
      simp only [xadv_stack, List.cons.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      have hamt := le64_injective heq
      obtain ⟨n', hr', -, hct⟩ := hcl hcltv
      rw [ScriptNum.read_encode false ((encode_nat_length ht).trans (by omega))] at hr'
      cases hr'
      refine ⟨sig, x, m, coin, out, rfl, hsig, hsize sig (by simp), hsize x (by simp), by omega,
        hsch, ?_, hread, hcoin', hspkIn,
        by simpa [ccvTarget, TxView.ofSpend] using hout, hspkOut, ?_, ?_⟩
      · intro t' ht'
        rw [hl] at ht'
        cases ht'
        exact hct
      · rw [← hamt, hamtIn]
      · simp [ScalarSpec.log, xadv, XState.withStack, XState.initial, TxView.ofSpend_amount]
        rfl

set_option maxHeartbeats 8000000 in
-- The run is followed token by token, and each step's state is a large term.
/-- **Completeness of the compiled leaf.** For a well-formed clause list,
`Accepts` makes the compiled leaf's run under layertree's table return the
log. -/
theorem complete (hwf : sp.WellFormed) {flags : Flags} {ctx : SpendContext}
    {annex : Option (List UInt8)} {weight : Int} {internalKey merkleRoot : List UInt8}
    {stack : List (List UInt8)} {log : List CcvEvent}
    (h : sp.Accepts ctx annex weight merkleRoot stack log) :
    xLeafRun ExtOpcodes.layertree flags ctx annex weight internalKey merkleRoot
      sp.script stack = .ok log := by
  have hwf' := hwf
  obtain ⟨hk, hstep, hlock⟩ := hwf'
  obtain ⟨sig, x, n, coin, out, rfl, hsig, hs1, hs2, hw, hsch, hlt, hn, hcoin, hspkIn, hout,
    hspkOut, hamt, rfl⟩ := h
  unfold xLeafRun
  rw [script, xExecuteWitnessScript_eq_ok_iff (tokens_direct hwf) (scan hwf)]
  refine ⟨by simp, by simp [hs1, hs2], ?_⟩
  simp only [script, tokens, bodyTokens, List.cons_append, List.nil_append] at hsch ⊢
  have hop : (pushToken sp.key).opcode.toNat ≤ 0x4e := by simp [pushToken, hk]
  have hsz : (pushToken sp.key).data.length ≤ 520 := by simp [pushToken, hk]
  have hamt' : (TxView.ofSpend ctx internalKey merkleRoot).amount = coin.value := by
    simp [TxView.amount, TxView.ofSpend, hcoin]
  -- <key>
  refine xrun_xok_step (xstep_pushData hop hsz rfl rfl) rfl (by simp [XState.initial,
    ExecState.initial]) ?_
  -- OP_CHECKSIGVERIFY
  refine xrun_step_ok (by
    rw [xstep_checkSigVerify rfl rfl, checkSig_verify_eq rfl rfl rfl hk]
    dsimp only [xadv, XState.initial, ExecState.initial]
    simp only [hsig, ite_false, show ¬ weight - 50 < 0 by omega, hsch]
    exact (xfinish_ok_eq_ok_iff _ _ _).mpr ⟨by simp, rfl⟩) rfl ?_
  dsimp only
  -- OP_DUP -1 0 -1 -1
  refine xrun_xok_step (xstep_dup rfl rfl rfl) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_oneNegate rfl rfl) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_zero rfl rfl) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_oneNegate rfl rfl) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_oneNegate rfl rfl) rfl (by simp []) ?_
  -- OP_CHECKCONTRACTVERIFY (input)
  refine xrun_step_ok ((xstep_ccv_nums_eq_ok (b := 0xc1) active_ccv rfl rfl rfl
    (mode := .checkInput) read_neg1 (ccvIndex_neg1 _)).mpr
    ⟨coin, by simpa [ccvTarget, TxView.ofSpend] using hcoin,
      by simpa [ccvTaptree, TxView.ofSpend] using hspkIn,
      _, ccvAmount_checkInput _ _ _, by simp [XState.withStack], rfl⟩) rfl ?_
  -- <step> OP_ADD
  refine xrun_xok_step (xstep_pushNum hstep rfl rfl) rfl (by simp [XState.withStack]) ?_
  refine xrun_xok_step (by
    rw [xstep_add rfl rfl]
    dsimp only [xadv, XState.withStack]
    rw [show readNumber x = .ok n by simp [readNumber, hn], readNumber_encode_nat hstep]) rfl
    (by simp []) ?_
  -- 0 0 -1 0
  refine xrun_xok_step (xstep_zero rfl rfl) rfl (by simp [XState.withStack]) ?_
  refine xrun_xok_step (xstep_zero rfl rfl) rfl (by simp [XState.withStack]) ?_
  refine xrun_xok_step (xstep_oneNegate rfl rfl) rfl (by simp [XState.withStack]) ?_
  refine xrun_xok_step (xstep_zero rfl rfl) rfl (by simp [XState.withStack]) ?_
  -- OP_CHECKCONTRACTVERIFY (output 0, default)
  refine xrun_step_ok ((xstep_ccv_nums_eq_ok (b := 0xc1) active_ccv rfl rfl rfl
    (mode := .default) read_zero (ccvIndex_zero _)).mpr
    ⟨out, by simpa [ccvTarget, TxView.ofSpend] using hout,
      by simpa [ccvTaptree, TxView.ofSpend] using hspkOut,
      _, ccvAmount_default _ _ _, by simp [XState.withStack], rfl⟩) rfl ?_
  -- 0x010800 OP_TX
  dsimp only [xadv, XState.withStack, XState.initial, ExecState.initial]
  refine xrun_xok_step (xstep_pushData (by decide) (by decide) rfl rfl) rfl
    (by simp []) ?_
  refine xrun_xok_step (xstep_txInputAmount (b := 0xbf) (rest := []) active_tx rfl rfl
    (by rw [encode_selInputAmount]; rfl)) rfl (by simp []) ?_
  -- 0 0x4300 OP_TX OP_DROP
  refine xrun_xok_step (xstep_zero rfl rfl) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_pushData (by decide) (by decide) rfl rfl) rfl
    (by simp []) ?_
  have hout' : (TxView.ofSpend ctx internalKey merkleRoot).outputs[0]? = some out := by
    simpa [TxView.ofSpend] using hout
  refine xrun_xok_step (by
    refine (xstep_txOutput (b := 0xbf) (j := 0)
      (rest := [le64 (TxView.ofSpend ctx internalKey merkleRoot).amount]) active_tx ?_ ?_ ?_
      read_zero).trans ?_
    · rfl
    · rfl
    · rw [encode_selOutputSingle]; rfl
    · rw [hout']) rfl (by simp []) ?_
  refine xrun_xok_step (xstep_drop rfl rfl rfl) rfl (by simp []) ?_
  cases hl : sp.lock with
  | none =>
    simp only [tailTokens]
    -- OP_EQUAL
    refine xrun_xok_step (xstep_equal rfl rfl) rfl (by simp []) ?_
    refine ⟨_, rfl, ?_, .inr ⟨rfl, rfl, _, rfl, ?_⟩⟩
    · simp [ScalarSpec.log, xadv, TxView.ofSpend_amount]
      rfl
    · simp [hamt', hamt, encodeBool, castToBool]
  | some t =>
    simp only [tailTokens]
    have ht := hlock t hl
    -- OP_EQUALVERIFY
    refine xrun_xok_step (stack := []) (alt := []) (by
      rw [xstep_equalVerify rfl rfl]
      simp [hamt', hamt]) rfl (by simp []) ?_
    -- <t> OP_CHECKLOCKTIMEVERIFY
    refine xrun_xok_step (xstep_pushNum ht rfl rfl) rfl (by simp []) ?_
    have hcl : CltvPasses ⟨flags, .tapscript, ctx.signatureChecker annex
        (some (tapleafHash tapscriptLeafVersion sp.script)), sp.script⟩
        (ScriptNum.encode (t : Int)) := fun _ =>
      ⟨t, ScriptNum.read_encode false ((encode_nat_length ht).trans (by omega)), by omega,
        hlt t hl⟩
    simp only [script, tokens, bodyTokens, List.cons_append, List.nil_append, hl,
      tailTokens] at hcl
    rw [xrun_cltv_eq rfl rfl rfl rfl hcl (by simp [xadv])]
    refine xrun_xok_step (xstep_drop rfl rfl rfl) rfl (by simp []) ?_
    refine xrun_xok_step (xstep_pushNumber 0x51 (m := 1) rfl rfl rfl rfl) rfl (by simp []) ?_
    have h1 : castToBool (ScriptNum.encode 1) = true := by decide +kernel
    refine ⟨_, rfl, ?_, .inr ⟨rfl, rfl, _, rfl, h1⟩⟩
    simp [ScalarSpec.log, xadv, TxView.ofSpend_amount]
    rfl

end ScalarSpec

end LeanScript
