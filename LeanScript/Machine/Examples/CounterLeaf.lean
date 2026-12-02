import LeanScript.XSteps
import LeanScript.XLeafSpec

/-!
  # A counter leaf, proved against the extended interpreter

  **The opcodes of the extended rule set are proposals, not consensus**
  (`BtcLean/Script/Ext/README.md`). The leaf uses the bytes of
  `ExtOpcodes.layertree` (`OP_TX = 0xbf`, `OP_CHECKCONTRACTVERIFY = 0xc1`).

  The smallest state-carrying program leaf: a coin's state is a number `x`
  (a script number, BIP 443's data of its output), and the leaf lets a key
  holder move it to `x + 1` while keeping the amount:

  ```
  <key> OP_CHECKSIGVERIFY                        -- authorised by key
  OP_DUP -1 0 -1 -1 OP_CHECKCONTRACTVERIFY       -- the input is ccvSpk(x, m)
  OP_1ADD 0 0 -1 0 OP_CHECKCONTRACTVERIFY        -- output 0 is ccvSpk(x+1, m),
                                                 --   default amount semantic
  0x010800 OP_TX                                 -- the input's amount
  0 0x4300 OP_TX OP_DROP OP_EQUAL                -- equals output 0's amount
  ```

  with witness `[sig, x]` (top first). `CounterAccepts` is its meaning: the
  stack is exactly `[sig, x]`; the signature is non-empty and the spend's
  tapscript checker accepts it for `key`; `x` reads as a number `n` of at
  most four bytes; the spent output is `ccvSpk x m` and output 0 is
  `ccvSpk (n + 1) m` for the input's Merkle root `m`; output 0's amount is
  the input's; and the log is the input check followed by the default
  check assigning the input's amount to output 0.

  Checked claims:
  * `counterScript_tokens`: the script is its tokens' bytes, every token
    direct and no `OP_CODESEPARATOR`.
  * `counter_sound`: an accepting run of the leaf satisfies
    `CounterAccepts` with the log it returns.
  * `counter_complete`: `CounterAccepts` makes the run return the log.
-/

namespace LeanScript.Machine.Examples

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

/-- The counter leaf's tokens for an authorising key. -/
def counterTokens (key : List UInt8) : List Token :=
  [pushToken key, opToken 0xad,
   opToken 0x76, opToken 0x4f, opToken 0x00, opToken 0x4f, opToken 0x4f, opToken 0xc1,
   opToken 0x8b, opToken 0x00, opToken 0x00, opToken 0x4f, opToken 0x00, opToken 0xc1,
   pushToken [0x00, 0x08, 0x01], opToken 0xbf,
   opToken 0x00, pushToken [0x00, 0x43], opToken 0xbf, opToken 0x75, opToken 0x87]

/-- The counter leaf script. -/
def counterScript (key : List UInt8) : List UInt8 := encodeTokens (counterTokens key)

/-- The log of a counter spend: the input check of the current input and
the default check assigning the input's amount to output 0. -/
def counterLog (ctx : SpendContext) : List CcvEvent :=
  [⟨.checkInput, ctx.index, 0⟩, ⟨.default, 0, ctx.amount⟩]

/-- The meaning of the counter leaf. -/
def CounterAccepts (key : List UInt8) (ctx : SpendContext) (annex : Option (List UInt8))
    (weight : Int) (merkleRoot : List UInt8) (stack : List (List UInt8))
    (log : List CcvEvent) : Prop :=
  ∃ sig x n coin out,
    stack = [sig, x] ∧ sig ≠ [] ∧ sig.length ≤ 520 ∧ x.length ≤ 520 ∧ 50 ≤ weight ∧
    (ctx.signatureChecker annex
      (some (tapleafHash tapscriptLeafVersion (counterScript key)))).checkSchnorr sig key
        0xFFFFFFFF = .ok () ∧
    ScriptNum.read false 4 x = some n ∧
    ctx.spentOutputs[ctx.index]? = some coin ∧
    ccvSpk x merkleRoot = some coin.scriptPubKey.code.val ∧
    ctx.tx.body.outputs.val[0]? = some out ∧
    ccvSpk (ScriptNum.encode (n + 1)) merkleRoot = some out.scriptPubKey.code.val ∧
    out.value = coin.value ∧ log = counterLog ctx

/-- The counter script is its tokens' bytes: every token direct, none an
`OP_CODESEPARATOR`, for a 32-byte key. -/
theorem counterScript_tokens {key : List UInt8} (hk : key.length = 32) :
    ∀ t ∈ counterTokens key, tokenIsDirect t = true ∧ t.opcode ≠ 0xab := by
  have hp : tokenIsDirect (pushToken key) = true ∧ (pushToken key).opcode ≠ 0xab := by
    simp [pushToken, tokenIsDirect, hk]
  intro t ht
  simp only [counterTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hp | decide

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

/-- The counter script passes the extended pre-scan under layertree's
table. -/
theorem counterScript_scan {key : List UInt8} (hk : key.length = 32) :
    xscan ExtOpcodes.layertree (counterScript key) = .exhausted := by
  apply xscan_encodeTokens
  have hp : tokenIsDirect (pushToken key) = true ∧
      stillOpSuccess ExtOpcodes.layertree (pushToken key).opcode = false := by
    refine ⟨by simp [pushToken, tokenIsDirect, hk], ?_⟩
    simp only [pushToken, hk]
    decide
  intro t ht
  simp only [counterTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hp | decide

set_option maxHeartbeats 4000000 in
-- The run is followed token by token, and each step's state is a large term.
/-- **Soundness of the counter leaf.** An accepting run of the counter leaf
under layertree's table, for a 32-byte key, satisfies `CounterAccepts` with
the log it returns. -/
theorem counter_sound {key : List UInt8} (hk : key.length = 32) {flags : Flags}
    {ctx : SpendContext} {annex : Option (List UInt8)} {weight : Int}
    {internalKey merkleRoot : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (h : xLeafRun ExtOpcodes.layertree flags ctx annex weight internalKey merkleRoot
      (counterScript key) stack = .ok log) :
    CounterAccepts key ctx annex weight merkleRoot stack log := by
  unfold xLeafRun at h
  rw [counterScript, xExecuteWitnessScript_eq_ok_iff (counterScript_tokens hk)
    (counterScript_scan hk)] at h
  obtain ⟨-, hsize, sf, hrun, rfl, hfin⟩ := h
  have hop : (pushToken key).opcode.toNat ≤ 0x4e := by simp [pushToken, hk]
  have hsz : (pushToken key).data.length ≤ 520 := by simp [pushToken, hk]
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
  -- OP_1ADD
  obtain ⟨s₉, h₉, hrun⟩ := xrunTokens_cons_inv hrun
  rw [xstep_oneAdd rfl rfl] at h₉
  dsimp only [XState.withStack, xadv] at h₉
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
  -- 0 0x4300 OP_TX OP_DROP OP_EQUAL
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
  have hcoin' : ctx.spentOutputs[ctx.index]? = some coin := by
    simpa [ccvTarget, TxView.ofSpend] using hcoin
  have hw' : ¬ weight - 50 < 0 := by simpa [xadv, XState.initial, ExecState.initial] using hw
  refine ⟨sig, x, m, coin, out, rfl, hsig, hsize sig (by simp), hsize x (by simp), by omega,
    hsch, ?_, hcoin', hspkIn, by simpa [ccvTarget, TxView.ofSpend] using hout, hspkOut, ?_, ?_⟩
  · revert hn; unfold readNumber; split <;> simp_all
  · rw [← hamt]; simp [TxView.amount, TxView.ofSpend, hcoin']
  · simp [counterLog, xadv, XState.withStack, XState.initial, TxView.ofSpend_amount]
    rfl

set_option maxHeartbeats 4000000 in
-- The run is followed token by token, and each step's state is a large term.
/-- **Completeness of the counter leaf.** `CounterAccepts` makes the counter
leaf's run under layertree's table, for a 32-byte key, return the log. -/
theorem counter_complete {key : List UInt8} (hk : key.length = 32) {flags : Flags}
    {ctx : SpendContext} {annex : Option (List UInt8)} {weight : Int}
    {internalKey merkleRoot : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (h : CounterAccepts key ctx annex weight merkleRoot stack log) :
    xLeafRun ExtOpcodes.layertree flags ctx annex weight internalKey merkleRoot
      (counterScript key) stack = .ok log := by
  obtain ⟨sig, x, n, coin, out, rfl, hsig, hs1, hs2, hw, hsch, hn, hcoin, hspkIn, hout, hspkOut,
    hamt, rfl⟩ := h
  unfold xLeafRun
  rw [counterScript] at hsch
  rw [counterScript, xExecuteWitnessScript_eq_ok_iff (counterScript_tokens hk)
    (counterScript_scan hk)]
  refine ⟨by simp, by simp [hs1, hs2], ?_⟩
  have hop : (pushToken key).opcode.toNat ≤ 0x4e := by simp [pushToken, hk]
  have hsz : (pushToken key).data.length ≤ 520 := by simp [pushToken, hk]
  have hv : TxView.ofSpend ctx internalKey merkleRoot = ⟨ctx.index, ctx.spentOutputs,
      ctx.tx.body.outputs.val, internalKey, merkleRoot⟩ := rfl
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
  -- OP_1ADD
  refine xrun_xok_step (by
    rw [xstep_oneAdd rfl rfl]
    dsimp only [xadv, XState.withStack]
    rw [show readNumber x = .ok n by simp [readNumber, hn]]) rfl (by simp []) ?_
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
  -- 0 0x4300 OP_TX OP_DROP OP_EQUAL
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
  refine xrun_xok_step (xstep_equal rfl rfl) rfl (by simp []) ?_
  refine ⟨_, rfl, ?_, .inr ⟨rfl, rfl, _, rfl, ?_⟩⟩
  · simp [counterLog, xadv, TxView.ofSpend_amount]
    rfl
  · simp [hamt', hamt, encodeBool, castToBool]

end LeanScript.Machine.Examples
