import LeanScript.Machine.Layertree.ExitLeafD
import LeanScript.Machine.Layertree.JoinScript

/-!
  # The `JOIN` leaf (dense, one join) proved against the extended interpreter

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `joinScriptD d h key` is layertree's CCV0 `JOIN` script for a dense tree
  of depth `d`, inserting one subtree of height `h` under the operator key
  `key` (`JoinScript.lean`; `JOIN_0` is `h = 0`). It is a signature check
  by the pushed key, the join head (`joinHead`: the new subtree's sum is a
  minimal non-negative number, its hash has 32 bytes, and the accumulators
  start from the new subtree and the empty subtree `E_h` of sum 0), the
  levels from `h` to `d` (`levels_sound`, `levels_complete`), and the same
  input check and final step as `EXIT_1`.

  `JoinAcceptsD d h key` is the leaf's meaning over the stack (top first)
  `sig ns nh`, `d - h` level witnesses and the four padding items of the
  old and new sums: the signature passes for `key`, `ns` encodes a number
  `m < 2 ^ 31`, `nh` has 32 bytes, the old root folded from `E_h` is the
  input's and the new root folded from `(nh, m)` is output 0's (or the
  empty tree's, with no output check).

  Checked claims:
  * `joinTokens_eqD`: the script is the macros' concatenation.
  * `joinHead_sound`, `joinHead_complete`: the join head.
  * `join_soundD`: an accepting run satisfies `JoinAcceptsD` with the log it
    returns.
  * `join_completeD`: for `d ≤ 100`, `JoinAcceptsD` with 32-byte sibling
    hashes makes the run return the log.
  * `joinLeafD`: the leaf as an extended program leaf.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- The join head after `NONNEG`: the new hash's size check and the
accumulators' set-up from the empty subtree hash `E`. -/
def joinHead (E : List UInt8) : List Token :=
  [⟨0x78, []⟩, ⟨0x82, []⟩, ⟨1, [0x20]⟩, ⟨0x88, []⟩, ⟨0x75, []⟩, ⟨64, nodePrefix⟩, ⟨0x7b, []⟩,
   ⟨0x7b, []⟩, ⟨32, E⟩, ⟨0, []⟩, ⟨0x72, []⟩]

/-- The `JOIN` script of depth `d`, height `h` and operator key `key`. -/
def joinScriptD (d h : Nat) (key : List UInt8) : List UInt8 :=
  joinScript d h key (Node.emptyAt h).hash (Node.emptyAt d).hash

/-- The script is the key push, `OP_CHECKSIGVERIFY` and the macros in
sequence. -/
theorem joinTokens_eqD (d h : Nat) {key : List UInt8} (hk : key.length = 32) (E : List UInt8) :
    joinTokens d h key (Node.emptyAt h).hash E =
      ⟨32, key⟩ :: ⟨0xad, []⟩ :: (nonneg ++ (joinHead (Node.emptyAt h).hash ++
        (levels (d - h) ++ (checkOld ++ final E)))) := by
  have h1 : ltNum 32 = ⟨1, [0x20]⟩ := by decide +kernel
  have h2 : ltPush nodePrefix = ⟨64, nodePrefix⟩ := by decide +kernel
  simp only [joinTokens, joinBlock, joinHead, ltPush_32 hk, ltPush_32 (Node.emptyAt_hash_length h),
    h1, h2, List.append_assoc, List.cons_append, List.nil_append]

/-- Every token of the `JOIN` script is direct, and none is
`OP_CODESEPARATOR` or an `OP_SUCCESSx` byte under layertree's table. -/
theorem joinTokens_directD (d h : Nat) {key : List UInt8} (hk : key.length = 32) :
    ∀ t ∈ joinTokens d h key (Node.emptyAt h).hash (Node.emptyAt d).hash,
      tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧ stillOpSuccess L t.opcode = false := by
  have hp : ∀ x : List UInt8, x.length = 32 → tokenIsDirect ⟨32, x⟩ = true ∧
      (32 : UInt8) ≠ 0xab ∧ stillOpSuccess L 32 = false := fun x hx =>
    ⟨by simp [tokenIsDirect, hx], by decide, by decide⟩
  have h1 : ∀ t ∈ [(⟨0xad, []⟩ : Token)] ++ nonneg ++ joinHead (List.replicate 32 0) ++ level ++
      checkOld,
      tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧ stillOpSuccess L t.opcode = false := by
    decide +kernel
  have h2 := exit1Tokens_directD d
  intro t ht
  rw [joinTokens_eqD d h hk] at ht
  simp only [List.mem_cons, List.mem_append] at ht
  rcases ht with rfl | rfl | ht | ht | ht | ht | ht
  · exact hp _ hk
  · exact h1 _ (by simp)
  · exact h1 t (by simp [ht])
  · simp only [joinHead, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
    · exact hp _ (Node.emptyAt_hash_length h)
    · exact h1 _ (by simp [joinHead])
    · exact h1 _ (by simp [joinHead])
  · exact h1 t (by simp [mem_levels ht])
  · exact h1 t (by simp [ht])
  · exact h2 t (by rw [exit1Tokens_eqD]; simp [ht])

/-- The `JOIN` script passes the extended pre-scan. -/
theorem joinScriptD_scan (d h : Nat) {key : List UInt8} (hk : key.length = 32) :
    xscan L (joinScriptD d h key) = .exhausted :=
  xscan_encodeTokens fun t ht =>
    ⟨(joinTokens_directD d h hk t ht).1, (joinTokens_directD d h hk t ht).2.2⟩

set_option maxHeartbeats 2000000 in
-- The macro is followed token by token.
/-- **The join head, soundness.** A successful run through `NONNEG` and the
join head: the stack is `ns nh …` with `ns` the encoding of some `m < 2 ^ 31`
and `nh` of 32 bytes, and the run went on with `ns nh 0 E nodePrefix …`. -/
theorem joinHead_sound (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {E : List UInt8}
    (hE : E.length = 32) {st : List (List UInt8)} (hs : s.core.stack = st)
    (h : xrunTokens L v ctx (nonneg ++ (joinHead E ++ ts)) s = .ok sf) :
    ∃ (m : Nat) (nh : List UInt8) (R : List (List UInt8)),
      st = ScriptNum.encode (m : Int) :: nh :: R ∧ m < 2 ^ 31 ∧ nh.length = 32 ∧
      xrunTokens L v ctx ts
        (xmk s (ScriptNum.encode (m : Int) :: nh :: ScriptNum.encode ((0 : Nat) : Int) :: E ::
          nodePrefix :: R) s.core.altStack s.core.conditions 15) = .ok sf := by
  rcases st with _ | ⟨x, st⟩
  · rw [nonneg_eq] at h
    obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv h
    rw [xstep_shuffle 0x76 (op := .dup) rfl rfl (by simp) hv hexec, hs] at h1
    cases h1
  obtain ⟨⟨m, hm, rfl⟩, h⟩ := nonneg_sound hv hexec hh hs h
  rw [joinHead] at h
  simp only [List.cons_append, List.nil_append] at h
  rcases st with _ | ⟨nh, R⟩
  · obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv h
    rw [xstep_shuffle 0x78 (op := .over) rfl rfl (by simp) hv (by simp [hexec])] at h1
    simp [shuffle] at h1
  obtain ⟨-, h⟩ := xrun_xok h (xstep_over hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨hl, h⟩ := sizeCheck_sound hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv)
    rfl h
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (by decide) (by simp [nodePrefix_length]) hv
    (by simp [hexec])) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_rot hv (by simp [hexec]) rfl) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by decide)
    (by simp [hE]) hv
    (by simp [hexec])) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_zero hv (by simp [hexec])) (by simpa using hh)
  obtain ⟨-, h⟩ := xrun_xok h (xstep_twoSwap hv (by simp [hexec]) rfl) (by simpa using hh)
  refine ⟨m, nh, R, rfl, hm, hl, ?_⟩
  rw [encode_zero]
  simpa using h

set_option maxHeartbeats 2000000 in
-- The macro is followed token by token.
/-- **The join head, completeness.** On `ns nh …` with `ns` the encoding of
some `m < 2 ^ 31` and `nh` of 32 bytes, the run goes on with
`ns nh 0 E nodePrefix …`. -/
theorem joinHead_complete (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false) {E : List UInt8}
    (hE : E.length = 32) {m : Nat} (hm : m < 2 ^ 31) {nh : List UInt8} (hl : nh.length = 32)
    {R : List (List UInt8)} (hs : s.core.stack = ScriptNum.encode (m : Int) :: nh :: R)
    (hroom : R.length + s.core.altStack.length + 6 ≤ 1000) :
    xrunTokens L v ctx (nonneg ++ (joinHead E ++ ts)) s =
      xrunTokens L v ctx ts
        (xmk s (ScriptNum.encode (m : Int) :: nh :: ScriptNum.encode ((0 : Nat) : Int) :: E ::
          nodePrefix :: R) s.core.altStack s.core.conditions 15) := by
  rw [nonneg_complete hv hexec hh hm hs (by simp; omega), joinHead]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_over hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (sizeCheck_eq hv (by simp [hexec]) (by simpa using hh) (pushesNum_32 hv) rfl
    hl (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData (by decide)
    (by simp [nodePrefix_length]) hv (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_rot hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushData
    (show (32 : UInt8).toNat ≤ 0x4e by decide) (by simp [hE]) hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_zero hv (by simp [hexec]))
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_twoSwap hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  rw [encode_zero]
  simp

/-- The run of the `JOIN` script is the run of its macros. -/
theorem xrunTokens_joinD {v : TxView} (d h : Nat) {key : List UInt8} (hk : key.length = 32)
    (E : List UInt8) (c : Context) (s : XState) :
    xrunTokens L v c (joinTokens d h key (Node.emptyAt h).hash E) s =
      xrunTokens L v c (⟨32, key⟩ :: ⟨0xad, []⟩ :: (nonneg ++ (joinHead (Node.emptyAt h).hash ++
        (levels (d - h) ++ (checkOld ++ final E))))) s := by
  rw [joinTokens_eqD d h hk]

/-- The meaning of the `JOIN` leaf of depth `d`, height `h` and operator
key `key`, over its `7 + 9 (d - h)` stack items (top first): a signature
`sig` that passes for `key`; the new subtree's sum `m < 2 ^ 31` (its
encoding) and 32-byte hash `nh`; the level witnesses; and the padding items
of the old and new sums. The old root folded from `E_h` (sum 0) is the
input's, its sum is the input's amount, and the new root folded from
`(nh, m)` is the empty tree's or output 0's with the new sum. -/
def JoinAcceptsD (d h : Nat) (key : List UInt8) (flags : Flags) (ctx : SpendContext)
    (annex : Option (List UInt8)) (w : Int) (ik mr : List UInt8) (stack : List (List UInt8))
    (log : List CcvEvent) : Prop :=
  let v := TxView.ofSpend ctx ik mr
  let c : Context := ⟨flags, .tapscript,
    ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion (joinScriptD d h key))),
    joinScriptD d h key⟩
  ∃ sig nh : List UInt8, ∃ ws : List (List UInt8 × List UInt8 × Nat),
  ∃ ow oz nw nz : List UInt8, ∃ (m : Nat) (coin : TxOut),
    let acc := levelsAcc nodePrefix m nh 0 (Node.emptyAt h).hash ws
    stack = [sig, ScriptNum.encode (m : Int), nh] ++ levelsWitness m 0 ws ++ [ow, oz, nw, nz] ∧
    ws.length = d - h ∧ (∀ x ∈ stack, x.length ≤ 520) ∧ SigPasses c sig key w ∧
    m < 2 ^ 31 ∧ nh.length = 32 ∧ LevelsOK m 0 ws ∧
    PadOf (ScriptNum.encode (acc.2.2.1 : Int)) oz ow ∧
    pad4 (ScriptNum.encode (acc.2.2.1 : Int)) ++ [0, 0, 0, 0] = Ext.le64 v.amount ∧
    v.spentOutputs[v.index]? = some coin ∧
    ccvSpk acc.2.2.2 v.merkleRoot = some coin.scriptPubKey.code.val ∧
    ((acc.2.1 = (Node.emptyAt d).hash ∧ log = [⟨.checkInput, v.index, 0⟩]) ∨
      (acc.2.1 ≠ (Node.emptyAt d).hash ∧ PadOf (ScriptNum.encode (acc.1 : Int)) nz nw ∧
        ∃ out0, v.outputs[0]? = some out0 ∧
          ccvSpk acc.2.1 v.merkleRoot = some out0.scriptPubKey.code.val ∧
          pad4 (ScriptNum.encode (acc.1 : Int)) ++ [0, 0, 0, 0] = Ext.le64 out0.value ∧
          log = [⟨.checkInput, v.index, 0⟩, ⟨.default, 0, v.amount⟩]))

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Soundness of the `JOIN` leaf.** For a 32-byte operator key, an
accepting run of the leaf under layertree's table satisfies `JoinAcceptsD`
with the log it returns. -/
theorem join_soundD {d h : Nat} {key : List UInt8} (hk : key.length = 32) {flags : Flags}
    {ctx : SpendContext} {annex : Option (List UInt8)} {w : Int} {ik mr : List UInt8}
    {stack : List (List UInt8)} {log : List CcvEvent}
    (hr : xLeafRun L flags ctx annex w ik mr (joinScriptD d h key) stack = .ok log) :
    JoinAcceptsD d h key flags ctx annex w ik mr stack log := by
  unfold xLeafRun at hr
  rw [joinScriptD, joinScript, xExecuteWitnessScript_eq_ok_iff
    (fun t ht => ⟨(joinTokens_directD d h hk t ht).1, (joinTokens_directD d h hk t ht).2.1⟩)
    (joinScriptD_scan d h hk)] at hr
  obtain ⟨-, hsize, sf, hr, rfl, hfin⟩ := hr
  rw [xrunTokens_joinD d h hk] at hr
  obtain ⟨-, hr⟩ := xrun_xok hr (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by decide)
    (by simp [hk]) rfl (by simp [XState.initial, ExecState.initial]))
    (by simp [XState.initial])
  rcases stack with _ | ⟨sig, st⟩
  · obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv hr
    rw [xstep_checkSigVerify rfl (by simp [XState.initial, ExecState.initial])] at h1
    simp [checkSig, XState.initial, ExecState.initial] at h1
  obtain ⟨hsig, hr⟩ := xrun_checkSigVerify_inv rfl hr
    (by simp [XState.initial, ExecState.initial]) (by simp [XState.initial])
    (by simp [XState.initial, ExecState.initial]) rfl
  obtain ⟨m, nh, R, rfl, hm, hnh, hr⟩ := joinHead_sound rfl
    (by simp [XState.initial, ExecState.initial]) (by simp [XState.initial])
    (Node.emptyAt_hash_length h) rfl hr
  obtain ⟨ws, R, hlen, rfl, hok, hr⟩ :=
    levels_sound rfl (d - h) (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial]) rfl hr
  have hb := levelsOK_bound hok hm (by norm_num)
  obtain ⟨ow, oz, R, rfl, hpo, hamt, coin, hcoin, hspk, hr⟩ :=
    checkOld_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial]) rfl
      (enc_length_le (by rw [levelsAcc_old]; omega)) hr
  obtain ⟨nw, nz, R, rfl, hfin'⟩ :=
    final_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, inputChecked]) (Node.emptyAt_hash_length d) rfl
      (enc_length_le (by rw [levelsAcc_fst]; omega)) hr
  have hR : R = [] := by
    rcases hfin' with ⟨-, h⟩ | ⟨-, -, -, -, -, -, h⟩ <;>
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      rcases hfin with hh | ⟨-, -, top, hst, -⟩
      · simp [XState.initial, inputChecked, outputAssigned] at hh
      · simp only [xmk_stack, List.cons.injEq] at hst
        exact hst.2
  subst hR
  refine ⟨sig, nh, ws, ow, oz, nw, nz, m, coin, by simp, hlen, hsize,
    by simpa [XState.initial, ExecState.initial, joinScriptD, joinScript] using hsig, hm, hnh, hok,
    hpo, hamt, hcoin,
    hspk, ?_⟩
  rcases hfin' with ⟨hE, h⟩ | ⟨hE, hpn, out0, hout, hspk0, hamt0, h⟩
  · rw [xrunTokens_nil, Except.ok.injEq] at h
    subst h
    exact .inl ⟨hE, by simp [inputChecked, xlog, XState.initial]⟩
  · rw [xrunTokens_nil, Except.ok.injEq] at h
    subst h
    refine .inr ⟨hE, hpn, out0, hout, hspk0, hamt0, ?_⟩
    simp [outputAssigned, inputChecked, xlog, XState.initial]

/-- The resource side condition of the `JOIN` leaf: the level witnesses'
sibling hashes (stack items `6 + 9 i`) have 32 bytes. -/
def JoinSideD (n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ i < n, ∀ x, stack[6 + 9 * i]? = some x → x.length = 32

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Completeness of the `JOIN` leaf.** For `d ≤ 100` and a 32-byte
operator key, `JoinAcceptsD` with 32-byte sibling hashes makes the leaf's
run under layertree's table return the log. -/
theorem join_completeD {d h : Nat} (hd : d ≤ 100) {key : List UInt8} (hk : key.length = 32)
    {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)} {w : Int}
    {ik mr : List UInt8} {stack : List (List UInt8)} {log : List CcvEvent}
    (hside : JoinSideD (d - h) stack)
    (hacc : JoinAcceptsD d h key flags ctx annex w ik mr stack log) :
    xLeafRun L flags ctx annex w ik mr (joinScriptD d h key) stack = .ok log := by
  obtain ⟨sig, nh, ws, ow, oz, nw, nz, m, coin, rfl, hlen, hsize, hsig, hm, hnh, hok, hpo, hamt,
    hcoin, hspk, hfin⟩ := hacc
  have hsh : ∀ x ∈ ws, x.1.length = 32 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    apply hside i (by omega)
    rw [show 6 + 9 * i = 3 + (9 * i + 3) by omega, List.append_assoc,
      List.getElem?_append_right (by simp), List.getElem?_append_left
        (by simp [levelsWitness_length]; omega)]
    simpa using levelsWitness_getElem ws m 0 i hi
  have hb := levelsOK_bound hok hm (by norm_num)
  unfold xLeafRun
  rw [joinScriptD, joinScript, xExecuteWitnessScript_eq_ok_iff
    (fun t ht => ⟨(joinTokens_directD d h hk t ht).1, (joinTokens_directD d h hk t ht).2.1⟩)
    (joinScriptD_scan d h hk)]
  refine ⟨by simp [levelsWitness_length]; omega, hsize, ?_⟩
  rw [xrunTokens_joinD d h hk]
  rw [xrunTokens_cons_xok_eq (xstep_pushData (show (32 : UInt8).toNat ≤ 0x4e by decide)
    (by simp [hk]) rfl (by simp [XState.initial, ExecState.initial])) (by simp [XState.initial])
    (by simp [XState.initial, ExecState.initial, levelsWitness_length]; omega)]
  rw [xrun_checkSigVerify_eq rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial]) (by simp [XState.initial, ExecState.initial]) rfl
    (by simpa [XState.initial, ExecState.initial, joinScriptD, joinScript] using hsig)
    (by simp [XState.initial, ExecState.initial, levelsWitness_length]; omega)]
  rw [joinHead_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial]) (Node.emptyAt_hash_length h) hm hnh rfl
    (by simp [XState.initial, ExecState.initial, levelsWitness_length]; omega)]
  rw [← hlen, levels_complete rfl ws (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial]) rfl hok hsh hnh (Node.emptyAt_hash_length h) nodePrefix_length
    (by simp [levelsWitness_length, XState.initial, ExecState.initial]; omega)]
  obtain ⟨hos, rfl, rfl⟩ := hpo
  rw [checkOld_complete rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial]) rfl hos hamt hcoin hspk
    (by simp [XState.initial, ExecState.initial])]
  rw [← List.append_nil (final (Node.emptyAt d).hash)]
  rcases hfin with ⟨hE, rfl⟩ | ⟨hE, ⟨hns, rfl, rfl⟩, out0, hout, hspk0, hamt0, rfl⟩
  · rw [final_complete_empty rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, inputChecked]) (Node.emptyAt_hash_length _) rfl hE
      (by simp [XState.initial, ExecState.initial, inputChecked])]
    refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, inputChecked],
      by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
    simp [inputChecked, xlog, XState.initial]
  · rw [final_complete_output rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, inputChecked]) (Node.emptyAt_hash_length _) rfl hE hns
      hout hspk0 hamt0
      (by simp [XState.initial, ExecState.initial, inputChecked])]
    refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, inputChecked, outputAssigned],
      by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
    simp [outputAssigned, inputChecked, xlog, XState.initial]

/-- The `JOIN` leaf of depth `d ≤ 100`, height `h` and a 32-byte operator
key, as an extended program leaf. -/
def joinLeafD (d h : Nat) (hd : d ≤ 100) (key : List UInt8) (hk : key.length = 32) :
    XLeafSpec ExtOpcodes.layertree where
  script := joinScriptD d h key
  Pre _ := True
  Accepts := JoinAcceptsD d h key
  Side _ _ _ _ _ _ stack := JoinSideD (d - h) stack
  sound _ hr := join_soundD hk hr
  complete _ hs hacc := join_completeD hd hk hs hacc

end LeanScript.Layertree
