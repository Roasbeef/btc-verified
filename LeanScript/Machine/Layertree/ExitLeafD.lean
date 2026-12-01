import LeanScript.Machine.Layertree.ExitLeaf
import LeanScript.Machine.Layertree.Levels
import LeanScript.Machine.Layertree.Node

/-!
  # The `EXIT_1` leaf at any depth, proved against the extended interpreter

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `exitScriptD d` is layertree's CCV0 `EXIT_1` script for a dense tree of
  depth `d`, with the empty tree's hash `E_d = (Node.emptyAt d).hash`. It
  is the composition of the depth-2 leaf's macros with `levels d` in place
  of the two levels, so its proofs are the depth-2 proofs with
  `levels_sound` and `levels_complete` (`Levels.lean`).

  `ExitAcceptsD d` is the leaf's meaning: the 15 items of the
  authorisation, output 1 and the leaf record, `d` level witnesses (each a
  sibling hash, a direction and a sibling sum, `levelsWitness`), and the
  four padding items of the old and new sums; the checks are the depth-2
  ones with the roots and sums folded by `levelsAcc`.

  Checked claims:
  * `exit1Tokens_eqD`: the script is the macros' concatenation.
  * `exit_soundD`: an accepting run satisfies `ExitAcceptsD` with the log it
    returns.
  * `exit_completeD`: for `d ≤ 100`, `ExitAcceptsD` with 32-byte sibling
    hashes makes the run return the log.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

/-- The depth-`d` `EXIT_1` script. -/
def exitScriptD (d : Nat) : List UInt8 := exit1Script d (Node.emptyAt d).hash

/-- The leaf hash and set-up tokens, as `ccv0ExitBlock` writes them. -/
theorem exitHead_eq :
    tagged leafPrefix ++ [op 0x6c] ++
        [ltPush nodePrefix, op 0x7b, op 0x7b, ltPush (List.replicate 32 0), op 0x00] =
      exitHead := by
  decide +kernel

/-- The depth-`d` script is its macros in sequence. -/
theorem exit1Tokens_eqD (d : Nat) (E : List UInt8) : exit1Tokens d E =
    exitAuth ++ (pay 1 ++ (leafJoin ++ (exitHead ++ (levels d ++ (checkOld ++ final E))))) := by
  rw [← exitHead_eq]
  simp only [exit1Tokens, exitBlock, List.append_assoc]

/-- Every token of `levels d` is a token of `level`. -/
theorem mem_levels {t : Token} {d : Nat} (h : t ∈ levels d) : t ∈ level := by
  simp only [levels, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨-, rfl⟩, ht⟩ := h
  exact ht

/-- Every token of the depth-`d` script is direct, and none is
`OP_CODESEPARATOR` or an `OP_SUCCESSx` byte under layertree's table. -/
theorem exit1Tokens_directD (d : Nat) :
    ∀ t ∈ exit1Tokens d (Node.emptyAt d).hash, tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧
      stillOpSuccess L t.opcode = false := by
  have hE := Node.emptyAt_hash_length d
  have hp : ltPush (Node.emptyAt d).hash = ⟨32, (Node.emptyAt d).hash⟩ := ltPush_32 hE
  have h1 : ∀ t ∈ exitAuth ++ (pay 1 ++ (leafJoin ++ exitHead)) ++ level ++ checkOld,
      tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧ stillOpSuccess L t.opcode = false := by
    decide +kernel
  have h2 : ∀ (E : List UInt8), E.length = 32 → ∀ t ∈ final E,
      tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧ stillOpSuccess L t.opcode = false := by
    intro E hE t ht
    rw [final_eq hE] at ht
    have hc : ∀ t ∈ [⟨0x7b, []⟩, ⟨0x75, []⟩, ⟨0x78, []⟩, ⟨0x87, []⟩, ⟨0x63, []⟩] ++
        (finalTerm ++ (⟨0x67, []⟩ :: (finalCont ++ [⟨0x68, []⟩]))),
        tokenIsDirect t = true ∧ t.opcode ≠ 0xab ∧ stillOpSuccess L t.opcode = false := by
      decide +kernel
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht
    · exact hc _ (by simp)
    · exact hc _ (by simp)
    · exact hc _ (by simp)
    · refine ⟨?_, show (32 : UInt8) ≠ 0xab by decide,
        show stillOpSuccess L 32 = false by decide⟩
      simp [tokenIsDirect, hE]
    · exact hc _ (by simp at ht ⊢; tauto)
  intro t ht
  rw [exit1Tokens_eqD] at ht
  simp only [List.mem_append] at ht
  rcases ht with h | h | h | h | h | h | h
  · exact h1 t (by simp [h])
  · exact h1 t (by simp [h])
  · exact h1 t (by simp [h])
  · exact h1 t (by simp [h])
  · exact h1 t (by simp [mem_levels h])
  · exact h1 t (by simp [h])
  · exact h2 _ hE t h

/-- The depth-`d` script passes the extended pre-scan. -/
theorem exitScriptD_scan (d : Nat) : xscan L (exitScriptD d) = .exhausted :=
  xscan_encodeTokens fun t ht => ⟨(exit1Tokens_directD d t ht).1, (exit1Tokens_directD d t ht).2.2⟩

/-- The run of the depth-`d` script is the run of its macros. -/
theorem xrunTokens_exit1D {v : TxView} (d : Nat) (E : List UInt8) (c : Context) (s : XState) :
    xrunTokens L v c (exit1Tokens d E) s =
      xrunTokens L v c (exitAuth ++ (pay 1 ++ (leafJoin ++ (exitHead ++ (levels d ++
        (checkOld ++ final E)))))) s := by
  rw [exit1Tokens_eqD]

/-- The sum of a path's sibling sums. -/
def sumC (ws : List (List UInt8 × List UInt8 × Nat)) : Nat := (ws.map fun w => w.2.2).sum

/-- The folded new sum is the start plus the siblings' sums. -/
theorem levelsAcc_fst (np : List UInt8) (ws : List (List UInt8 × List UInt8 × Nat)) :
    ∀ a nh b oh, (levelsAcc np a nh b oh ws).1 = a + sumC ws := by
  induction ws with
  | nil => intros; simp [levelsAcc, sumC]
  | cons w ws ih => intros; simp [levelsAcc, ih, sumC]; ring

/-- The folded old sum is the start plus the siblings' sums. -/
theorem levelsAcc_old (np : List UInt8) (ws : List (List UInt8 × List UInt8 × Nat)) :
    ∀ a nh b oh, (levelsAcc np a nh b oh ws).2.2.1 = b + sumC ws := by
  induction ws with
  | nil => intros; simp [levelsAcc, sumC]
  | cons w ws ih => intros; simp [levelsAcc, ih, sumC]; ring

/-- Along a path passing `LevelsOK` the sums stay below `2 ^ 32`. -/
theorem levelsOK_bound {a b : Nat} {ws : List (List UInt8 × List UInt8 × Nat)}
    (h : LevelsOK a b ws) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    a + sumC ws < 2 ^ 32 ∧ b + sumC ws < 2 ^ 32 := by
  induction ws generalizing a b with
  | nil => simp [sumC]; omega
  | cons w ws ih =>
    obtain ⟨hc, -, -, -, h'⟩ := h
    cases ws with
    | nil => simp [sumC]; omega
    | cons w' ws' =>
      obtain ⟨-, ha', hb', -, -⟩ := id h'
      have := ih h' ha' hb'
      simp only [sumC, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The meaning of the depth-`d` `EXIT_1` leaf, over its `19 + 9 d` stack
items (top first): the depth-2 meaning, with the path's `d` level
witnesses and the roots and sums folded along them. -/
def ExitAcceptsD (d : Nat) (flags : Flags) (ctx : SpendContext) (annex : Option (List UInt8))
    (w : Int) (ik mr : List UInt8) (stack : List (List UInt8)) (log : List CcvEvent) : Prop :=
  let v := TxView.ofSpend ctx ik mr
  let c : Context := ⟨flags, .tapscript,
    ctx.signatureChecker annex (some (tapleafHash tapscriptLeafVersion (exitScriptD d))),
    exitScriptD d⟩
  ∃ ie sig we ze ean wa za an seq nonce ea evk ok ek a8 : List UInt8,
  ∃ ws : List (List UInt8 × List UInt8 × Nat), ∃ ow oz nw nz : List UInt8,
  ∃ (m : Nat) (o1 coin : TxOut),
    let acc := levelsAcc nodePrefix 0 (List.replicate 32 0) m
      (Sha256.sha256 (leafPrefix ++ joinRecord seq nonce ea evk ok ek a8)) ws
    stack = [ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8] ++
      levelsWitness 0 m ws ++ [ow, oz, nw, nz] ∧ ws.length = d ∧
    (∀ x ∈ stack, x.length ≤ 520) ∧
    AuthChecks c w ie sig we ze ean ea evk ok ∧ PayChecks v ek a8 o1 ∧
    LeafFields wa za an seq nonce ea evk ok ek a8 ∧ an = ScriptNum.encode (m : Int) ∧
    LevelsOK 0 m ws ∧
    PadOf (ScriptNum.encode (acc.2.2.1 : Int)) oz ow ∧
    pad4 (ScriptNum.encode (acc.2.2.1 : Int)) ++ [0, 0, 0, 0] = Ext.le64 v.amount ∧
    v.spentOutputs[v.index]? = some coin ∧
    ccvSpk acc.2.2.2 v.merkleRoot = some coin.scriptPubKey.code.val ∧
    ((acc.2.1 = (Node.emptyAt d).hash ∧ log = [deductEvent o1, ⟨.checkInput, v.index, 0⟩]) ∨
      (acc.2.1 ≠ (Node.emptyAt d).hash ∧ PadOf (ScriptNum.encode (acc.1 : Int)) nz nw ∧
        ∃ out0, v.outputs[0]? = some out0 ∧
          ccvSpk acc.2.1 v.merkleRoot = some out0.scriptPubKey.code.val ∧
          pad4 (ScriptNum.encode (acc.1 : Int)) ++ [0, 0, 0, 0] = Ext.le64 out0.value ∧
          log = [deductEvent o1, ⟨.checkInput, v.index, 0⟩,
            ⟨.default, 0, v.amount - o1.value⟩]))

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Soundness of the depth-`d` `EXIT_1` leaf.** An accepting run of the
leaf under layertree's table satisfies `ExitAcceptsD` with the log it
returns. -/
theorem exit_soundD {d : Nat} {flags : Flags} {ctx : SpendContext}
    {annex : Option (List UInt8)} {w : Int} {ik mr : List UInt8} {stack : List (List UInt8)}
    {log : List CcvEvent}
    (h : xLeafRun L flags ctx annex w ik mr (exitScriptD d) stack = .ok log) :
    ExitAcceptsD d flags ctx annex w ik mr stack log := by
  unfold xLeafRun at h
  rw [exitScriptD, exit1Script, xExecuteWitnessScript_eq_ok_iff
    (fun t ht => ⟨(exit1Tokens_directD d t ht).1, (exit1Tokens_directD d t ht).2.1⟩)
    (exitScriptD_scan d)] at h
  obtain ⟨-, hsize, sf, h, rfl, hfin⟩ := h
  rw [xrunTokens_exit1D] at h
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, R, rfl, hauth, h⟩ :=
    exitAuth_sound rfl rfl rfl rfl rfl hsize h
  obtain ⟨ok, ek, a8, R, o1, naked, rfl, ho1, hn, hspk1, hle, ha8, h⟩ :=
    pay_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial]) rfl rfl h
  obtain ⟨hf, h⟩ := leafJoin_sound rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl h
  obtain ⟨⟨m, hm, rfl⟩, -⟩ := id hf
  have h := head_sound rfl (by simp [XState.initial, ExecState.initial])
    (by simp [XState.initial, deducted]) rfl rfl h
  obtain ⟨ws, R, hlen, rfl, hok, h⟩ :=
    levels_sound rfl d (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl h
  have hb := levelsOK_bound hok (by norm_num) hm
  obtain ⟨ow, oz, R, rfl, hpo, hamt, coin, hcoin, hspk, h⟩ :=
    checkOld_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl
      (enc_length_le (by rw [levelsAcc_old]; omega)) h
  obtain ⟨nw, nz, R, rfl, hfin'⟩ :=
    final_sound rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted, inputChecked]) (Node.emptyAt_hash_length d) rfl
      (enc_length_le (by rw [levelsAcc_fst]; omega)) h
  have hR : R = [] := by
    rcases hfin' with ⟨-, h⟩ | ⟨-, -, -, -, -, -, h⟩ <;>
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      rcases hfin with hh | ⟨-, -, top, hst, -⟩
      · simp [XState.initial, deducted, inputChecked, outputAssigned] at hh
      · simp only [xmk_stack, List.cons.injEq] at hst
        exact hst.2
  subst hR
  refine ⟨ie, sig, we, ze, ean, wa, za, ScriptNum.encode (m : Int), seq, nonce, ea, evk, ok, ek,
    a8, ws, ow, oz, nw, nz, m, o1, coin, by simp, hlen, hsize, ?_, ⟨ho1, ⟨naked, hn, hspk1⟩,
    by simpa [XState.initial] using hle, ha8⟩, hf, rfl, hok, hpo, hamt, hcoin, hspk, ?_⟩
  · rcases hauth with ⟨rfl, he⟩ | ⟨rfl, ok', R', hR', hsig⟩
    · exact .inl ⟨rfl, he⟩
    · simp only [List.cons.injEq] at hR'
      obtain ⟨rfl, -⟩ := hR'
      exact .inr ⟨rfl, hsig⟩
  · rcases hfin' with ⟨hE, h⟩ | ⟨hE, hpn, out0, hout, hspk0, hamt0, h⟩
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      exact .inl ⟨hE, by simp [inputChecked, deducted, xlog, XState.initial, deductEvent]⟩
    · rw [xrunTokens_nil, Except.ok.injEq] at h
      subst h
      refine .inr ⟨hE, hpn, out0, hout, hspk0, hamt0, ?_⟩
      simp [outputAssigned, inputChecked, deducted, xlog, XState.initial, deductEvent]

/-- The resource side condition of the depth-`d` leaf: the level witnesses'
sibling hashes (stack items `18 + 9 i`) have 32 bytes. -/
def ExitSideD (d : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ i < d, ∀ x, stack[18 + 9 * i]? = some x → x.length = 32

/-- Item `9 i + 3` of a path's witness is level `i`'s sibling hash. -/
theorem levelsWitness_getElem (ws : List (List UInt8 × List UInt8 × Nat)) :
    ∀ (a b i : Nat) (hi : i < ws.length),
      (levelsWitness a b ws)[9 * i + 3]? = some (ws[i]'hi).1 := by
  induction ws with
  | nil => intro _ _ _ hi; simp at hi
  | cons w ws ih =>
    intro a b i hi
    cases i with
    | zero => simp [levelsWitness, levelWitness, padItems]
    | succ i =>
      have hl : (levelWitness a b w).length = 9 := by simp [levelWitness, padItems]
      simp only [levelsWitness]
      rw [List.getElem?_append_right (by omega), hl,
        show 9 * (i + 1) + 3 - 9 = 9 * i + 3 by omega]
      exact ih _ _ i (by simpa using hi)

set_option maxHeartbeats 8000000 in
-- The macros are applied in sequence; each state is described by `simp` facts.
/-- **Completeness of the depth-`d` `EXIT_1` leaf.** For `d ≤ 100`,
`ExitAcceptsD` with 32-byte sibling hashes makes the leaf's run under
layertree's table return the log. -/
theorem exit_completeD {d : Nat} (hd : d ≤ 100) {flags : Flags} {ctx : SpendContext}
    {annex : Option (List UInt8)} {w : Int} {ik mr : List UInt8} {stack : List (List UInt8)}
    {log : List CcvEvent} (hside : ExitSideD d stack)
    (h : ExitAcceptsD d flags ctx annex w ik mr stack log) :
    xLeafRun L flags ctx annex w ik mr (exitScriptD d) stack = .ok log := by
  obtain ⟨ie, sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok, ek, a8, ws, ow, oz, nw, nz,
    m, o1, coin, rfl, rfl, hsize, hauth, ⟨ho1, ⟨naked, hn, hspk1⟩, hle, rfl⟩, hf, rfl, hok, hpo,
    hamt, hcoin, hspk, hfin⟩ := h
  have hsh : ∀ x ∈ ws, x.1.length = 32 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    apply hside i hi
    rw [show 18 + 9 * i = 15 + (9 * i + 3) by omega, List.append_assoc,
      List.getElem?_append_right (by simp), List.getElem?_append_left
        (by simp [levelsWitness_length]; omega)]
    simpa using levelsWitness_getElem ws 0 m i hi
  obtain ⟨-, hm', -, -, -, hseq, hnon, hea, hevk, hok', hek⟩ := id hf
  obtain ⟨⟨m', hm, hmm⟩, -⟩ := id hf
  have hmm' : m' = m := by exact_mod_cast ScriptNum.encode_injective hmm.symm
  subst hmm'
  have hb := levelsOK_bound hok (by norm_num) hm
  have hrec : (joinRecord seq nonce ea evk ok ek (Ext.le64 o1.value)).length ≤ 456 := by
    simp [joinRecord, hseq, hnon, hea, hevk, hok', hek, Ext.le64]
  unfold xLeafRun
  rw [exitScriptD, exit1Script, xExecuteWitnessScript_eq_ok_iff
    (fun t ht => ⟨(exit1Tokens_directD ws.length t ht).1, (exit1Tokens_directD ws.length t ht).2.1⟩)
    (exitScriptD_scan ws.length)]
  refine ⟨by simp [levelsWitness_length]; omega, hsize, ?_⟩
  rw [xrunTokens_exit1D]
  rcases hauth with ⟨rfl, he⟩ | ⟨rfl, hsig⟩
  on_goal 1 => rw [exitAuth_complete_evict rfl rfl rfl rfl rfl he
      (by simp [XState.initial, ExecState.initial, levelsWitness_length]; omega)]
  on_goal 2 => rw [exitAuth_complete_owner rfl rfl rfl rfl rfl hsig
      (by simp [XState.initial, ExecState.initial, levelsWitness_length]; omega)]
  all_goals
    rw [pay_complete rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial]) rfl rfl ho1 hn hspk1 (by simpa [XState.initial] using hle)
      (by simp [levelsWitness_length, XState.initial, ExecState.initial]; omega)]
    rw [leafJoin_complete rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl hf
      (by simp [levelsWitness_length, XState.initial, ExecState.initial, deducted]; omega)]
    rw [head_complete rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl rfl hrec
      (by simp [levelsWitness_length, XState.initial, ExecState.initial, deducted]; omega)]
    rw [levels_complete rfl ws (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl hok hsh (by simp) (Sha256.sha256_length _)
      nodePrefix_length
      (by simp [levelsWitness_length, XState.initial, ExecState.initial, deducted]; omega)]
    obtain ⟨hos, rfl, rfl⟩ := hpo
    rw [checkOld_complete rfl (by simp [XState.initial, ExecState.initial])
      (by simp [XState.initial, deducted]) rfl hos hamt hcoin hspk
      (by simp [XState.initial, ExecState.initial, deducted])]
    rw [← List.append_nil (final (Node.emptyAt ws.length).hash)]
    rcases hfin with ⟨hE, rfl⟩ | ⟨hE, ⟨hns, rfl, rfl⟩, out0, hout, hspk0, hamt0, rfl⟩
    · rw [final_complete_empty rfl (by simp [XState.initial, ExecState.initial])
        (by simp [XState.initial, deducted, inputChecked]) (Node.emptyAt_hash_length _) rfl hE
        (by simp [XState.initial, ExecState.initial, deducted, inputChecked])]
      refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, deducted, inputChecked],
        by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
      simp [inputChecked, deducted, xlog, XState.initial, deductEvent]
    · rw [final_complete_output rfl (by simp [XState.initial, ExecState.initial])
        (by simp [XState.initial, deducted, inputChecked]) (Node.emptyAt_hash_length _) rfl hE hns
        hout hspk0 hamt0
        (by simp [XState.initial, ExecState.initial, deducted, inputChecked])]
      refine ⟨_, rfl, ?_, .inr ⟨by simp [XState.initial, deducted, inputChecked, outputAssigned],
        by simp [XState.initial, ExecState.initial], [1], by simp, by decide⟩⟩
      simp [outputAssigned, inputChecked, deducted, xlog, XState.initial, deductEvent]

/-- The depth-`d` `EXIT_1` leaf as an extended program leaf (`d ≤ 100`); its
machine-level use needs BIP65 active. -/
def exitLeafD (d : Nat) (hd : d ≤ 100) : XLeafSpec ExtOpcodes.layertree where
  script := exitScriptD d
  Pre flags := flags.checkLockTimeVerify = true
  Accepts := ExitAcceptsD d
  Side _ _ _ _ _ _ stack := ExitSideD d stack
  sound _ h := exit_soundD h
  complete _ hs h := exit_completeD hd hs h

end LeanScript.Layertree
