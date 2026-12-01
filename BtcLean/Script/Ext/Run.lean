import BtcLean.Script.Ext.Properties

/-!
  # Run lemmas for the proposed opcodes

  Hoare-style facts for each proposed opcode: under a precondition on the
  stack (and, for `OP_CHECKCONTRACTVERIFY`, on the resolved operands and
  the target), the exact post-state, including the residual and the
  `OP_CHECKCONTRACTVERIFY` log; and, conversely, what a successful run
  implies. Program-leaf proofs compose these with the consensus step
  lemmas (`Ext.Properties`) token by token.

  The step-level lemmas `xstep_of_execOp` and `xstep_of_execOp_halted`
  turn an opcode-level post-state into the step's post-state;
  `xstep_ext_ok_inv` is the converse.

  Checked claims:
  * `xstep_of_execOp`, `xstep_of_execOp_halted`, `xstep_ext_ok_inv`: an
    active token's step is its opcode, then (unless it halted) the
    stack-size check.
  * `opCat_eq`, `opCat_eq_ok_iff`: `OP_CAT` on `x1 x2` with at most 520
    bytes together pushes `x1 ‖ x2`, and only then succeeds.
  * `opCsfs_eq`: `OP_CHECKSIGFROMSTACK` under a 32-byte key: an empty
    signature pushes false; a non-empty one costs 50 weight, fails when the
    budget goes negative, and otherwise pushes true exactly when BIP340
    verification of the message passes, failing otherwise.
  * `opTx_inputAmount`, `opTx_outputSingle`, `opTx_eq_ok_cases`: the two
    modelled `OP_TX` selectors push the current input's amount, and an
    output's amount and scriptPubKey; a successful `OP_TX` was one of them
    or halted on undefined bits.
  * `opCcv_eq`, `opCcv_halt`, `opCcv_eq_ok_iff`: `OP_CHECKCONTRACTVERIFY`
    resolves its operands, checks the target's scriptPubKey against
    `ccvKey`, and applies the amount rule; an undefined mode halts.
  * `ccvAmount_default`, `ccvAmount_deduct`, `ccvAmount_deduct_lt`,
    `ccvAmount_ignore`, `ccvAmount_checkInput`: the per-input amount rule
    of each mode, with the event it logs.
  * `opCcv_default`, `opCcv_deduct`, `opCcv_ignore`, `opCcv_checkInput`:
    the full opcode in each mode.
  * `ccvCheck_nums_iff`: with an empty `<pk>` (NUMS) the check succeeds
    exactly when the target's scriptPubKey is `ccvSpk data taptree` and the
    amount rule succeeds.
-/

namespace BtcLean.Script.Ext

open BtcLean.Script.Interpreter BtcLean.Secp256k1

/-! ## Steps on active tokens -/

/-- In an executing branch, an active token whose opcode runs to a state
that did not halt and has at most 1,000 elements steps to that state with
the opcode position advanced. -/
theorem xstep_of_execOp {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token} {n : Nat}
    {s s₁ : XState} {op : ExtOp} (hact : ops.active ctx.sigVersion t.opcode = some op)
    (hexec : s.core.conditions.all id = true) (hx : execOp op v s = .ok s₁)
    (hh : s₁.halted = false)
    (hroom : s₁.core.stack.length + s₁.core.altStack.length ≤ 1000) :
    xstep ops v ctx t n s =
      .ok { s₁ with core := { s₁.core with opcodePosition := s₁.core.opcodePosition + 1 } } := by
  rw [xstep_ext_exec v n hact hexec, hx]
  simp [hh, checkStackSize_of_le hroom]

/-- In an executing branch, an active token whose opcode halts steps to the
halted state. -/
theorem xstep_of_execOp_halted {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token}
    {n : Nat} {s s₁ : XState} {op : ExtOp} (hact : ops.active ctx.sigVersion t.opcode = some op)
    (hexec : s.core.conditions.all id = true) (hx : execOp op v s = .ok s₁)
    (hh : s₁.halted = true) : xstep ops v ctx t n s = .ok s₁ := by
  rw [xstep_ext_exec v n hact hexec, hx]
  simp [hh]

/-- In an executing branch, a successful step on an active token ran its
opcode to a state that either halted (and is the result) or has at most
1,000 elements and became the result with the opcode position advanced. -/
theorem xstep_ext_ok_inv {ops : ExtOpcodes} {v : TxView} {ctx : Context} {t : Token} {n : Nat}
    {s s' : XState} {op : ExtOp} (hact : ops.active ctx.sigVersion t.opcode = some op)
    (hexec : s.core.conditions.all id = true) (h : xstep ops v ctx t n s = .ok s') :
    ∃ s₁, execOp op v s = .ok s₁ ∧
      ((s₁.halted = true ∧ s' = s₁) ∨
        (s₁.halted = false ∧ s₁.core.stack.length + s₁.core.altStack.length ≤ 1000 ∧
          s' = { s₁ with core := { s₁.core with opcodePosition := s₁.core.opcodePosition + 1 } }))
    := by
  rw [xstep_ext_exec v n hact hexec] at h
  cases hx : execOp op v s with
  | error e => rw [hx] at h; cases h
  | ok s₁ =>
    rw [hx] at h
    refine ⟨s₁, rfl, ?_⟩
    cases hh : s₁.halted
    · simp only [hh, Bool.false_eq_true, ite_false, liftStep_eq_ok_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      obtain ⟨rfl, hroom⟩ := checkStackSize_eq_ok hc
      exact .inr ⟨rfl, hroom, rfl⟩
    · simp only [hh, ite_true, Except.ok.injEq] at h
      exact .inl ⟨rfl, h.symm⟩

/-! ## `OP_CAT` -/

/-- `OP_CAT` on `x1 x2` (top `x2`) of at most 520 bytes together replaces
them with `x1 ‖ x2`. -/
theorem opCat_eq {s : XState} {x1 x2 : List UInt8} {rest : List (List UInt8)}
    (hstack : s.core.stack = x2 :: x1 :: rest) (hlen : x1.length + x2.length ≤ 520) :
    opCat s = .ok (s.withStack ((x1 ++ x2) :: rest)) := by
  simp [opCat, hstack, show ¬ 520 < x1.length + x2.length by omega]

/-- `OP_CAT` succeeds exactly on a stack `x1 x2 …` (top `x2`) of at most 520
bytes together, replacing them with `x1 ‖ x2`. -/
theorem opCat_eq_ok_iff {s s' : XState} :
    opCat s = .ok s' ↔ ∃ x1 x2 rest, s.core.stack = x2 :: x1 :: rest ∧
      x1.length + x2.length ≤ 520 ∧ s' = s.withStack ((x1 ++ x2) :: rest) := by
  constructor
  · intro h
    unfold opCat at h
    split at h
    · rename_i x2 x1 rest hs
      split at h
      · cases h
      · cases h; exact ⟨x1, x2, rest, hs, by omega, rfl⟩
    · cases h
  · rintro ⟨x1, x2, rest, hs, hlen, rfl⟩
    exact opCat_eq hs hlen

/-! ## `OP_CHECKSIGFROMSTACK` -/

/-- `OP_CHECKSIGFROMSTACK` on `sig msg pk` (top `pk`) with a 32-byte key: an
empty signature pushes the empty string; a non-empty one costs 50 weight,
fails when the budget goes negative, and otherwise pushes `[0x01]` when
BIP340 verification of `msg` under `pk` passes and fails when it does
not. -/
theorem opCsfs_eq {s : XState} {pk msg sig : List UInt8} {rest : List (List UInt8)}
    (hstack : s.core.stack = pk :: msg :: sig :: rest) (hpk : pk.length = 32) :
    opCsfs s =
      if sig = [] then .ok (s.withStack ([] :: rest))
      else if s.core.validationWeight - 50 < 0 then
        .error (scriptError .tapscriptValidationWeight)
      else if Schnorr.verify pk msg sig then
        .ok { s with core := { s.core with
          stack := [1] :: rest
          validationWeight := s.core.validationWeight - 50 } }
      else .error (scriptError .schnorrSignature) := by
  have hkne : pk.isEmpty = false := by
    cases pk with
    | nil => simp at hpk
    | cons _ _ => rfl
  unfold opCsfs
  rw [hstack]
  by_cases hs : sig = []
  · subst hs
    simp [hkne, encodeBool, XState.withStack]
  · have hsne : sig.isEmpty = false := by
      cases sig with
      | nil => exact absurd rfl hs
      | cons _ _ => rfl
    by_cases hw : s.core.validationWeight - 50 < 0
    · simp [hs, hsne, hw]
    · cases hv : Schnorr.verify pk msg sig <;>
        simp [hs, hsne, hw, hkne, hpk, hv, encodeBool]

/-! ## `OP_TX` -/

private theorem readMinimal_encode {n : Int} (h : (ScriptNum.encode n).length ≤ 4) :
    readMinimal (ScriptNum.encode n) = .ok n := by
  simp [readMinimal, ScriptNum.read_encode true h]

/-- `OP_TX` with the selector `0x10800` (`INPUT_AMOUNT |
INPUTSELECT_CURRENT`) replaces it with the current input's amount as 8
little-endian bytes. -/
theorem opTx_inputAmount {v : TxView} {s : XState} {rest : List (List UInt8)}
    (hstack : s.core.stack = ScriptNum.encode selInputAmount :: rest) :
    opTx v s = .ok (s.withStack (le64 v.amount :: rest)) := by
  have hr : readMinimal (ScriptNum.encode selInputAmount) = .ok selInputAmount :=
    readMinimal_encode (by decide +kernel)
  simp only [opTx, hstack]
  rw [hr]
  simp [bind, Except.bind, selInputAmount, txDefinedBits]

/-- `OP_TX` with the selector `0x4300` (`OUTPUT_AMOUNT | OUTPUT_SCRIPT |
OUTPUTSELECT_SINGLE`) on an index naming output `out` replaces selector and
index with the output's amount (8 little-endian bytes) and, on top, its
scriptPubKey. -/
theorem opTx_outputSingle {v : TxView} {s : XState} {idxItem : List UInt8} {j : Nat}
    {out : TxOut} {rest : List (List UInt8)}
    (hstack : s.core.stack = ScriptNum.encode selOutputSingle :: idxItem :: rest)
    (hidx : ScriptNum.read true 4 idxItem = some (j : Int)) (hout : v.outputs[j]? = some out) :
    opTx v s = .ok (s.withStack (out.scriptPubKey.code.val :: le64 out.value :: rest)) := by
  have hr : readMinimal (ScriptNum.encode selOutputSingle) = .ok selOutputSingle :=
    readMinimal_encode (by decide +kernel)
  have hi : readMinimal idxItem = .ok (j : Int) := by simp [readMinimal, hidx]
  simp only [opTx, hstack]
  rw [hr]
  simp [hi, hout, bind, Except.bind, selInputAmount, selOutputSingle, txDefinedBits]

/-- A successful `OP_TX` halted on a selector with undefined bits, or was one
of the two modelled selectors with the corresponding post-state. -/
theorem opTx_eq_ok_cases {v : TxView} {s s' : XState} (h : opTx v s = .ok s') :
    ∃ selItem rest sel, s.core.stack = selItem :: rest ∧ readMinimal selItem = .ok sel ∧
      ((txDefinedBits < sel ∧ s' = { s with halted := true }) ∨
       (sel = selInputAmount ∧ s' = s.withStack (le64 v.amount :: rest)) ∨
       (sel = selOutputSingle ∧ ∃ (idxItem : List UInt8) (rest' : List (List UInt8)) (j : Nat)
          (out : TxOut), rest = idxItem :: rest' ∧
          readMinimal idxItem = .ok (j : Int) ∧ v.outputs[j]? = some out ∧
          s' = s.withStack (out.scriptPubKey.code.val :: le64 out.value :: rest'))) := by
  unfold opTx at h
  split at h
  · rename_i selItem rest hs
    cases hr : readMinimal selItem with
    | error e => simp [hr, bind, Except.bind] at h
    | ok sel =>
      simp only [hr, bind, Except.bind] at h
      refine ⟨selItem, rest, sel, hs, hr, ?_⟩
      split_ifs at h with h1 h2 h3 h4
      · cases h; exact .inl ⟨h2, rfl⟩
      · cases h; exact .inr (.inl ⟨h3, rfl⟩)
      · split at h
        · rename_i idxItem rest'
          cases hi : readMinimal idxItem with
          | error e => simp [hi] at h
          | ok idx =>
            simp only [hi] at h
            split_ifs at h with h5
            split at h
            · cases h
            · rename_i out hout
              cases h
              refine .inr (.inr ⟨h4, idxItem, rest', idx.toNat, out, rfl, ?_, hout, rfl⟩)
              rw [hi]; congr 1; omega
        · cases h
  · cases h

/-! ## `OP_CHECKCONTRACTVERIFY` -/

/-- A default check assigns the whole residual to the output, zeroes the
residual, and logs the assignment. -/
theorem ccvAmount_default (i : Nat) (target : TxOut) (s : XState) :
    ccvAmount .default i target s =
      .ok { s with residual := 0, log := s.log ++ [⟨.default, i, s.residual⟩] } := rfl

/-- A deduct check of an output whose amount is at most the residual
subtracts it from the residual and logs the deduction. -/
theorem ccvAmount_deduct (i : Nat) {target : TxOut} {s : XState}
    (h : target.value ≤ s.residual) :
    ccvAmount .deduct i target s =
      .ok { s with
        residual := s.residual - target.value
        log := s.log ++ [⟨.deduct, i, target.value⟩] } := by
  simp [ccvAmount, show ¬ s.residual < target.value from fun h' => absurd h (by
    rw [UInt64.not_le]; exact h')]

/-- A deduct check of an output whose amount exceeds the residual fails. -/
theorem ccvAmount_deduct_lt (i : Nat) {target : TxOut} {s : XState}
    (h : s.residual < target.value) : ccvAmount .deduct i target s = .error .ccvAmount := by
  simp [ccvAmount, h]

/-- An ignore check only logs. -/
theorem ccvAmount_ignore (i : Nat) (target : TxOut) (s : XState) :
    ccvAmount .ignore i target s = .ok { s with log := s.log ++ [⟨.ignore, i, 0⟩] } := rfl

/-- An input check only logs. -/
theorem ccvAmount_checkInput (i : Nat) (target : TxOut) (s : XState) :
    ccvAmount .checkInput i target s = .ok { s with log := s.log ++ [⟨.checkInput, i, 0⟩] } :=
  rfl

private theorem readMinimal_eq_ok {item : List UInt8} {m : Int}
    (h : ScriptNum.read true 4 item = some m) : readMinimal item = .ok m := by
  simp [readMinimal, h]

/-- `OP_CHECKCONTRACTVERIFY` on `data index pk taptree mode` (top `mode`) in
a defined mode, whose index names `i`, whose target is `target`, whose
naked key and taptree tweak to `key`, and whose target's scriptPubKey is
`P2TR(key)`: pops the five and applies the mode's amount rule. -/
theorem opCcv_eq {v : TxView} {s : XState} {modeItem taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {mode : CcvMode} {i : Nat} {target : TxOut}
    {naked key : List UInt8}
    (hstack : s.core.stack = modeItem :: taptree :: pk :: index :: data :: rest)
    (hmode : ScriptNum.read true 4 modeItem = some mode.toInt) (hi : ccvIndex v index = some i)
    (ht : ccvTarget v mode i = some target) (hn : ccvNakedKey v pk = some naked)
    (hk : ccvKey naked data (ccvTaptree v taptree) = some key)
    (hspk : target.scriptPubKey.code.val = p2trScript key) :
    opCcv v s = ccvAmount mode i target (s.withStack rest) := by
  simp [opCcv, hstack, readMinimal_eq_ok hmode, bind, Except.bind, ccvCheck, hi, ht, hn, hk,
    hspk]

/-- `OP_CHECKCONTRACTVERIFY` with an undefined mode halts the script with
success. -/
theorem opCcv_halt {v : TxView} {s : XState} {modeItem taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {m : Int}
    (hstack : s.core.stack = modeItem :: taptree :: pk :: index :: data :: rest)
    (hmode : ScriptNum.read true 4 modeItem = some m) (hund : CcvMode.ofInt m = Option.none) :
    opCcv v s = .ok { s with halted := true } := by
  simp [opCcv, hstack, readMinimal_eq_ok hmode, bind, Except.bind, hund]

/-- `OP_CHECKCONTRACTVERIFY` succeeds exactly when the stack holds the five
operands, the mode reads as a minimal number, and either the mode is
undefined (and the script halts) or the index, target, naked key and key
resolve, the target's scriptPubKey is `P2TR(key)`, and the mode's amount
rule succeeds on the popped state. -/
theorem opCcv_eq_ok_iff {v : TxView} {s s' : XState} :
    opCcv v s = .ok s' ↔ ∃ modeItem taptree pk index data rest m,
      s.core.stack = modeItem :: taptree :: pk :: index :: data :: rest ∧
      ScriptNum.read true 4 modeItem = some m ∧
      ((CcvMode.ofInt m = Option.none ∧ s' = { s with halted := true }) ∨
       ∃ mode i target naked key, CcvMode.ofInt m = some mode ∧ ccvIndex v index = some i ∧
         ccvTarget v mode i = some target ∧ ccvNakedKey v pk = some naked ∧
         ccvKey naked data (ccvTaptree v taptree) = some key ∧
         target.scriptPubKey.code.val = p2trScript key ∧
         ccvAmount mode i target (s.withStack rest) = .ok s') := by
  constructor
  · intro h
    unfold opCcv at h
    split at h
    · rename_i modeItem taptree pk index data rest hs
      cases hr : ScriptNum.read true 4 modeItem with
      | none => simp [readMinimal, hr, bind, Except.bind] at h
      | some m =>
        simp only [readMinimal, hr, bind, Except.bind] at h
        refine ⟨modeItem, taptree, pk, index, data, rest, m, hs, hr, ?_⟩
        cases hm : CcvMode.ofInt m with
        | none => simp only [hm, Except.ok.injEq] at h; exact .inl ⟨rfl, h.symm⟩
        | some mode =>
          simp only [hm, ccvCheck] at h
          refine .inr ⟨mode, ?_⟩
          split at h
          · cases h
          · rename_i i hi
            split at h
            · cases h
            · rename_i target htg
              split at h
              · cases h
              · rename_i naked hn
                split at h
                · cases h
                · rename_i key hk
                  split_ifs at h with hspk
                  exact ⟨i, target, naked, key, rfl, hi, htg, hn, hk, hspk, h⟩
    · cases h
  · rintro ⟨modeItem, taptree, pk, index, data, rest, m, hs, hr, h⟩
    rcases h with ⟨hm, rfl⟩ | ⟨mode, i, target, naked, key, hm, hi, ht, hn, hk, hspk, ha⟩
    · exact opCcv_halt hs hr hm
    · have hmode : m = mode.toInt := by
        cases mode <;> simp [CcvMode.ofInt, CcvMode.toInt] at hm ⊢ <;> split_ifs at hm <;>
          simp_all
      subst hmode
      rw [opCcv_eq hs hr hi ht hn hk hspk, ha]

/-- `OP_CHECKCONTRACTVERIFY` in default mode (`0`): with the operands
resolved and the target matching, it pops the five operands, assigns the
whole residual to output `i`, zeroes the residual, and logs
`⟨default, i, residual⟩`. -/
theorem opCcv_default {v : TxView} {s : XState} {taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {i : Nat} {target : TxOut} {naked key : List UInt8}
    (hstack : s.core.stack = [] :: taptree :: pk :: index :: data :: rest)
    (hi : ccvIndex v index = some i) (ht : v.outputs[i]? = some target)
    (hn : ccvNakedKey v pk = some naked) (hk : ccvKey naked data (ccvTaptree v taptree) = some key)
    (hspk : target.scriptPubKey.code.val = p2trScript key) :
    opCcv v s = .ok { s.withStack rest with
      residual := 0
      log := s.log ++ [⟨.default, i, s.residual⟩] } := by
  rw [opCcv_eq (mode := .default) hstack rfl hi (by simpa [ccvTarget] using ht) hn hk hspk]
  rfl

/-- `OP_CHECKCONTRACTVERIFY` in deduct mode (`2`): with the operands
resolved, the target matching, and output `i`'s amount at most the
residual, it pops the five operands, subtracts the amount from the residual,
and logs `⟨deduct, i, amount⟩`. -/
theorem opCcv_deduct {v : TxView} {s : XState} {taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {i : Nat} {target : TxOut} {naked key : List UInt8}
    (hstack : s.core.stack = [2] :: taptree :: pk :: index :: data :: rest)
    (hi : ccvIndex v index = some i) (ht : v.outputs[i]? = some target)
    (hn : ccvNakedKey v pk = some naked) (hk : ccvKey naked data (ccvTaptree v taptree) = some key)
    (hspk : target.scriptPubKey.code.val = p2trScript key) (hamt : target.value ≤ s.residual) :
    opCcv v s = .ok { s.withStack rest with
      residual := s.residual - target.value
      log := s.log ++ [⟨.deduct, i, target.value⟩] } := by
  rw [opCcv_eq (mode := .deduct) hstack rfl hi (by simpa [ccvTarget] using ht) hn hk hspk]
  exact ccvAmount_deduct i hamt

/-- `OP_CHECKCONTRACTVERIFY` in ignore mode (`1`): with the operands resolved
and the target matching, it pops the five operands and logs
`⟨ignore, i, 0⟩`. -/
theorem opCcv_ignore {v : TxView} {s : XState} {taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {i : Nat} {target : TxOut} {naked key : List UInt8}
    (hstack : s.core.stack = [1] :: taptree :: pk :: index :: data :: rest)
    (hi : ccvIndex v index = some i) (ht : v.outputs[i]? = some target)
    (hn : ccvNakedKey v pk = some naked) (hk : ccvKey naked data (ccvTaptree v taptree) = some key)
    (hspk : target.scriptPubKey.code.val = p2trScript key) :
    opCcv v s = .ok { s.withStack rest with log := s.log ++ [⟨.ignore, i, 0⟩] } := by
  rw [opCcv_eq (mode := .ignore) hstack rfl hi (by simpa [ccvTarget] using ht) hn hk hspk]
  rfl

/-- `OP_CHECKCONTRACTVERIFY` in input mode (`-1`): with the operands resolved
and input `i`'s spent output matching, it pops the five operands and logs
`⟨checkInput, i, 0⟩`. -/
theorem opCcv_checkInput {v : TxView} {s : XState} {taptree pk index data : List UInt8}
    {rest : List (List UInt8)} {i : Nat} {target : TxOut} {naked key : List UInt8}
    (hstack : s.core.stack = [0x81] :: taptree :: pk :: index :: data :: rest)
    (hi : ccvIndex v index = some i) (ht : v.spentOutputs[i]? = some target)
    (hn : ccvNakedKey v pk = some naked) (hk : ccvKey naked data (ccvTaptree v taptree) = some key)
    (hspk : target.scriptPubKey.code.val = p2trScript key) :
    opCcv v s = .ok { s.withStack rest with log := s.log ++ [⟨.checkInput, i, 0⟩] } := by
  rw [opCcv_eq (mode := .checkInput) hstack rfl hi (by simpa [ccvTarget] using ht) hn hk hspk]
  rfl

/-- With an empty `<pk>` (the NUMS key), data `r` and a taptree operand
naming `m`, the check succeeds exactly when the target's scriptPubKey is
`ccvSpk r m` and the mode's amount rule succeeds. -/
theorem ccvCheck_nums_iff {v : TxView} {mode : CcvMode} {taptree index r : List UInt8}
    {i : Nat} {target : TxOut} {s s' : XState} (hi : ccvIndex v index = some i)
    (ht : ccvTarget v mode i = some target) :
    ccvCheck v mode taptree [] index r s = .ok s' ↔
      ccvSpk r (ccvTaptree v taptree) = some target.scriptPubKey.code.val ∧
        ccvAmount mode i target s = .ok s' := by
  have hn : ccvNakedKey v [] = some numsKey := rfl
  simp only [ccvCheck, hi, ht, hn, ccvSpk]
  cases hk : ccvKey numsKey r (ccvTaptree v taptree) with
  | none => simp
  | some key =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases hspk : target.scriptPubKey.code.val = p2trScript key
    · simp [hspk]
    · simp only [hspk, ite_false, reduceCtorEq, false_iff, not_and]
      intro h; exact absurd h.symm hspk

end BtcLean.Script.Ext
