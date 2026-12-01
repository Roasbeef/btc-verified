import BtcLean.Script.Ext.CcvLedger

/-!
  # The amount rule does not depend on the order of the inputs

  BIP 443 states its amount rule as sequential pseudocode over a mutable,
  transaction-wide state (`CcvLedger`, `ccvSequential`). `ccvTxOk` states
  it as conditions on the multiset of checks. They agree on every order of
  the checks, so in particular on every order in which a node could
  evaluate the inputs.

  Checked claims:
  * `ccvSequential_iff`: running BIP 443's bookkeeping over a list of
    checks succeeds exactly when `ccvEventsOk` holds of it.
  * `ccvEventsOk_perm`: `ccvEventsOk` does not depend on the order of the
    checks.
  * `ccvTxOk_iff_sequential`: for any reordering of the inputs' logs,
    running BIP 443's pseudocode over the reordered checks succeeds exactly
    when `ccvTxOk` holds; `ccvTxOk_iff_sequential_events`: the same for any
    permutation of all the checks.
-/

namespace BtcLean.Script.Ext

open CcvEvent

section Counts

@[simp] private theorem defaultCount_nil (j : Nat) : defaultCount [] j = 0 := rfl
@[simp] private theorem deductCount_nil (j : Nat) : deductCount [] j = 0 := rfl
@[simp] private theorem defaultTotal_nil (j : Nat) : defaultTotal [] j = 0 := rfl

private theorem defaultCount_cons (e : CcvEvent) (evs : List CcvEvent) (j : Nat) :
    defaultCount (e :: evs) j = defaultCount evs j + if isDefaultTo j e then 1 else 0 := by
  simp [defaultCount, List.countP_cons]

private theorem deductCount_cons (e : CcvEvent) (evs : List CcvEvent) (j : Nat) :
    deductCount (e :: evs) j = deductCount evs j + if isDeductTo j e then 1 else 0 := by
  simp [deductCount, List.countP_cons]

private theorem defaultTotal_cons (e : CcvEvent) (evs : List CcvEvent) (j : Nat) :
    defaultTotal (e :: evs) j = defaultTotal evs j + if isDefaultTo j e then e.amount.toNat
      else 0 := by
  unfold defaultTotal
  by_cases h : isDefaultTo j e
  · simp [h]; omega
  · simp [h]

private theorem defaultTotal_eq_zero {evs : List CcvEvent} {j : Nat}
    (h : defaultCount evs j = 0) : defaultTotal evs j = 0 := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    rw [defaultCount_cons] at h
    rw [defaultTotal_cons]
    by_cases he : isDefaultTo j e <;> simp_all

end Counts

/-- The per-output condition the bookkeeping enforces from state `σ` on the
remaining checks `evs`. -/
private def Remaining (outputs : List TxOut) (σ : CcvLedger) (evs : List CcvEvent) (j : Nat) :
    Prop :=
  (0 < defaultCount evs j →
    σ.minAmount j + defaultTotal evs j ≤ outputValue outputs j ∧ σ.checkedDeduct j = false ∧
      deductCount evs j = 0) ∧
  (0 < deductCount evs j →
    σ.checkedDefault j = false ∧ σ.checkedDeduct j = false ∧ deductCount evs j = 1)

private theorem isDefaultTo_iff (j : Nat) (e : CcvEvent) :
    isDefaultTo j e = true ↔ e.mode = .default ∧ e.index = j := by
  simp [isDefaultTo]

private theorem isDeductTo_iff (j : Nat) (e : CcvEvent) :
    isDeductTo j e = true ↔ e.mode = .deduct ∧ e.index = j := by
  simp [isDeductTo]

private theorem foldlM_isSome_iff (outputs : List TxOut) :
    ∀ (evs : List CcvEvent) (σ : CcvLedger),
      (evs.foldlM (ccvLedgerStep outputs) σ).isSome = true ↔
        (∀ e ∈ evs, ccvIndexOk outputs e = true) ∧ ∀ j, Remaining outputs σ evs j
  | [], σ => by simp [Remaining]
  | e :: evs, σ => by
    rw [List.foldlM_cons]
    obtain ⟨mode, i, a⟩ := e
    cases mode with
    | checkInput =>
      have hstep : ccvLedgerStep outputs σ ⟨.checkInput, i, a⟩ = some σ := rfl
      rw [hstep, Option.bind_eq_bind, Option.bind_some, foldlM_isSome_iff outputs evs σ]
      simp [ccvIndexOk, CcvMode.isAmount, Remaining, defaultCount_cons, deductCount_cons,
        defaultTotal_cons, isDefaultTo, isDeductTo]
    | ignore =>
      have hstep : ccvLedgerStep outputs σ ⟨.ignore, i, a⟩ = some σ := rfl
      rw [hstep, Option.bind_eq_bind, Option.bind_some, foldlM_isSome_iff outputs evs σ]
      simp [ccvIndexOk, CcvMode.isAmount, Remaining, defaultCount_cons, deductCount_cons,
        defaultTotal_cons, isDefaultTo, isDeductTo]
    | default =>
      by_cases hc : i < outputs.length ∧ σ.checkedDeduct i = false ∧
          σ.minAmount i + a.toNat ≤ outputValue outputs i
      · have hstep : ccvLedgerStep outputs σ ⟨.default, i, a⟩ = some { σ with
            minAmount := Function.update σ.minAmount i (σ.minAmount i + a.toNat)
            checkedDefault := Function.update σ.checkedDefault i true } := by
          simp [ccvLedgerStep, hc]
        rw [hstep, Option.bind_eq_bind, Option.bind_some, foldlM_isSome_iff outputs evs]
        simp only [List.mem_cons, forall_eq_or_imp, ccvIndexOk, CcvMode.isAmount,
          Bool.not_true, Bool.false_or, decide_eq_true_eq, hc.1, true_and]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        simp only [Remaining, defaultCount_cons, deductCount_cons, defaultTotal_cons,
          isDefaultTo, isDeductTo]
        by_cases hj : i = j
        · subst hj
          have hz := @defaultTotal_eq_zero evs i
          simp only [beq_self_eq_true, Bool.and_self, ite_true, Function.update_self,
            reduceCtorEq, Bool.and_true, beq_iff_eq, ite_false, Nat.add_zero, hc.2.1]
          have hle := hc.2.2
          rcases Nat.eq_zero_or_pos (defaultCount evs i) with h0 | h0 <;>
            rcases Nat.eq_zero_or_pos (deductCount evs i) with k0 | k0 <;>
            (simp_all; try omega)
        · have hne : (i == j) = false := by simpa using hj
          simp only [hne, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero,
            Function.update_of_ne (Ne.symm hj)]
      · have hstep : ccvLedgerStep outputs σ ⟨.default, i, a⟩ = Option.none := by
          simp only [ccvLedgerStep, ite_eq_right_iff, reduceCtorEq, imp_false]
          exact hc
        rw [hstep]
        simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none,
          Bool.false_eq_true, false_iff]
        rintro ⟨hidx, hall⟩
        have hi : i < outputs.length := by
          simpa [ccvIndexOk, CcvMode.isAmount] using hidx _ List.mem_cons_self
        have := (hall i).1
        simp only [defaultCount_cons, defaultTotal_cons, isDefaultTo, beq_self_eq_true,
          Bool.and_self, ite_true] at this
        obtain ⟨h1, h2, -⟩ := this (by omega)
        exact hc ⟨hi, h2, by omega⟩
    | deduct =>
      by_cases hc : i < outputs.length ∧ σ.checkedDefault i = false ∧ σ.checkedDeduct i = false
      · have hstep : ccvLedgerStep outputs σ ⟨.deduct, i, a⟩ = some { σ with
            checkedDeduct := Function.update σ.checkedDeduct i true } := by
          simp [ccvLedgerStep, hc]
        rw [hstep, Option.bind_eq_bind, Option.bind_some, foldlM_isSome_iff outputs evs]
        simp only [List.mem_cons, forall_eq_or_imp, ccvIndexOk, CcvMode.isAmount,
          Bool.not_true, Bool.false_or, decide_eq_true_eq, hc.1, true_and]
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        simp only [Remaining, defaultCount_cons, deductCount_cons, defaultTotal_cons,
          isDefaultTo, isDeductTo]
        by_cases hj : i = j
        · subst hj
          simp only [beq_self_eq_true, Bool.and_self, ite_true, Function.update_self,
            reduceCtorEq, Bool.and_true, beq_iff_eq, ite_false, Nat.add_zero, hc.2.1, hc.2.2]
          rcases Nat.eq_zero_or_pos (defaultCount evs i) with h0 | h0 <;>
            rcases Nat.eq_zero_or_pos (deductCount evs i) with k0 | k0 <;>
            (simp_all; try omega)
        · have hne : (i == j) = false := by simpa using hj
          simp only [hne, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero,
            Function.update_of_ne (Ne.symm hj)]
      · have hstep : ccvLedgerStep outputs σ ⟨.deduct, i, a⟩ = Option.none := by
          simp only [ccvLedgerStep, ite_eq_right_iff, reduceCtorEq, imp_false]
          exact hc
        rw [hstep]
        simp only [Option.bind_eq_bind, Option.bind_none, Option.isSome_none,
          Bool.false_eq_true, false_iff]
        rintro ⟨hidx, hall⟩
        have hi : i < outputs.length := by
          simpa [ccvIndexOk, CcvMode.isAmount] using hidx _ List.mem_cons_self
        have := (hall i).2
        simp only [deductCount_cons, isDeductTo, beq_self_eq_true, Bool.and_self,
          ite_true] at this
        obtain ⟨h1, h2, -⟩ := this (by omega)
        exact hc ⟨hi, h1, h2⟩

/-- Running BIP 443's transaction-wide bookkeeping over a list of checks
succeeds exactly when every default or deduct check names an existing
output and, for every output, the assigned residuals sum to at most its
amount, it is not checked by both a default and a deduct check, and it is
checked by at most one deduct check. -/
theorem ccvSequential_iff (outputs : List TxOut) (events : List CcvEvent) :
    ccvSequential outputs events = true ↔ ccvEventsOk outputs events = true := by
  rw [ccvSequential, foldlM_isSome_iff]
  simp only [ccvEventsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  apply and_congr_right
  intro hidx
  have hout : ∀ j, outputs.length ≤ j →
      defaultCount events j = 0 ∧ deductCount events j = 0 := by
    intro j hj
    constructor
    · rw [defaultCount, List.countP_eq_zero]
      intro e he hd
      rw [isDefaultTo_iff] at hd
      have := hidx e he
      simp [ccvIndexOk, hd.1, CcvMode.isAmount] at this
      omega
    · rw [deductCount, List.countP_eq_zero]
      intro e he hd
      rw [isDeductTo_iff] at hd
      have := hidx e he
      simp [ccvIndexOk, hd.1, CcvMode.isAmount] at this
      omega
  constructor
  · intro h j _
    have hz := @defaultTotal_eq_zero events j
    obtain ⟨h1, h2⟩ := h j
    simp only [ccvOutputOk, Bool.and_eq_true, decide_eq_true_eq]
    simp only [CcvLedger.initial, Nat.zero_add] at h1 h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h0 : defaultCount events j = 0
      · rw [hz h0]; omega
      · exact (h1 (by omega)).1
    · by_cases h0 : defaultCount events j = 0
      · exact .inl h0
      · exact .inr (h1 (by omega)).2.2
    · by_cases h0 : deductCount events j = 0
      · omega
      · exact (h2 (by omega)).2.2.le
  · intro h j
    by_cases hj : j < outputs.length
    · have := h j hj
      simp only [ccvOutputOk, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      simp only [Remaining, CcvLedger.initial, Nat.zero_add]
      refine ⟨fun hd => ⟨h1, by simp, by omega⟩, fun hk => ⟨by simp, by simp, by omega⟩⟩
    · obtain ⟨h1, h2⟩ := hout j (by omega)
      simp [Remaining, h1, h2]

/-- The amount rule over a list of checks does not depend on their order. -/
theorem ccvEventsOk_perm (outputs : List TxOut) {events events' : List CcvEvent}
    (h : events.Perm events') : ccvEventsOk outputs events = ccvEventsOk outputs events' := by
  have hd : ∀ j, defaultCount events j = defaultCount events' j :=
    fun j => h.countP_eq _
  have hk : ∀ j, deductCount events j = deductCount events' j :=
    fun j => h.countP_eq _
  have ht : ∀ j, defaultTotal events j = defaultTotal events' j :=
    fun j => ((h.filter _).map _).sum_eq
  have ho : ccvOutputOk outputs events = ccvOutputOk outputs events' := by
    funext j
    simp only [ccvOutputOk, hd, hk, ht]
  simp only [ccvEventsOk, ho, h.all_eq]

/-- For any permutation of all the checks of all inputs, running BIP 443's
sequential bookkeeping over it succeeds exactly when `ccvTxOk` holds. -/
theorem ccvTxOk_iff_sequential_events (outputs : List TxOut) {logs : List (List CcvEvent)}
    {events : List CcvEvent} (h : events.Perm logs.flatten) :
    ccvSequential outputs events = true ↔ ccvTxOk outputs logs = true := by
  rw [ccvSequential_iff, ccvTxOk, ccvEventsOk_perm outputs h]

/-- For any order of the inputs, running BIP 443's sequential pseudocode
over their checks in that order succeeds exactly when `ccvTxOk` holds over
their logs. -/
theorem ccvTxOk_iff_sequential (outputs : List TxOut) {logs order : List (List CcvEvent)}
    (h : order.Perm logs) :
    ccvSequential outputs order.flatten = true ↔ ccvTxOk outputs logs = true :=
  ccvTxOk_iff_sequential_events outputs h.flatten

end BtcLean.Script.Ext
