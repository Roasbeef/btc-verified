import LeanScript.Std.Prim

/-!
  # The standard primitives: tokens, meaning and satisfier

  The interpreter-free facts the `Primitive` record asks of the standard
  primitives.

  Checked claims:
  * `Prim.tokens_plain`: a well-formed primitive emits only plain tokens.
  * `Prim.eval_holds`: a primitive yielding true on witness items holds for
    their offer; for a threshold, the keys at the hit positions form a
    sublist of `k` signed keys.
  * `Prim.satisfy_sound` and `Prim.satisfy_complete`: the satisfier's items
    make the primitive true, and it succeeds whenever the primitive holds
    for the material's offer; for a threshold the greedy choice of
    signatures reaches `k` hits whenever `k` keys have signatures.
-/

namespace LeanScript

open BtcLean.Script

private theorem small_push_table : ∀ n < 76,
    isOpSuccess (UInt8.ofNat n) = false ∧
      (Opcode.ofByte (UInt8.ofNat n)).isConditional = false ∧
      (Opcode.ofByte (UInt8.ofNat n)).isDisabled = false ∧ UInt8.ofNat n ≠ 0xab := by
  decide +kernel

/-- A direct push of at most 75 bytes is a plain token. -/
theorem pushToken_plain {data : List UInt8} (h : data.length ≤ 75) :
    tokenIsPlain (pushToken data) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := small_push_table data.length (by omega)
  have hop : (UInt8.ofNat data.length).toNat = data.length := by simp; omega
  simp [tokenIsPlain, tokenIsDirect, pushToken, h1, h2, h3, h4, hop, h]

private theorem small_number_table : ∀ n < 17, 0 < n →
    tokenIsPlain (opToken (UInt8.ofNat (0x50 + n))) = true := by
  decide +kernel

/-- Pushing a number below `2 ^ 31` is a plain token. -/
theorem pushNum_plain {n : Nat} (h : n < 2 ^ 31) : tokenIsPlain (pushNum n) = true := by
  unfold pushNum
  by_cases h0 : n = 0
  · simp only [h0, ite_true]; rfl
  · by_cases h16 : n ≤ 16
    · simp only [h0, h16, ite_false, ite_true]
      exact small_number_table n (by omega) (by omega)
    · simp only [h0, h16, ite_false]
      exact pushToken_plain (by
        have := ScriptNum.encode_length_le (n := n) (k := 4) (by simp; omega)
        omega)

/-- The hit count over a signature at the head adds one for a hit. -/
theorem hitCount_cons (env : Env) (sig key : List UInt8) (sigs keys : List (List UInt8)) :
    hitCount env (sig :: sigs) (key :: keys) =
      (if sigHit env sig key then 1 else 0) + hitCount env sigs keys := by
  unfold hitCount
  by_cases h : sigHit env sig key <;> simp [h]; omega

/-- A hit is a non-empty accepted signature. -/
theorem sigHit_eq_true {env : Env} {sig key : List UInt8} :
    sigHit env sig key = true ↔ sig ≠ [] ∧ env.sigOk sig key = true := by
  simp [sigHit]

private theorem mem_zip_of_mem {α β : Type} {x : α} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, h => by cases h
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := mem_zip_of_mem (by simpa using hl) h
      exact ⟨y, by simp [hy]⟩

/-- The keys whose material signature is a hit. -/
private def available (env : Env) (m : Material) (keys : List (List UInt8)) : Nat :=
  (keys.filter fun key => match m.signature key with
    | some sig => sigHit env sig key
    | none => false).length

private theorem threshWitness_length (env : Env) (m : Material) :
    ∀ (n : Nat) (keys : List (List UInt8)), (threshWitness env m n keys).length = keys.length
  | _, [] => rfl
  | 0, _ :: keys => by simp [threshWitness, threshWitness_length env m 0 keys]
  | n + 1, key :: keys => by
    simp only [threshWitness]
    split
    · split <;> simp [threshWitness_length]
    · simp [threshWitness_length]

private theorem threshWitness_entries (env : Env) (m : Material) :
    ∀ (n : Nat) (keys : List (List UInt8)), ∀ p ∈ (threshWitness env m n keys).zip keys,
      p.1 = [] ∨ sigHit env p.1 p.2 = true
  | _, [] => by simp [threshWitness]
  | 0, key :: keys => by
    intro p hp
    simp only [threshWitness, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact .inl rfl
    · exact threshWitness_entries env m 0 keys p hp
  | n + 1, key :: keys => by
    intro p hp
    simp only [threshWitness] at hp
    split at hp
    · split at hp
      · rename_i hhit
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact .inr hhit
        · exact threshWitness_entries env m n keys p hp
      · simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact .inl rfl
        · exact threshWitness_entries env m (n + 1) keys p hp
    · simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact .inl rfl
      · exact threshWitness_entries env m (n + 1) keys p hp

private theorem hitCount_threshWitness (env : Env) (m : Material) :
    ∀ (n : Nat) (keys : List (List UInt8)),
      hitCount env (threshWitness env m n keys) keys = min n (available env m keys)
  | _, [] => by simp [threshWitness, hitCount, available]
  | 0, key :: keys => by
    simp only [threshWitness, hitCount_cons, hitCount_threshWitness env m 0 keys]
    simp [sigHit]
  | n + 1, key :: keys => by
    simp only [threshWitness]
    have hav : available env m (key :: keys) =
        (match m.signature key with
          | some sig => if sigHit env sig key then 1 else 0
          | none => 0) + available env m keys := by
      unfold available
      split <;> rename_i hs
      · simp only [List.filter_cons, hs]
        split <;> simp_all [Nat.add_comm]
      · simp [hs]
    cases hs : m.signature key with
    | none =>
      rw [hav, hs, hitCount_cons, hitCount_threshWitness env m (n + 1) keys]
      simp [sigHit]
    | some sig =>
      by_cases hhit : sigHit env sig key = true
      · rw [hav, hs]
        simp only [hhit, ite_true, hitCount_cons, hitCount_threshWitness env m n keys]
        omega
      · rw [hav, hs]
        simp only [hhit, Bool.false_eq_true, ite_false, Nat.zero_add]
        rw [hitCount_cons, hitCount_threshWitness env m (n + 1) keys]
        simp [sigHit]

private theorem length_le_available (env : Env) (m : Material) {sub keys : List (List UInt8)}
    (hsub : sub.Sublist keys)
    (hall : ∀ key ∈ sub, ∃ sig, m.signature key = some sig ∧ sig ≠ [] ∧
      env.sigOk sig key = true) :
    sub.length ≤ available env m keys := by
  have hf := hsub.filter (fun key => match m.signature key with
    | some sig => sigHit env sig key
    | none => false)
  have heq : sub.filter (fun key => match m.signature key with
      | some sig => sigHit env sig key
      | none => false) = sub := by
    rw [List.filter_eq_self]
    intro key hk
    obtain ⟨sig, hs, hne, hok⟩ := hall key hk
    simp [hs, sigHit_eq_true.mpr ⟨hne, hok⟩]
  rw [heq] at hf
  exact hf.length_le

namespace Prim

/-- A well-formed primitive emits only plain tokens. -/
theorem tokens_plain {o : Out} {b : Backend} (p : Prim o) (h : wellFormed b p = true) :
    ∀ t ∈ tokens b p, tokenIsPlain t = true := by
  have hkey (b : Backend) : keyLength b ≤ 75 := by cases b <;> decide
  cases p with
  | pk key =>
    simp only [wellFormed, beq_iff_eq] at h
    simp only [tokens, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact pushToken_plain (by rw [h]; exact hkey b)
    · rfl
  | hash fn digest =>
    simp only [wellFormed, beq_iff_eq] at h
    have hd : digest.length ≤ 75 := by rw [h]; cases fn <;> decide
    simp only [tokens, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
    · rfl
    · rfl
    · rfl
    · cases fn <;> rfl
    · exact pushToken_plain hd
    · rfl
  | after n =>
    simp only [wellFormed, decide_eq_true_eq] at h
    simp only [tokens, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl)
    · exact pushNum_plain h
    · rfl
    · rfl
  | older n =>
    simp only [wellFormed, decide_eq_true_eq] at h
    simp only [tokens, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl)
    · exact pushNum_plain h
    · rfl
    · rfl
  | thresh k keys =>
    simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hlen⟩, hk⟩, hn⟩ := h
    cases keys with
    | nil => simp [tokens]
    | cons key keys =>
      have hkl : ∀ x ∈ key :: keys, x.length ≤ 75 := fun x hx => by
        rw [hlen x hx]; exact hkey b
      have hnum : tokenIsPlain (pushNum k) = true := pushNum_plain (lt_of_le_of_lt hk hn)
      cases b <;> simp only [tokens, List.mem_append, List.mem_cons, List.mem_flatMap,
          List.not_mem_nil, or_false] <;> intro t ht
      · rcases ht with ((rfl | rfl) | ⟨x, hx, rfl | rfl⟩) | rfl | rfl
        · exact pushToken_plain (hkl _ (by simp))
        · rfl
        · exact pushToken_plain (hkl _ (by simp [hx]))
        · rfl
        · exact hnum
        · rfl
      · rcases ht with ((rfl | rfl) | ⟨x, hx, rfl | rfl | rfl | rfl⟩) | rfl | rfl
        · exact pushToken_plain (hkl _ (by simp))
        · rfl
        · rfl
        · exact pushToken_plain (hkl _ (by simp [hx]))
        · rfl
        · rfl
        · exact hnum
        · rfl

/-- A `.verify` primitive only ever yields true. -/
theorem eval_verify {env : Env} {w : List (List UInt8)} {v : Bool} (p : Prim .verify)
    (h : eval env p w v) : v = true := by
  cases p with
  | after n => exact h.2.2
  | older n => exact h.2.2

/-- In tapscript, the items a primitive evaluates on fit the 520-byte limit
when every accepted signature does. -/
theorem eval_size {o : Out} {env : Env} {w : List (List UInt8)} {v : Bool} (p : Prim o)
    (hb : env.backend = .tapscript) (henv : env.SignatureSize) (h : eval env p w v) :
    ∀ x ∈ w, x.length ≤ 520 := by
  have hsig {sig key : List UInt8} (ha : SigAllowed env sig key) : sig.length ≤ 520 := by
    rcases ha with rfl | ha | ha
    · simp
    · exact (henv _ _ ha).2
    · rw [hb] at ha; cases ha
  cases p with
  | pk key =>
    obtain ⟨sig, rfl, ha, -⟩ := h
    simpa using hsig ha
  | hash fn digest =>
    obtain ⟨x, rfl, hx, -⟩ := h
    simp [hx]
  | after n => obtain ⟨rfl, -⟩ := h; simp
  | older n => obtain ⟨rfl, -⟩ := h; simp
  | thresh k keys =>
    obtain ⟨hl, hall, -⟩ := h
    intro x hx
    obtain ⟨key, hk⟩ := mem_zip_of_mem hl hx
    exact hsig (hall _ hk)

/-- A primitive yielding true on witness items holds for their offer. -/
theorem eval_holds {o : Out} {env : Env} {w : List (List UInt8)} (p : Prim o)
    (h : eval env p w true) : holds (Offer.ofWitness env w) p := by
  cases p with
  | pk key =>
    obtain ⟨sig, rfl, -, hv⟩ := h
    obtain ⟨hne, hok⟩ := sigHit_eq_true.mp hv.symm
    exact ⟨sig, by simp, hne, hok⟩
  | hash fn digest =>
    obtain ⟨x, rfl, hx, hv⟩ := h
    exact ⟨x, by simp [Offer.ofWitness], hx, by simpa using hv.symm⟩
  | after n => exact h.2.1
  | older n => exact h.2.1
  | thresh k keys =>
    obtain ⟨hl, -, hv⟩ := h
    have hk : hitCount env w keys = k := by simpa using hv.symm
    refine ⟨((w.zip keys).filter fun p => sigHit env p.1 p.2).map Prod.snd, ?_, ?_, ?_⟩
    · have := (List.filter_sublist (l := w.zip keys) (p := fun p => sigHit env p.1 p.2)).map
        Prod.snd
      rwa [List.map_snd_zip (by omega)] at this
    · simpa [hitCount] using hk
    · intro key hkey
      obtain ⟨⟨sig, key'⟩, hp, rfl⟩ := List.mem_map.mp hkey
      obtain ⟨hz, hhit⟩ := List.mem_filter.mp hp
      obtain ⟨hne, hok⟩ := sigHit_eq_true.mp hhit
      exact ⟨sig, (List.of_mem_zip hz).1, hne, hok⟩

/-- The stack-free meaning is monotone in the offer. -/
theorem holds_mono {o : Out} {a b : Offer} (p : Prim o) (hle : a.Le b) :
    holds a p → holds b p := by
  obtain ⟨hs, hr, ha, hrel⟩ := hle
  cases p with
  | pk key => exact hs key
  | hash fn digest => exact fun ⟨x, hx, h1, h2⟩ => ⟨x, hr x hx, h1, h2⟩
  | after n => exact ha n
  | older n => exact hrel n
  | thresh k keys => exact fun ⟨sub, h1, h2, h3⟩ => ⟨sub, h1, h2, fun key hk => hs key (h3 key hk)⟩

/-- The satisfier's items make the primitive yield true. -/
theorem satisfy_sound {o : Out} {env : Env} {m : Material} {w : List (List UInt8)} (p : Prim o)
    (h : satisfy env m p = some w) : eval env p w true := by
  cases p with
  | pk key =>
    simp only [satisfy] at h
    split at h
    · rename_i sig hs
      split at h
      · rename_i hhit
        cases h
        exact ⟨sig, rfl, .inr (.inl (sigHit_eq_true.mp hhit).2), hhit.symm⟩
      · cases h
    · cases h
  | hash fn digest =>
    simp only [satisfy] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨x, rfl, this.1, by simp [this.2]⟩
  | after n =>
    simp only [satisfy] at h
    split at h
    · cases h; exact ⟨rfl, by assumption, rfl⟩
    · cases h
  | older n =>
    simp only [satisfy] at h
    split at h
    · cases h; exact ⟨rfl, by assumption, rfl⟩
    · cases h
  | thresh k keys =>
    simp only [satisfy] at h
    split at h
    · rename_i hk
      cases h
      refine ⟨threshWitness_length env m k keys, fun p hp => ?_, by simp [hk]⟩
      rcases threshWitness_entries env m k keys p hp with h0 | hhit
      · exact .inl h0
      · exact .inr (.inl (sigHit_eq_true.mp hhit).2)
    · cases h

/-- The satisfier succeeds whenever the primitive holds for the material's
offer. -/
theorem satisfy_complete {o : Out} {env : Env} {m : Material} (p : Prim o)
    (h : holds (Offer.ofMaterial env m) p) : (satisfy env m p).isSome = true := by
  cases p with
  | pk key =>
    obtain ⟨sig, hs, hne, hok⟩ := h
    simp [satisfy, hs, sigHit_eq_true.mpr ⟨hne, hok⟩]
  | hash fn digest =>
    obtain ⟨x, hx, hl, hd⟩ := h
    have : (m.preimages.find? fun x => x.length == 32 && fn.apply x == digest).isSome := by
      rw [List.find?_isSome]
      exact ⟨x, hx, by simp [hl, hd]⟩
    simpa [satisfy] using this
  | after n => simp [satisfy, show env.lockTimeOk n = true from h]
  | older n => simp [satisfy, show env.sequenceOk n = true from h]
  | thresh k keys =>
    obtain ⟨sub, hsub, hlen, hall⟩ := h
    have hle := length_le_available env m hsub hall
    have hc := hitCount_threshWitness env m k keys
    simp only [satisfy]
    have hk : hitCount env (threshWitness env m k keys) keys = k := by rw [hc]; omega
    simp [hk]

end Prim

end LeanScript
