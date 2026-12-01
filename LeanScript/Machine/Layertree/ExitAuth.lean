import LeanScript.Machine.Layertree.Macros

/-!
  # `EXIT_1`'s authorisation, proved over a general state

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  `midExitAuth` (owner branch by transaction signature) on the stack
  `ie sig we ze ean wa za an seq nonce ea evk …` (top first): `ie` must be
  `[]` (owner) or `[0x01]` (evict) and is parked on the altstack. The
  evict branch checks the lock time `ean`, a signature by `evk` and that
  `ean` padded to four bytes (`PADZ` with `ze`, `we`) is the leaf's `ea`
  field; the owner branch checks a signature by the key `ok` below `evk`.
  Both leave `wa za an seq nonce ea evk …`.

  Checked claims:
  * `exitAuth_sound`: a successful run through the macro is one of the two
    branches with its checks.
  * `exitAuth_complete_evict`, `exitAuth_complete_owner`: each branch's
    checks make the run continue after the macro.
-/

namespace LeanScript.Layertree

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Ext LeanScript

local notation "L" => ExtOpcodes.layertree

variable {v : TxView} {ctx : Context} {s sf : XState} {ts : List Token}

/-- The evict branch of `midExitAuth`. -/
def exitEvict : List Token :=
  [⟨0x53, []⟩, ⟨0x79, []⟩, ⟨0xb1, []⟩, ⟨0x75, []⟩, ⟨0x5a, []⟩, ⟨0x79, []⟩, ⟨0xad, []⟩] ++ padz ++
    [⟨0x56, []⟩, ⟨0x79, []⟩, ⟨0x88, []⟩]

/-- The owner branch of `midExitAuth`. -/
def exitOwner : List Token := [⟨0x5b, []⟩, ⟨0x79, []⟩, ⟨0xad, []⟩, ⟨0x6d, []⟩, ⟨0x75, []⟩]

/-- `midExitAuth` is `OP_DUP OP_TOALTSTACK OP_IF`, the evict branch, `OP_ELSE`, the
owner branch and `OP_ENDIF`. -/
theorem exitAuth_eq :
    exitAuth = [⟨0x76, []⟩, ⟨0x6b, []⟩, ⟨0x63, []⟩] ++
      (exitEvict ++ (⟨0x67, []⟩ :: (exitOwner ++ [⟨0x68, []⟩]))) := by
  decide +kernel

/-- Every token of the evict branch can be passed over in a skipped branch. -/
theorem exitEvict_skip (hv : ctx.sigVersion = .tapscript) :
    exitEvict.all (Skippable L ctx.sigVersion) = true := by
  rw [hv]; decide +kernel

/-- Every token of the owner branch can be passed over in a skipped branch. -/
theorem exitOwner_skip (hv : ctx.sigVersion = .tapscript) :
    exitOwner.all (Skippable L ctx.sigVersion) = true := by
  rw [hv]; decide +kernel

/-- The evict branch has 24 tokens. -/
theorem exitEvict_length : exitEvict.length = 24 := by decide +kernel

/-- The owner branch has 5 tokens. -/
theorem exitOwner_length : exitOwner.length = 5 := by decide +kernel


/-- The evict branch's checks: the lock time, the evictor's signature, and
`ean` padded by `ze`, `we` to the `ea` field. -/
def EvictChecks (ctx : Context) (w : Int) (sig we ze ean ea evk : List UInt8) : Prop :=
  CltvPasses ctx ean ∧ SigPasses ctx sig evk w ∧ ean.length ≤ 4 ∧
    ze = List.replicate (4 - ean.length) 0 ∧ we = List.replicate ean.length 0 ∧ pad4 ean = ea

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token in both branches.
/-- **`midExitAuth`, soundness.** A successful run through the macro, from an
executing state without code separator whose stack items have at most 520
bytes: the stack is `ie sig we ze ean wa za an seq nonce ea evk …`, and
either `ie = [0x01]` with the evict branch's checks or `ie = []` with a
signature by the key below `evk`; the run went on with `wa … evk …`, `ie` on
the altstack and 50 less weight. -/
theorem exitAuth_sound (hv : ctx.sigVersion = .tapscript) (hexec : s.core.conditions.all id = true)
    (hh : s.halted = false) (hcs : s.core.codeSeparator = Option.none) {st : List (List UInt8)}
    (hs : s.core.stack = st) (hsz : ∀ x ∈ st, x.length ≤ 520)
    (h : xrunTokens L v ctx (exitAuth ++ ts) s = .ok sf) :
    ∃ ie sig we ze ean wa za an seq nonce ea evk R,
      st = ie :: sig :: we :: ze :: ean :: wa :: za :: an :: seq :: nonce :: ea :: evk :: R ∧
      ((ie = [1] ∧ EvictChecks ctx s.core.validationWeight sig we ze ean ea evk) ∨
        (ie = [] ∧ ∃ ok R', R = ok :: R' ∧ SigPasses ctx sig ok s.core.validationWeight)) ∧
      xrunTokens L v ctx ts
        (xmk (xweight s (s.core.validationWeight - 50))
          (wa :: za :: an :: seq :: nonce :: ea :: evk :: R) (ie :: s.core.altStack)
          s.core.conditions 34) = .ok sf := by
  rw [exitAuth_eq] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  -- OP_DUP
  rcases st with _ | ⟨ie, st⟩
  · obtain ⟨_, h1, -⟩ := xrunTokens_cons_inv h
    rw [xstep_shuffle 0x76 (op := .dup) rfl rfl (by simp) hv hexec, hs] at h1
    cases h1
  obtain ⟨-, h⟩ := xrun_xok h (xstep_dup hv hexec hs) hh
  -- OP_TOALTSTACK
  obtain ⟨-, h⟩ := xrun_xok h (xstep_toAlt hv (by exact hexec) rfl) hh
  -- OP_IF
  obtain ⟨hsel, hroom, h⟩ := xrun_opIf_inv 0x63 false rfl rfl hv h (by exact hexec) rfl hh
  rcases hsel with rfl | rfl
  · -- owner
    simp only [Bool.false_eq_true, ↓reduceIte, castToBool_empty] at h
    rw [xrunTokens_skip hv (exitEvict_skip hv) _ (by simp) (by simpa using hh)
      (by simpa using hroom)] at h
    rw [xrun_else_eq hv rfl (by simpa using hh) (by simpa using hroom)] at h
    simp only [Bool.not_false] at h
    -- 11 OP_PICK
    rw [exitOwner] at h
    simp only [List.cons_append, List.nil_append] at h
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5b (m := 11) rfl rfl hv
      (by simp [hexec])) hh
    obtain ⟨x, hx, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 11)
      (by norm_num) rfl hh
    rcases st with _ | ⟨sig, _ | ⟨we, _ | ⟨ze, _ | ⟨ean, _ | ⟨wa, _ | ⟨za, _ | ⟨an,
      _ | ⟨seq, _ | ⟨nonce, _ | ⟨ea, _ | ⟨evk, _ | ⟨ok, R⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_nil,
          Option.some.injEq, reduceCtorEq, xmk_stack,
              ] at hx
    subst hx
    -- OP_CHECKSIGVERIFY
    obtain ⟨hsig, h⟩ := xrun_checkSigVerify_inv hv h (by simp [hexec]) hh (by simpa using hcs) rfl
    -- OP_2DROP OP_DROP
    obtain ⟨-, h⟩ := xrun_xok h (xstep_twoDrop hv (by simp [hexec]) rfl) hh
    obtain ⟨hroom', h⟩ := xrun_xok h (xstep_drop hv (by simp [hexec]) rfl) hh
    -- OP_ENDIF
    rw [xrun_endif_eq hv rfl (by simpa using hh) hroom'] at h
    refine ⟨[], sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, ok :: R, rfl,
      .inr ⟨rfl, ok, R, rfl, hsig⟩, ?_⟩
    exact h
  · -- evict
    simp only [Bool.false_eq_true, ↓reduceIte, castToBool_oneByte] at h
    rw [exitEvict] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    -- 3 OP_PICK
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
      (by simp [hexec])) hh
    obtain ⟨x, hx, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 3)
      (by norm_num) rfl hh
    rcases st with _ | ⟨sig, _ | ⟨we, _ | ⟨ze, _ | ⟨ean,
        st⟩⟩⟩⟩ <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            
      List.getElem?_nil,
        Option.some.injEq, reduceCtorEq, xmk_stack,
            ] at hx
    subst hx
    -- OP_CHECKLOCKTIMEVERIFY OP_DROP
    obtain ⟨hcltv, h⟩ := xrun_cltv_inv hv h (by simp [hexec]) hh rfl
    obtain ⟨-, h⟩ := xrun_xok h (xstep_drop hv (by simp [hexec]) rfl) hh
    -- 10 OP_PICK
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x5a (m := 10) rfl rfl hv
      (by simp [hexec])) hh
    obtain ⟨x, hx, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 10)
      (by norm_num) rfl hh
    rcases st with _ | ⟨wa, _ | ⟨za, _ | ⟨an, _ | ⟨seq, _ | ⟨nonce, _ | ⟨ea, _ | ⟨evk, R⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_nil,
          Option.some.injEq, reduceCtorEq, xadv_stack, xmk_stack,
              ] at hx
    subst hx
    -- OP_CHECKSIGVERIFY
    obtain ⟨hsig, h⟩ := xrun_checkSigVerify_inv hv h (by simp [hexec]) hh (by simpa using hcs) rfl
    -- PADZ
    obtain ⟨hpad, h⟩ := padz_sound hv (by simp [hexec]) (by simpa using hh) rfl
      (hsz ean (by simp)) h
    -- 6 OP_PICK OP_EQUALVERIFY
    obtain ⟨-, h⟩ := xrun_xok h (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
      (by simp [hexec])) (by simpa using hh)
    obtain ⟨y, hy, -, h⟩ := xrun_pickAt_inv hv h (by simp [hexec]) (k := 6)
      (by norm_num) rfl (by simpa using hh)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      
        Option.some.injEq, xadv_stack, xmk_stack,
            ] at hy
    subst hy
    obtain ⟨hea, hroom', h⟩ := xrun_iteOk_inv h (xstep_equalVerify hv (by simp [hexec]))
      (by simpa using hh)
    -- OP_ELSE, skip, OP_ENDIF
    rw [xrun_else_eq hv rfl (by simpa using hh) hroom'] at h
    simp only [Bool.not_true] at h
    rw [xrunTokens_skip hv (exitOwner_skip hv) _ (by simp) (by simpa using hh) hroom'] at h
    rw [xrun_endif_eq hv rfl (by simpa using hh) hroom'] at h
    refine ⟨[1], sig, we, ze, ean, wa, za, an, seq, nonce, ea, evk, R, rfl,
      .inl ⟨rfl, hcltv, hsig, hpad.1, hpad.2.1, hpad.2.2, hea⟩, ?_⟩
    exact h

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`midExitAuth`, completeness of the evict branch.** With `ie = [0x01]` and
the evict branch's checks, the run goes on with `wa … evk …`, `ie` on the
altstack and 50 less weight. -/
theorem exitAuth_complete_evict (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    (hcs : s.core.codeSeparator = Option.none)
    {sig we ze ean wa za an seq nonce ea evk : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack =
      [1] :: sig :: we :: ze :: ean :: wa :: za :: an :: seq :: nonce :: ea :: evk :: R)
    (hc : EvictChecks ctx s.core.validationWeight sig we ze ean ea evk)
    (hroom : R.length + s.core.altStack.length + 16 ≤ 1000) :
    xrunTokens L v ctx (exitAuth ++ ts) s =
      xrunTokens L v ctx ts
        (xmk (xweight s (s.core.validationWeight - 50))
          (wa :: za :: an :: seq :: nonce :: ea :: evk :: R) ([1] :: s.core.altStack)
          s.core.conditions 34) := by
  obtain ⟨hcltv, hsig, hl, rfl, rfl, rfl⟩ := hc
  rw [exitAuth_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_dup hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_opIf_eq 0x63 false rfl rfl hv (by exact hexec) rfl (.inr rfl)
    (by exact hh) (by simp; omega)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, castToBool_oneByte]
  rw [exitEvict]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x53 (m := 3) rfl rfl hv
    (by simp [hexec])) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 3) (by norm_num) rfl
    (x := ean) rfl (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_cltv_eq hv (by simp [hexec]) (by exact hh) rfl (by exact hcltv)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by simp [hexec]) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5a (m := 10) rfl rfl hv
    (by simp [hexec])) (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 10) (by norm_num) rfl
    (x := evk) rfl (by exact hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_checkSigVerify_eq hv (by simp [hexec]) (by exact hh) (by simpa using hcs)
    rfl (by exact hsig) (by simp; omega)) ?_
  refine Eq.trans (padz_complete hv (by simp [hexec]) (by simpa using hh) rfl hl
    (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x56 (m := 6) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 6) (by norm_num) rfl
    (x := pad4 ean) rfl (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_iteOk_eq (xstep_equalVerify hv (by simp [hexec])) rfl
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_else_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  simp only [Bool.not_true]
  refine Eq.trans (xrunTokens_skip hv (exitOwner_skip hv) _ (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_endif_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  rfl

set_option maxHeartbeats 4000000 in
-- The macro is followed token by token.
/-- **`midExitAuth`, completeness of the owner branch.** With `ie = []` and a
signature by `ok`, the run goes on with `wa … evk ok …`, `ie` on the
altstack and 50 less weight. -/
theorem exitAuth_complete_owner (hv : ctx.sigVersion = .tapscript)
    (hexec : s.core.conditions.all id = true) (hh : s.halted = false)
    (hcs : s.core.codeSeparator = Option.none)
    {sig we ze ean wa za an seq nonce ea evk ok : List UInt8} {R : List (List UInt8)}
    (hs : s.core.stack =
      [] :: sig :: we :: ze :: ean :: wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: R)
    (hsig : SigPasses ctx sig ok s.core.validationWeight)
    (hroom : R.length + s.core.altStack.length + 16 ≤ 1000) :
    xrunTokens L v ctx (exitAuth ++ ts) s =
      xrunTokens L v ctx ts
        (xmk (xweight s (s.core.validationWeight - 50))
          (wa :: za :: an :: seq :: nonce :: ea :: evk :: ok :: R) ([] :: s.core.altStack)
          s.core.conditions 34) := by
  rw [exitAuth_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_dup hv hexec hs) hh (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_toAlt hv (by exact hexec) rfl) (by exact hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_opIf_eq 0x63 false rfl rfl hv (by exact hexec) rfl (.inl rfl)
    (by exact hh) (by simp; omega)) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, castToBool_empty]
  refine Eq.trans (xrunTokens_skip hv (exitEvict_skip hv) _ (by simp) (by simpa using hh)
    (by simp; omega)) ?_
  refine Eq.trans (xrun_else_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  simp only [Bool.not_false]
  rw [exitOwner]
  simp only [List.cons_append, List.nil_append]
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_pushNumber 0x5b (m := 11) rfl rfl hv
    (by simp [hexec])) (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_pickAt_eq hv (by simp [hexec]) (k := 11) (by norm_num) rfl
    (x := ok) rfl (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_checkSigVerify_eq hv (by simp [hexec]) (by simpa using hh)
    (by simpa using hcs) rfl (by exact hsig) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_twoDrop hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrunTokens_cons_xok_eq (xstep_drop hv (by simp [hexec]) rfl)
    (by simpa using hh) (by simp; omega)) ?_
  refine Eq.trans (xrun_endif_eq hv rfl (by simpa using hh) (by simp; omega)) ?_
  rfl

end LeanScript.Layertree
