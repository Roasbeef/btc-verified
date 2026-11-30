import Txscript.Engine.Sig.MultiSig

/-!
  # The shape of a successful `OP_CHECKMULTISIG` model run

  `checkMultiSig_ok_shape`: outside tapscript, a successful run of the
  Go-order model `Sig.checkMultiSig` pops at least three items (the two counts
  and the dummy element), adds to the operation count, and pushes a Boolean;
  nothing else in the state changes. The refinement proofs use it to close the
  engine around the new data stack and operation count, and to bound the stack
  that `abstractVerify` pops in `OP_CHECKMULTISIGVERIFY`.

  Checked claims:
  * `popByteArray_ok`, `popInt_ok`, `popN_ok`: what a successful pop leaves.
  * `checkMultiSig_ok_shape`.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

open _root_.BtcVerified.Script (ExecState)

/-- A successful `popByteArray` removes the top item and changes nothing
else. -/
theorem popByteArray_ok {s s1 : ExecState} {x : List UInt8}
    (h : popByteArray s = .ok (x, s1)) :
    ∃ rest, s.stack = x :: rest ∧ s1 = { s with stack := rest } := by
  unfold popByteArray at h
  split at h
  · rename_i top rest hs
    cases h
    exact ⟨rest, hs, rfl⟩
  · cases h

/-- A successful `popInt` removes the top item and changes nothing else. -/
theorem popInt_ok {m : Bool} {s s1 : ExecState} {n : Int} (h : popInt m s = .ok (n, s1)) :
    ∃ x rest, s.stack = x :: rest ∧ s1 = { s with stack := rest } := by
  unfold popInt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨x, s2⟩ := v
    obtain ⟨rest, hs, rfl⟩ := popByteArray_ok hv
    split at h
    · cases h; exact ⟨x, rest, hs, rfl⟩
    · cases h

/-- A successful `popN k` removes the top `k` items and changes nothing
else. -/
theorem popN_ok {k : Nat} {s s1 : ExecState} {xs : List (List UInt8)}
    (h : popN k s = .ok (xs, s1)) :
    k ≤ s.stack.length ∧ s1 = { s with stack := s.stack.drop k } := by
  rw [popN_eq] at h
  split_ifs at h with hk
  cases h
  exact ⟨hk, rfl⟩

/-- Outside tapscript, a successful `checkMultiSig` run returns the state with
a Boolean pushed onto a stack at least three items shorter, and some amount
added to the operation count. -/
theorem checkMultiSig_ok_shape (ops : SigOps) (env : SigEnv) (s s' : ExecState)
    (ht : env.taprootActive = false) (h : checkMultiSig ops env s = .ok s') :
    ∃ (b : Bool) (rest : List (List UInt8)) (n : Nat),
      s' = pushBool b { s with stack := rest, opCount := s.opCount + n } ∧
      rest.length + 3 ≤ s.stack.length := by
  unfold checkMultiSig at h
  simp only [ht, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v1 h1
  obtain ⟨n1, s1⟩ := v1
  obtain ⟨x1, r1, hs1, rfl⟩ := popInt_ok h1
  simp only at h
  split_ifs at h
  all_goals (
    split at h
    · cases h
    rename_i v2 h2
    obtain ⟨keys, s2⟩ := v2
    obtain ⟨hk2, rfl⟩ := popN_ok h2
    simp only at h
    split at h
    · cases h
    rename_i v3 h3
    obtain ⟨n3, s3⟩ := v3
    obtain ⟨x3, r3, hs3, rfl⟩ := popInt_ok h3
    simp only at h
    split_ifs at h
    split at h
    · cases h
    rename_i v4 h4
    obtain ⟨sigs, s4⟩ := v4
    obtain ⟨hk4, rfl⟩ := popN_ok h4
    simp only at h
    split at h
    · cases h
    rename_i v5 h5
    obtain ⟨dummy, s5⟩ := v5
    obtain ⟨r5, hs5, rfl⟩ := popByteArray_ok h5
    simp only at h hs3 hs5 hk4
    have e3 := congrArg List.length hs3
    have e5 := congrArg List.length hs5
    simp only [List.length_drop, List.length_cons] at e3 e5 hk4
    have hlen : r5.length + 3 ≤ s.stack.length := by rw [hs1]; simp only [List.length_cons]; omega
    repeat' (first | (split at h) | (split_ifs at h))
    all_goals first | (cases h; done) | skip
    all_goals (injection h with h; subst h; exact ⟨_, r5, (clampInt32 n1).toNat, rfl, hlen⟩))

end Sig
end TxscriptEngine
end Perennial
