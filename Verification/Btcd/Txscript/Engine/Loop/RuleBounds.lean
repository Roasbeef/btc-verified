import BtcLean.Script.Interpreter.ElementSize
import BtcLean.Script.Interpreter.Skip

/-!
  # How far one rule step moves the bounded quantities

  Pure facts about the Lean rule's `dispatch` (`Interpreter/Step.lean`),
  used to discharge the numeric preconditions of the Go step theorem.
  `StepBound nb s s'` says that going from `s` to `s'`:

  * adds at most three elements to the stack and altstack together
    (`OP_3DUP` adds three, the most of any opcode);
  * keeps an operation count of at most 201 at most 201: `countOpcode` and
    `OP_CHECKMULTISIG` fail rather than exceed it, and nothing else changes
    the count;
  * keeps the byte offset after the last executed code separator, or sets it
    to `nb` (`OP_CODESEPARATOR`);
  * keeps the tapscript validation weight, or leaves it non-negative (a
    signature check subtracts 50 only when the result is non-negative).

  `dispatch_bound` proves this of every successful `dispatch` of a token
  whose payload is at most 520 bytes (which `dispatch` itself checks).

  Checked claims:
  * `shuffle_length`: a stack rearrangement adds at most three elements.
  * `checkSignature_fields`: a signature check changes only the validation
    weight, keeping it or leaving it non-negative.
  * `applyShuffle_bound`, `verifyTop_bound`, `unary_bound`, `binary_bound`,
    `within_bound`, `pickOrRoll_bound`, `equal_bound`, `hashTop_bound`,
    `conditional_bound`, `checkSig_bound`, `checkSigAdd_bound`,
    `checkMultiSig_bound`: each operation satisfies `StepBound`.
  * `execute_bound`, `dispatch_bound`: so do `execute` and `dispatch`.
  * `read_countedNoData`: `Token.read` of an opcode above `OP_16` gives a
    token without data.
-/

namespace Perennial.TxscriptEngine
open BtcLean.Script
open BtcLean.Script.Interpreter

/-- The byte offset after the last executed code separator, `0` if none
(the start of the script code signatures commit to). -/
def codeSepEnd (s : ExecState) : Nat := (s.codeSeparator.map (·.byteAfter)).getD 0

/-- What one step may change of the bounded quantities (module header). -/
def StepBound (nb : Nat) (s s' : ExecState) : Prop :=
  s'.stack.length + s'.altStack.length ≤ s.stack.length + s.altStack.length + 3 ∧
  (s.opCount ≤ 201 → s'.opCount ≤ 201) ∧
  (codeSepEnd s' = codeSepEnd s ∨ codeSepEnd s' = nb) ∧
  (s'.validationWeight = s.validationWeight ∨ 0 ≤ s'.validationWeight)

/-- A state that adds at most three stack elements and keeps the altstack,
the operation count and the code separator, and keeps the weight or leaves it
non-negative, is a `StepBound` step. -/
theorem StepBound.of_fields {nb : Nat} {s s' : ExecState}
    (hst : s'.stack.length ≤ s.stack.length + 3) (halt : s'.altStack = s.altStack)
    (hop : s'.opCount = s.opCount) (hcs : s'.codeSeparator = s.codeSeparator)
    (hw : s'.validationWeight = s.validationWeight ∨ 0 ≤ s'.validationWeight) :
    StepBound nb s s' :=
  ⟨by rw [halt]; omega, by rw [hop]; exact id, Or.inl (by simp [codeSepEnd, hcs]), hw⟩

/-- Replacing the stack by one at most three elements longer is a
`StepBound` step. -/
theorem StepBound.of_stack {nb : Nat} {s : ExecState} {st : List (List UInt8)}
    (h : st.length ≤ s.stack.length + 3) : StepBound nb s { s with stack := st } :=
  StepBound.of_fields h rfl rfl rfl (Or.inl rfl)

/-- Keeping the state is a `StepBound` step. -/
theorem StepBound.refl (nb : Nat) (s : ExecState) : StepBound nb s s :=
  StepBound.of_fields (by omega) rfl rfl rfl (Or.inl rfl)

/-- A stack rearrangement adds at most three elements. -/
theorem shuffle_length {op : Opcode} {stack result : List (List UInt8)}
    (h : shuffle op stack = some result) : result.length ≤ stack.length + 3 := by
  unfold shuffle at h
  split at h <;> (try cases h) <;> (try split) <;> simp <;> omega

/-- `applyShuffle` is a `StepBound` step. -/
theorem applyShuffle_bound {nb : Nat} {op : Opcode} {s s' : ExecState}
    (h : applyShuffle op s = .ok s') : StepBound nb s s' := by
  unfold applyShuffle at h
  split at h
  · rename_i stack hsh
    cases h
    exact .of_stack (shuffle_length hsh)
  · cases h

/-- `verifyTop` is a `StepBound` step. -/
theorem verifyTop_bound {nb : Nat} {err : ScriptError} {s s' : ExecState}
    (h : verifyTop err s = .ok s') : StepBound nb s s' := by
  unfold verifyTop at h
  split at h
  · cases h
  · rename_i top rest hst
    split at h
    · cases h; exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)
    · cases h

/-- A one-operand numeric opcode is a `StepBound` step. -/
theorem unary_bound {nb : Nat} {f : Int → Int} {s s' : ExecState}
    (h : unary f s = .ok s') : StepBound nb s s' := by
  unfold unary at h
  split at h
  · cases h
  · rename_i x rest hst
    cases hn : readNumber x with
    | error e => simp [hn, bind, Except.bind] at h
    | ok n =>
      simp only [hn, bind, Except.bind, Except.ok.injEq] at h
      subst h
      exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)

/-- A two-operand numeric opcode is a `StepBound` step. -/
theorem binary_bound {nb : Nat} {f : Int → Int → Int} {s s' : ExecState}
    (h : binary f s = .ok s') : StepBound nb s s' := by
  unfold binary at h
  split at h
  · rename_i x2 x1 rest hst
    cases ha : readNumber x1 with
    | error e => simp [ha, bind, Except.bind] at h
    | ok a =>
      cases hb : readNumber x2 with
      | error e => simp [ha, hb, bind, Except.bind] at h
      | ok b =>
        simp only [ha, hb, bind, Except.bind, Except.ok.injEq] at h
        subst h
        exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)
  · cases h

/-- `OP_WITHIN` is a `StepBound` step. -/
theorem within_bound {nb : Nat} {s s' : ExecState} (h : within s = .ok s') :
    StepBound nb s s' := by
  unfold within at h
  split at h
  · rename_i high low x rest hst
    cases hx : readNumber x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok x' =>
      cases hl : readNumber low with
      | error e => simp [hx, hl, bind, Except.bind] at h
      | ok l =>
        cases hh : readNumber high with
        | error e => simp [hx, hl, hh, bind, Except.bind] at h
        | ok hi =>
          simp only [hx, hl, hh, bind, Except.bind, Except.ok.injEq] at h
          subst h
          exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)
  · cases h

/-- `OP_PICK` and `OP_ROLL` are `StepBound` steps. -/
theorem pickOrRoll_bound {nb : Nat} {roll : Bool} {s s' : ExecState}
    (h : pickOrRoll roll s = .ok s') : StepBound nb s s' := by
  unfold pickOrRoll at h
  split at h
  · rename_i x y rest hst
    cases hn : readNumber x with
    | error e => simp [hn, bind, Except.bind] at h
    | ok n =>
      simp only [hn, bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i item _
          cases h
          refine .of_stack ?_
          have he := List.length_eraseIdx_le (y :: rest) n.toNat
          rw [hst]
          split <;> simp only [List.length_cons] at he ⊢ <;> omega
  · cases h

/-- `OP_EQUAL` and `OP_EQUALVERIFY` are `StepBound` steps. -/
theorem equal_bound {nb : Nat} {verify : Bool} {s s' : ExecState}
    (h : equal verify s = .ok s') : StepBound nb s s' := by
  unfold equal at h
  split at h
  · rename_i b a rest hst
    split at h
    · split at h
      · cases h; exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)
      · cases h
    · cases h; exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)
  · cases h

/-- Hashing the top element is a `StepBound` step. -/
theorem hashTop_bound {nb : Nat} {hash : List UInt8 → List UInt8} {s s' : ExecState}
    (h : hashTop hash s = .ok s') : StepBound nb s s' := by
  unfold hashTop at h
  split at h
  · cases h
  · rename_i x rest hst
    cases h
    exact .of_stack (by rw [hst]; simp only [List.length_cons]; omega)

/-- The conditional opcodes are `StepBound` steps. -/
theorem conditional_bound {nb : Nat} {ctx : Context} {op : Opcode} {executing : Bool}
    {s s' : ExecState} (h : conditional ctx op executing s = .ok s') : StepBound nb s s' := by
  unfold conditional at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i top rest hst
        split at h
        · cases h
        · cases h
          exact .of_fields (by rw [hst]; simp only [List.length_cons]; omega) rfl rfl rfl
            (Or.inl rfl)
    · cases h; exact .of_fields (Nat.le_add_right _ _) rfl rfl rfl (Or.inl rfl)
  · split at h
    · cases h
    · cases h; exact .of_fields (Nat.le_add_right _ _) rfl rfl rfl (Or.inl rfl)
  · split at h
    · cases h
    · cases h; exact .of_fields (Nat.le_add_right _ _) rfl rfl rfl (Or.inl rfl)
  · cases h
  · cases h; exact .refl nb s

/-- A signature check changes only the validation weight, and keeps it or
leaves it non-negative. -/
theorem checkSignature_fields {ctx : Context} {s s₁ : ExecState} {sig pubkey : List UInt8}
    {b : Bool} (h : checkSignature ctx s sig pubkey = .ok (b, s₁)) :
    s₁ = { s with validationWeight := s₁.validationWeight } ∧
      (s₁.validationWeight = s.validationWeight ∨ 0 ≤ s₁.validationWeight) := by
  unfold checkSignature at h
  split at h
  · cases he : checkSignatureEncoding ctx.flags sig <;>
      simp only [he, bind, Except.bind, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, Or.inl rfl⟩
  · cases he : checkSignatureEncoding ctx.flags sig <;>
      simp only [he, bind, Except.bind, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, Or.inl rfl⟩
  · dsimp only at h
    split_ifs at h with h1 h2 h3 h4 <;> (try simp only [bind, Except.bind] at h) <;>
      (try split at h) <;> cases h
    all_goals
      refine ⟨rfl, ?_⟩
      first
        | (left; rfl)
        | (right; simp only [h1, Bool.true_and, decide_eq_true_eq] at h2; dsimp only; omega)

/-- `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` are `StepBound` steps. -/
theorem checkSig_bound {nb : Nat} {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkSig ctx verify s = .ok s') : StepBound nb s s' := by
  unfold checkSig at h
  split at h
  · rename_i pubkey sig rest hst
    cases hc : checkSignature ctx s sig pubkey with
    | error e => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨success, s₁⟩ := pair
      obtain ⟨hs₁, hw⟩ := checkSignature_fields hc
      simp only [hc, bind, Except.bind] at h
      rw [hs₁] at h
      split at h
      · split at h
        · cases h
          exact .of_fields (by rw [hst]; simp only [List.length_cons]; omega) rfl rfl rfl hw
        · cases h
      · cases h
        exact .of_fields (by rw [hst]; simp only [List.length_cons]; omega) rfl rfl rfl hw
  · cases h

/-- `OP_CHECKSIGADD` is a `StepBound` step. -/
theorem checkSigAdd_bound {nb : Nat} {ctx : Context} {s s' : ExecState}
    (h : checkSigAdd ctx s = .ok s') : StepBound nb s s' := by
  unfold checkSigAdd at h
  split at h
  · cases h
  · split at h
    · rename_i pubkey num sig rest hst
      cases hn : readNumber num with
      | error e => simp [hn, bind, Except.bind] at h
      | ok n =>
        cases hc : checkSignature ctx s sig pubkey with
        | error e => simp [hn, hc, bind, Except.bind] at h
        | ok pair =>
          obtain ⟨success, s₁⟩ := pair
          obtain ⟨hs₁, hw⟩ := checkSignature_fields hc
          simp only [hn, hc, bind, Except.bind, Except.ok.injEq] at h
          subst h
          rw [hs₁]
          exact .of_fields (by rw [hst]; simp only [List.length_cons]; omega) rfl rfl rfl hw
    · cases h

/-- `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` are `StepBound` steps:
they add the key count to the operation count only when the sum is at most
201. -/
theorem checkMultiSig_bound {nb : Nat} {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkMultiSig ctx verify s = .ok s') : StepBound nb s s' := by
  unfold checkMultiSig at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i keyCountItem rest hst
      cases hk : readNumber keyCountItem with
      | error e => simp [hk, bind, Except.bind] at h
      | ok keyCount =>
        simp only [hk, bind, Except.bind] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hops
            split at h
            · cases h
            · rename_i sigCountItem _
              cases hsc : readNumber sigCountItem with
              | error e => simp [hsc] at h
              | ok sigCount =>
                simp only [hsc] at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · have hop : s.opCount + keyCount.toNat ≤ 201 := by omega
                        split at h
                        · split at h
                          · cases h
                            exact ⟨by simp only [List.length_drop]; omega, fun _ => hop,
                              Or.inl rfl, Or.inl rfl⟩
                          · cases h
                        · cases h
                          exact ⟨by simp only [List.length_drop, List.length_cons]; omega,
                            fun _ => hop, Or.inl rfl, Or.inl rfl⟩

/-- In an executing branch, every opcode is a `StepBound` step, with `nb`
the byte offset after the token. -/
theorem execute_bound {ctx : Context} {data : List UInt8} {nb : Nat} {op : Opcode}
    {s s' : ExecState} (h : execute ctx data nb op s = .ok s') : StepBound nb s s' := by
  cases op <;> simp only [execute] at h
  case pushData | pushNumber | depth => cases h; exact .of_stack (by simp)
  case invalid | opReturn | disabled => cases h
  case nop | upgradableNop => cases h; exact .refl nb s
  case checkLockTimeVerify => cases checkLockTimeVerify_eq h; exact .refl nb s
  case checkSequenceVerify => cases checkSequenceVerify_eq h; exact .refl nb s
  case opIf | verIf | opElse | endIf => exact conditional_bound h
  case verify => exact verifyTop_bound h
  case toAltStack =>
    split at h
    · cases h
    · rename_i x rest hst
      cases h
      exact ⟨by rw [hst]; simp only [List.length_cons]; omega, id, Or.inl rfl, Or.inl rfl⟩
  case fromAltStack =>
    split at h
    · cases h
    · rename_i x rest hst
      cases h
      exact ⟨by rw [hst]; simp only [List.length_cons]; omega, id, Or.inl rfl, Or.inl rfl⟩
  case twoDrop | twoDup | threeDup | twoOver | twoRot | twoSwap | ifDup | drop | dup | nip
      | over | rot | swap | tuck => exact applyShuffle_bound h
  case pick | roll => exact pickOrRoll_bound h
  case size =>
    split at h
    · cases h
    · cases h; exact .of_stack (by simp)
  case equal => exact equal_bound h
  case oneAdd | oneSub | negate | abs | not | zeroNotEqual => exact unary_bound h
  case add | sub | boolAnd | boolOr | numNotEqual | lessThan | greaterThan | lessThanOrEqual
      | greaterThanOrEqual | min | max => exact binary_bound h
  case numEqual verify =>
    cases hb : binary (fun a b => boolNumber (a = b)) s with
    | error e => simp [hb, bind, Except.bind] at h
    | ok s₁ =>
      have h₁ : StepBound nb s s₁ := binary_bound hb
      simp only [hb, bind, Except.bind] at h
      split at h
      · have h₂ : StepBound nb s₁ s' := verifyTop_bound h
        obtain ⟨a1, b1, c1, d1⟩ := h₁
        unfold verifyTop at h
        split at h
        · cases h
        · rename_i top rest hst
          split at h
          · cases h
            refine ⟨?_, b1, c1, d1⟩
            simp only [List.length_cons, hst] at a1 ⊢
            omega
          · cases h
      · cases h; exact h₁
  case within => exact within_bound h
  case ripemd160 | sha1 | sha256 | hash160 | hash256 => exact hashTop_bound h
  case codeSeparator =>
    cases h
    exact ⟨by simp, id, Or.inr rfl, Or.inl rfl⟩
  case checkSig => exact checkSig_bound h
  case checkMultiSig => exact checkMultiSig_bound h
  case checkSigAdd => exact checkSigAdd_bound h

/-- Counting an opcode keeps an operation count of at most 201 at most 201,
and changes nothing else. -/
theorem countOpcode_fields {ctx : Context} {opcode : UInt8} {s s' : ExecState}
    (h : countOpcode ctx opcode s = .ok s') :
    s' = { s with opCount := s'.opCount } ∧ (s.opCount ≤ 201 → s'.opCount ≤ 201) ∧
      s'.opCount ≤ s.opCount + 1 := by
  unfold countOpcode at h
  split at h
  · split at h
    · cases h
    · rename_i hle
      cases h
      refine ⟨rfl, fun _ => ?_, ?_⟩ <;> dsimp only <;> omega
  · cases h; exact ⟨rfl, id, by omega⟩

/-- Every successful `dispatch` is a `StepBound` step, with `nb` the byte
offset after the token. -/
theorem dispatch_bound {ctx : Context} {token : Token} {nb : Nat} {s s' : ExecState}
    (h : dispatch ctx token nb s = .ok s') : StepBound nb s s' := by
  unfold dispatch at h
  split at h
  · cases h
  · cases hc : countOpcode ctx token.opcode s with
    | error e => simp [hc, bind, Except.bind] at h
    | ok s₀ =>
      obtain ⟨hs₀, hop, -⟩ := countOpcode_fields hc
      simp only [hc, bind, Except.bind] at h
      have h₁ : StepBound nb s₀ s' := by
        split at h
        · cases h
        · split at h
          · exact execute_bound h
          · split at h
            · exact conditional_bound h
            · cases h; exact .refl nb _
      obtain ⟨a, b, c, d⟩ := h₁
      rw [hs₀] at a c d
      exact ⟨a, fun hs => b (hop hs), c, d⟩

/-- `Token.read` of an opcode above `OP_16` gives a token without data. -/
theorem read_countedNoData {op : UInt8} {tail rest : List UInt8} {t : Token}
    (h : Token.read op tail = some (t, rest)) (hop : 0x60 < op.toNat) : t.data = [] := by
  rw [Token.read_of_lt (by omega) tail] at h
  cases h
  rfl

end Perennial.TxscriptEngine
