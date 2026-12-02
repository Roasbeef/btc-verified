import BtcLean.Script.Interpreter.Properties

/-!
  # The element-size invariant

  No opcode creates a stack element longer than 520 bytes: pushes are
  limited to 520 bytes (`src/script/interpreter.cpp:446-447`, v28.0), numbers
  are produced from operands of at most four bytes (or small counts) and
  take at most five, hashes are 20 or 32 bytes, booleans at most one, and
  every other opcode only moves or copies existing elements. Together with
  the 1,000-element limit checked after every step this gives a state
  invariant.

  Checked claims:
  * `step_fits`: a successful step from a state whose stack and altstack
    hold at most 1,000 elements of at most 520 bytes ends in such a state.
  * `run_fits`, `eval_fits`: on success, if every input element has at most
    520 bytes and there are at most 1,000 of them, the same holds for the
    final stack.
-/

namespace BtcLean.Script

namespace Interpreter

/-- Every element of a stack is at most 520 bytes long. -/
def ElementsFit (stack : List (List UInt8)) : Prop := ∀ x ∈ stack, x.length ≤ 520

/-- The state invariant: at most 1,000 elements on the stack and altstack
together, each at most 520 bytes long. -/
def StateFits (s : ExecState) : Prop :=
  ElementsFit s.stack ∧ ElementsFit s.altStack ∧ s.stack.length + s.altStack.length ≤ 1000

/-- A stack with an element on top fits exactly when the element and the rest
fit. -/
@[simp] theorem elementsFit_cons {x : List UInt8} {stack : List (List UInt8)} :
    ElementsFit (x :: stack) ↔ x.length ≤ 520 ∧ ElementsFit stack := by
  simp [ElementsFit]

/-- The empty stack fits. -/
@[simp] theorem elementsFit_nil : ElementsFit [] := by simp [ElementsFit]

/-- A stack whose elements all occur in a fitting stack fits. -/
theorem ElementsFit.of_subset {a b : List (List UInt8)} (hb : ElementsFit b)
    (h : ∀ x ∈ a, x ∈ b) : ElementsFit a := fun x hx => hb x (h x hx)

/-- A suffix of a fitting stack fits. -/
theorem ElementsFit.drop {stack : List (List UInt8)} (h : ElementsFit stack) (n : Nat) :
    ElementsFit (stack.drop n) := h.of_subset fun _ hx => List.mem_of_mem_drop hx

/-- An integer of magnitude below `2 ^ 39` encodes in at most 520 bytes. -/
theorem encode_length_le_520 {n : Int} (h : |n| < 2 ^ 39) :
    (ScriptNum.encode n).length ≤ 520 :=
  (ScriptNum.encode_length_le (k := 5) (by simpa using h)).trans (by omega)

/-- A number read as a 4-byte operand has magnitude below `2 ^ 31`. -/
theorem abs_lt_of_readNumber {bytes : List UInt8} {n : Int} (h : readNumber bytes = .ok n) :
    |n| < 2 ^ 31 := by
  unfold readNumber at h
  split at h
  · rename_i m hm
    cases h
    simpa using ScriptNum.abs_lt_of_read_eq_some hm
  · cases h

/-- A boolean element is at most one byte. -/
theorem encodeBool_length_le (b : Bool) : (encodeBool b).length ≤ 520 := by
  cases b <;> simp [encodeBool]

/-- A truth value as a number has magnitude below `2 ^ 39`. -/
theorem abs_boolNumber_lt (p : Prop) [Decidable p] : |boolNumber p| < 2 ^ 39 := by
  unfold boolNumber; split <;> norm_num

/-- A one-operand numeric opcode with a result below `2 ^ 39` in magnitude
keeps the stack fitting and the altstack unchanged. -/
theorem unary_fits {f : Int → Int} (hf : ∀ n, |n| < 2 ^ 31 → |f n| < 2 ^ 39)
    {s s' : ExecState} (h : unary f s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold unary at h
  split at h
  · cases h
  · rename_i x rest hst
    rw [hst] at hs
    cases hr : readNumber x with
    | error e => simp [hr, bind, Except.bind] at h
    | ok n =>
      simp only [hr, bind, Except.bind, Except.ok.injEq] at h
      subst h
      exact ⟨elementsFit_cons.mpr ⟨encode_length_le_520 (hf n (abs_lt_of_readNumber hr)),
        (elementsFit_cons.mp hs).2⟩, rfl⟩

/-- A two-operand numeric opcode with a result below `2 ^ 39` in magnitude
keeps the stack fitting and the altstack unchanged. -/
theorem binary_fits {f : Int → Int → Int}
    (hf : ∀ a b, |a| < 2 ^ 31 → |b| < 2 ^ 31 → |f a b| < 2 ^ 39)
    {s s' : ExecState} (h : binary f s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold binary at h
  split at h
  · rename_i x2 x1 rest hst
    rw [hst] at hs
    cases ha : readNumber x1 with
    | error e => simp [ha, bind, Except.bind] at h
    | ok a =>
      cases hb : readNumber x2 with
      | error e => simp [ha, hb, bind, Except.bind] at h
      | ok b =>
        simp only [ha, hb, bind, Except.bind, Except.ok.injEq] at h
        subst h
        simp only [elementsFit_cons] at hs
        exact ⟨elementsFit_cons.mpr ⟨encode_length_le_520
          (hf a b (abs_lt_of_readNumber ha) (abs_lt_of_readNumber hb)), hs.2.2⟩, rfl⟩
  · cases h

/-- `OP_WITHIN` keeps the stack fitting and the altstack unchanged. -/
theorem within_fits {s s' : ExecState} (h : within s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold within at h
  split at h
  · rename_i high low x rest hst
    rw [hst] at hs
    simp only [elementsFit_cons] at hs
    cases hx : readNumber x <;> cases hl : readNumber low <;> cases hh : readNumber high <;>
      simp only [hx, hl, hh, bind, Except.bind, reduceCtorEq, Except.ok.injEq] at h
    subst h
    exact ⟨elementsFit_cons.mpr ⟨encodeBool_length_le _, hs.2.2.2⟩, rfl⟩
  · cases h

/-- `OP_PICK` and `OP_ROLL` keep the stack fitting and the altstack
unchanged. -/
theorem pickOrRoll_fits {roll : Bool} {s s' : ExecState} (h : pickOrRoll roll s = .ok s')
    (hs : ElementsFit s.stack) : ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold pickOrRoll at h
  split at h
  · rename_i x y rest hst
    rw [hst] at hs
    have hbelow : ElementsFit (y :: rest) := (elementsFit_cons.mp hs).2
    cases hn : readNumber x with
    | error e => simp [hn, bind, Except.bind] at h
    | ok n =>
      simp only [hn, bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i item hitem
          cases h
          refine ⟨elementsFit_cons.mpr ⟨hbelow item (List.mem_of_getElem? hitem), ?_⟩, rfl⟩
          split
          · exact hbelow.of_subset fun _ hx => List.mem_of_mem_eraseIdx hx
          · exact hbelow
  · cases h

/-- `OP_EQUAL` and `OP_EQUALVERIFY` keep the stack fitting and the altstack
unchanged. -/
theorem equal_fits {verify : Bool} {s s' : ExecState} (h : equal verify s = .ok s')
    (hs : ElementsFit s.stack) : ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold equal at h
  split at h
  · rename_i b a rest hst
    rw [hst] at hs
    simp only [elementsFit_cons] at hs
    split at h
    · split at h
      · cases h; exact ⟨hs.2.2, rfl⟩
      · cases h
    · cases h; exact ⟨elementsFit_cons.mpr ⟨encodeBool_length_le _, hs.2.2⟩, rfl⟩
  · cases h

/-- Hashing the top element with a hash of at most 520 bytes keeps the stack
fitting and the altstack unchanged. -/
theorem hashTop_fits {hash : List UInt8 → List UInt8} (hhash : ∀ x, (hash x).length ≤ 520)
    {s s' : ExecState} (h : hashTop hash s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold hashTop at h
  split at h
  · cases h
  · rename_i x rest hst
    rw [hst] at hs
    cases h
    exact ⟨elementsFit_cons.mpr ⟨hhash x, (elementsFit_cons.mp hs).2⟩, rfl⟩

/-- Popping a true top element keeps the stack fitting and the altstack
unchanged. -/
theorem verifyTop_fits {err : ScriptError} {s s' : ExecState} (h : verifyTop err s = .ok s')
    (hs : ElementsFit s.stack) : ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold verifyTop at h
  split at h
  · cases h
  · rename_i x rest hst
    rw [hst] at hs
    split at h
    · cases h; exact ⟨(elementsFit_cons.mp hs).2, rfl⟩
    · cases h

/-- A stack rearrangement keeps the stack fitting and the altstack
unchanged. -/
theorem applyShuffle_fits {op : Opcode} {s s' : ExecState} (h : applyShuffle op s = .ok s')
    (hs : ElementsFit s.stack) : ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold applyShuffle at h
  split at h
  · rename_i stack hshuffle
    cases h
    exact ⟨hs.of_subset (shuffle_mem hshuffle), rfl⟩
  · cases h

/-- A signature check leaves the stack and altstack unchanged. -/
theorem checkSignature_stacks {ctx : Context} {s s₁ : ExecState} {sig pubkey : List UInt8}
    {b : Bool} (h : checkSignature ctx s sig pubkey = .ok (b, s₁)) :
    s₁.stack = s.stack ∧ s₁.altStack = s.altStack := by
  unfold checkSignature at h
  split at h
  · cases he : checkSignatureEncoding ctx.flags sig <;>
      simp only [he, bind, Except.bind, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · cases he : checkSignatureEncoding ctx.flags sig <;>
      simp only [he, bind, Except.bind, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · dsimp only at h
    split_ifs at h <;> (try simp only [bind, Except.bind] at h) <;> (try split at h) <;>
      cases h <;> exact ⟨rfl, rfl⟩

/-- `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` keep the stack fitting and the
altstack unchanged. -/
theorem checkSig_fits {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkSig ctx verify s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold checkSig at h
  split at h
  · rename_i pubkey sig rest hst
    rw [hst] at hs
    simp only [elementsFit_cons] at hs
    cases hc : checkSignature ctx s sig pubkey with
    | error e => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨success, s₁⟩ := pair
      obtain ⟨-, halt⟩ := checkSignature_stacks hc
      simp only [hc, bind, Except.bind] at h
      split at h
      · split at h
        · cases h; exact ⟨hs.2.2, halt⟩
        · cases h
      · cases h; exact ⟨elementsFit_cons.mpr ⟨encodeBool_length_le _, hs.2.2⟩, halt⟩
  · cases h

/-- `OP_CHECKSIGADD` keeps the stack fitting and the altstack unchanged. -/
theorem checkSigAdd_fits {ctx : Context} {s s' : ExecState} (h : checkSigAdd ctx s = .ok s')
    (hs : ElementsFit s.stack) : ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold checkSigAdd at h
  split at h
  · cases h
  · split at h
    · rename_i pubkey num sig rest hst
      rw [hst] at hs
      simp only [elementsFit_cons] at hs
      cases hn : readNumber num with
      | error e => simp [hn, bind, Except.bind] at h
      | ok n =>
        cases hc : checkSignature ctx s sig pubkey with
        | error e => simp [hn, hc, bind, Except.bind] at h
        | ok pair =>
          obtain ⟨success, s₁⟩ := pair
          obtain ⟨-, halt⟩ := checkSignature_stacks hc
          simp only [hn, hc, bind, Except.bind, Except.ok.injEq] at h
          subst h
          have hbound := abs_lt_of_readNumber hn
          refine ⟨elementsFit_cons.mpr ⟨encode_length_le_520 ?_, hs.2.2.2⟩, halt⟩
          rw [abs_lt] at hbound ⊢
          constructor <;> split <;> linarith [hbound.1, hbound.2]
    · cases h

/-- `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` keep the stack fitting and
the altstack unchanged. -/
theorem checkMultiSig_fits {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkMultiSig ctx verify s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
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
          · split at h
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
                  · rename_i dummy _
                    split at h
                    · cases h
                    · rename_i success _
                      split at h
                      · cases h
                      · split at h
                        · split at h
                          · cases h; exact ⟨hs.drop _, rfl⟩
                          · cases h
                        · cases h
                          exact ⟨elementsFit_cons.mpr ⟨encodeBool_length_le _, hs.drop _⟩, rfl⟩

/-- The conditional opcodes keep the stack fitting and the altstack
unchanged. -/
theorem conditional_fits {ctx : Context} {op : Opcode} {executing : Bool} {s s' : ExecState}
    (h : conditional ctx op executing s = .ok s') (hs : ElementsFit s.stack) :
    ElementsFit s'.stack ∧ s'.altStack = s.altStack := by
  unfold conditional at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i top rest hst
        rw [hst] at hs
        split at h
        · cases h
        · cases h; exact ⟨(elementsFit_cons.mp hs).2, rfl⟩
    · cases h; exact ⟨hs, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨hs, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨hs, rfl⟩
  · cases h
  · cases h; exact ⟨hs, rfl⟩

/-- `OP_CHECKLOCKTIMEVERIFY` returns its input state when it succeeds. -/
theorem checkLockTimeVerify_eq {ctx : Context} {s s' : ExecState}
    (h : checkLockTimeVerify ctx s = .ok s') : s' = s := by
  unfold checkLockTimeVerify at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; rfl
          · cases h

/-- `OP_CHECKSEQUENCEVERIFY` returns its input state when it succeeds. -/
theorem checkSequenceVerify_eq {ctx : Context} {s s' : ExecState}
    (h : checkSequenceVerify ctx s = .ok s') : s' = s := by
  unfold checkSequenceVerify at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · cases h

/-- Adding or subtracting one, negating or taking the absolute value of an
integer of magnitude below `2 ^ 31` stays below `2 ^ 39` in magnitude. -/
theorem abs_lt_of_abs_lt_add {n m : Int} (hn : |n| < 2 ^ 31) (hm : |m| < 2 ^ 31) :
    |n + m| < 2 ^ 39 ∧ |n - m| < 2 ^ 39 := by
  rw [abs_lt] at hn hm
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith [hn.1, hn.2, hm.1, hm.2]

/-- In an executing branch, running an opcode that is the meaning of some
byte, with a payload of at most 520 bytes, from a fitting state ends with
fitting stacks. -/
theorem execute_fits {ctx : Context} {data : List UInt8} {nextByte : Nat} {op : Opcode}
    {s s' : ExecState} (hop : ∀ n, op = .pushNumber n → -1 ≤ n ∧ n ≤ 16)
    (hdata : data.length ≤ 520) (h : execute ctx data nextByte op s = .ok s')
    (hs : StateFits s) : ElementsFit s'.stack ∧ ElementsFit s'.altStack := by
  obtain ⟨hstack, halt, hcount⟩ := hs
  have fin : ∀ {s'' : ExecState}, ElementsFit s''.stack ∧ s''.altStack = s.altStack →
      ElementsFit s''.stack ∧ ElementsFit s''.altStack := fun hr => ⟨hr.1, hr.2 ▸ halt⟩
  have one : |(1 : Int)| < 2 ^ 31 := by norm_num
  cases op <;> simp only [execute] at h
  case pushData =>
    cases h; exact ⟨elementsFit_cons.mpr ⟨hdata, hstack⟩, halt⟩
  case pushNumber n =>
    cases h
    obtain ⟨lo, hi⟩ := hop n rfl
    exact ⟨elementsFit_cons.mpr ⟨encode_length_le_520 (abs_lt.mpr ⟨by linarith, by linarith⟩),
      hstack⟩, halt⟩
  case invalid | opReturn | disabled => cases h
  case nop | upgradableNop => cases h; exact ⟨hstack, halt⟩
  case checkLockTimeVerify => cases checkLockTimeVerify_eq h; exact ⟨hstack, halt⟩
  case checkSequenceVerify => cases checkSequenceVerify_eq h; exact ⟨hstack, halt⟩
  case opIf | verIf | opElse | endIf => exact fin (conditional_fits h hstack)
  case verify => exact fin (verifyTop_fits h hstack)
  case toAltStack =>
    split at h
    · cases h
    · rename_i x rest hst
      rw [hst] at hstack
      cases h
      exact ⟨(elementsFit_cons.mp hstack).2,
        elementsFit_cons.mpr ⟨(elementsFit_cons.mp hstack).1, halt⟩⟩
  case fromAltStack =>
    split at h
    · cases h
    · rename_i x rest hst
      rw [hst] at halt
      cases h
      exact ⟨elementsFit_cons.mpr ⟨(elementsFit_cons.mp halt).1, hstack⟩,
        (elementsFit_cons.mp halt).2⟩
  case twoDrop | twoDup | threeDup | twoOver | twoRot | twoSwap | ifDup | drop | dup | nip
      | over | rot | swap | tuck => exact fin (applyShuffle_fits h hstack)
  case depth =>
    cases h
    refine ⟨elementsFit_cons.mpr ⟨encode_length_le_520 ?_, hstack⟩, halt⟩
    have : (s.stack.length : Int) ≤ 1000 := by omega
    rw [abs_lt]; constructor <;> linarith
  case pick => exact fin (pickOrRoll_fits h hstack)
  case roll => exact fin (pickOrRoll_fits h hstack)
  case size =>
    split at h
    · cases h
    · rename_i x rest hst
      have hx := (elementsFit_cons.mp (hst ▸ hstack)).1
      cases h
      refine ⟨elementsFit_cons.mpr ⟨encode_length_le_520 ?_, hstack⟩, halt⟩
      have : (x.length : Int) ≤ 520 := by omega
      rw [abs_lt]; constructor <;> linarith
  case equal => exact fin (equal_fits h hstack)
  case oneAdd =>
    exact fin (unary_fits (fun n hn => (abs_lt_of_abs_lt_add hn one).1) h hstack)
  case oneSub =>
    exact fin (unary_fits (fun n hn => (abs_lt_of_abs_lt_add hn one).2) h hstack)
  case negate =>
    exact fin (unary_fits (fun n hn => by rw [abs_neg]; exact hn.trans (by norm_num)) h hstack)
  case abs =>
    exact fin (unary_fits (fun n hn => by rw [abs_abs]; exact hn.trans (by norm_num)) h hstack)
  case not => exact fin (unary_fits (fun _ _ => abs_boolNumber_lt _) h hstack)
  case zeroNotEqual => exact fin (unary_fits (fun _ _ => abs_boolNumber_lt _) h hstack)
  case add =>
    exact fin (binary_fits (fun a b ha hb => (abs_lt_of_abs_lt_add ha hb).1) h hstack)
  case sub =>
    exact fin (binary_fits (fun a b ha hb => (abs_lt_of_abs_lt_add ha hb).2) h hstack)
  case boolAnd | boolOr | numNotEqual | lessThan | greaterThan | lessThanOrEqual
      | greaterThanOrEqual =>
    exact fin (binary_fits (fun _ _ _ _ => abs_boolNumber_lt _) h hstack)
  case numEqual verify =>
    cases hb : binary (fun a b => boolNumber (a = b)) s with
    | error e => simp [hb, bind, Except.bind] at h
    | ok s₁ =>
      have h₁ := binary_fits (fun _ _ _ _ => abs_boolNumber_lt _) hb hstack
      simp only [hb, bind, Except.bind] at h
      split at h
      · have h₂ := verifyTop_fits h h₁.1
        exact ⟨h₂.1, h₂.2 ▸ h₁.2 ▸ halt⟩
      · cases h; exact fin h₁
  case min =>
    exact fin (binary_fits (fun a b ha hb => by
      split
      · exact ha.trans (by norm_num)
      · exact hb.trans (by norm_num)) h hstack)
  case max =>
    exact fin (binary_fits (fun a b ha hb => by
      split
      · exact ha.trans (by norm_num)
      · exact hb.trans (by norm_num)) h hstack)
  case within => exact fin (within_fits h hstack)
  case ripemd160 =>
    exact fin (hashTop_fits (fun x => by rw [Ripemd160.ripemd160_length]; omega) h hstack)
  case sha1 => exact fin (hashTop_fits (fun x => by rw [Sha1.sha1_length]; omega) h hstack)
  case sha256 =>
    exact fin (hashTop_fits (fun x => by rw [Sha256.sha256_length]; omega) h hstack)
  case hash160 =>
    exact fin (hashTop_fits (fun x => by rw [Hash160.hash160_length]; omega) h hstack)
  case hash256 =>
    exact fin (hashTop_fits (fun x => by rw [Sha256.sha256d_length]; omega) h hstack)
  case codeSeparator => cases h; exact ⟨hstack, halt⟩
  case checkSig => exact fin (checkSig_fits h hstack)
  case checkMultiSig => exact fin (checkMultiSig_fits h hstack)
  case checkSigAdd => exact fin (checkSigAdd_fits h hstack)

/-- Counting an opcode leaves the stacks unchanged. -/
theorem countOpcode_stacks {ctx : Context} {opcode : UInt8} {s s' : ExecState}
    (h : countOpcode ctx opcode s = .ok s') : s'.stack = s.stack ∧ s'.altStack = s.altStack := by
  unfold countOpcode at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- A successful step from a fitting state ends in a fitting state. -/
theorem step_fits {ctx : Context} {token : Token} {nextByte : Nat} {s s' : ExecState}
    (hs : StateFits s) (h : step ctx token nextByte s = .ok s') : StateFits s' := by
  have hcount := step_stackCount_le h
  unfold step at h
  cases hd : dispatch ctx token nextByte s with
  | error e => simp [hd, bind, Except.bind] at h
  | ok s₁ =>
    simp only [hd, bind, Except.bind] at h
    unfold checkStackSize at h
    split at h
    · cases h
    · cases h
      refine ⟨?_, ?_, hcount⟩ <;> simp only
      all_goals
        unfold dispatch at hd
        split at hd
        · cases hd
        · rename_i hsize
          cases hc : countOpcode ctx token.opcode s with
          | error e => simp [hc, bind, Except.bind] at hd
          | ok s₀ =>
            obtain ⟨hst, halt⟩ := countOpcode_stacks hc
            have hs₀ : StateFits s₀ := by
              obtain ⟨a, b, c⟩ := hs
              exact ⟨hst ▸ a, halt ▸ b, by rw [hst, halt]; exact c⟩
            simp only [hc, bind, Except.bind] at hd
            split at hd
            · cases hd
            · split at hd
              · have := execute_fits (fun n hn => Opcode.ofByte_eq_pushNumber hn)
                  (by omega) hd hs₀
                first | exact this.1 | exact this.2
              · split at hd
                · have := conditional_fits hd hs₀.1
                  first | exact this.1 | exact this.2 ▸ hs₀.2.1
                · cases hd
                  first | exact hs₀.1 | exact hs₀.2.1

/-- A successful run from a fitting state ends in a fitting state. -/
theorem run_fits {ctx : Context} {rest : List UInt8} {s s' : ExecState}
    (hs : StateFits s) (h : run ctx rest s = .ok s') : StateFits s' := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil =>
      rw [run_nil] at h
      split at h
      · cases h; exact hs
      · cases h
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => rw [run_cons_of_read_none s hr] at h; cases h
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [run_cons_of_read s hr] at h
        cases hstep : step ctx token (ctx.script.length - after.length) s with
        | error e => rw [hstep] at h; cases h
        | ok next =>
          rw [hstep] at h
          exact ih after.length (hn ▸ Token.read_progress hr) (step_fits hs hstep) h rfl

/-- On success, a script run on at most 1,000 stack elements of at most 520
bytes each leaves at most 1,000 elements of at most 520 bytes each. -/
theorem eval_fits {flags : Flags} {sigVersion : SigVersion} {checker : SignatureChecker}
    {validationWeight : Int} {script : List UInt8} {stack final : List (List UInt8)}
    (hcount : stack.length ≤ 1000) (hsize : ∀ x ∈ stack, x.length ≤ 520)
    (h : eval flags sigVersion checker validationWeight script stack = .ok final) :
    final.length ≤ 1000 ∧ ∀ x ∈ final, x.length ≤ 520 := by
  unfold eval at h
  cases he : evalState flags sigVersion checker validationWeight script stack with
  | error e => rw [he] at h; cases h
  | ok s' =>
    rw [he] at h
    cases h
    unfold evalState at he
    split at he
    · cases he
    · obtain ⟨h1, -, h3⟩ := run_fits (s := ExecState.initial stack validationWeight)
        ⟨hsize, elementsFit_nil, by simpa [ExecState.initial] using hcount⟩ he
      exact ⟨by change s'.stack.length ≤ 1000; omega, h1⟩

end Interpreter

end BtcLean.Script
