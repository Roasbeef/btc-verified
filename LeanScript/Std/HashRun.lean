import LeanScript.Std.PrimMeaning
import LeanScript.Std.Steps

/-!
  # Tapscript run of a hash lock

  `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL` from a ready state
  whose top item is the candidate preimage.

  Checked claims:
  * `hash_run_complete`: a 32-byte top item, with room for two more
    elements, is replaced by whether it hashes to the digest.
  * `hash_run_sound`: every successful run had a 32-byte top item and
    replaced it by whether it hashes to the digest, leaving the weight.
-/

namespace LeanScript

open BtcLean.Script BtcLean.Script.Interpreter

private theorem byte_size : Opcode.ofByte 0x82 = .size := rfl
private theorem byte_equalVerify : Opcode.ofByte 0x88 = .equal true := rfl
private theorem byte_equal : Opcode.ofByte 0x87 = .equal false := rfl

private theorem execute_hash (ctx : Context) (fn : HashFn) (s : ExecState) :
    execute ctx [] 0 (Opcode.ofByte fn.opcode) s = hashTop fn.apply s := by
  cases fn <;> rfl

private theorem hash_notDisabled (fn : HashFn) :
    (Opcode.ofByte (opToken fn.opcode).opcode).isDisabled = false := by
  cases fn <;> rfl

private theorem encode_eq_32 (n : Nat) : ScriptNum.encode n = [0x20] ↔ n = 32 := by
  have h32 : ScriptNum.encode 32 = [0x20] := by decide +kernel
  constructor
  · intro h
    rw [← h32] at h
    exact_mod_cast ScriptNum.encode_injective h
  · rintro rfl; exact h32

/-- `OP_SIZE <32> OP_EQUALVERIFY fn <digest> OP_EQUAL` on a ready tapscript
state whose stack is `x :: rest` with `x` of 32 bytes, with room for two
more elements, leaves whether `x` hashes to the digest on `rest`. -/
theorem hash_run_complete {ctx : Context} (hctx : TapContext ctx) (fn : HashFn)
    {digest : List UInt8} (hdig : digest.length ≤ 75) {s : ExecState} {x : List UInt8}
    {rest : List (List UInt8)} (hs : Ready s) (hstack : s.stack = x :: rest)
    (hx : x.length = 32) (hroom : s.stack.length + s.altStack.length + 2 ≤ 1000) :
    ∃ s', runTokens ctx [opToken 0x82, pushToken [0x20], opToken 0x88, opToken fn.opcode,
        pushToken digest, opToken 0x87] s = .ok s' ∧ Frame s s' ∧
      s'.stack = encodeBool (decide (fn.apply x = digest)) :: rest ∧
      s'.validationWeight = s.validationWeight := by
  have hv := hctx.1
  have hlen := congrArg List.length hstack
  simp only [List.length_cons] at hlen
  have h20 : ScriptNum.encode (x.length : Int) = [0x20] := by
    rw [hx]; exact (encode_eq_32 32).mpr rfl
  -- OP_SIZE
  set s₁ : ExecState := { s with stack := [0x20] :: s.stack,
                                 opcodePosition := s.opcodePosition + 1 }
  have h₁ : step ctx (opToken 0x82) 0 s = .ok s₁ := by
    rw [step_of_execute (s₁ := push [0x20] s) hv hs.1 (by simp [opToken]) rfl
      (by simp [opToken, byte_size, execute, hstack, h20])]
    exact checkStackSize_of_le (by simp [push]; omega)
  -- <32>
  set s₂ : ExecState := { s₁ with stack := [0x20] :: s₁.stack,
                                  opcodePosition := s₁.opcodePosition + 1 }
  have h₂ : step ctx (pushToken [0x20]) 0 s₁ = .ok s₂ := by
    rw [step_of_execute (s := s₁) hv hs.1 (by simp [pushToken])
      (pushToken_notDisabled (by simp)) (execute_pushToken ctx 0 (by simp) s₁)]
    exact checkStackSize_of_le (by simp [push, s₁]; omega)
  -- OP_EQUALVERIFY
  set s₃ : ExecState := { s₂ with stack := s.stack, opcodePosition := s₂.opcodePosition + 1 }
  have h₃ : step ctx (opToken 0x88) 0 s₂ = .ok s₃ := by
    rw [step_of_execute (s := s₂) (s₁ := { s₂ with stack := s.stack }) hv hs.1
      (by simp [opToken]) rfl (by simp [opToken, byte_equalVerify, execute, equal, s₂, s₁])]
    exact checkStackSize_of_le (by simp [s₂, s₁]; omega)
  -- fn
  set s₄ : ExecState := { s₃ with stack := fn.apply x :: rest,
                                  opcodePosition := s₃.opcodePosition + 1 }
  have h₄ : step ctx (opToken fn.opcode) 0 s₃ = .ok s₄ := by
    rw [step_of_execute (s := s₃) (s₁ := { s₃ with stack := fn.apply x :: rest }) hv hs.1
      (by simp [opToken]) (hash_notDisabled fn)
      (by simp only [opToken]; rw [execute_hash]; simp [hashTop, s₃, hstack])]
    exact checkStackSize_of_le (by simp [s₃, s₂, s₁]; omega)
  -- <digest>
  set s₅ : ExecState := { s₄ with stack := digest :: s₄.stack,
                                  opcodePosition := s₄.opcodePosition + 1 }
  have h₅ : step ctx (pushToken digest) 0 s₄ = .ok s₅ := by
    rw [step_of_execute (s := s₄) hv hs.1 (by simp [pushToken]; omega)
      (pushToken_notDisabled hdig) (execute_pushToken ctx 0 hdig s₄)]
    exact checkStackSize_of_le (by simp [push, s₄, s₃, s₂, s₁]; omega)
  -- OP_EQUAL
  have h₆ : step ctx (opToken 0x87) 0 s₅ =
      .ok { s₅ with stack := encodeBool (decide (fn.apply x = digest)) :: rest,
                    opcodePosition := s₅.opcodePosition + 1 } := by
    rw [step_of_execute (s := s₅)
      (s₁ := { s₅ with stack := encodeBool (decide (fn.apply x = digest)) :: rest }) hv hs.1
      (by simp [opToken]) rfl (by simp [opToken, byte_equal, execute, equal, s₅, s₄])]
    exact checkStackSize_of_le (by simp [s₅, s₄, s₃, s₂, s₁]; omega)
  refine ⟨{ s₅ with stack := encodeBool (decide (fn.apply x = digest)) :: rest,
                    opcodePosition := s₅.opcodePosition + 1 }, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [runTokens_cons, h₁]; simp only [bind, Except.bind]
  rw [runTokens_cons, h₂]; simp only [bind, Except.bind]
  rw [runTokens_cons, h₃]; simp only [bind, Except.bind]
  rw [runTokens_cons, h₄]; simp only [bind, Except.bind]
  rw [runTokens_cons, h₅]; simp only [bind, Except.bind]
  rw [runTokens_singleton, h₆]

/-- Every successful run of `OP_SIZE <32> OP_EQUALVERIFY fn <digest>
OP_EQUAL` from a ready tapscript state had a 32-byte top item `x` and
replaced it by whether `x` hashes to the digest, keeping the frame and the
weight. -/
theorem hash_run_sound {ctx : Context} (hctx : TapContext ctx) (fn : HashFn)
    {digest : List UInt8} (hdig : digest.length ≤ 75) {s s' : ExecState} (hs : Ready s)
    (h : runTokens ctx [opToken 0x82, pushToken [0x20], opToken 0x88, opToken fn.opcode,
        pushToken digest, opToken 0x87] s = .ok s') :
    ∃ x rest, s.stack = x :: rest ∧ x.length = 32 ∧
      s'.stack = encodeBool (decide (fn.apply x = digest)) :: rest ∧ Frame s s' ∧
      s'.validationWeight = s.validationWeight := by
  have hv := hctx.1
  -- OP_SIZE
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₁, h₁, h⟩ := h
  obtain ⟨x₁, hx₁, rfl, -⟩ := step_ok_inv h₁ hv hs.1
    (by simp [opToken]) rfl
  simp only [opToken, byte_size, execute] at hx₁
  split at hx₁
  · cases hx₁
  rename_i x rest hst
  cases hx₁
  -- <32>
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₂, h₂, h⟩ := h
  obtain ⟨x₂, hx₂, rfl, -⟩ := step_ok_inv h₂ hv hs.1
    (by simp [pushToken]) (pushToken_notDisabled (by simp))
  rw [execute_pushToken (data := [0x20]) ctx 0 (by simp)] at hx₂
  cases hx₂
  -- OP_EQUALVERIFY
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₃, h₃, h⟩ := h
  obtain ⟨x₃, hx₃, rfl, -⟩ := step_ok_inv h₃ hv hs.1
    (by simp [opToken]) rfl
  simp only [opToken, byte_equalVerify, execute, equal, push, ite_true] at hx₃
  have hsz : ScriptNum.encode (x.length : Int) = [0x20] := by
    by_contra hne
    simp [hne] at hx₃
  have hx : x.length = 32 := (encode_eq_32 x.length).mp hsz
  simp only [hsz, ite_true, Except.ok.injEq] at hx₃
  subst hx₃
  -- fn
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₄, h₄, h⟩ := h
  obtain ⟨x₄, hx₄, rfl, -⟩ := step_ok_inv h₄ hv hs.1
    (by simp [opToken]) (hash_notDisabled fn)
  simp only [opToken] at hx₄
  rw [execute_hash] at hx₄
  simp only [hashTop, hst] at hx₄
  cases hx₄
  -- <digest>
  rw [runTokens_cons, bind_eq_ok] at h
  obtain ⟨s₅, h₅, h⟩ := h
  obtain ⟨x₅, hx₅, rfl, -⟩ := step_ok_inv h₅ hv hs.1
    (by simp [pushToken]; omega) (pushToken_notDisabled hdig)
  rw [execute_pushToken ctx 0 hdig] at hx₅
  cases hx₅
  -- OP_EQUAL
  rw [runTokens_singleton] at h
  obtain ⟨x₆, hx₆, rfl, -⟩ := step_ok_inv h hv hs.1
    (by simp [opToken]) rfl
  simp only [opToken, byte_equal, execute, equal, push, Bool.false_eq_true, ite_false] at hx₆
  cases hx₆
  exact ⟨x, rest, hst, hx, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

end LeanScript
