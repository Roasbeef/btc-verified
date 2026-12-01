import BtcLean.Script.Interpreter.Properties
import Aesop

/-!
  # The opcode position stays below the script length

  The interpreter counts opcodes in `ExecState.opcodePosition` (Core's
  `opcode_pos`, a `uint32_t`, `src/script/interpreter.cpp:432, 438`, v28.0)
  and records it, as `UInt32.ofNat`, when tapscript executes
  `OP_CODESEPARATOR`. `UInt32.ofNat` wraps at `2 ^ 32`. Every opcode keeps
  the position, a successful step advances it by exactly one, and every step
  consumes at least one byte, so a run never advances the position by more
  than the bytes it reads: for a script shorter than `2 ^ 32` bytes, which
  every consensus-valid script is (a block holds at most 4,000,000 weight
  units), the position never wraps.

  Checked claims:
  * `Interpreter.execute_pos`, `Interpreter.dispatch_pos`: running an opcode
    keeps the position.
  * `Interpreter.step_pos`: a successful step advances it by one.
  * `Interpreter.run_pos`: a successful run over `rest` advances it by at
    most `rest.length`.
  * `evalState_opcodePosition_le`: after a successful evaluation the
    position is at most the script length.
  * `toNat_ofNat_opcodePosition`: so, for a script shorter than `2 ^ 32`
    bytes, `UInt32.ofNat` of the position does not wrap.
-/

namespace BtcLean.Script

namespace Interpreter

/-- A one-operand numeric opcode keeps the opcode position. -/
theorem unary_pos {f : Int → Int} {s s' : ExecState} (h : unary f s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold unary at h; aesop (add norm simp [bind, Except.bind])

/-- A two-operand numeric opcode keeps the opcode position. -/
theorem binary_pos {f : Int → Int → Int} {s s' : ExecState} (h : binary f s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold binary at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_WITHIN` keeps the opcode position. -/
theorem within_pos {s s' : ExecState} (h : within s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold within at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_PICK` and `OP_ROLL` keep the opcode position. -/
theorem pickOrRoll_pos {roll : Bool} {s s' : ExecState} (h : pickOrRoll roll s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold pickOrRoll at h; aesop (add norm simp [bind, Except.bind])

/-- `OP_CHECKMULTISIG` keeps the opcode position. -/
theorem checkMultiSig_pos {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkMultiSig ctx verify s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold checkMultiSig at h; aesop (add norm simp [bind, Except.bind])

/-- A signature check keeps the opcode position. -/
theorem checkSignature_pos {ctx : Context} {sig pubkey : List UInt8} {s : ExecState}
    {r : Bool × ExecState} (h : checkSignature ctx s sig pubkey = .ok r) :
    r.2.opcodePosition = s.opcodePosition := by
  unfold checkSignature at h
  aesop (add norm simp [bind, Except.bind, checkSignatureEncoding])

/-- `OP_CHECKSIG` keeps the opcode position. -/
theorem checkSig_pos {ctx : Context} {verify : Bool} {s s' : ExecState}
    (h : checkSig ctx verify s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold checkSig at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      have := checkSignature_pos hr
      aesop
  · cases h

/-- `OP_CHECKSIGADD` keeps the opcode position. -/
theorem checkSigAdd_pos {ctx : Context} {s s' : ExecState} (h : checkSigAdd ctx s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  unfold checkSigAdd at h
  split at h
  · cases h
  · split at h
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i r hr
          have := checkSignature_pos hr
          aesop
    · cases h

/-- The conditional opcodes keep the opcode position. -/
theorem conditional_pos {ctx : Context} {op : Opcode} {executing : Bool} {s s' : ExecState}
    (h : conditional ctx op executing s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold conditional at h; aesop

/-- `OP_CHECKLOCKTIMEVERIFY` keeps the opcode position. -/
theorem checkLockTimeVerify_pos {ctx : Context} {s s' : ExecState}
    (h : checkLockTimeVerify ctx s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold checkLockTimeVerify at h; aesop

/-- `OP_CHECKSEQUENCEVERIFY` keeps the opcode position. -/
theorem checkSequenceVerify_pos {ctx : Context} {s s' : ExecState}
    (h : checkSequenceVerify ctx s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold checkSequenceVerify at h; aesop

/-- Running any opcode keeps the opcode position. -/
theorem execute_pos {ctx : Context} {data : List UInt8} {nextByte : Nat} {op : Opcode}
    {s s' : ExecState} (h : execute ctx data nextByte op s = .ok s') :
    s'.opcodePosition = s.opcodePosition := by
  cases op <;> simp only [execute] at h <;>
    first
    | (cases h; rfl)
    | exact unary_pos h | exact binary_pos h | exact within_pos h | exact pickOrRoll_pos h
    | exact checkSig_pos h | exact checkSigAdd_pos h | exact checkMultiSig_pos h
    | exact conditional_pos h | exact checkLockTimeVerify_pos h | exact checkSequenceVerify_pos h
    | (unfold verifyTop at h; aesop (config := { terminal := true }))
    | (unfold equal at h; aesop (config := { terminal := true }))
    | (unfold hashTop at h; aesop (config := { terminal := true }))
    | (unfold applyShuffle at h; aesop (config := { terminal := true }))
    | aesop (config := { terminal := true })
    | (cases h1 : binary (fun a b => boolNumber (a = b)) s with
       | error e => simp [h1, bind, Except.bind] at h
       | ok s1 =>
         simp only [h1, bind, Except.bind] at h
         rw [← binary_pos h1]
         split at h
         · unfold verifyTop at h; aesop (config := { terminal := true })
         · cases h; rfl)

/-- Counting an opcode keeps the opcode position. -/
theorem countOpcode_pos {ctx : Context} {opcode : UInt8} {s s' : ExecState}
    (h : countOpcode ctx opcode s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold countOpcode at h; aesop

/-- One loop iteration before the stack-size check keeps the opcode position. -/
theorem dispatch_pos {ctx : Context} {token : Token} {nextByte : Nat} {s s' : ExecState}
    (h : dispatch ctx token nextByte s = .ok s') : s'.opcodePosition = s.opcodePosition := by
  unfold dispatch at h
  split at h
  · cases h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i s1 hs1
  rw [← countOpcode_pos hs1]
  split at h
  · cases h
  split at h
  · exact execute_pos h
  · split at h
    · exact conditional_pos h
    · cases h; rfl

/-- A successful loop iteration advances the opcode position by exactly one. -/
theorem step_pos {ctx : Context} {token : Token} {nextByte : Nat} {s s' : ExecState}
    (h : step ctx token nextByte s = .ok s') : s'.opcodePosition = s.opcodePosition + 1 := by
  unfold step at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i s1 hs1
  unfold checkStackSize at h
  split at h
  · cases h
  cases h
  simp [dispatch_pos hs1]

/-- A successful run over `rest` advances the opcode position by at most the
length of `rest`: every step consumes at least one byte. -/
theorem run_pos {ctx : Context} {rest : List UInt8} {s s' : ExecState}
    (h : run ctx rest s = .ok s') : s'.opcodePosition ≤ s.opcodePosition + rest.length := by
  induction hn : rest.length using Nat.strongRecOn generalizing rest s with
  | _ n ih =>
    cases rest with
    | nil =>
      rw [run_nil] at h
      split at h
      · cases h; simp
      · cases h
    | cons op tail =>
      cases hr : Token.read op tail with
      | none => rw [run_cons_of_read_none s hr] at h; cases h
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [run_cons_of_read s hr] at h
        split at h
        · cases h
        · rename_i next hnext
          have hp := Token.read_progress hr
          have := ih _ (hn ▸ hp) h rfl
          rw [step_pos hnext] at this
          simp only [List.length_cons] at hp hn ⊢
          omega

end Interpreter

/-- After a successful evaluation the opcode position is at most the script
length. -/
theorem evalState_opcodePosition_le {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)} {s : ExecState}
    (h : evalState flags sigVersion checker validationWeight script stack = .ok s) :
    s.opcodePosition ≤ script.length := by
  unfold evalState at h
  split at h
  · cases h
  · have := Interpreter.run_pos h
    simpa [ExecState.initial] using this

/-- For a script shorter than `2 ^ 32` bytes, the 32-bit opcode position after
a successful evaluation is the position itself: `UInt32.ofNat` does not
wrap. -/
theorem toNat_ofNat_opcodePosition {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {validationWeight : Int} {script : List UInt8}
    {stack : List (List UInt8)} {s : ExecState}
    (h : evalState flags sigVersion checker validationWeight script stack = .ok s)
    (hlen : script.length < 2 ^ 32) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition := by
  have := evalState_opcodePosition_le h
  exact UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)

end BtcLean.Script
