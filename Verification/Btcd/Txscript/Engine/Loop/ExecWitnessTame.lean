import Txscript.Engine.Loop.CodeReach
import Txscript.Engine.Loop.ExecModel

/-!
  # The opcodes the legacy scripts of a witness program spend reach

  With a recorded witness program, the scripts the engine runs before the
  witness script are a push-only scriptSig (under BIP16), a P2SH scriptPubKey
  (under BIP16), or a witness program (the native scriptPubKey, the nested
  redeem script). `Tame x` says every token reached from `x` is a push or a
  small number (opcode at most `OP_16`), `OP_HASH160` or `OP_EQUAL`: none of
  them is a signature opcode or a conditional, so their handlers need no
  signature cover and no MINIMALIF agreement.

  Checked claims:
  * `isPushOnly_reaches`: every suffix reached from a push-only script is
    push-only.
  * `tame_of_pushOnly`, `isPushOnly_of_witnessProgram`, `tame_of_p2sh`: the
    three kinds of script are `Tame`.
  * `tame_of_closed`: `Tame` from a set of suffixes closed under reads.
-/

namespace Perennial.TxscriptEngine.Exec
open _root_.BtcVerified.Script

/-- Every token reached from `x` is a push or small number, `OP_HASH160` or
`OP_EQUAL` (module header). -/
def Tame (x : List UInt8) : Prop :=
  ∀ op tail, Reaches x (op :: tail) → op.toNat ≤ 0x60 ∨ op = 0xa9 ∨ op = 0x87

/-- `Tame` holds of `x` when some set of byte strings holding `x` is closed
under reading a token and every one of them that is not empty starts with an
allowed opcode. -/
theorem tame_of_closed (S : List UInt8 → Prop) {x : List UInt8} (h0 : S x)
    (hstep : ∀ y z, S y → ReadStep y z → S z)
    (hhead : ∀ op tail, S (op :: tail) → op.toNat ≤ 0x60 ∨ op = 0xa9 ∨ op = 0x87) :
    Tame x := by
  intro op tail h
  have : ∀ y, Reaches x y → S y := by
    intro y hy
    induction hy with
    | refl => exact h0
    | tail _ hs ih => exact hstep _ _ ih hs
  exact hhead op tail (this _ h)

/-- A push-only script that is not empty starts with a push or a small
number, and what reading its first token leaves is push-only. -/
theorem isPushOnly_cons {op : UInt8} {tail : List UInt8} (h : isPushOnly (op :: tail) = true) :
    op.toNat ≤ 0x60 ∧ ∀ t rest, Token.read op tail = some (t, rest) → isPushOnly rest = true := by
  rw [isPushOnly] at h
  split at h
  · cases h
  · rename_i t rest hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, fun t' rest' hr' => ?_⟩
    rw [hr] at hr'
    cases hr'
    exact h.2

/-- Every suffix reached from a push-only script is push-only. -/
theorem isPushOnly_reaches {x y : List UInt8} (hx : isPushOnly x = true) (h : Reaches x y) :
    isPushOnly y = true := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨op, tail, t, rfl, hr⟩ := hs
    exact (isPushOnly_cons ih).2 t _ hr

/-- A push-only script is `Tame`. -/
theorem tame_of_pushOnly {x : List UInt8} (hx : isPushOnly x = true) : Tame x :=
  tame_of_closed (fun y => isPushOnly y = true) hx
    (fun _ _ hy hs => by
      obtain ⟨op, tail, t, rfl, hr⟩ := hs
      exact (isPushOnly_cons hy).2 t _ hr)
    (fun _ _ h => Or.inl (isPushOnly_cons h).1)

/-- An opcode without a length field reads no data when it is not a direct
push of a positive length. -/
theorem read_field0 {op : UInt8} (tail : List UInt8) (hfield : Token.lengthFieldSize op = 0)
    (hpush : 75 < op.toNat) : Token.read op tail = some (⟨op, []⟩, tail) :=
  read_noData tail hfield (fun h => absurd h (by omega))

/-- A direct push reads its data and leaves the rest. -/
theorem read_direct {op : UInt8} (tail : List UInt8) (hop : op.toNat ≤ 75)
    (hlen : op.toNat ≤ tail.length) :
    Token.read op tail = some (⟨op, tail.take op.toNat⟩, tail.drop op.toNat) := by
  have hfield : Token.lengthFieldSize op = 0 := by
    have ne (x : UInt8) (hx : 75 < x.toNat) : op ≠ x := by rintro rfl; omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
      ne 0x4e (by decide)]
  have field : _root_.BtcVerified.Serialize.decodeBitVecLE (Token.lengthFieldSize op) tail =
      some (0, tail) := by
    rw [hfield]; rfl
  simp [Token.read, field, Token.directPushLength, hop, hlen]

/-- A witness program script is push-only. -/
theorem isPushOnly_of_witnessProgram {s : List UInt8} {info : Nat × List UInt8}
    (h : witnessProgram? s = some info) : isPushOnly s = true := by
  unfold witnessProgram? at h
  rcases s with _ | ⟨op, _ | ⟨size, program⟩⟩
  · cases h
  · cases h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨-, hl42, hop, hsize⟩ := hc
    simp only [List.length_cons] at hl42 hsize
    have hop60 : op.toNat ≤ 0x60 := by
      rcases hop with h0 | h0
      · subst h0; decide
      · exact h0.2
    have hread1 : Token.read op (size :: program) = some (⟨op, []⟩, size :: program) := by
      have hfield0 : Token.lengthFieldSize op = 0 := by
        have ne (x : UInt8) (hx : 0x4c ≤ x.toNat ∧ x.toNat ≤ 0x4e) : op ≠ x := by
          rintro rfl; rcases hop with h0 | h0
          · subst h0; simp at hx
          · omega
        simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide),
          ne 0x4e (by decide)]
      exact read_noData _ hfield0 (by
        intro h75; rcases hop with h0 | h0
        · subst h0; rfl
        · omega)
    have hread2 := read_direct (op := size) program (by omega) (by omega)
    have hdrop : program.drop size.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hread2
    rw [isPushOnly, hread1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hop60, ?_⟩
    rw [isPushOnly, hread2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [isPushOnly]
  · cases h

/-- A P2SH scriptPubKey is `Tame`. -/
theorem tame_of_p2sh {x : List UInt8} (h : isPayToScriptHash x = true) : Tame x := by
  unfold isPayToScriptHash at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, h0⟩, h1⟩, h22⟩ := h
  rcases x with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ,
    List.length_cons] at h0 h1 h22 hl
  subst h0 h1
  have hrl : rest.length = 21 := by omega
  have hlast : rest.drop 20 = [0x87] := by
    have h20 : rest[20]? = some 0x87 := h22
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [List.cons.injEq, and_true]
    exact (List.getElem?_eq_some_iff.mp h20).2
  have r1 : Token.read 0xa9 (0x14 :: rest) = some (⟨0xa9, []⟩, 0x14 :: rest) :=
    read_field0 _ (by decide) (by decide)
  have r2 : Token.read 0x14 rest = some (⟨0x14, rest.take 20⟩, [0x87]) := by
    rw [← hlast]
    exact read_direct rest (by decide) (by simp [hrl])
  have r3 : Token.read 0x87 [] = some (⟨0x87, []⟩, []) := read_field0 _ (by decide) (by decide)
  refine tame_of_closed
    (fun y => y = 0xa9 :: 0x14 :: rest ∨ y = 0x14 :: rest ∨ y = [0x87] ∨ y = [])
    (Or.inl rfl) ?_ ?_
  · intro y z hy hs
    obtain ⟨op, tail, t, rfl, hr⟩ := hs
    rcases hy with hy | hy | hy | hy
    · simp only [List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      rw [r1] at hr; cases hr
      exact Or.inr (Or.inl rfl)
    · simp only [List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      rw [r2] at hr; cases hr
      exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      rw [r3] at hr; cases hr
      exact Or.inr (Or.inr (Or.inr rfl))
    · cases hy
  · intro op tail hy
    rcases hy with hy | hy | hy | hy
    · simp only [List.cons.injEq] at hy; rw [hy.1]; decide
    · simp only [List.cons.injEq] at hy; rw [hy.1]; decide
    · simp only [List.cons.injEq] at hy; rw [hy.1]; decide
    · cases hy

end Perennial.TxscriptEngine.Exec
