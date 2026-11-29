import Txscript.Engine.StackOps

/-!
  # Numeric handlers: `OP_1ADD` and `OP_ADD`

  `opcode1Add` pops a number with `PopInt` and pushes `m + 1` with
  `PushInt`; `opcodeAdd` pops `v0` (the top) and `v1` and pushes `v0 + v1`.
  `PopInt` decodes with `MakeScriptNum(item, verifyMinimalData, 4)`, which is
  `ScriptNum.read minimal 4` (`wpPopInt`); the Lean rule's `readNumber` is
  `ScriptNum.read false 4`, so both theorems assume the data stack's
  minimal flag is off (MINIMALDATA is policy; `FrameRel.dstackMinimal`
  ties the flag to the bit). The cover is therefore `dstackMinimal = false`,
  implied by `PolicyOff` of the flag word.

  The 4-byte operand rule bounds each operand's magnitude below `2 ^ 31`
  (`ScriptNum.abs_lt_of_read_eq_some`), so the `int64` sum is exact and
  far from `-2 ^ 63`, the one value `PushInt` cannot encode
  (`wpPushInt`'s side condition). Results may need five bytes; the Lean rule
  pushes them as is, and so does btcd.

  Order of failures. Go pops and decodes the top operand before it looks at
  the second; the Lean `binary` first requires two items and then decodes
  the lower one first. On every input both fail or both succeed with the
  same result; only the error class can differ (a one-item stack whose item
  is not a number: btcd reports the number error, the Lean rule
  `invalidStackOperation`).

  Snapshot bodies unfolded: `opcode1Add`, `opcodeAdd`; through the stack
  triples `stack.PopInt`, `stack.PopByteArray`, `stack.nipN`,
  `MakeScriptNum`, `checkMinimalDataEncoding`, `stack.PushInt`,
  `scriptNum.Bytes`, `stack.PushByteArray`, `scriptError`.

  Checked claims:
  * `abs_lt_of_readNumber`: a decoded 4-byte operand is below `2 ^ 31` in
    magnitude.
  * `stackHandler_opcode1Add`, `refines_opcode1Add`: `OP_1ADD` (`0x8b`).
  * `stackHandler_opcodeAdd`, `refines_opcodeAdd`: `OP_ADD` (`0x93`).
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute unary binary readNumber)

namespace TxscriptEngine

/-- An operand `ScriptNum.read false 4` decodes is below `2 ^ 31` in
magnitude. -/
theorem abs_lt_of_readNumber {x : List UInt8} {k : Int}
    (h : _root_.BtcVerified.Script.ScriptNum.read false 4 x = some k) : |k| < 2 ^ 31 :=
  _root_.BtcVerified.Script.ScriptNum.abs_lt_of_read_eq_some h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]

/-- `opcode1Add` computes `OP_1ADD`'s stack function, with MINIMALDATA
off. -/
theorem stackHandler_opcode1Add [FuncUnfold txscript.v2.opcode1Add [] txscript.v2.opcode1Add.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcode1Add (unaryStack (· + 1)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n %err Hpost
  unfold unaryStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    unfold readNumber
    cases hread : _root_.BtcVerified.Script.ScriptNum.read false 4 x with
    | none =>
      rw [hread] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd
    | some k =>
      rw [hread] at Hres
      obtain ⟨rfl, Hn⟩ := Hres
      have hk := abs_lt_of_readNumber hread
      have hsum : sint.Z (n + W64 1) = k + 1 := by
        rw [abs_lt] at hk; rw [← Hn] at hk ⊢; word
      wp_auto
      wp_apply wpPushInt (dstackRef vm) false (rest.map ofU8) (n + W64 1)
        (by rw [hsum]; rw [abs_lt] at hk; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; rfl
      · iExactEq Hd
        rw [hsum] at Hbs
        rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcode1Add` refines `OP_1ADD` with MINIMALDATA off. -/
theorem refines_opcode1Add [FuncUnfold txscript.v2.opcode1Add [] txscript.v2.opcode1Add.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode1Add
      (· = W8 0x8b) :=
  refines_of_stackHandler I X stackHandler_opcode1Add
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact unary_eq_liftStack _ s)

/-- `opcodeAdd` computes `OP_ADD`'s stack function, with MINIMALDATA off. -/
theorem stackHandler_opcodeAdd [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl] :
    StackHandler (GF := GF) (· = false) txscript.v2.opcodeAdd (binaryStack (· + ·)) := by
  intro vm opp dataSl minimal st value name data hmin hsmall
  subst hmin
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopInt (dstackRef vm) false (st.map ofU8) (by simp only [List.length_map]; omega)
    $$ [$Hd] as %n0 %err Hpost
  unfold binaryStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact stackError_ne_nil _
    · iexists _; iexact Hd
  | cons x2 rest =>
    simp only [List.map_cons]
    icases Hpost with ⟨%Hres, Hd⟩
    simp only [toU8_ofU8] at Hres
    have hsmall' : rest.length < 2 ^ 30 := by simp at hsmall; omega
    cases hread2 : _root_.BtcVerified.Script.ScriptNum.read false 4 x2 with
    | none =>
      rw [hread2] at Hres
      obtain ⟨rfl, Herr⟩ := Hres
      cases err
      all_goals first | exact absurd rfl Herr | skip
      wp_auto
      iapply HΦ
      cases rest with
      | nil =>
        isplitr
        · ipureintro; exact Herr
        · iexists _; iexact Hd
      | cons x1 rest' =>
        have hr2 : readNumber x2 = .error .invalidNumber := by simp [readNumber, hread2]
        simp only [hr2]
        cases readNumber x1 with
        | ok a =>
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | error e =>
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
    | some b =>
      rw [hread2] at Hres
      obtain ⟨rfl, Hn0⟩ := Hres
      wp_auto
      wp_apply wpPopInt (dstackRef vm) false (rest.map ofU8)
        (by simp only [List.length_map]; omega) $$ [$Hd] as %n1 %err Hpost
      cases rest with
      | nil =>
        simp only [List.map_nil]
        icases Hpost with ⟨%Herr, Hd⟩
        obtain ⟨rfl, rfl⟩ := Herr
        simp only [stackError]
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact stackError_ne_nil _
        · iexists _; iexact Hd
      | cons x1 rest' =>
        simp only [List.map_cons]
        icases Hpost with ⟨%Hres, Hd⟩
        simp only [toU8_ofU8] at Hres
        have hr2 : readNumber x2 = .ok b := by simp [readNumber, hread2]
        simp only [hr2]
        unfold readNumber
        cases hread1 : _root_.BtcVerified.Script.ScriptNum.read false 4 x1 with
        | none =>
          rw [hread1] at Hres
          obtain ⟨rfl, Herr⟩ := Hres
          cases err
          all_goals first | exact absurd rfl Herr | skip
          wp_auto
          iapply HΦ
          isplitr
          · ipureintro; exact Herr
          · iexists _; iexact Hd
        | some a =>
          rw [hread1] at Hres
          obtain ⟨rfl, Hn1⟩ := Hres
          have ha := abs_lt_of_readNumber hread1
          have hb := abs_lt_of_readNumber hread2
          have hsum : sint.Z (n0 + n1) = a + b := by
            rw [abs_lt] at ha hb; rw [← Hn0, ← Hn1] at *; rw [add_comm (sint.Z n1)]; word
          wp_auto
          wp_apply wpPushInt (dstackRef vm) false (rest'.map ofU8) (n0 + n1)
            (by rw [hsum]; rw [abs_lt] at ha hb; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
          iapply HΦ
          isplitr
          · ipureintro; rfl
          · iExactEq Hd
            rw [hsum] at Hbs
            rw [List.map_cons, ← Hbs, TxscriptCrypto.ofU8_toU8]

/-- `opcodeAdd` refines `OP_ADD` with MINIMALDATA off. -/
theorem refines_opcodeAdd [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeAdd
      (· = W8 0x93) :=
  refines_of_stackHandler I X stackHandler_opcodeAdd
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact binary_eq_liftStack _ s)

end

end TxscriptEngine
end Perennial
