import Txscript.Engine.Trivial
import Txscript.Engine.StackOps

/-!
  # Byte comparison and verification: `OP_EQUAL`, `OP_EQUALVERIFY`, `OP_VERIFY`

  `opcodeEqual` pops `a` (the top) and `b`, and pushes
  `PushBool(bytes.Equal(a, b))`. `abstractVerify(op, vm, c)` pops a Boolean
  with `PopBool` and returns `scriptError(c, …)` when it is false.
  `opcodeEqualVerify` is `opcodeEqual` followed, if that succeeded, by
  `abstractVerify(op, vm, ErrEqualVerify)`; `opcodeVerify` is
  `abstractVerify(op, vm, ErrVerify)`.

  `bytes.Equal` is the Go standard library's; Perennial proves its spec in
  `Perennial/Proof/bytes/Equal.lean`, but that module is not built in the
  shared package directory, so `BytesEqualContract` restates it as a
  hypothesis: equal byte contents, ownership returned. Perennial's spec
  also asks for `isPkgInit bytes`; the contract leaves that out (the
  function reads no package state), which makes it a slightly stronger
  assumption than Perennial's proved one.

  Snapshot bodies unfolded: `opcodeEqual`, `opcodeEqualVerify`,
  `opcodeVerify`, `abstractVerify` (`Opcode.lean`); through the stack
  triples `stack.PopByteArray`, `stack.nipN`, `stack.PopBool`, `asBool`,
  `stack.PushBool`, `fromBool`, `stack.PushByteArray`, `scriptError`.

  Checked claims:
  * `wpAbstractVerify`: pops the top item; nil error exactly when it is
    true as a Script Boolean.
  * `stackHandler_opcodeEqual`, `refines_opcodeEqual`: `OP_EQUAL` (`0x87`).
  * `stackHandler_opcodeEqualVerify`, `refines_opcodeEqualVerify`:
    `OP_EQUALVERIFY` (`0x88`).
  * `stackHandler_opcodeVerify`, `refines_opcodeVerify`: `OP_VERIFY`
    (`0x69`).
  All for every flag word.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8 ofU8_toU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError castToBool)
open _root_.BtcVerified.Script.Interpreter (execute equal verifyTop encodeBool)

namespace TxscriptEngine

/-- `ofU8` is injective. -/
theorem ofU8_injective : Function.Injective ofU8 := by
  intro a b h
  rw [← toU8_ofU8 a, h, toU8_ofU8]

/-- `fromBool`'s bytes are the Lean `encodeBool` in Go bytes. -/
theorem boolBytes_eq_ofU8 (b : Bool) : boolBytes b = ofU8 (encodeBool b) := by
  cases b <;> rfl

/-- `castToBool` of an encoded Boolean is that Boolean. -/
theorem castToBool_encodeBool (b : Bool) : castToBool (encodeBool b) = b := by
  cases b <;> rfl

/-- The stack function of `OP_VERIFY` and the `…VERIFY` tails. -/
def verifyStack (err : ScriptError) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  match st with
  | [] => .error .invalidStackOperation
  | top :: rest => if castToBool top then .ok rest else .error err

/-- `verifyTop` is `liftStack` of its stack function. -/
theorem verifyTop_eq_liftStack (err : ScriptError) (s : ExecState) :
    verifyTop err s = liftStack (verifyStack err) s := by
  unfold verifyTop liftStack verifyStack
  rcases s.stack with _ | ⟨x, rest⟩
  · rfl
  · simp only; split_ifs <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

/-- The behaviour of Go's `bytes.Equal` that the engine relies on: it
returns whether the two slices hold the same bytes and gives both back
(Perennial's `bytes.Equal.spec`, without its package-initialization
premise). -/
def BytesEqualContract : Prop :=
  ∀ (sl0 sl1 : GoSlice) (d0 d1 : DFrac) (b0 b1 : List w8),
    {{ (sl0 ↦*{d0} b0 ∗ sl1 ↦*{d1} b1 : IProp GF) }}
      (App (App (Val #(functions bytes.Equal [])) (Val #sl0)) (Val #sl1))
    {{ RET #(decide (b0 = b1)); sl0 ↦*{d0} b0 ∗ sl1 ↦*{d1} b1 }}

variable [SliceInt32Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions] [txscript.v2.Error.TypeAssumptions]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]

/-- `abstractVerify(op, vm, c)` on a represented data stack pops the top
item and returns the nil error when it is true as a Script Boolean and a
non-nil error when it is false or the stack is empty. -/
theorem wpAbstractVerify [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    (vm opp : Loc) (value : w8) (name : GoString) (minimal : Bool) (items : List (List w8))
    (c : w64) (fits : items.length < 2 ^ 31) :
    {{ (ownStack (dstackRef vm) minimal items ∗ ownOpcode opp value name : IProp GF) }}
      (App (App (App (Val #(functions txscript.v2.abstractVerify [])) (Val #opp)) (Val #vm))
        (Val #c))
    {{ (err : GoInterface), RET #err;
       match items with
       | x :: rest =>
           (if castToBool (toU8 x) then ⌜err = interface.nil⌝ else ⌜err ≠ interface.nil⌝) ∗
             ownStack (dstackRef vm) minimal rest
       | [] => ⌜err ≠ interface.nil⌝ ∗ ownStack (dstackRef vm) minimal [] }} := by
  wp_start as ⟨Hd, #Hop⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  wp_apply wpPopBool (dstackRef vm) minimal items fits $$ [$Hd] as %b %err Hpost
  cases items with
  | nil =>
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    simp only [stackError]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact stackError_ne_nil _
  | cons x rest =>
    icases Hpost with ⟨%Herr, Hd⟩
    obtain ⟨rfl, rfl⟩ := Herr
    wp_auto
    by_cases hb : castToBool (x.map UInt8.ofBitVec) = true
    · rw [hb]
      wp_auto
      iapply HΦ
      simp only [hb, ite_true]
      iframe
    · rw [Bool.not_eq_true] at hb
      rw [hb]
      wp_auto
      wp_apply wpScriptError
      iapply HΦ
      simp only [hb, Bool.false_eq_true, ite_false]
      iframe
      ipureintro; exact scriptErrorValue_ne_nil _ _

/-- `opcodeVerify` computes `OP_VERIFY`'s stack function. -/
theorem stackHandler_opcodeVerify
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeVerify [] txscript.v2.opcodeVerify.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeVerify (verifyStack .verify) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpAbstractVerify vm opp value name minimal (st.map ofU8) _
    (by simp only [List.length_map]; omega) $$ [$Hd $Hop] as %err Hpost
  iapply HΦ
  unfold verifyStack StackPost
  cases st with
  | nil =>
    simp only [List.map_nil]
    icases Hpost with ⟨%Herr, Hd⟩
    isplitr
    · ipureintro; exact Herr
    · iexists _; iexact Hd
  | cons x rest =>
    simp only [List.map_cons, toU8_ofU8]
    icases Hpost with ⟨Herr, Hd⟩
    by_cases hb : castToBool x = true
    · simp only [hb, ite_true]
      icases Herr with %Herr
      isplitr
      · ipureintro; exact Herr
      · iexact Hd
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ite_false]
      icases Herr with %Herr
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd

/-- `opcodeVerify` refines `OP_VERIFY` (`0x69`) for every flag word. -/
theorem refines_opcodeVerify
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeVerify [] txscript.v2.opcodeVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeVerify (· = W8 0x69) :=
  refines_of_stackHandler I X stackHandler_opcodeVerify
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact verifyTop_eq_liftStack _ s)

omit [txscript.v2.opcode.TypeAssumptions]
  [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl] in
/-- `opcodeEqual` computes `OP_EQUAL`'s stack function, given `bytes.Equal`'s
contract. -/
theorem stackHandler_opcodeEqual (beq : BytesEqualContract (GF := GF))
    [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
    [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeEqual (equalStack false) := by
  intro vm opp dataSl minimal st value name data _ hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPopByteArray (dstackRef vm) minimal (st.map ofU8)
    (by simp only [List.length_map]; omega) $$ [$Hd] as %sa %err Hpost
  unfold equalStack StackPost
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
    icases Hpost with ⟨%Herr, #Hsa, Hd⟩
    subst Herr
    wp_auto
    wp_apply wpPopByteArray (dstackRef vm) minimal (rest.map ofU8)
      (by simp only [List.length_map, List.length_cons] at hsmall ⊢; omega) $$ [$Hd]
      as %sb %err Hpost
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
      icases Hpost with ⟨%Herr, #Hsb, Hd⟩
      subst Herr
      wp_auto
      wp_apply beq sa sb DFrac.discard DFrac.discard (ofU8 x2) (ofU8 x1) $$ [$Hsa $Hsb] as -
      wp_apply wpPushBool (dstackRef vm) minimal (rest'.map ofU8) _ $$ [$Hd] as Hd
      iapply HΦ
      simp only [Bool.false_eq_true, ite_false]
      isplitr
      · ipureintro; trivial
      · iExactEq Hd
        rw [boolBytes_eq_ofU8, List.map_cons]
        congr 3
        congr 1
        apply decide_eq_decide.mpr
        exact ⟨fun h => (ofU8_injective h).symm, fun h => by rw [h]⟩

omit [txscript.v2.opcode.TypeAssumptions]
  [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl] in
/-- `opcodeEqual` refines `OP_EQUAL` (`0x87`) for every flag word, given
`bytes.Equal`'s contract. -/
theorem refines_opcodeEqual (beq : BytesEqualContract (GF := GF))
    [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
    [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEqual (· = W8 0x87) :=
  refines_of_stackHandler I X (stackHandler_opcodeEqual beq)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact equal_eq_liftStack _ s)

/-- `opcodeEqualVerify` computes `OP_EQUALVERIFY`'s stack function, given
`bytes.Equal`'s contract. -/
theorem stackHandler_opcodeEqualVerify (beq : BytesEqualContract (GF := GF))
    [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
    [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeEqualVerify [] txscript.v2.opcodeEqualVerify.impl] :
    StackHandler (GF := GF) (fun _ => True) txscript.v2.opcodeEqualVerify (equalStack true) := by
  intro vm opp dataSl minimal st value name data hcov hsmall
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply (stackHandler_opcodeEqual beq vm opp dataSl minimal st value name data hcov hsmall)
    $$ [$Hd $Hop $Hdata] as %err Hpost
  unfold StackPost equalStack
  rcases st with _ | ⟨b, _ | ⟨a, rest⟩⟩
  · icases Hpost with ⟨%Herr, %st', Hd⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact Herr
    · iexists _; iexact Hd
  · icases Hpost with ⟨%Herr, %st', Hd⟩
    cases err
    all_goals first | exact absurd rfl Herr | skip
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact Herr
    · iexists _; iexact Hd
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    icases Hpost with ⟨%Herr, Hd⟩
    subst Herr
    wp_auto
    wp_apply wpAbstractVerify vm opp value name minimal
      ((encodeBool (decide (a = b)) :: rest).map ofU8) _
      (by simp only [List.length_map, List.length_cons] at hsmall ⊢; omega) $$ [$Hd $Hop]
      as %err Hpost
    simp only [toU8_ofU8, castToBool_encodeBool]
    by_cases hab : a = b
    · simp only [hab, decide_true, ite_true]
      icases Hpost with ⟨%Herr, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexact Hd
    · simp only [hab, decide_false, Bool.false_eq_true, ite_false]
      icases Hpost with ⟨%Herr, Hd⟩
      iapply HΦ
      isplitr
      · ipureintro; exact Herr
      · iexists _; iexact Hd

/-- `opcodeEqualVerify` refines `OP_EQUALVERIFY` (`0x88`) for every flag
word, given `bytes.Equal`'s contract. -/
theorem refines_opcodeEqualVerify (beq : BytesEqualContract (GF := GF))
    [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
    [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl]
    [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
    [FuncUnfold txscript.v2.opcodeEqualVerify [] txscript.v2.opcodeEqualVerify.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEqualVerify (· = W8 0x88) :=
  refines_of_stackHandler I X (stackHandler_opcodeEqualVerify beq)
    (by intro v hv; subst hv; decide)
    (by intro v hv ctx data nextByte s; subst hv; exact equal_eq_liftStack _ s)

end

end TxscriptEngine
end Perennial
