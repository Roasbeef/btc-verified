import Txscript.Engine.Push.Lift
import Txscript.Engine.Trivial

/-!
  # Push handlers: `OP_0`, the data pushes, `OP_1NEGATE`, `OP_1`–`OP_16`

  Four handlers push one item and touch nothing but the data stack.

  * `opcodeFalse` (`OP_0`, `0x00`) pushes the `nil` slice. The Lean rule
    reads `0x00` as `pushData` and pushes the token's data. The two agree on
    the data the tokenizer produces for `OP_0`, which is empty; the theorem
    is stated for that data (`HandlerRefinesOn … (fun _ d => d = [])`). On
    a non-empty data slice they would differ, but `dispatchOpcode` never
    passes one: the tokenizer gives `OP_0` no payload.
  * `opcodePushData` (`OP_DATA_1`–`OP_DATA_75`, `OP_PUSHDATA1/2/4`,
    `0x01..0x4e`) pushes the `data` slice it is given, unchanged: the very
    slice the tokenizer cut from the script, so the stack item aliases the
    script bytes. `ownStack` owns every item read-only (`↦*□`), and the
    handler receives the data read-only, so the alias is sound: nothing
    writes through either. The handler checks nothing. In particular it
    does not check the 520-byte element limit nor the minimal-push policy
    (MINIMALDATA); btcd does both in `executeOpcode` before dispatch
    (`engine.go`: `checkElementSize`/`MaxScriptElementSize` for every data
    push, `checkMinimalDataPush` under `ScriptVerifyMinimalData`). The Lean
    `runOpcode` does not check them either: the push-size check is part of
    `dispatch` before `runOpcode` (`dispatch_eq`), and MINIMALDATA is policy
    the Lean rule does not apply. So on every data the handler and
    `runOpcode` agree: both push the data.
  * `opcode1Negate` (`OP_1NEGATE`, `0x4f`) pushes `PushInt(-1)`, the
    script number `0x81`; the Lean rule pushes `ScriptNum.encode (-1)`.
  * `opcodeN` (`OP_1`–`OP_16`, `0x51..0x60`) pushes
    `PushInt(scriptNum(op.value - (OP_1 - 1)))`, the byte subtraction
    `value - 0x50` in `uint8` (no wrap on these bytes), widened to
    `int64`; the Lean rule pushes `ScriptNum.encode (value - 0x50)`.

  All four are for every flag word and every data-stack minimal flag.

  Snapshot bodies unfolded: `opcodeFalse`, `opcodePushData`,
  `opcode1Negate`, `opcodeN` (`Opcode.lean`); through the stack triples
  `stack.PushByteArray`, `stack.PushInt`, `scriptNum.Bytes`.

  Checked claims:
  * `stackHandler_opcodeFalse`, `refines_opcodeFalse`: `OP_0` on empty data.
  * `stackHandler_opcodePushData`, `refines_opcodePushData`: every data push
    byte `0x01..0x4e`, on every data.
  * `stackHandler_opcode1Negate`, `refines_opcode1Negate`: `OP_1NEGATE`.
  * `stackHandler_opcodeN`, `refines_opcodeN`: `OP_1`–`OP_16`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8 toU8_ofU8 ofU8_toU8)
open _root_.BtcVerified.Script (Context ExecState Opcode ScriptError)
open _root_.BtcVerified.Script.Interpreter (execute push)

namespace TxscriptEngine

/-- The stack function of a push of `item`. -/
def pushStack (item : List UInt8) (st : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  .ok (item :: st)

/-- A push is `liftStack` of its stack function. -/
theorem push_eq_liftStack (item : List UInt8) (s : ExecState) :
    (.ok (push item s) : Except ScriptError ExecState) = liftStack (pushStack item) s := rfl

/-- The Lean opcode of a byte `0x51..0x60` is the push of `byte - 0x50`. -/
theorem ofByte_small_number (v : w8) (h1 : 0x51 ≤ v.toNat) (h2 : v.toNat ≤ 0x60) :
    Opcode.ofByte (UInt8.ofBitVec v) = .pushNumber ((v.toNat : Int) - 0x50) := by
  unfold Opcode.ofByte
  have hn : (UInt8.ofBitVec v).toNat = v.toNat := rfl
  simp only [hn]
  split_ifs <;> first | rfl | omega

/-- The Lean opcode of a byte `0x01..0x4e` is a data push. -/
theorem ofByte_pushData (v : w8) (h : v.toNat ≤ 0x4e) :
    Opcode.ofByte (UInt8.ofBitVec v) = .pushData := by
  unfold Opcode.ofByte
  have hn : (UInt8.ofBitVec v).toNat = v.toNat := rfl
  simp only [hn, h, ↓reduceIte]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.stack.TypeAssumptions] [txscript.v2.Engine.TypeAssumptions]

attribute [-instance] go.SliceSemantics.composite_literal_slice

/-- `opcodeFalse` pushes the empty item. -/
theorem stackHandler_opcodeFalse
    [FuncUnfold txscript.v2.opcodeFalse [] txscript.v2.opcodeFalse.impl] :
    StackHandlerData (GF := GF) (fun _ => True) txscript.v2.opcodeFalse (fun _ d => d = [])
      (fun _ _ => pushStack []) := by
  intro vm opp dataSl minimal st value name data _ _ _
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
  wp_apply wpPushByteArray (dstackRef vm) minimal (st.map ofU8) slice.nil [] $$ [$Hd $Hnil] as Hd
  iapply HΦ
  unfold pushStack StackPost
  isplitr
  · ipureintro; rfl
  · iExactEq Hd; rfl

/-- `opcodeFalse` refines `OP_0` (`0x00`) on the empty data the tokenizer
gives it, for every flag word. -/
theorem refines_opcodeFalse
    [FuncUnfold txscript.v2.opcodeFalse [] txscript.v2.opcodeFalse.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefinesOn I X (fun _ _ => True) txscript.v2.opcodeFalse (· = W8 0x00)
      (fun _ d => d = []) :=
  refines_of_stackHandlerData I X stackHandler_opcodeFalse
    (by intro v hv; subst hv; decide)
    (by
      intro v d hv hd ctx nextByte s; subst hv; subst hd
      rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x00)) = .pushData by decide]
      rfl)

/-- `opcodePushData` pushes its data. -/
theorem stackHandler_opcodePushData
    [FuncUnfold txscript.v2.opcodePushData [] txscript.v2.opcodePushData.impl] :
    StackHandlerData (GF := GF) (fun _ => True) txscript.v2.opcodePushData (fun _ _ => True)
      (fun _ d => pushStack (toU8 d)) := by
  intro vm opp dataSl minimal st value name data _ _ _
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPushByteArray (dstackRef vm) minimal (st.map ofU8) dataSl data
    $$ [$Hd $Hdata] as Hd
  iapply HΦ
  unfold pushStack StackPost
  isplitr
  · ipureintro; rfl
  · iExactEq Hd; rw [List.map_cons, ofU8_toU8]

/-- `opcodePushData` refines every data push (`0x01..0x4e`) on every data, for
every flag word. -/
theorem refines_opcodePushData
    [FuncUnfold txscript.v2.opcodePushData [] txscript.v2.opcodePushData.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodePushData
      (fun v => 0x01 ≤ v.toNat ∧ v.toNat ≤ 0x4e) :=
  handlerRefines_of_on I X (hdata := fun _ _ => True) (fun _ _ _ => trivial)
    (refines_of_stackHandlerData I X stackHandler_opcodePushData
      (by intro v hv; rw [ofByte_pushData v hv.2]; rfl)
      (by
        intro v d hv _ ctx nextByte s
        rw [ofByte_pushData v hv.2]
        rfl))

variable [txscript.v2.scriptNum.TypeAssumptions]

/-- `opcode1Negate` pushes the script number `-1`. -/
theorem stackHandler_opcode1Negate
    [FuncUnfold txscript.v2.opcode1Negate [] txscript.v2.opcode1Negate.impl] :
    StackHandlerData (GF := GF) (fun _ => True) txscript.v2.opcode1Negate (fun _ _ => True)
      (fun _ _ => pushStack (_root_.BtcVerified.Script.ScriptNum.encode (-1))) := by
  intro vm opp dataSl minimal st value name data _ _ _
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  wp_auto
  wp_apply wpPushInt (dstackRef vm) minimal (st.map ofU8) (W64 (-1)) (by decide)
    $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
  iapply HΦ
  unfold pushStack StackPost
  isplitr
  · ipureintro; rfl
  · iExactEq Hd
    rw [show sint.Z (W64 (-1)) = -1 by decide] at Hbs
    rw [List.map_cons, ← Hbs, ofU8_toU8]

/-- `opcode1Negate` refines `OP_1NEGATE` (`0x4f`) for every flag word. -/
theorem refines_opcode1Negate
    [FuncUnfold txscript.v2.opcode1Negate [] txscript.v2.opcode1Negate.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcode1Negate (· = W8 0x4f) :=
  handlerRefines_of_on I X (hdata := fun _ _ => True) (fun _ _ _ => trivial)
    (refines_of_stackHandlerData I X stackHandler_opcode1Negate
      (by intro v hv; subst hv; decide)
      (by
        intro v d hv _ ctx nextByte s; subst hv
        rw [show Opcode.ofByte (UInt8.ofBitVec (W8 0x4f)) = .pushNumber (-1) by decide]
        rfl))

variable [txscript.v2.opcode.TypeAssumptions]

/-- `opcodeN` pushes the script number `value - 0x50` for a value byte in
`0x51..0x60`. -/
theorem stackHandler_opcodeN [FuncUnfold txscript.v2.opcodeN [] txscript.v2.opcodeN.impl] :
    StackHandlerData (GF := GF) (fun _ => True) txscript.v2.opcodeN
      (fun v _ => 0x51 ≤ v.toNat ∧ v.toNat ≤ 0x60)
      (fun v _ =>
        pushStack (_root_.BtcVerified.Script.ScriptNum.encode ((v.toNat : Int) - 0x50))) := by
  intro vm opp dataSl minimal st value name data _ hv _
  wp_start as ⟨Hd, #Hop, #Hdata⟩
  unfold ownOpcode
  icases Hop with ⟨#Hv, #Hn⟩
  wp_auto
  have hsub : sint.Z (W64 (uint.Z (value - W8 80))) = (value.toNat : Int) - 0x50 := by
    have h1 := hv.1; have h2 := hv.2
    rw [show value.toNat = (uint.Z value).toNat from by simp [uint.Z]] at h1 h2 ⊢
    word
  wp_apply wpPushInt (dstackRef vm) minimal (st.map ofU8) (W64 (uint.Z (value - W8 80)))
    (by rw [hsub]; omega) $$ [$Hd] as ⟨%bs, %Hbs, Hd⟩
  iapply HΦ
  unfold pushStack StackPost
  isplitr
  · ipureintro; rfl
  · iExactEq Hd
    rw [hsub] at Hbs
    rw [List.map_cons, ← Hbs, ofU8_toU8]

/-- `opcodeN` refines `OP_1`–`OP_16` (`0x51..0x60`) for every flag word. -/
theorem refines_opcodeN [FuncUnfold txscript.v2.opcodeN [] txscript.v2.opcodeN.impl]
    (I : TokenizerRep GF) (X : ExtrasRep GF) :
    HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeN
      (fun v => 0x51 ≤ v.toNat ∧ v.toNat ≤ 0x60) :=
  handlerRefines_of_on I X (hdata := fun v _ => 0x51 ≤ v.toNat ∧ v.toNat ≤ 0x60)
    (fun _ _ hv => hv)
    (refines_of_stackHandlerData I X stackHandler_opcodeN
      (by intro v hv; rw [ofByte_small_number v hv.1 hv.2]; rfl)
      (by
        intro v d hv _ ctx nextByte s
        rw [ofByte_small_number v hv.1 hv.2]
        rfl))

end

end TxscriptEngine
end Perennial
