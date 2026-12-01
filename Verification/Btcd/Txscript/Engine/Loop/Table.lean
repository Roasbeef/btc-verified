import Txscript.Engine.Loop.Refines
import Txscript.Engine.If
import Txscript.Engine.Push.LockTime
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0
import Txscript.Engine.Sig.Go.TapscriptRefines
import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Txscript.Engine.Sig.Go.MultiSigRefines
import Txscript.Engine.Sig.Go.MultiSigWitnessV0Refines
import Txscript.Engine.Sig.Go.MultiSigTapscript
import Mathlib.Tactic.IntervalCases

/-!
  # The handler table and the refinement of `dispatchOpcode`

  `HandlerTable I X S` collects one refinement statement per `case` of the
  fork's dispatch switch. Each field is stated exactly as the conclusion of
  the handler theorem that proves it (`TableProved.lean` fills them in), so
  the table is the list of hypotheses the dispatch proof rests on:

  * `HandlerRefines` fields, with the handler's cover and byte predicate;
  * `opFalse`, a `HandlerRefinesOn` field (`OP_0` is proved on empty data);
  * the signature opcodes, one `SigHandlerRefines` field per script mode the
    handler theorems separate: legacy, witness v0 and tapscript for
    `OP_CHECKSIG(VERIFY)` and `OP_CHECKMULTISIG(VERIFY)`, tapscript and "no
    taproot context" for `OP_CHECKSIGADD`.

  `DispatchCover I X S n` is the precondition the table gives for the byte
  `n`: the cover of the handler `handlerOf n`, its data condition for
  `OP_0`, and for the signature opcodes the disjunction over the modes of
  "this mode's cover and state precondition". Nothing is hidden: the
  combined theorem holds exactly under the cover the handler theorems
  carry.

  Checked claims:
  * `HandlerTable.byteRefines`: from the table, the handler `handlerOf
    v.toNat` refines every byte `v` under `DispatchCover I X S v.toNat`.
  * `refines_dispatchOpcode_table`: from the table, `vm.dispatchOpcode(op,
    data)` refines every byte `v` under `DispatchCover I X S v.toNat`:
    on a represented engine it returns nil exactly when the Lean
    `runOpcode` succeeds on `Opcode.ofByte v`, and then the engine
    represents the new Lean state.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode)

namespace TxscriptEngine

/-- The bytes of `OP_RESERVED`, `OP_VER`, `OP_VERIF`, `OP_VERNOTIF`,
`OP_RESERVED1` and `OP_RESERVED2` mean `invalid` or `verIf` to the rule. -/
theorem ofByte_reserved (n : Nat) (_hn : n < 256)
    (h : n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138) :
    Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .invalid ∨
      Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .verIf := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl

/-- The bytes of `OP_NOP`, `OP_NOP1` and `OP_NOP4` … `OP_NOP10` mean `nop` or
`upgradableNop` to the rule. -/
theorem ofByte_nop (n : Nat) (_hn : n < 256)
    (h : n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨
      n = 185) :
    Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .nop ∨
      Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .upgradableNop := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl

/-- The bytes of the fifteen disabled opcodes mean `disabled` to the rule. -/
theorem ofByte_disabled (n : Nat) (_hn : n < 256)
    (h : n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨
      n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153) :
    Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .disabled := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rfl

/-- The bytes from `0xbb` on mean `invalid` to the rule. -/
theorem ofByte_invalid (n : Nat) (hn : n < 256) (h : 187 ≤ n) :
    Opcode.ofByte (UInt8.ofBitVec (W8 (n : Int))) = .invalid := by
  interval_cases n <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

variable (I : TokenizerRep GF) (X : ExtrasRep GF) (S : SigRep X)

/-- The cover of the NOP handlers: the DISCOURAGE_UPGRADABLE_NOPS bit is
clear. -/
def NopCover (F : EngineFrame I.State X.State) (_ctx : Context) : Prop :=
  hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false

/-- The cover of `OP_CHECKLOCKTIMEVERIFY`: with its flag off the
discourage-NOPs bit is clear, with it on MINIMALDATA is off. -/
def CltvCover (F : EngineFrame I.State X.State) (_ctx : Context) : Prop :=
  (hasFlagBit F.mode.flags flagCheckLockTimeVerify = false →
      hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false) ∧
    (hasFlagBit F.mode.flags flagCheckLockTimeVerify = true → F.mode.dstackMinimal = false)

/-- The cover of `OP_CHECKSEQUENCEVERIFY`: with its flag off the
discourage-NOPs bit is clear, with it on MINIMALDATA is off. -/
def CsvCover (F : EngineFrame I.State X.State) (_ctx : Context) : Prop :=
  (hasFlagBit F.mode.flags flagCheckSequenceVerify = false →
      hasFlagBit F.mode.flags flagDiscourageUpgradableNops = false) ∧
    (hasFlagBit F.mode.flags flagCheckSequenceVerify = true → F.mode.dstackMinimal = false)

/-- **The handler table**: one refinement statement per `case` of the
dispatch switch (and per script mode for the signature opcodes), each in the
shape of the handler theorem that proves it. -/
structure HandlerTable : Prop where
  /-- `OP_0` (on empty data). -/
  opFalse : HandlerRefinesOn I X (fun _ _ => True) txscript.v2.opcodeFalse (· = W8 0)
    (fun _ d => d = [])
  /-- `OP_DATA_1` … `OP_PUSHDATA4`. -/
  pushData : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodePushData
    (fun v => 1 ≤ v.toNat ∧ v.toNat ≤ 78)
  /-- `OP_1NEGATE`. -/
  oneNegate : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode1Negate (· = W8 79)
  /-- `OP_RESERVED`, `OP_VER`, `OP_VERIF`, `OP_VERNOTIF`, `OP_RESERVED1/2`. -/
  reserved : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeReserved
    (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .invalid ∨
      Opcode.ofByte (UInt8.ofBitVec v) = .verIf)
  /-- `OP_1` … `OP_16`. -/
  smallInt : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeN
    (fun v => 81 ≤ v.toNat ∧ v.toNat ≤ 96)
  /-- `OP_NOP`, `OP_NOP1`, `OP_NOP4` … `OP_NOP10`. -/
  nop : HandlerRefines I X (NopCover I X) txscript.v2.opcodeNop
    (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .nop ∨
      Opcode.ofByte (UInt8.ofBitVec v) = .upgradableNop)
  /-- `OP_IF`. -/
  opIf : HandlerRefines I X (fun F _ => IfModeAgrees F.mode) txscript.v2.opcodeIf (· = W8 99)
  /-- `OP_NOTIF`. -/
  notIf : HandlerRefines I X (fun F _ => IfModeAgrees F.mode) txscript.v2.opcodeNotIf
    (· = W8 100)
  /-- `OP_ELSE`. -/
  opElse : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeElse (· = W8 103)
  /-- `OP_ENDIF`. -/
  endIf : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEndif (· = W8 104)
  /-- `OP_VERIFY`. -/
  verify : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeVerify (· = W8 105)
  /-- `OP_RETURN`. -/
  opReturn : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeReturn (· = W8 106)
  /-- `OP_TOALTSTACK`. -/
  toAltStack : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeToAltStack (· = W8 107)
  /-- `OP_FROMALTSTACK`. -/
  fromAltStack : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeFromAltStack
    (· = W8 108)
  /-- `OP_2DROP`. -/
  twoDrop : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Drop (· = W8 109)
  /-- `OP_2DUP`. -/
  twoDup : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Dup (· = W8 110)
  /-- `OP_3DUP`. -/
  threeDup : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode3Dup (· = W8 111)
  /-- `OP_2OVER`. -/
  twoOver : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Over (· = W8 112)
  /-- `OP_2ROT`. -/
  twoRot : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Rot (· = W8 113)
  /-- `OP_2SWAP`. -/
  twoSwap : HandlerRefines I X (fun _ _ => True) txscript.v2.opcode2Swap (· = W8 114)
  /-- `OP_IFDUP`. -/
  ifDup : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeIfDup (· = W8 115)
  /-- `OP_DEPTH`. -/
  depth : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDepth (· = W8 116)
  /-- `OP_DROP`. -/
  drop : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDrop (· = W8 117)
  /-- `OP_DUP`. -/
  dup : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDup (· = W8 118)
  /-- `OP_NIP`. -/
  nip : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeNip (· = W8 119)
  /-- `OP_OVER`. -/
  over : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeOver (· = W8 120)
  /-- `OP_PICK`. -/
  pick : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodePick
    (· = W8 121)
  /-- `OP_ROLL`. -/
  roll : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeRoll
    (· = W8 122)
  /-- `OP_ROT`. -/
  rot : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeRot (· = W8 123)
  /-- `OP_SWAP`. -/
  swap : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSwap (· = W8 124)
  /-- `OP_TUCK`. -/
  tuck : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeTuck (· = W8 125)
  /-- The fifteen disabled opcodes. -/
  disabled : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeDisabled
    (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .disabled)
  /-- `OP_SIZE`. -/
  size : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSize (· = W8 130)
  /-- `OP_EQUAL`. -/
  equal : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEqual (· = W8 135)
  /-- `OP_EQUALVERIFY`. -/
  equalVerify : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeEqualVerify (· = W8 136)
  /-- `OP_1ADD`. -/
  oneAdd : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode1Add
    (· = W8 139)
  /-- `OP_1SUB`. -/
  oneSub : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcode1Sub
    (· = W8 140)
  /-- `OP_NEGATE`. -/
  negate : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeNegate (· = W8 143)
  /-- `OP_ABS`. -/
  abs : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeAbs
    (· = W8 144)
  /-- `OP_NOT`. -/
  opNot : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeNot
    (· = W8 145)
  /-- `OP_0NOTEQUAL`. -/
  zeroNotEqual : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcode0NotEqual (· = W8 146)
  /-- `OP_ADD`. -/
  add : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeAdd
    (· = W8 147)
  /-- `OP_SUB`. -/
  sub : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeSub
    (· = W8 148)
  /-- `OP_BOOLAND`. -/
  boolAnd : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeBoolAnd (· = W8 154)
  /-- `OP_BOOLOR`. -/
  boolOr : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeBoolOr (· = W8 155)
  /-- `OP_NUMEQUAL`. -/
  numEqual : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeNumEqual (· = W8 156)
  /-- `OP_NUMEQUALVERIFY`. -/
  numEqualVerify : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeNumEqualVerify (· = W8 157)
  /-- `OP_NUMNOTEQUAL`. -/
  numNotEqual : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeNumNotEqual (· = W8 158)
  /-- `OP_LESSTHAN`. -/
  lessThan : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeLessThan (· = W8 159)
  /-- `OP_GREATERTHAN`. -/
  greaterThan : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeGreaterThan (· = W8 160)
  /-- `OP_LESSTHANOREQUAL`. -/
  lessThanOrEqual : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeLessThanOrEqual (· = W8 161)
  /-- `OP_GREATERTHANOREQUAL`. -/
  greaterThanOrEqual : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeGreaterThanOrEqual (· = W8 162)
  /-- `OP_MIN`. -/
  min : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeMin
    (· = W8 163)
  /-- `OP_MAX`. -/
  max : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false) txscript.v2.opcodeMax
    (· = W8 164)
  /-- `OP_WITHIN`. -/
  within : HandlerRefines I X (fun F _ => F.mode.dstackMinimal = false)
    txscript.v2.opcodeWithin (· = W8 165)
  /-- `OP_RIPEMD160`. -/
  ripemd160 : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeRipemd160 (· = W8 166)
  /-- `OP_SHA1`. -/
  sha1 : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSha1 (· = W8 167)
  /-- `OP_SHA256`. -/
  sha256 : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeSha256 (· = W8 168)
  /-- `OP_HASH160`. -/
  hash160 : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeHash160 (· = W8 169)
  /-- `OP_HASH256`. -/
  hash256 : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeHash256 (· = W8 170)
  /-- `OP_CODESEPARATOR`. -/
  codeSeparator : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeCodeSeparator
    (· = W8 171)
  /-- `OP_CHECKSIG` in legacy scripts. -/
  checkSigLegacy : Sig.SigHandlerRefines I X (Sig.LegacySigCover I S) (Sig.LegacySigPre I S)
    txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIG` in witness v0 scripts. -/
  checkSigWitnessV0 : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S)
    (Sig.WitnessV0SigPre I S) txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIG` in tapscripts. -/
  checkSigTapscript : Sig.SigHandlerRefines I X (Sig.TapSigCover I S) (Sig.TapBudgetFits I)
    txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIGVERIFY` in legacy scripts. -/
  checkSigVerifyLegacy : Sig.SigHandlerRefines I X (Sig.LegacySigCover I S)
    (Sig.LegacySigPre I S) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKSIGVERIFY` in witness v0 scripts. -/
  checkSigVerifyWitnessV0 : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S)
    (Sig.WitnessV0SigPre I S) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKSIGVERIFY` in tapscripts. -/
  checkSigVerifyTapscript : Sig.SigHandlerRefines I X (Sig.TapSigCover I S)
    (Sig.TapBudgetFits I) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKMULTISIG` in legacy scripts. -/
  checkMultiSigLegacy : Sig.SigHandlerRefines I X (Sig.LegacySigCover I S)
    (Sig.MultiSigLegacyPre I S) txscript.v2.opcodeCheckMultiSig (· = W8 0xae)
  /-- `OP_CHECKMULTISIG` in witness v0 scripts. -/
  checkMultiSigWitnessV0 : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S)
    (Sig.MultiSigWitnessV0Pre I S) txscript.v2.opcodeCheckMultiSig (· = W8 0xae)
  /-- `OP_CHECKMULTISIG` with a taproot context. -/
  checkMultiSigTapscript : HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null)
    txscript.v2.opcodeCheckMultiSig (· = W8 0xae)
  /-- `OP_CHECKMULTISIGVERIFY` in legacy scripts. -/
  checkMultiSigVerifyLegacy : Sig.SigHandlerRefines I X (Sig.LegacySigCover I S)
    (Sig.MultiSigLegacyPre I S) txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)
  /-- `OP_CHECKMULTISIGVERIFY` in witness v0 scripts. -/
  checkMultiSigVerifyWitnessV0 : Sig.SigHandlerRefines I X (Sig.WitnessV0SigCover I S)
    (Sig.MultiSigWitnessV0Pre I S) txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)
  /-- `OP_CHECKMULTISIGVERIFY` with a taproot context. -/
  checkMultiSigVerifyTapscript : HandlerRefines I X (fun F _ => F.mode.taprootCtx ≠ null)
    txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)
  /-- `OP_CHECKLOCKTIMEVERIFY`. -/
  checkLockTimeVerify : HandlerRefines I X (CltvCover I X) txscript.v2.opcodeCheckLockTimeVerify
    (· = W8 177)
  /-- `OP_CHECKSEQUENCEVERIFY`. -/
  checkSequenceVerify : HandlerRefines I X (CsvCover I X)
    txscript.v2.opcodeCheckSequenceVerify (· = W8 178)
  /-- `OP_CHECKSIGADD` with a taproot context. -/
  checkSigAddTapscript : Sig.SigHandlerRefines I X (Sig.CheckSigAddCover I S)
    (Sig.TapBudgetFits I)
    txscript.v2.opcodeCheckSigAdd (· = W8 0xba)
  /-- `OP_CHECKSIGADD` without a taproot context. -/
  checkSigAddNoTaproot : HandlerRefines I X (fun F _ => F.mode.taprootCtx = null)
    txscript.v2.opcodeCheckSigAdd (· = W8 0xba)
  /-- The unassigned bytes `0xbb` … `0xff`. -/
  invalid : HandlerRefines I X (fun _ _ => True) txscript.v2.opcodeInvalid
    (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .invalid)

/-- The precondition the handler table gives for the byte `n`, case by case
as `handlerOf`: the handler's cover; for `OP_0` empty data; for the
signature opcodes, the disjunction over the script modes of that mode's
cover and state precondition. -/
def DispatchCover (n : Nat) : StepPre I X :=
  if n = 0 then fun _ _ _ d => True ∧ d = []
  else if 1 ≤ n ∧ n ≤ 78 then fun _ _ _ _ => True
  else if n = 79 then fun _ _ _ _ => True
  else if n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138 then fun _ _ _ _ => True
  else if 81 ≤ n ∧ n ≤ 96 then fun _ _ _ _ => True
  else if n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨
    n = 185 then
    fun F ctx _ _ => NopCover I X F ctx
  else if n = 99 then fun F _ _ _ => IfModeAgrees F.mode
  else if n = 100 then fun F _ _ _ => IfModeAgrees F.mode
  else if n = 103 then fun _ _ _ _ => True
  else if n = 104 then fun _ _ _ _ => True
  else if n = 105 then fun _ _ _ _ => True
  else if n = 106 then fun _ _ _ _ => True
  else if n = 107 then fun _ _ _ _ => True
  else if n = 108 then fun _ _ _ _ => True
  else if n = 109 then fun _ _ _ _ => True
  else if n = 110 then fun _ _ _ _ => True
  else if n = 111 then fun _ _ _ _ => True
  else if n = 112 then fun _ _ _ _ => True
  else if n = 113 then fun _ _ _ _ => True
  else if n = 114 then fun _ _ _ _ => True
  else if n = 115 then fun _ _ _ _ => True
  else if n = 116 then fun _ _ _ _ => True
  else if n = 117 then fun _ _ _ _ => True
  else if n = 118 then fun _ _ _ _ => True
  else if n = 119 then fun _ _ _ _ => True
  else if n = 120 then fun _ _ _ _ => True
  else if n = 121 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 122 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 123 then fun _ _ _ _ => True
  else if n = 124 then fun _ _ _ _ => True
  else if n = 125 then fun _ _ _ _ => True
  else if n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨
    n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153 then
    fun _ _ _ _ => True
  else if n = 130 then fun _ _ _ _ => True
  else if n = 135 then fun _ _ _ _ => True
  else if n = 136 then fun _ _ _ _ => True
  else if n = 139 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 140 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 143 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 144 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 145 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 146 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 147 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 148 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 154 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 155 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 156 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 157 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 158 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 159 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 160 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 161 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 162 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 163 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 164 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 165 then fun F _ _ _ => F.mode.dstackMinimal = false
  else if n = 166 then fun _ _ _ _ => True
  else if n = 167 then fun _ _ _ _ => True
  else if n = 168 then fun _ _ _ _ => True
  else if n = 169 then fun _ _ _ _ => True
  else if n = 170 then fun _ _ _ _ => True
  else if n = 171 then fun _ _ _ _ => True
  else if n = 172 then
    fun F ctx s _ =>
      ((Sig.LegacySigCover I S F ctx ∧ Sig.LegacySigPre I S F ctx s) ∨
        (Sig.WitnessV0SigCover I S F ctx ∧ Sig.WitnessV0SigPre I S F ctx s)) ∨
      (Sig.TapSigCover I S F ctx ∧ Sig.TapBudgetFits I F ctx s)
  else if n = 173 then
    fun F ctx s _ =>
      ((Sig.LegacySigCover I S F ctx ∧ Sig.LegacySigPre I S F ctx s) ∨
        (Sig.WitnessV0SigCover I S F ctx ∧ Sig.WitnessV0SigPre I S F ctx s)) ∨
      (Sig.TapSigCover I S F ctx ∧ Sig.TapBudgetFits I F ctx s)
  else if n = 174 then
    fun F ctx s _ =>
      ((Sig.LegacySigCover I S F ctx ∧ Sig.MultiSigLegacyPre I S F ctx s) ∨
        (Sig.WitnessV0SigCover I S F ctx ∧ Sig.MultiSigWitnessV0Pre I S F ctx s)) ∨
      F.mode.taprootCtx ≠ null
  else if n = 175 then
    fun F ctx s _ =>
      ((Sig.LegacySigCover I S F ctx ∧ Sig.MultiSigLegacyPre I S F ctx s) ∨
        (Sig.WitnessV0SigCover I S F ctx ∧ Sig.MultiSigWitnessV0Pre I S F ctx s)) ∨
      F.mode.taprootCtx ≠ null
  else if n = 177 then fun F ctx _ _ => CltvCover I X F ctx
  else if n = 178 then fun F ctx _ _ => CsvCover I X F ctx
  else if n = 186 then
    fun F ctx s _ =>
      (Sig.CheckSigAddCover I S F ctx ∧ Sig.TapBudgetFits I F ctx s) ∨
      F.mode.taprootCtx = null
  else fun _ _ _ _ => True

variable {I X S}

set_option maxHeartbeats 4000000 in
-- one branch per `case` of the switch (69), each closed by a handler theorem
/-- **The table at one byte.** From the handler table, the handler the
switch selects for `v` refines `v` under `DispatchCover I X S v.toNat`. -/
theorem HandlerTable.byteRefines (T : HandlerTable I X S) (v : w8) :
    ByteRefines I X (DispatchCover I X S v.toNat) (handlerOf v.toNat) v := by
  have hlt : v.toNat < 256 := v.isLt
  have hv : v = W8 (v.toNat : Int) := w8_eq_W8_toNat v
  generalize hn : v.toNat = n at hlt hv ⊢
  unfold DispatchCover handlerOf
  by_cases h : n = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefinesOn T.opFalse (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : 1 ≤ n ∧ n ≤ 78
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.pushData (by rw [hn]; exact h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 79
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.oneNegate (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.reserved (by rw [hv]; exact ofByte_reserved n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : 81 ≤ n ∧ n ≤ 96
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.smallInt (by rw [hn]; exact h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨
      n = 184 ∨ n = 185
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.nop (by rw [hv]; exact ofByte_nop n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 99
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.opIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 100
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.notIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 103
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.opElse (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 104
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.endIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 105
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.verify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 106
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.opReturn (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 107
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.toAltStack (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 108
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.fromAltStack (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 109
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.twoDrop (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 110
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.twoDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 111
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.threeDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 112
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.twoOver (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 113
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.twoRot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 114
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.twoSwap (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 115
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.ifDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 116
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.depth (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 117
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.drop (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 118
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.dup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 119
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.nip (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 120
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.over (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 121
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.pick (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 122
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.roll (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 123
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.rot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 124
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.swap (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 125
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.tuck (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨
      n = 134 ∨ n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.disabled (by rw [hv]; exact ofByte_disabled n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 130
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.size (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 135
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.equal (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 136
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.equalVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 139
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.oneAdd (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 140
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.oneSub (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 143
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.negate (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 144
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.abs (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 145
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.opNot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 146
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.zeroNotEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 147
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.add (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 148
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.sub (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 154
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.boolAnd (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 155
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.boolOr (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 156
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.numEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 157
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.numEqualVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 158
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.numNotEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 159
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.lessThan (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 160
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.greaterThan (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 161
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.lessThanOrEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 162
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.greaterThanOrEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 163
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.min (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 164
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.max (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 165
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.within (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 166
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.ripemd160 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 167
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.sha1 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 168
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.sha256 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 169
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.hash160 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 170
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.hash256 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 171
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.codeSeparator (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 172
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefines_of_sigHandlerRefines T.checkSigLegacy hv).or
      (byteRefines_of_sigHandlerRefines T.checkSigWitnessV0 hv)).or
      (byteRefines_of_sigHandlerRefines T.checkSigTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 173
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefines_of_sigHandlerRefines T.checkSigVerifyLegacy hv).or
      (byteRefines_of_sigHandlerRefines T.checkSigVerifyWitnessV0 hv)).or
      (byteRefines_of_sigHandlerRefines T.checkSigVerifyTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 174
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefines_of_sigHandlerRefines T.checkMultiSigLegacy hv).or
      (byteRefines_of_sigHandlerRefines T.checkMultiSigWitnessV0 hv)).or
      (byteRefines_of_handlerRefines T.checkMultiSigTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 175
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefines_of_sigHandlerRefines T.checkMultiSigVerifyLegacy hv).or
      (byteRefines_of_sigHandlerRefines T.checkMultiSigVerifyWitnessV0 hv)).or
      (byteRefines_of_handlerRefines T.checkMultiSigVerifyTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 177
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.checkLockTimeVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 178
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefines_of_handlerRefines T.checkSequenceVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 186
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact (byteRefines_of_sigHandlerRefines T.checkSigAddTapscript hv).or
      (byteRefines_of_handlerRefines T.checkSigAddNoTaproot hv)
  rw [ite_eq_right h, ite_eq_right h]
  exact byteRefines_of_handlerRefines T.invalid
    (by rw [hv]; exact ofByte_invalid n hlt (by omega))

variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

/-- **`dispatchOpcode` refines the rule's opcode dispatch.** From the
handler table, for every opcode byte `v`, `vm.dispatchOpcode(op, data)` on a
represented engine with `DispatchCover I X S v.toNat` and `HandlerPre`
returns nil exactly when the Lean `runOpcode` succeeds on `Opcode.ofByte v`,
and then the engine represents its new state. -/
theorem refines_dispatchOpcode_table (T : HandlerTable I X S) (v : w8) :
    DispatchRefines I X (DispatchCover I X S v.toNat) v :=
  refines_dispatchOpcode (T.byteRefines v)

end

end TxscriptEngine
end Perennial
