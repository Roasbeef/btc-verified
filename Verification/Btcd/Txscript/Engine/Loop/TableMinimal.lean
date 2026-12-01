import Txscript.Engine.Loop.Table
import Txscript.Engine.Loop.RefinesMinimal
import Txscript.Engine.IfMinimal
import Txscript.Engine.Sig.Go.LegacySigCoverMinimal
import Txscript.Engine.Sig.Go.WitnessV0SigCoverMinimal
import Txscript.Engine.Sig.Go.CheckSigAddCoverMinimal
import Txscript.Engine.Sig.Go.RefinesCheckSigLegacyMinimal
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0Minimal
import Txscript.Engine.Sig.Go.TapscriptRefinesMinimal

/-!
  # The handler table without the minimal-data covers

  `HandlerTable` (`Table.lean`) states each handler under its cover; for the
  numeric handlers, `OP_PICK`, `OP_ROLL`, the lock-time handlers, the legacy
  and witness v0 multisig handlers and `OP_CHECKSIGADD` in tapscript that
  cover includes MINIMALDATA off (`dstackMinimal = false`, or `PolicyOff`,
  which clears the MINIMALDATA bit). `HandlerTableMinimal` has one field for
  each of these, in the accept-only shape (`HandlerRefinesStrict`,
  `Sig.SigHandlerRefinesStrict`) with that part of the cover removed: no
  cover for the numeric handlers, `OP_PICK`/`OP_ROLL` and the lock-time
  handlers, and `PolicyOffMinimal` in place of
  `PolicyOff` for the multisig and `OP_CHECKSIGADD` handlers
  (`Sig.LegacySigCoverMinimal`, `Sig.WitnessV0SigCoverMinimal`,
  `Sig.CheckSigAddCoverMinimal`). The `OP_CHECKSIG(VERIFY)` handlers do not
  read the MINIMALDATA bit; their fields are stated under the same three-mode
  covers with `PolicyOffMinimal` (`Sig.LegacySigCoverMinimal`,
  `Sig.WitnessV0SigCoverMinimal`, `Sig.TapSigCoverMinimal`), all
  accept-only (with CONST_SCRIPTCODE free the legacy handler returns an error
  where the rule's check passes).

  The witness v0 and tapscript covers do not ask for the previous outputs to
  resolve or, in tapscript, for a hash cache: their handlers are stated with
  the triples that return `ErrMissingPrevOut` (or report an invalid
  signature) where an entry or the cache they read is missing, a non-nil
  error where the rule may accept.

  The DISCOURAGE_UPGRADABLE_NOPS bit is free as well: the NOP handler
  (`nop`, `refines_opcodeNop_strict`) and the lock-time handlers with their
  flag off return an error with the bit set where the rule's NOP succeeds,
  so their fields are accept-only with no cover.

  MINIMALIF is free too: `opIf` and `notIf` (`refines_opcodeIf_strict`,
  `refines_opcodeNotIf_strict`) are accept-only under `IfModeWeak` (btcd
  applies its MINIMALIF test at least where the rule does).

  `DispatchCoverMinimal n` is `DispatchCover n` with those covers; no part of
  it asks for the MINIMALDATA, DISCOURAGE_UPGRADABLE_NOPS or MINIMALIF bit
  to be clear. From the two tables every byte
  is accept-only under it: the changed fields directly, the others through
  `ByteRefines.strict`.

  Checked claims:
  * `HandlerTableMinimal.byteRefinesStrict`: from `HandlerTable` and
    `HandlerTableMinimal`, the handler `handlerOf v.toNat` is accept-only at
    every byte `v` under `DispatchCoverMinimal I X S v.toNat`.
  * `refines_dispatchOpcode_tableMinimal`: the same for
    `vm.dispatchOpcode(op, data)`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Script (Context ExecState Opcode)

namespace TxscriptEngine

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [wire.v2.OutPoint.TypeAssumptions] [chainhash.v2.Hash.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions] [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]

variable (I : TokenizerRep GF) (X : ExtrasRep GF) (S : SigRep X)

/-- **The minimal-data-free table**: for each handler whose `HandlerTable`
field carries a minimal-data cover (the numeric handlers, `OP_PICK`,
`OP_ROLL`, the lock-time handlers, the legacy and witness v0 multisig
handlers and `OP_CHECKSIGADD` in tapscript), an accept-only statement with
that cover removed. -/
structure HandlerTableMinimal : Prop where
  /-- `OP_NOP` and the upgradable NOPs, with DISCOURAGE_UPGRADABLE_NOPS
  free. -/
  nop : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeNop
    (fun v => Opcode.ofByte (UInt8.ofBitVec v) = .nop ∨
      Opcode.ofByte (UInt8.ofBitVec v) = .upgradableNop)
  /-- `OP_IF`, with MINIMALIF free. -/
  opIf : HandlerRefinesStrict I X (fun F _ => IfModeWeak F.mode) txscript.v2.opcodeIf
    (· = W8 0x63)
  /-- `OP_NOTIF`, with MINIMALIF free. -/
  notIf : HandlerRefinesStrict I X (fun F _ => IfModeWeak F.mode) txscript.v2.opcodeNotIf
    (· = W8 0x64)
  /-- `OP_PICK`. -/
  pick : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodePick
    (· = W8 121)
  /-- `OP_ROLL`. -/
  roll : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeRoll
    (· = W8 122)
  /-- `OP_1ADD`. -/
  oneAdd : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcode1Add
    (· = W8 139)
  /-- `OP_1SUB`. -/
  oneSub : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcode1Sub
    (· = W8 140)
  /-- `OP_NEGATE`. -/
  negate : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeNegate (· = W8 143)
  /-- `OP_ABS`. -/
  abs : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeAbs
    (· = W8 144)
  /-- `OP_NOT`. -/
  opNot : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeNot
    (· = W8 145)
  /-- `OP_0NOTEQUAL`. -/
  zeroNotEqual : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcode0NotEqual (· = W8 146)
  /-- `OP_ADD`. -/
  add : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeAdd
    (· = W8 147)
  /-- `OP_SUB`. -/
  sub : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeSub
    (· = W8 148)
  /-- `OP_BOOLAND`. -/
  boolAnd : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeBoolAnd (· = W8 154)
  /-- `OP_BOOLOR`. -/
  boolOr : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeBoolOr (· = W8 155)
  /-- `OP_NUMEQUAL`. -/
  numEqual : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeNumEqual (· = W8 156)
  /-- `OP_NUMEQUALVERIFY`. -/
  numEqualVerify : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeNumEqualVerify (· = W8 157)
  /-- `OP_NUMNOTEQUAL`. -/
  numNotEqual : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeNumNotEqual (· = W8 158)
  /-- `OP_LESSTHAN`. -/
  lessThan : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeLessThan (· = W8 159)
  /-- `OP_GREATERTHAN`. -/
  greaterThan : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeGreaterThan (· = W8 160)
  /-- `OP_LESSTHANOREQUAL`. -/
  lessThanOrEqual : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeLessThanOrEqual (· = W8 161)
  /-- `OP_GREATERTHANOREQUAL`. -/
  greaterThanOrEqual : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeGreaterThanOrEqual (· = W8 162)
  /-- `OP_MIN`. -/
  min : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeMin
    (· = W8 163)
  /-- `OP_MAX`. -/
  max : HandlerRefinesStrict I X (fun _ _ => True) txscript.v2.opcodeMax
    (· = W8 164)
  /-- `OP_WITHIN`. -/
  within : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeWithin (· = W8 165)
  /-- `OP_CHECKSIG` in legacy scripts. -/
  checkSigLegacy : Sig.SigHandlerRefinesStrict I X (Sig.LegacySigCoverMinimal I S)
    (Sig.LegacySigPre I S) txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIG` in witness v0 scripts. -/
  checkSigWitnessV0 : Sig.SigHandlerRefinesStrict I X (Sig.WitnessV0SigCoverMinimal I S)
    (Sig.WitnessV0SigPre I S) txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIG` in tapscripts. -/
  checkSigTapscript : Sig.SigHandlerRefinesStrict I X (Sig.TapSigCoverMinimal I S)
    (Sig.TapBudgetFits I) txscript.v2.opcodeCheckSig (· = W8 0xac)
  /-- `OP_CHECKSIGVERIFY` in legacy scripts. -/
  checkSigVerifyLegacy : Sig.SigHandlerRefinesStrict I X (Sig.LegacySigCoverMinimal I S)
    (Sig.LegacySigPre I S) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKSIGVERIFY` in witness v0 scripts. -/
  checkSigVerifyWitnessV0 : Sig.SigHandlerRefinesStrict I X (Sig.WitnessV0SigCoverMinimal I S)
    (Sig.WitnessV0SigPre I S) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKSIGVERIFY` in tapscripts. -/
  checkSigVerifyTapscript : Sig.SigHandlerRefinesStrict I X (Sig.TapSigCoverMinimal I S)
    (Sig.TapBudgetFits I) txscript.v2.opcodeCheckSigVerify (· = W8 0xad)
  /-- `OP_CHECKMULTISIG` in legacy scripts. -/
  checkMultiSigLegacy : Sig.SigHandlerRefinesStrict I X (Sig.LegacySigCoverMinimal I S)
    (Sig.MultiSigLegacyPre I S) txscript.v2.opcodeCheckMultiSig (· = W8 0xae)
  /-- `OP_CHECKMULTISIG` in witness v0 scripts. -/
  checkMultiSigWitnessV0 : Sig.SigHandlerRefinesStrict I X (Sig.WitnessV0SigCoverMinimal I S)
    (Sig.MultiSigWitnessV0Pre I S) txscript.v2.opcodeCheckMultiSig (· = W8 0xae)
  /-- `OP_CHECKMULTISIGVERIFY` in legacy scripts. -/
  checkMultiSigVerifyLegacy : Sig.SigHandlerRefinesStrict I X (Sig.LegacySigCoverMinimal I S)
    (Sig.MultiSigLegacyPre I S) txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)
  /-- `OP_CHECKMULTISIGVERIFY` in witness v0 scripts. -/
  checkMultiSigVerifyWitnessV0 : Sig.SigHandlerRefinesStrict I X (Sig.WitnessV0SigCoverMinimal I S)
    (Sig.MultiSigWitnessV0Pre I S) txscript.v2.opcodeCheckMultiSigVerify (· = W8 0xaf)
  /-- `OP_CHECKSIGADD` with a taproot context. -/
  checkSigAddTapscript : Sig.SigHandlerRefinesStrict I X (Sig.CheckSigAddCoverMinimal I S)
    (Sig.TapBudgetFits I)
    txscript.v2.opcodeCheckSigAdd (· = W8 0xba)
  /-- `OP_CHECKLOCKTIMEVERIFY`. -/
  checkLockTimeVerify : HandlerRefinesStrict I X
      (fun _ _ => True) txscript.v2.opcodeCheckLockTimeVerify
    (· = W8 177)
  /-- `OP_CHECKSEQUENCEVERIFY`. -/
  checkSequenceVerify : HandlerRefinesStrict I X (fun _ _ => True)
    txscript.v2.opcodeCheckSequenceVerify (· = W8 178)

/-- The precondition the two tables give for the byte `n`: `DispatchCover`
with the minimal-data-free covers of `HandlerTableMinimal` in place of the
numeric, `OP_PICK`/`OP_ROLL`, lock-time, multisig and `OP_CHECKSIGADD`
covers. -/
def DispatchCoverMinimal (n : Nat) : StepPre I X :=
  if n = 0 then fun _ _ _ d => True ∧ d = []
  else if 1 ≤ n ∧ n ≤ 78 then fun _ _ _ _ => True
  else if n = 79 then fun _ _ _ _ => True
  else if n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138 then fun _ _ _ _ => True
  else if 81 ≤ n ∧ n ≤ 96 then fun _ _ _ _ => True
  else if n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨
    n = 185 then
    fun _ _ _ _ => True
  else if n = 99 then fun F _ _ _ => IfModeWeak F.mode
  else if n = 100 then fun F _ _ _ => IfModeWeak F.mode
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
  else if n = 121 then fun _ _ _ _ => True
  else if n = 122 then fun _ _ _ _ => True
  else if n = 123 then fun _ _ _ _ => True
  else if n = 124 then fun _ _ _ _ => True
  else if n = 125 then fun _ _ _ _ => True
  else if n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨
    n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153 then
    fun _ _ _ _ => True
  else if n = 130 then fun _ _ _ _ => True
  else if n = 135 then fun _ _ _ _ => True
  else if n = 136 then fun _ _ _ _ => True
  else if n = 139 then fun _ _ _ _ => True
  else if n = 140 then fun _ _ _ _ => True
  else if n = 143 then fun _ _ _ _ => True
  else if n = 144 then fun _ _ _ _ => True
  else if n = 145 then fun _ _ _ _ => True
  else if n = 146 then fun _ _ _ _ => True
  else if n = 147 then fun _ _ _ _ => True
  else if n = 148 then fun _ _ _ _ => True
  else if n = 154 then fun _ _ _ _ => True
  else if n = 155 then fun _ _ _ _ => True
  else if n = 156 then fun _ _ _ _ => True
  else if n = 157 then fun _ _ _ _ => True
  else if n = 158 then fun _ _ _ _ => True
  else if n = 159 then fun _ _ _ _ => True
  else if n = 160 then fun _ _ _ _ => True
  else if n = 161 then fun _ _ _ _ => True
  else if n = 162 then fun _ _ _ _ => True
  else if n = 163 then fun _ _ _ _ => True
  else if n = 164 then fun _ _ _ _ => True
  else if n = 165 then fun _ _ _ _ => True
  else if n = 166 then fun _ _ _ _ => True
  else if n = 167 then fun _ _ _ _ => True
  else if n = 168 then fun _ _ _ _ => True
  else if n = 169 then fun _ _ _ _ => True
  else if n = 170 then fun _ _ _ _ => True
  else if n = 171 then fun _ _ _ _ => True
  else if n = 172 then
    fun F ctx s _ =>
      ((Sig.LegacySigCoverMinimal I S F ctx ∧ Sig.LegacySigPre I S F ctx s) ∨
        (Sig.WitnessV0SigCoverMinimal I S F ctx ∧ Sig.WitnessV0SigPre I S F ctx s)) ∨
      (Sig.TapSigCoverMinimal I S F ctx ∧ Sig.TapBudgetFits I F ctx s)
  else if n = 173 then
    fun F ctx s _ =>
      ((Sig.LegacySigCoverMinimal I S F ctx ∧ Sig.LegacySigPre I S F ctx s) ∨
        (Sig.WitnessV0SigCoverMinimal I S F ctx ∧ Sig.WitnessV0SigPre I S F ctx s)) ∨
      (Sig.TapSigCoverMinimal I S F ctx ∧ Sig.TapBudgetFits I F ctx s)
  else if n = 174 then
    fun F ctx s _ =>
      ((Sig.LegacySigCoverMinimal I S F ctx ∧ Sig.MultiSigLegacyPre I S F ctx s) ∨
        (Sig.WitnessV0SigCoverMinimal I S F ctx ∧ Sig.MultiSigWitnessV0Pre I S F ctx s)) ∨
      F.mode.taprootCtx ≠ null
  else if n = 175 then
    fun F ctx s _ =>
      ((Sig.LegacySigCoverMinimal I S F ctx ∧ Sig.MultiSigLegacyPre I S F ctx s) ∨
        (Sig.WitnessV0SigCoverMinimal I S F ctx ∧ Sig.MultiSigWitnessV0Pre I S F ctx s)) ∨
      F.mode.taprootCtx ≠ null
  else if n = 177 then fun _ _ _ _ => True
  else if n = 178 then fun _ _ _ _ => True
  else if n = 186 then
    fun F ctx s _ =>
      (Sig.CheckSigAddCoverMinimal I S F ctx ∧ Sig.TapBudgetFits I F ctx s) ∨
      F.mode.taprootCtx = null
  else fun _ _ _ _ => True

variable {I X S}

set_option maxHeartbeats 4000000 in
-- one branch per `case` of the switch (69), each closed by a handler theorem
/-- **The tables at one byte, accept-only.** From the handler table and the
minimal-data-free table, the handler the switch selects for `v` is
accept-only at `v` under `DispatchCoverMinimal I X S v.toNat`. -/
theorem HandlerTableMinimal.byteRefinesStrict (T : HandlerTable I X S)
    (M : HandlerTableMinimal I X S) (v : w8) :
    ByteRefinesStrict I X (DispatchCoverMinimal I X S v.toNat) (handlerOf v.toNat) v := by
  have hlt : v.toNat < 256 := v.isLt
  have hv : v = W8 (v.toNat : Int) := w8_eq_W8_toNat v
  generalize hn : v.toNat = n at hlt hv ⊢
  unfold DispatchCoverMinimal handlerOf
  by_cases h : n = 0
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefinesOn T.opFalse (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : 1 ≤ n ∧ n ≤ 78
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.pushData (by rw [hn]; exact h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 79
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.oneNegate (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.reserved (by rw [hv]; exact ofByte_reserved n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : 81 ≤ n ∧ n ≤ 96
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.smallInt (by rw [hn]; exact h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨
      n = 184 ∨ n = 185
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.nop (by rw [hv]; exact ofByte_nop n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 99
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.opIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 100
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.notIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 103
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.opElse (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 104
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.endIf (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 105
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.verify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 106
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.opReturn (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 107
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.toAltStack (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 108
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.fromAltStack (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 109
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.twoDrop (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 110
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.twoDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 111
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.threeDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 112
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.twoOver (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 113
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.twoRot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 114
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.twoSwap (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 115
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.ifDup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 116
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.depth (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 117
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.drop (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 118
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.dup (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 119
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.nip (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 120
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.over (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 121
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.pick (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 122
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.roll (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 123
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.rot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 124
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.swap (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 125
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.tuck (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨
      n = 134 ∨ n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.disabled (by rw [hv]; exact ofByte_disabled n hlt h)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 130
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.size (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 135
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.equal (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 136
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.equalVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 139
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.oneAdd (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 140
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.oneSub (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 143
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.negate (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 144
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.abs (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 145
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.opNot (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 146
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.zeroNotEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 147
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.add (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 148
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.sub (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 154
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.boolAnd (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 155
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.boolOr (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 156
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.numEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 157
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.numEqualVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 158
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.numNotEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 159
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.lessThan (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 160
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.greaterThan (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 161
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.lessThanOrEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 162
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.greaterThanOrEqual (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 163
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.min (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 164
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.max (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 165
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.within (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 166
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.ripemd160 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 167
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.sha1 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 168
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.sha256 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 169
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.hash160 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 170
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.hash256 (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 171
  · rw [ite_eq_left h, ite_eq_left h]
    refine ByteRefines.strict ?_
    exact byteRefines_of_handlerRefines T.codeSeparator (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 172
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigLegacy hv).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigWitnessV0 hv)).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 173
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigVerifyLegacy hv).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigVerifyWitnessV0 hv)).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigVerifyTapscript hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 174
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefinesStrict_of_sigHandlerRefinesStrict M.checkMultiSigLegacy hv).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkMultiSigWitnessV0 hv)).or
      (byteRefines_of_handlerRefines T.checkMultiSigTapscript hv).strict
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 175
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact ((byteRefinesStrict_of_sigHandlerRefinesStrict M.checkMultiSigVerifyLegacy hv).or
      (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkMultiSigVerifyWitnessV0 hv)).or
      (byteRefines_of_handlerRefines T.checkMultiSigVerifyTapscript hv).strict
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 177
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.checkLockTimeVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 178
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteRefinesStrict_of_handlerRefinesStrict M.checkSequenceVerify (by subst h; exact hv)
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h : n = 186
  · rw [ite_eq_left h, ite_eq_left h]
    subst h
    exact (byteRefinesStrict_of_sigHandlerRefinesStrict M.checkSigAddTapscript hv).or
      (byteRefines_of_handlerRefines T.checkSigAddNoTaproot hv).strict
  rw [ite_eq_right h, ite_eq_right h]
  refine ByteRefines.strict ?_
  exact byteRefines_of_handlerRefines T.invalid
    (by rw [hv]; exact ofByte_invalid n hlt (by omega))


variable [txscript.v2.Engine.TypeAssumptions] [txscript.v2.opcode.TypeAssumptions]

/-- **`dispatchOpcode` is accept-only for the rule's opcode dispatch.** From
the two tables, for every opcode byte `v`, `vm.dispatchOpcode(op, data)` on a
represented engine with `DispatchCoverMinimal I X S v.toNat` and `HandlerPre`
returns nil only when the Lean `runOpcode` succeeds on `Opcode.ofByte v`, the
engine then representing its new state, and returns a non-nil error whenever
the Lean `runOpcode` fails. -/
theorem refines_dispatchOpcode_tableMinimal (T : HandlerTable I X S)
    (M : HandlerTableMinimal I X S) (v : w8) :
    DispatchRefinesStrict I X (DispatchCoverMinimal I X S v.toNat) v :=
  refines_dispatchOpcode_strict (M.byteRefinesStrict T v)

end

end TxscriptEngine
end Perennial
