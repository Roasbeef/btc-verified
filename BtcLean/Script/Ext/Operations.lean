import BtcLean.Script.Interpreter.Operations
import BtcLean.Crypto.Secp256k1.Schnorr
import BtcLean.Script.Ext.ExtOp
import BtcLean.Script.Ext.ExtError
import BtcLean.Script.Ext.TxView
import BtcLean.Script.Ext.XState
import BtcLean.Script.Ext.Key

/-!
  # The proposed opcodes

  Each opcode is written from its specification; the stack is top first.
  These run only in an executing tapscript branch (`Ext.Step`).

  **`OP_CAT`** (BIP 347, bitcoin/bips `24e96e87`): `(x1 x2 -- x1 ‖ x2)`;
  fewer than two elements fail (`INVALID_STACK_OPERATION`), a result longer
  than 520 bytes fails (`PUSH_SIZE`), as in the BIP's reference code.

  **`OP_CHECKSIGFROMSTACK`** (BIP 348, `24e96e87`): `(sig msg pk -- bool)`.
  Fewer than three elements fail. A non-empty signature spends 50 units of
  the BIP342 validation weight and fails when the budget goes negative; an
  empty key fails; under a 32-byte key a non-empty signature must pass
  BIP340 verification of the message itself (`Schnorr.verify`, any message
  length) or the script fails; a key of any other length is an unknown key
  type and its non-empty signatures succeed. The result is `[0x01]` for a
  non-empty signature and empty otherwise. Documented choice: the budget is
  charged before the key checks, in the order Core's
  `EvalChecksigTapscript` uses for `OP_CHECKSIG`; the BIP lists the key
  checks first. Only the error reported differs; every failure fails.

  **`OP_TX`** (draft BIP `bip-unknown-optx`, Rusty Russell, version 0.1.0,
  `rustyrussell/bips` branch `guilt/varops`), the two selectors layertree's
  CCV0 tier uses (its spec 8.1):
  * `0x10800` (`INPUT_AMOUNT | INPUTSELECT_CURRENT`): push the current
    input's amount as 8 little-endian bytes;
  * `0x4300` (`OUTPUT_AMOUNT | OUTPUT_SCRIPT | OUTPUTSELECT_SINGLE`): pop an
    output index; fail if no such output; push its amount (8 little-endian
    bytes), then its scriptPubKey (on top).
  The draft defines `OP_TX` for tapleaf `0xC2` numerics; for `0xC0` the
  selector and index are read as minimally encoded 4-byte `CScriptNum`s
  (layertree assumption [A-5]; its simulator reads them so). Documented
  choices for other selectors: a negative selector fails; a selector with a
  bit outside the draft's defined bits `0xFFFFF` succeeds the script
  immediately, as the draft says; every other selector fails here
  (`txSelector`), although the draft defines an output for it — this model
  covers only the two selectors.

  **`OP_CHECKCONTRACTVERIFY`** (BIP 443, `24e96e87`): `(data index pk
  taptree mode -- )`, all five popped. `mode` is a minimally encoded
  number of at most 4 bytes (else fail); a value outside `-1..2` ends the
  script with success (documented choice, following layertree's simulator:
  "succeed validation immediately for the current input" ends the current
  input's whole script, keeping the checks made before it). `index` is a
  minimally encoded `-1` (the current input) or non-negative number;
  `pk` is empty (NUMS), `[0x81]` (the current input's internal key) or 32
  bytes; `taptree` is `[0x81]` (the current input's Merkle root), empty
  (no taptweak) or 32 bytes; anything else fails. The target is
  `spentOutputs[index]` in mode `-1` and `outputs[index]` otherwise (fail
  if missing), and its scriptPubKey must be `P2TR(ccvKey pk data taptree)`.
  Then the amount rule: default (`0`) assigns the whole residual to the
  output and sets the residual to `0`; deduct (`2`) fails if the residual
  is below the output's amount and otherwise subtracts it; modes `1` and
  `-1` touch no amounts. The transaction-wide part of the amount rule
  (`output_min_amount` and the two checked flags) is not evaluated here:
  each successful check appends a `CcvEvent` to the log and `ccvTxOk`
  judges all inputs' logs together (`Ext.Sequential`).
-/

namespace BtcLean.Script.Ext

open BtcLean.Script.Interpreter BtcLean.Secp256k1

/-- A consensus script error as an extended error. -/
def scriptError (e : ScriptError) : ExtError := .spend (.script e)

/-- Replace the stack of the core state. -/
def XState.withStack (s : XState) (stack : List (List UInt8)) : XState :=
  { s with core := { s.core with stack } }

/-- An amount as 8 little-endian bytes. -/
def le64 (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (x.toNat / 256 ^ i)

/-- `le64` produces 8 bytes. -/
@[simp] theorem le64_length (x : UInt64) : (le64 x).length = 8 := by simp [le64]

/-- Read a minimally encoded number of at most 4 bytes. -/
def readMinimal (bytes : List UInt8) : Except ExtError Int :=
  match ScriptNum.read true 4 bytes with
  | some n => .ok n
  | Option.none => .error (scriptError .invalidNumber)

/-- `OP_CAT` (BIP 347). -/
def opCat (s : XState) : Except ExtError XState :=
  match s.core.stack with
  | x2 :: x1 :: rest =>
    if 520 < x1.length + x2.length then .error (scriptError .pushSize)
    else .ok (s.withStack ((x1 ++ x2) :: rest))
  | _ => .error (scriptError .invalidStackOperation)

/-- `OP_CHECKSIGFROMSTACK` (BIP 348). -/
def opCsfs (s : XState) : Except ExtError XState :=
  match s.core.stack with
  | pk :: msg :: sig :: rest =>
    let success := !sig.isEmpty
    let weight := if success then s.core.validationWeight - 50 else s.core.validationWeight
    if success && decide (weight < 0) then .error (scriptError .tapscriptValidationWeight)
    else if pk.isEmpty then .error (scriptError .pubkeyType)
    else if pk.length = 32 && success && !Schnorr.verify pk msg sig then
      .error (scriptError .schnorrSignature)
    else .ok { s with core := { s.core with stack := encodeBool success :: rest,
                                             validationWeight := weight } }
  | _ => .error (scriptError .invalidStackOperation)

/-- The `OP_TX` selector `INPUT_AMOUNT | INPUTSELECT_CURRENT`. -/
def selInputAmount : Int := 0x10800

/-- The `OP_TX` selector `OUTPUT_AMOUNT | OUTPUT_SCRIPT |
OUTPUTSELECT_SINGLE`. -/
def selOutputSingle : Int := 0x4300

/-- The selector bits the `OP_TX` draft defines. -/
def txDefinedBits : Int := 0xFFFFF

/-- `OP_TX` (draft), the selectors `selInputAmount` and `selOutputSingle`. -/
def opTx (v : TxView) (s : XState) : Except ExtError XState :=
  match s.core.stack with
  | selItem :: rest => do
    let sel ← readMinimal selItem
    if sel < 0 then .error .txSelector
    else if txDefinedBits < sel then .ok { s with halted := true }
    else if sel = selInputAmount then .ok (s.withStack (le64 v.amount :: rest))
    else if sel = selOutputSingle then
      match rest with
      | idxItem :: rest' => do
        let idx ← readMinimal idxItem
        if idx < 0 then .error .txIndex else
        match v.outputs[idx.toNat]? with
        | Option.none => .error .txIndex
        | some out => .ok (s.withStack (out.scriptPubKey.code.val :: le64 out.value :: rest'))
      | [] => .error (scriptError .invalidStackOperation)
    else .error .txSelector
  | [] => .error (scriptError .invalidStackOperation)

/-- The index an `<index>` operand names: a minimally encoded `-1` is the
current input, a minimally encoded non-negative number is itself. -/
def ccvIndex (v : TxView) (item : List UInt8) : Option Nat :=
  match ScriptNum.read true 4 item with
  | some n => if n = -1 then some v.index else if 0 ≤ n then some n.toNat else Option.none
  | Option.none => Option.none

/-- The naked key a `<pk>` operand names: empty is NUMS, `[0x81]` is the
current input's internal key, 32 bytes are themselves. -/
def ccvNakedKey (v : TxView) (item : List UInt8) : Option (List UInt8) :=
  if item = [] then some numsKey
  else if item = [0x81] then some v.internalKey
  else if item.length = 32 then some item
  else Option.none

/-- The taptree a `<taptree>` operand names: `[0x81]` is the current input's
Merkle root, anything else is itself (`ccvKey` rejects lengths other than 0
and 32). -/
def ccvTaptree (v : TxView) (item : List UInt8) : List UInt8 :=
  if item = [0x81] then v.merkleRoot else item

/-- The checked input's spent output (mode `checkInput`) or the checked
output. -/
def ccvTarget (v : TxView) (mode : CcvMode) (index : Nat) : Option TxOut :=
  if mode = .checkInput then v.spentOutputs[index]? else v.outputs[index]?

/-- BIP 443's per-input amount rule for a check of `target` at `index`,
recording the check in the log. -/
def ccvAmount (mode : CcvMode) (index : Nat) (target : TxOut) (s : XState) :
    Except ExtError XState :=
  match mode with
  | .default => .ok { s with residual := 0, log := s.log ++ [⟨.default, index, s.residual⟩] }
  | .deduct =>
    if s.residual < target.value then .error .ccvAmount
    else .ok { s with residual := s.residual - target.value,
                      log := s.log ++ [⟨.deduct, index, target.value⟩] }
  | m => .ok { s with log := s.log ++ [⟨m, index, 0⟩] }

/-- `OP_CHECKCONTRACTVERIFY` (BIP 443) with its operands already popped:
resolve them, check the target's scriptPubKey, apply the amount rule. -/
def ccvCheck (v : TxView) (mode : CcvMode) (taptree pk index data : List UInt8)
    (s : XState) : Except ExtError XState :=
  match ccvIndex v index with
  | Option.none => .error .ccvOperand
  | some i =>
    match ccvTarget v mode i with
    | Option.none => .error .ccvIndex
    | some target =>
      match ccvNakedKey v pk with
      | Option.none => .error .ccvOperand
      | some naked =>
        match ccvKey naked data (ccvTaptree v taptree) with
        | Option.none => .error .ccvKey
        | some key =>
          if target.scriptPubKey.code.val = p2trScript key then ccvAmount mode i target s
          else .error .ccvMismatch

/-- `OP_CHECKCONTRACTVERIFY` (BIP 443). -/
def opCcv (v : TxView) (s : XState) : Except ExtError XState :=
  match s.core.stack with
  | modeItem :: taptree :: pk :: index :: data :: rest => do
    let m ← readMinimal modeItem
    match CcvMode.ofInt m with
    | Option.none => .ok { s with halted := true }
    | some mode => ccvCheck v mode taptree pk index data (s.withStack rest)
  | _ => .error (scriptError .invalidStackOperation)

/-- Run a proposed opcode in an executing branch. -/
def execOp (op : ExtOp) (v : TxView) (s : XState) : Except ExtError XState :=
  match op with
  | .cat => opCat s
  | .tx => opTx v s
  | .csfs => opCsfs s
  | .ccv => opCcv v s

end BtcLean.Script.Ext
