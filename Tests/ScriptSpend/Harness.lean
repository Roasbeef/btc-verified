import BtcLean.Script.Spend
import Tests.ScriptInterpreter.CoreHarness
import BtcLean.Transaction.Txid

/-!
  # Shared test-side plumbing for spend verification

  Hex and wire-format helpers, Core's flag and error names, and the
  transactions Bitcoin Core's tests build, all on top of the specification
  (`verifyScript`, `scriptCheck`) and the repository's own transaction
  decoder. Test infrastructure only; nothing here is trusted by the
  specification.
-/

namespace Tests.ScriptSpend

open BtcLean BtcLean.Script Tests.ScriptInterpreter

/-! ## Bytes -/

/-- Bytes from hexadecimal characters, accumulated in reverse; tail-recursive,
so that witness elements of tens of kilobytes do not exhaust the stack. -/
def parseHexAcc : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | hi :: lo :: rest, acc =>
    match hexDigit hi, hexDigit lo with
    | some h, some l => parseHexAcc rest (UInt8.ofNat (16 * h + l) :: acc)
    | _, _ => none
  | [_], _ => none

/-- Bytes from a hexadecimal string, or `none` if it is not hex. -/
def hex? (s : String) : Option (List UInt8) := parseHexAcc s.toList []

/-- Bytes from a hexadecimal string (empty if it is not hex). -/
def hex (s : String) : List UInt8 := (hex? s).getD []

/-- `n` as `width` little-endian bytes. -/
def le (width n : Nat) : List UInt8 := (List.range width).map fun i => UInt8.ofNat (n >>> (8 * i))

/-- A CompactSize length prefix. -/
def compact (n : Nat) : List UInt8 := CompactSize.encode (UInt64.ofNat n)

/-- A CompactSize-prefixed byte string. -/
def prefixed (bytes : List UInt8) : List UInt8 := compact bytes.length ++ bytes

/-- Split a string on a character into its fields. -/
def fields (s : String) (c : Char) : List String := (s.split (· == c)).toList.map (·.toString)

/-- A witness field: `-` for none, otherwise `n:hex,hex,…`. -/
def parseWitness (field : String) : Option (List (List UInt8)) :=
  match fields field ':' with
  | [count, body] =>
    if count.toNat! = 0 then some [] else some ((fields body ',').map hex)
  | _ => none

/-- Decode a whole serialized transaction. -/
def decodeTxExact (bytes : List UInt8) : Option Tx :=
  match decodeTx bytes with
  | some (tx, []) => some tx
  | _ => none

/-- Decode a whole serialized output. -/
def decodeTxOutExact (bytes : List UInt8) : Option TxOut :=
  match (Serialize.Codec.decode bytes : Option (TxOut × List UInt8)) with
  | some (out, []) => some out
  | _ => none

/-! ## Flags and errors -/

/-- The consensus flags `Flags` models, by Core's name. -/
def consensusFlagNames : List String :=
  ["P2SH", "DERSIG", "NULLDUMMY", "CHECKLOCKTIMEVERIFY", "CHECKSEQUENCEVERIFY", "WITNESS",
    "TAPROOT"]

/-- The flag names of a comma-separated flag field (`NONE` and empty are no
flags). -/
def flagNames (field : String) : List String :=
  (fields field ',').filter fun f => f ≠ "" && f ≠ "NONE"

/-- The policy flags among a set of flag names. -/
def policyFlags (names : List String) : List String :=
  names.filter fun f => !consensusFlagNames.contains f

/-- The flag set of a list of Core flag names (unknown names are ignored;
every name in the vector files is known). -/
def verifyFlagsOf (names : List String) : VerifyFlags :=
  VerifyFlags.ofList (names.filterMap VerifyFlag.ofName?)

/-- Core's name for each spend error (`script_error.cpp`). -/
def spendErrorName : SpendError → String
  | .script e => coreErrorName e
  | .evalFalse => "EVAL_FALSE"
  | .sigPushOnly => "SIG_PUSHONLY"
  | .witnessMalleated => "WITNESS_MALLEATED"
  | .witnessMalleatedP2sh => "WITNESS_MALLEATED_P2SH"
  | .witnessUnexpected => "WITNESS_UNEXPECTED"
  | .witnessProgramWrongLength => "WITNESS_PROGRAM_WRONG_LENGTH"
  | .witnessProgramWitnessEmpty => "WITNESS_PROGRAM_WITNESS_EMPTY"
  | .witnessProgramMismatch => "WITNESS_PROGRAM_MISMATCH"
  | .cleanStack => "CLEANSTACK"
  | .taprootWrongControlSize => "TAPROOT_WRONG_CONTROL_SIZE"
  | .schnorrSigSize => "SCHNORR_SIG_SIZE"
  | .schnorrSigHashType => "SCHNORR_SIG_HASHTYPE"
  | .schnorrSig => "SCHNORR_SIG"
  | .discourageUpgradableWitnessProgram => "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM"
  | .discourageUpgradableTaprootVersion => "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION"
  | .discourageOpSuccess => "DISCOURAGE_OP_SUCCESS"

/-- `OK`, or Core's name for the error. -/
def resultName (r : Except SpendError Unit) : String :=
  match r with
  | .ok () => "OK"
  | .error e => spendErrorName e

/-! ## Transactions -/

/-- The serialized transaction with the given version, inputs (outpoint,
scriptSig, sequence), outputs, per-input witnesses and lock time: BIP144 form
if any witness is non-empty, legacy form otherwise. -/
def serializeTx (version : Nat) (inputs : List (List UInt8 × List UInt8 × Nat))
    (outputs : List UInt8) (outputCount : Nat) (witnesses : List (List (List UInt8)))
    (lockTime : Nat) : List UInt8 :=
  let ins := compact inputs.length ++
    (inputs.map fun (outpoint, sig, sequence) => outpoint ++ prefixed sig ++ le 4 sequence).flatten
  let outs := compact outputCount ++ outputs
  if witnesses.all (·.isEmpty) then le 4 version ++ ins ++ outs ++ le 4 lockTime
  else
    le 4 version ++ [0, 1] ++ ins ++ outs ++
      (witnesses.map fun w => compact w.length ++ (w.map prefixed).flatten).flatten ++
      le 4 lockTime

/-- Core's `BuildCreditingTransaction`: version 1, one coinbase-style input
(null outpoint, scriptSig `OP_0 OP_0`, final sequence), one output of the
given value and scriptPubKey, lock time 0. -/
def creditingTx (scriptPubKey : List UInt8) (value : Nat) : Option Tx :=
  decodeTxExact (serializeTx 1 [(List.replicate 32 0 ++ le 4 0xffffffff, [0, 0], 0xffffffff)]
    (le 8 value ++ prefixed scriptPubKey) 1 [[]] 0)

/-- Core's `BuildSpendingTransaction`: version 1, one input spending output
0 of the crediting transaction with the scriptSig, witness and final
sequence, one output of the same value with an empty script, lock time 0. -/
def spendingTx (credit : Tx) (scriptSig : List UInt8) (witness : List (List UInt8))
    (value : Nat) : Option Tx :=
  decodeTxExact (serializeTx 1 [(credit.txid.bytes ++ le 4 0, scriptSig, 0xffffffff)]
    (le 8 value ++ prefixed []) 1 [witness] 0)

/-- The transaction with input `index`'s scriptSig and witness replaced (as
Core's asset test does before verifying), re-serialized and decoded. -/
def withInput (tx : Tx) (index : Nat) (scriptSig : List UInt8) (witness : List (List UInt8)) :
    Option Tx :=
  let body := tx.body
  let inputs := body.inputs.val.zipIdx.map fun (input, i) =>
    (Serialize.Codec.encode input.prevout,
      if i = index then scriptSig else input.scriptSig.code.val, input.sequence.toNat)
  let witnesses := (List.range body.inputs.val.length).map fun i =>
    if i = index then witness else tx.inputWitness i
  let outputs := (body.outputs.val.map Serialize.Codec.encode).flatten
  decodeTxExact (serializeTx body.version.toNat inputs outputs body.outputs.val.length witnesses
    body.lockTime.toNat)

/-- A coin for a spent output; the provenance is irrelevant to scripts. -/
def coinOf (output : TxOut) : Coin := ⟨output, ⟨0, false⟩⟩

end Tests.ScriptSpend
