import BtcLean.Script.Ext
import Tests.GoldenVectors

/-!
  # A differential case for the extended interpreter

  One tapscript spend built by layertree's Go code: the unsigned transaction,
  the outputs its inputs spend, the spent input's Taproot internal key and
  Merkle root, the leaf script and its witness stack, and the verdict of
  layertree's simulator. `XCase.verdict` runs the leaf with
  `xExecuteWitnessScript` (input 0, real BIP341 signature hashes from the
  decoded transaction) and then the transaction-level amount rule `ccvTxOk`
  over its log; the other inputs spend no tapscript and contribute empty
  logs. Their own witnesses are not in the dump and are not checked.

  The BIP342 budget is computed from the stack, the script and a 33-byte
  control block, a lower bound of the real witness's (the dump does not
  carry the control block).
-/

namespace Tests.ExtInterpreter

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Ext Tests.GoldenVectors

/-- A spend from layertree's transaction dump and its expected verdict. -/
structure XCase where
  /-- The dump's case name. -/
  name : String
  /-- The unsigned transaction, legacy serialization, hex. -/
  tx : String
  /-- The outputs the inputs spend: amount and scriptPubKey hex. -/
  spent : List (Nat × String)
  /-- The tree input's internal key, hex. -/
  internalKey : String
  /-- The tree input's script-tree Merkle root, hex. -/
  merkleRoot : String
  /-- The leaf's tapleaf hash, hex. -/
  leafHash : String
  /-- The leaf script, hex. -/
  script : String
  /-- The witness stack without script and control block, bottom first, hex. -/
  stack : List String
  /-- Whether layertree's simulator accepts the spend. -/
  expect : Bool

namespace XCase

/-- Hex to bytes, empty on malformed input. -/
def bytes (s : String) : List UInt8 := (hexBytes? s).getD []

/-- An output from its amount and scriptPubKey hex. -/
def output (amount : Nat) (spk : String) : Option TxOut :=
  let b := bytes spk
  if h : b.length < 2 ^ 64 then some ⟨UInt64.ofNat amount, ⟨⟨b, by simpa using h⟩⟩⟩ else none

/-- The spend context of input 0. -/
def context (c : XCase) : Option SpendContext := do
  let (tx, rest) ← Codec.decode (α := Tx) (bytes c.tx)
  if rest ≠ [] then none else
  let spent ← c.spent.mapM fun (a, s) => output a s
  some ⟨spent, 0, tx⟩

/-- The BIP342 budget used (see the module header). -/
def weight (c : XCase) : Int :=
  witnessSerializedSize (c.stack.map bytes ++ [bytes c.script, List.replicate 33 0]) + 50

/-- The leaf run under a table: the log, or the failure. -/
def run (c : XCase) (ops : ExtOpcodes) : Option (Except ExtError (List CcvEvent)) := do
  let ctx ← c.context
  let script := bytes c.script
  let checker := ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script))
  some (xExecuteWitnessScript ops (TxView.ofSpend ctx (bytes c.internalKey) (bytes c.merkleRoot))
    Flags.all .tapscript checker c.weight script (c.stack.map bytes).reverse)

/-- The extended verdict under layertree's table: the leaf runs and the
amount rule holds over its log and the other inputs' empty logs. -/
def verdict (c : XCase) : Bool :=
  match c.context, c.run ExtOpcodes.layertree with
  | some ctx, some (.ok log) =>
    ccvTxOk ctx.tx.body.outputs.val (log :: (ctx.spentOutputs.drop 1).map fun _ => [])
  | _, _ => false

/-- The consensus verdict on the same leaf (`executeWitnessScript`). -/
def consensusVerdict (c : XCase) : Bool :=
  match c.context with
  | none => false
  | some ctx =>
    let script := bytes c.script
    let checker := ctx.signatureChecker none (some (tapleafHash tapscriptLeafVersion script))
    match executeWitnessScript Flags.all .tapscript checker c.weight script
        (c.stack.map bytes).reverse with
    | .ok () => true
    | .error _ => false

/-- The case is consistent: the tapleaf hash is the dump's, and the tree
input's scriptPubKey is the P2TR output of its internal key tweaked towards
its Merkle root. -/
def consistent (c : XCase) : Bool :=
  match c.context with
  | none => false
  | some ctx =>
    (tapleafHash tapscriptLeafVersion (bytes c.script)).bytes == bytes c.leafHash &&
      ((ctx.spentOutputs[0]?).map fun o => o.scriptPubKey.code.val) ==
        ((Taproot.tweakPubKey (bytes c.internalKey) (bytes c.merkleRoot)).map
          fun k => p2trScript k.2)

end XCase

end Tests.ExtInterpreter
