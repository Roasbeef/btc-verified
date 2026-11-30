import Txscript.Engine.Sig.SigRep
import Txscript.Engine.Push.LockTime

/-!
  # The abstract state of the concrete engine extras

  `ExtrasState` is the state type of the concrete `ExtrasRep` built in
  `Setup/Extras.lean`. It records the Go values of the engine fields the
  signature and lock-time opcodes read, as the two existing views name them
  (`SigView`, `LockTimeView`), the previous-output entries the `prevOuts`
  slice holds (`some` where resolved), and the two Lean inputs of the
  represented checker that only a Taproot spend fixes: the annex and the
  tapleaf hash. The tapleaf hash is `none` outside tapscript, where the
  represented checker is the Lean rule's `signatureChecker none none`.

  The represented transaction, spent outputs and input index are not part of
  the state: they are parameters of the extras (a `SpendContext`), fixed once
  `NewEngine` is called.

  Checked claims: none; this module fixes a type.
-/

namespace Perennial
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Setup

/-- The Go values and Lean checker inputs the concrete extras track (module
header). -/
structure ExtrasState where
  /-- The fields the signature opcodes read. -/
  sig : SigView
  /-- The fields the lock-time opcodes read. -/
  lock : LockTimeView
  /-- The entries of `vm.prevOuts`, `some` where resolved. -/
  prevOutEntries : List (Option _root_.BtcVerified.TxOut)
  /-- The annex the represented checker signs (`none` outside Taproot). -/
  annex : Option (List UInt8)
  /-- The tapleaf hash the represented checker signs (`none` outside
  tapscript). -/
  leaf : Option _root_.BtcVerified.Hash256
  /-- `vm.savedFirstStack`. -/
  saved : GoSlice := slice.nil
  /-- `vm.taprootCtx.mustSucceed` (meaningful with a taproot context). -/
  mustSucceed : Bool := false

end Setup
end TxscriptEngine
end Perennial
