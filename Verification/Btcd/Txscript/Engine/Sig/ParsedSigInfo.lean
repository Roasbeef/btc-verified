/-!
  # A multisig signature with its parse status

  `parsedSigInfo` (`txscript/opcode.go`, fork revision `adf3176`): a raw
  signature popped by `OP_CHECKMULTISIG`, whether its encoding has been
  checked and parsed yet, and whether it parses. `opcodeCheckMultiSig`
  checks and parses each signature at most once, the first time it is the
  current signature of the key walk, and keeps the result here.
-/

namespace Perennial
namespace TxscriptEngine
namespace Sig

/-- `parsedSigInfo`: a raw signature (hash-type byte last) and its parse
status. -/
structure ParsedSigInfo where
  /-- `signature`: the raw stack item. -/
  signature : List UInt8
  /-- `parses`: the signature without its hash-type byte parses
  (meaningful once `parsed`). -/
  parses : Bool
  /-- `parsed`: the encoding checks and the parse have run. -/
  parsed : Bool
  deriving DecidableEq, Repr

/-- A signature not yet checked or parsed (`&parsedSigInfo{signature: s}`). -/
def ParsedSigInfo.fresh (sig : List UInt8) : ParsedSigInfo := ⟨sig, false, false⟩

end Sig
end TxscriptEngine
end Perennial
