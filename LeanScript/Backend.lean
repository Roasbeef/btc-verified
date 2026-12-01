/-!
  # Compilation backends

  The script dialect a condition is compiled for. Tapscript (BIP342) and
  witness version 0 (BIP141 P2WSH) share most opcodes but differ where the
  language must care: x-only keys and `OP_CHECKSIGADD` against compressed
  keys and `OP_CHECKMULTISIG`, MINIMALIF as consensus against policy, and a
  validation-weight budget against the 201-opcode and sigop limits. Every
  compiler function takes the backend, so a primitive whose bytes differ can
  say so, and correctness is stated per backend.
-/

namespace LeanScript

/-- The script dialect a condition is compiled for. -/
inductive Backend where
  /-- BIP342 tapscript, leaf version `0xc0`. -/
  | tapscript
  /-- BIP141 witness version 0 scripts (P2WSH). -/
  | witnessV0
  deriving DecidableEq, Repr

end LeanScript
