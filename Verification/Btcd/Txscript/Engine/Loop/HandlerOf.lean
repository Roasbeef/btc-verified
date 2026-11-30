import Txscript.Engine.Handler

/-!
  # The handler each opcode byte dispatches to

  The fork's `dispatchOpcode` (`opcode_dispatch.go`, commit `b544d11`) is a
  256-way `switch op.value` with one `case` per handler; every byte is listed
  in exactly one case, and the `default` clause calls `opcodeInvalid`.
  `handlerOf n` transcribes that table: the name of the Go function the
  switch calls for the byte `n`. The cases are in the switch's order; each
  condition is the byte list of one `case` (contiguous runs written as
  ranges).

  This module states no theorem. `DispatchBytes/` proves that the Go switch
  calls `handlerOf n` for every byte, `Dispatch.lean` collects that proof.
-/

namespace Perennial
open github_com.btcsuite.btcd

namespace TxscriptEngine

section
variable [GooseExts] [GoGlobalContext]

/-- The Go function `dispatchOpcode` calls for the opcode byte `n`: the
`case` of `opcode_dispatch.go` listing `n`, and `opcodeInvalid` for the
bytes above `OP_CHECKSIGADD` that are not `OP_NOP` aliases. -/
noncomputable def handlerOf (n : Nat) : GoString :=
  if n = 0 then txscript.v2.opcodeFalse
  else if 1 ≤ n ∧ n ≤ 78 then txscript.v2.opcodePushData
  else if n = 79 then txscript.v2.opcode1Negate
  else if n = 80 ∨ n = 98 ∨ n = 101 ∨ n = 102 ∨ n = 137 ∨ n = 138 then
    txscript.v2.opcodeReserved
  else if 81 ≤ n ∧ n ≤ 96 then txscript.v2.opcodeN
  else if n = 97 ∨ n = 176 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨
    n = 185 then txscript.v2.opcodeNop
  else if n = 99 then txscript.v2.opcodeIf
  else if n = 100 then txscript.v2.opcodeNotIf
  else if n = 103 then txscript.v2.opcodeElse
  else if n = 104 then txscript.v2.opcodeEndif
  else if n = 105 then txscript.v2.opcodeVerify
  else if n = 106 then txscript.v2.opcodeReturn
  else if n = 107 then txscript.v2.opcodeToAltStack
  else if n = 108 then txscript.v2.opcodeFromAltStack
  else if n = 109 then txscript.v2.opcode2Drop
  else if n = 110 then txscript.v2.opcode2Dup
  else if n = 111 then txscript.v2.opcode3Dup
  else if n = 112 then txscript.v2.opcode2Over
  else if n = 113 then txscript.v2.opcode2Rot
  else if n = 114 then txscript.v2.opcode2Swap
  else if n = 115 then txscript.v2.opcodeIfDup
  else if n = 116 then txscript.v2.opcodeDepth
  else if n = 117 then txscript.v2.opcodeDrop
  else if n = 118 then txscript.v2.opcodeDup
  else if n = 119 then txscript.v2.opcodeNip
  else if n = 120 then txscript.v2.opcodeOver
  else if n = 121 then txscript.v2.opcodePick
  else if n = 122 then txscript.v2.opcodeRoll
  else if n = 123 then txscript.v2.opcodeRot
  else if n = 124 then txscript.v2.opcodeSwap
  else if n = 125 then txscript.v2.opcodeTuck
  else if n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨
    n = 141 ∨ n = 142 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153 then
    txscript.v2.opcodeDisabled
  else if n = 130 then txscript.v2.opcodeSize
  else if n = 135 then txscript.v2.opcodeEqual
  else if n = 136 then txscript.v2.opcodeEqualVerify
  else if n = 139 then txscript.v2.opcode1Add
  else if n = 140 then txscript.v2.opcode1Sub
  else if n = 143 then txscript.v2.opcodeNegate
  else if n = 144 then txscript.v2.opcodeAbs
  else if n = 145 then txscript.v2.opcodeNot
  else if n = 146 then txscript.v2.opcode0NotEqual
  else if n = 147 then txscript.v2.opcodeAdd
  else if n = 148 then txscript.v2.opcodeSub
  else if n = 154 then txscript.v2.opcodeBoolAnd
  else if n = 155 then txscript.v2.opcodeBoolOr
  else if n = 156 then txscript.v2.opcodeNumEqual
  else if n = 157 then txscript.v2.opcodeNumEqualVerify
  else if n = 158 then txscript.v2.opcodeNumNotEqual
  else if n = 159 then txscript.v2.opcodeLessThan
  else if n = 160 then txscript.v2.opcodeGreaterThan
  else if n = 161 then txscript.v2.opcodeLessThanOrEqual
  else if n = 162 then txscript.v2.opcodeGreaterThanOrEqual
  else if n = 163 then txscript.v2.opcodeMin
  else if n = 164 then txscript.v2.opcodeMax
  else if n = 165 then txscript.v2.opcodeWithin
  else if n = 166 then txscript.v2.opcodeRipemd160
  else if n = 167 then txscript.v2.opcodeSha1
  else if n = 168 then txscript.v2.opcodeSha256
  else if n = 169 then txscript.v2.opcodeHash160
  else if n = 170 then txscript.v2.opcodeHash256
  else if n = 171 then txscript.v2.opcodeCodeSeparator
  else if n = 172 then txscript.v2.opcodeCheckSig
  else if n = 173 then txscript.v2.opcodeCheckSigVerify
  else if n = 174 then txscript.v2.opcodeCheckMultiSig
  else if n = 175 then txscript.v2.opcodeCheckMultiSigVerify
  else if n = 177 then txscript.v2.opcodeCheckLockTimeVerify
  else if n = 178 then txscript.v2.opcodeCheckSequenceVerify
  else if n = 186 then txscript.v2.opcodeCheckSigAdd
  else txscript.v2.opcodeInvalid

end

end TxscriptEngine
end Perennial
