/-!
  # Executed code separator

  Legacy and SegWit v0 signature hashing use the suffix beginning after the
  last executed separator. Tapscript commits to the zero-based opcode position
  of that separator. A multi-byte push counts as one opcode. This state
  describes a separator that dispatch has elected to execute.

  Checked claims:
  * Executing a separator records the next byte offset in every mode.
  * Only Tapscript records the separator's opcode ordinal.
-/

namespace BtcVerified.Script

/-- The two positions recorded by an executed OP_CODESEPARATOR. -/
structure CodeSeparator where
  /-- First byte following the executed separator. -/
  byteAfter : Nat
  /-- Its zero-based opcode ordinal when running Tapscript. -/
  tapPosition : Option UInt32
  deriving DecidableEq

/-- Record the suffix boundary and, in Tapscript, the current opcode index. -/
def CodeSeparator.executed (nextByte : Nat) (opcodeIndex : UInt32) (tapscript : Bool) :
    CodeSeparator := ⟨nextByte, if tapscript then some opcodeIndex else none⟩

/-- The next byte offset becomes the suffix boundary in every mode. -/
theorem CodeSeparator.executed_byteAfter (nextByte : Nat) (ordinal : UInt32) (tap : Bool) :
    (CodeSeparator.executed nextByte ordinal tap).byteAfter = nextByte := rfl

/-- The committed opcode position is present exactly in the Tapscript mode. -/
theorem CodeSeparator.executed_tapPosition (nextByte : Nat) (ordinal : UInt32) (tap : Bool) :
    (CodeSeparator.executed nextByte ordinal tap).tapPosition =
      (if tap then some ordinal else none) := rfl

end BtcVerified.Script
