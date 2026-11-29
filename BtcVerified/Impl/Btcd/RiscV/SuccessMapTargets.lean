import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked addresses used by the success-opcode map lookup

  The ELF loader zero-fills the global map slot. The scanner reads its live
  value after package initialization and calls the linked runtime lookup.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

/-- Address of the txscript package's successOpcodes map variable. -/
def mapSlot : Word := 0xaf7590

/-- Entry of the Go runtime routine that returns the map membership Boolean. -/
def mapEntry : Word := 0x1d390

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
