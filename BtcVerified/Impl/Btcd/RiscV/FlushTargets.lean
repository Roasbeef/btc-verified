import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked targets of the normal Go buffer flush

  Generated from the authenticated ELF symbols and read-only closure descriptor.
-/

namespace BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Flush

/-- Address of the function value passed on the caller's stack. -/
def callbackDescriptor : Word := 0x661530

/-- Program counter stored in the linked descriptor's first word. -/
def callbackEntry : Word := 0x78468

/-- Entry of the ABI routine that calls the closure on the system stack. -/
def systemStackEntry : Word := 0x80108

end BtcVerified.Impl.Btcd.RiscV.WriteBarrier.Flush
