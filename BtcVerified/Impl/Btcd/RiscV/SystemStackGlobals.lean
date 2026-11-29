import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked Go stack-switch globals

  The marker symbol belongs to executable text. The ELF loader initially
  zero-fills the runtime cgo flag in a writable segment.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SystemStack

/-- Entry of the stack marker the Go runtime uses for unwinding. -/
def marker : Word := 0x800f0

/-- Address of the one-byte cgo flag read from live process memory. -/
def cgoFlag : Word := 0xb1be14

end BtcVerified.Impl.Btcd.RiscV.SystemStack
