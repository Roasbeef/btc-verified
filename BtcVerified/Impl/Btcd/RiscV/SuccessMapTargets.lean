import BtcVerified.Impl.Btcd.RiscV.SuccessMapLookupImage

/-!
  # Linked addresses used by the success-opcode map lookup

  The ELF loader zero-fills the global map slot. The scanner reads its live
  value after package initialization and calls the linked runtime lookup.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan

/-- Address of the txscript package's successOpcodes map variable. -/
def mapSlot : Word := 0xaf7590

/-- Entry of the Go runtime routine that returns the map membership Boolean. -/
abbrev mapEntry := MapLookup.entry

/-- Linked runtime.mapassign entry used by the package initializer. -/
def assignEntry : Word := 0x1d610

/-- Linked type descriptor passed by the scanner to the runtime. -/
def mapType : Word := 0x4c9920

/-- Read-only function descriptor from the map type's hasher field. -/
def hashDescriptor : Word := 0x660a80

/-- Address of the runtime's four-word per-process hash key. -/
def hashKey : Word := 0xb1c420

/-- Address of the read-only multiplicative mixing constant. -/
def hashConstantAddr : Word := 0x664948

/-- The eight-byte little-endian mixing constant in the authenticated ELF. -/
def hashConstant : Word := 0x1d8e4e27c47d124f

end BtcVerified.Impl.Btcd.RiscV.SuccessScan
