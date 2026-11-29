import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked data for probing the success-opcode map

  The type fields, descriptors and scalar constants come from the read-only
  load segment. The trailing-zero table has initial contents in writable data.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeData

/-- Type descriptor of the byte keys. -/
def keyType : Word := 0x490620

/-- Function value used to compare two byte keys. -/
def equalDescriptor : Word := 0x660a78

/-- Byte stride between successive groups. -/
def groupSize : Word := 0x18

/-- Byte stride between successive slots. -/
def slotSize : Word := 0x2

/-- Offset of the element from its slot base. -/
def elemOffset : Word := 0x1

/-- Map type flags read as an unsigned 32-bit word. -/
def typeFlags : Word := 0x0

/-- Address of the ones literal. -/
def onesAddr : Word := 0x664e28

/-- Word with one in each byte. -/
def ones : Word := 0x101010101010101

/-- Address of the negOnes literal. -/
def negOnesAddr : Word := 0x664eb8

/-- Two's complement of the repeated one bytes. -/
def negOnes : Word := 0xfefefefefefefeff

/-- Address of the highBits literal. -/
def highBitsAddr : Word := 0x6646a0

/-- High bit of each control byte. -/
def highBits : Word := 0x8080808080808080

/-- Address of the deBruijn literal. -/
def deBruijnAddr : Word := 0x664920

/-- Multiplier for identifying the least set bit. -/
def deBruijn : Word := 0x3f79d71b4ca8b09

/-- Linked address of Go's trailing-zero lookup table. -/
def tableAddr : Word := 0xa94ae0

/-- Address of Go's zero value returned on a lookup miss. -/
def zeroVal : Word := 0xb1e1a0

/-- Initial contents of the writable trailing-zero lookup table. -/
def table : Array (BitVec 8) := #[
    0x00, 0x01, 0x38, 0x02, 0x39, 0x31, 0x1c, 0x03, 0x3d, 0x3a, 0x2a, 0x32,
    0x26, 0x1d, 0x11, 0x04, 0x3e, 0x2f, 0x3b, 0x24, 0x2d, 0x2b, 0x33, 0x16,
    0x35, 0x27, 0x21, 0x1e, 0x18, 0x12, 0x0c, 0x05, 0x3f, 0x37, 0x30, 0x1b,
    0x3c, 0x29, 0x25, 0x10, 0x2e, 0x23, 0x2c, 0x15, 0x34, 0x20, 0x17, 0x0b,
    0x36, 0x1a, 0x28, 0x0f, 0x22, 0x14, 0x1f, 0x0a, 0x19, 0x0e, 0x13, 0x09,
    0x0d, 0x08, 0x07, 0x06]

end BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeData
