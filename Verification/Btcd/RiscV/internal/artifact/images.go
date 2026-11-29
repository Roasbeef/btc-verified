package artifact

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

const namespace = "BtcVerified.Impl.Btcd.RiscV"

// Root locates the proof tree above the current directory. In particular,
// go -C Verification/Btcd/RiscV run starts inside the fixture module.
func Root() string {
	dir, err := os.Getwd()
	check(err)
	for {
		if info, err := os.Stat(filepath.Join(dir, "lakefile.lean")); err == nil && !info.IsDir() {
			return dir
		}
		parent := filepath.Dir(dir)
		require(parent != dir, "could not find the btc-verified repository root")
		dir = parent
	}
}

// CheckImages binds the linked code and opcode data to the committed Lean
// sources. With write enabled, it regenerates those files from the pinned ELF.
func CheckImages(root, path string, write bool) {
	a := Read(path)
	target := filepath.Join(root, "BtcVerified", "Impl", "Btcd", "RiscV")
	for _, symbol := range []struct {
		name, digest, file, suffix, title string
	}{
		{FinalityName, FinalityDigest, "Image.lean", "", "Linked btcd finality image"},
		{CodeSeparatorName, CodeSeparatorDigest, "CodeSeparatorImage.lean", ".CodeSeparator", "Linked OP_CODESEPARATOR handler"},
		{FlushThunkName, FlushThunkDigest, "BarrierFlushThunkImage.lean", ".WriteBarrier.FlushThunk", "Go flush ABI thunk"},
		{FlushName, FlushDigest, "BarrierFlushImage.lean", ".WriteBarrier.Flush", "Go write-barrier flush"},
		{FlushCallbackName, FlushCallbackDigest, "FlushCallbackImage.lean", ".WriteBarrier.Callback", "Go write-barrier flush callback"},
		{"runtime.wbBufFlush1", "abc8cfdfc65ab0620820a202398f4222bedbf17e786c89f44afbb120771c0e3c", "FlushWorkImage.lean", ".WriteBarrier.Work", "Go write-barrier buffer processor"},
		{SystemStackName, SystemStackDigest, "SystemStackImage.lean", ".SystemStack", SystemStackName},
		{GoSaveName, GoSaveDigest, "SystemStackSaveImage.lean", ".SystemStack.Save", GoSaveName},
		{SaveGName, SaveGDigest, "SaveGImage.lean", ".SystemStack.SaveG", SaveGName},
		{SuccessScanName, SuccessScanDigest, "SuccessScanImage.lean", ".SuccessScan", "Linked Tapscript success scanner"},
		{scriptPackage + "MakeScriptTokenizer", "c8162cff916fb1cd6f1cdf1ced65a071d58f7bd8bddff4fd7a4dfc8ab84f20f5", "SuccessTokenizerImage.lean", ".SuccessScan.Constructor", "Linked Go tokenizer constructor"},
		{"runtime.mapaccess2-tramp1", "83b442ffed489398e437fba64c19e1ec5ffd646285a7f3381454adbbc5989696", "SuccessMapThunkImage.lean", ".SuccessScan.MapThunk", "Linked Go map lookup trampoline"},
		{"runtime.mapaccess2", "7a4a87957f53f4889b30b3910acbbb5382bd2ad9d618c305c1a2d25b6c5bf6a5", "SuccessMapLookupImage.lean", ".SuccessScan.MapLookup", "Linked Go map lookup"},
		{HashFallbackName, HashFallbackDigest, "SuccessHashFallbackImage.lean", ".SuccessScan.ByteHash", "Linked Go fallback map hash"},
		{Hash8Name, Hash8Digest, "SuccessHash8Image.lean", ".SuccessScan.Hash8", "Linked Go one-byte map hash wrapper"},
		{MapAssignName, MapAssignDigest, "SuccessMapAssignImage.lean", ".SuccessScan.MapAssign", "Linked Go map insertion"},
		{"internal/runtime/maps.typedmemmove", "c6c58659c763d1073c76feda332ff576bbfaf2b95780b9471ab12d3314c3673e", "SuccessTypedCopyImage.lean", ".SuccessScan.TypedCopy", "Linked Go map typed-copy wrapper"},
		{"runtime.typedmemmove", "1a86e39ec93cc824d94d03f7de08530fdc0fad5a998a4f685b33fc00ec2a5081", "SuccessRuntimeTypedCopyImage.lean", ".SuccessScan.RuntimeTypedCopy", "Linked Go typed-copy implementation"},
		{"runtime.memmove", "eb12a2bbfdb84c308645d95943b4959c8e8c3fe974b893f7ece4862b49480ebe", "SuccessMemmoveImage.lean", ".SuccessScan.Memmove", "Linked Go byte-copy implementation"},
		{Equal8Name, Equal8Digest, "SuccessEqual8Image.lean", ".SuccessScan.Equal8", "Linked Go one-byte key equality"},
		{HashThunkName, HashThunkDigest, "SuccessHashThunkImage.lean", ".SuccessScan.HashThunk", "Linked Go map hash trampoline"},
		{scriptPackage + "map.init.2", "f3e189dd9878b6f2601269187e50846478df7a651b3d21fa255611eac6cffc21", "SuccessMapInitImage.lean", ".SuccessScan.MapInit", "Linked initialization of the Tapscript success opcode map"},
		{"runtime.mapassign-tramp1", "82ba07c107fcec0014d736a0d57fc49b5d7f763a565e9d8be668d62d75df10a4", "SuccessAssignThunkImage.lean", ".SuccessScan.AssignThunk", "Linked Go map insertion trampoline"},
		{TokenizerName, TokenizerDigest, "TokenizerImage.lean", ".Tokenizer", "Linked btcd Script tokenizer"},
		{TrampolineName, TrampolineDigest, "BarrierTrampolineImage.lean", ".WriteBarrier.Trampoline", TrampolineName},
		{ThreeName, ThreeDigest, "BarrierThreeImage.lean", ".WriteBarrier.Three", ThreeName},
		{ReserveName, ReserveDigest, "BarrierReserveImage.lean", ".WriteBarrier.Reserve", ReserveName},
	} {
		code := a.Code(symbol.name, symbol.digest)
		if symbol.name == CodeSeparatorName {
			a.checkOpcodeTable(target, code.Address, write)
		}
		checkFile(filepath.Join(target, symbol.file), renderImage(code, namespace+symbol.suffix, symbol.title), write)
		fmt.Printf("Verified %s at %#x, %d bytes in ELF %s.\n", symbol.name, code.Address, len(code.Bytes), ELFDigest)
	}
	a.checkFlushTargets(target, write)
	a.checkStackGlobals(target, write)
	a.checkSuccessMap(target, write)
	a.checkSuccessKeys(target, write)
}

// The map initializer passes addresses in this anonymous read-only literal
// to mapassign. Lean checks the instructions that compute each address.
func (a *Artifact) checkSuccessKeys(dir string, write bool) {
	const base, size = 0x670cb0, 87
	keys := a.ReadOnly(base, size).Bytes
	require(fmt.Sprintf("%x", sha256.Sum256(keys)) == "32f2178a0d4d2601e050cb6e610dab0ffd6c510d66c7b4c8e6d9f4c6104338df",
		"unexpected successOpcodes initializer literal")
	source := fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Tapscript opcode keys in the linked package initializer

  These bytes come from the file-backed read-only load segment. The Go
  initializer visits the key addresses in increasing order.
-/

namespace %s.SuccessScan.MapKeys

/-- Address of the first byte in the key literal. -/
def entry : Word := %#x

/-- All 87 bytes in the linked initializer's literal. -/
def bytes : Array (BitVec 8) := #[
    %s]

end %s.SuccessScan.MapKeys
`, namespace, base, byteRows(keys), namespace)
	checkFile(filepath.Join(dir, "SuccessMapKeysImage.lean"), source, write)
}

// Bind the scanner's global map slot and the lookup routine reached by its trampoline.
func (a *Artifact) checkSuccessMap(dir string, write bool) {
	slot := a.zeroGlobal(scriptPackage+"successOpcodes", 8)
	key := a.HashKeyAddress()
	// The scanner passes this type address to mapaccess2. Offset 72 is
	// the function value that the linked map lookup invokes to hash a key.
	const typeAddr, constantAddr = 0x4c9920, 0x664948
	a.checkProbeData(dir, typeAddr, write)
	descriptor := a.ReadOnlyWord(typeAddr + 72)
	target := a.Code(Hash8Name, Hash8Digest)
	assign := a.Code(MapAssignName, MapAssignDigest)
	require(a.ReadOnlyWord(descriptor) == target.Address, "unexpected one-byte Go map hasher")
	source := fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.SuccessMapLookupImage

/-!
  # Linked addresses used by the success-opcode map lookup

  The ELF loader zero-fills the global map slot. The scanner reads its live
  value after package initialization and calls the linked runtime lookup.
-/

namespace %s.SuccessScan

/-- Address of the txscript package's successOpcodes map variable. -/
def mapSlot : Word := %#x

/-- Entry of the Go runtime routine that returns the map membership Boolean. -/
abbrev mapEntry := MapLookup.entry

/-- Linked runtime.mapassign entry used by the package initializer. -/
def assignEntry : Word := %#x

/-- Linked type descriptor passed by the scanner to the runtime. -/
def mapType : Word := %#x

/-- Read-only function descriptor from the map type's hasher field. -/
def hashDescriptor : Word := %#x

/-- Address of the runtime's four-word per-process hash key. -/
def hashKey : Word := %#x

/-- Address of the read-only multiplicative mixing constant. -/
def hashConstantAddr : Word := %#x

/-- The eight-byte little-endian mixing constant in the authenticated ELF. -/
def hashConstant : Word := %#x

end %s.SuccessScan
`, namespace, slot, assign.Address, typeAddr, descriptor, key, constantAddr, a.ReadOnlyWord(constantAddr), namespace)
	checkFile(filepath.Join(dir, "SuccessMapTargets.lean"), source, write)
}

// The runtime saves a PC inside its stack marker and reads the live iscgo byte.
func (a *Artifact) checkStackGlobals(dir string, write bool) {
	marker := a.Code(stackMarkerName, stackMarkerDigest)
	source := fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked Go stack-switch globals

  The marker symbol belongs to executable text. The ELF loader initially
  zero-fills the runtime cgo flag in a writable segment.
-/

namespace %s.SystemStack

/-- Entry of the stack marker the Go runtime uses for unwinding. -/
def marker : Word := %#x

/-- Address of the one-byte cgo flag read from live process memory. -/
def cgoFlag : Word := %#x

end %s.SystemStack
`, namespace, marker.Address, a.CgoFlag(), namespace)
	checkFile(filepath.Join(dir, "SystemStackGlobals.lean"), source, write)
}

// FlushClosure returns the read-only function descriptor and authenticates the
// code symbol it names. The emulator maps these same eight bytes in guest RAM.
func (a *Artifact) FlushClosure() (Image, uint64) {
	callback := a.Code(FlushCallbackName, FlushCallbackDigest)
	segment := a.loadSegment(FlushDescriptor, 8, elf.PF_R)
	body := readSegment(segment, FlushDescriptor-segment.Vaddr, 8)
	require(binary.LittleEndian.Uint64(body) == callback.Address, "flush descriptor does not refer to %s", FlushCallbackName)
	return Image{Address: FlushDescriptor, Bytes: body}, callback.Address
}

// The normal flush passes a Go function value on its stack. Bind the addresses
// of this argument, its target and the call to the Lean declarations.
func (a *Artifact) checkFlushTargets(dir string, write bool) {
	stack := a.Code(SystemStackName, SystemStackDigest)
	descriptor, target := a.FlushClosure()
	source := fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked targets of the normal Go buffer flush

  Generated from the authenticated ELF symbols and read-only closure descriptor.
-/

namespace %s.WriteBarrier.Flush

/-- Address of the function value passed on the caller's stack. -/
def callbackDescriptor : Word := %#x

/-- Program counter stored in the linked descriptor's first word. -/
def callbackEntry : Word := %#x

/-- Entry of the ABI routine that calls the closure on the system stack. -/
def systemStackEntry : Word := %#x

end %s.WriteBarrier.Flush
`, namespace, descriptor.Address, target, stack.Address, namespace)
	checkFile(filepath.Join(dir, "FlushTargets.lean"), source, write)
	fmt.Printf("Verified systemstack at %#x and flush descriptor %#x -> %#x.\n",
		stack.Address, descriptor.Address, target)
}

func checkFile(path, source string, write bool) {
	expected := []byte(source)
	if write {
		check(os.WriteFile(path, expected, 0o644))
		return
	}
	actual, err := os.ReadFile(path)
	check(err)
	require(bytes.Equal(actual, expected), "pinned ELF and %s differ", filepath.Base(path))
}

// The opcode array contains fixed-size Go records. Check every opcode and
// width against the encoding rules, then resolve the CODESEPARATOR function
// descriptor through the read-only load segment and check its target.
func (a *Artifact) checkOpcodeTable(dir string, separator uint64, write bool) {
	const recordSize = 40
	table := a.Symbol(OpcodeTableName, OpcodeTableDigest, elf.STT_OBJECT, elf.PF_R|elf.PF_W)
	require(len(table.Bytes) == 256*recordSize, "unexpected Go opcode record count or size")
	widths := make([]string, 0, 256)
	for op := range 256 {
		record := table.Bytes[op*recordSize : (op+1)*recordSize]
		length := int64(binary.LittleEndian.Uint64(record[24:]))
		expected := int64(1)
		switch {
		case op <= 75:
			expected = int64(op + 1)
		case op <= 78:
			expected = -1 << (op - 76)
		}
		require(record[0] == byte(op) && length == expected, "incorrect opcode or length at table index %#x", op)
		width := strconv.FormatInt(length, 10)
		if length < 0 {
			width = "(" + width + ")"
		}
		widths = append(widths, width)
	}

	descriptor := binary.LittleEndian.Uint64(table.Bytes[0xab*recordSize+32:])
	segment := a.loadSegment(descriptor, 8, elf.PF_R)
	target := binary.LittleEndian.Uint64(readSegment(segment, descriptor-segment.Vaddr, 8))
	require(target == separator, "opcode 0xab does not refer to the proved function")
	checkFile(filepath.Join(dir, "OpcodeTableImage.lean"), renderOpcodeTable(table.Address, widths), write)
	fmt.Printf("Verified 256 linked opcode lengths at %#x; 0xab targets %#x.\n", table.Address, target)
}

// Lay out both generated arrays in fixed-width rows for review by address
// and byte index. The committed source is compared byte for byte.
func rows(values []string, columns int) string {
	var lines []string
	for start := 0; start < len(values); start += columns {
		end := min(start+columns, len(values))
		lines = append(lines, strings.Join(values[start:end], ", "))
	}
	return strings.Join(lines, ",\n    ")
}

func byteRows(data []byte) string {
	parcels := make([]string, 0, len(data))
	for _, b := range data {
		parcels = append(parcels, fmt.Sprintf("0x%02x", b))
	}
	return rows(parcels, 12)
}

func renderImage(code Image, scope, title string) string {
	return fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # %s

  Generated by Verification/Btcd/RiscV/artifact/main.go from the ELF symbol and
  its executable load segment. The bytes are in increasing address order.
-/

namespace %s

/-- Virtual entry address of the linked Go function. -/
def entry : Word := %#x

/-- All file-backed bytes of the linked symbol, including compressed instructions. -/
def image : Array (BitVec 8) := #[
    %s]

end %s
`, title, scope, code.Address, byteRows(code.Bytes), scope)
}

func renderOpcodeTable(address uint64, widths []string) string {
	return fmt.Sprintf(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked btcd opcode lengths

  Generated from each record's eight little-endian length bytes in the
  authenticated ELF data segment by Verification/Btcd/RiscV/artifact/main.go.
-/

namespace BtcVerified.Impl.Btcd.RiscV.OpcodeTable

/-- Address of the first Go opcode record in the pinned ELF. -/
def base : Word := %#x

/-- The 256 machine words loaded from record offset 24, in opcode order. -/
def widths : Array Word := #[
    %s]

end BtcVerified.Impl.Btcd.RiscV.OpcodeTable
`, address, rows(widths, 16))
}

// checkProbeData reads the scanner's map layout, equality function value and
// scalar literals at the addresses loaded by the lookup instructions.
func (a *Artifact) checkProbeData(dir string, mapType uint64, write bool) {
	keyType := a.ReadOnlyWord(mapType + 48)
	equal := a.ReadOnlyWord(keyType + 24)
	require(a.ReadOnlyWord(equal) == a.Code(Equal8Name, Equal8Digest).Address,
		"unexpected equality function for successOpcodes")
	table := a.DeBruijnTable()
	var out strings.Builder
	out.WriteString(`import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked data for probing the success-opcode map

  The type fields, descriptors and scalar constants come from the read-only
  load segment. The trailing-zero table has initial contents in writable data.
-/

namespace BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeData
`)
	word := func(name, doc string, value uint64) {
		fmt.Fprintf(&out, "\n/-- %s -/\ndef %s : Word := %#x\n", doc, name, value)
	}
	word("keyType", "Type descriptor of the byte keys.", keyType)
	word("equalDescriptor", "Function value used to compare two byte keys.", equal)
	word("groupSize", "Byte stride between successive groups.", a.ReadOnlyWord(mapType+80))
	word("slotSize", "Byte stride between successive slots.", a.ReadOnlyWord(mapType+88))
	word("elemOffset", "Offset of the element from its slot base.", a.ReadOnlyWord(mapType+96))
	word("typeFlags", "Map type flags read as an unsigned 32-bit word.", uint64(binary.LittleEndian.Uint32(a.ReadOnly(mapType+104, 4).Bytes)))
	for _, literal := range []struct {
		name, doc string
		address   uint64
	}{
		{"ones", "Word with one in each byte.", 0x664e28},
		{"negOnes", "Two's complement of the repeated one bytes.", 0x664eb8},
		{"highBits", "High bit of each control byte.", 0x6646a0},
		{"deBruijn", "Multiplier for identifying the least set bit.", 0x664920},
	} {
		word(literal.name+"Addr", "Address of the "+literal.name+" literal.", literal.address)
		word(literal.name, literal.doc, a.ReadOnlyWord(literal.address))
	}
	word("tableAddr", "Linked address of Go's trailing-zero lookup table.", table.Address)
	word("zeroVal", "Address of Go's zero value returned on a lookup miss.", a.zeroGlobal("runtime.zeroVal", 1024))
	fmt.Fprintf(&out, "\n/-- Initial contents of the writable trailing-zero lookup table. -/\ndef table : Array (BitVec 8) := #[\n    %s]\n", byteRows(table.Bytes))
	out.WriteString("\nend BtcVerified.Impl.Btcd.RiscV.SuccessScan.ProbeData\n")
	checkFile(filepath.Join(dir, "SuccessProbeData.lean"), out.String(), write)
}
