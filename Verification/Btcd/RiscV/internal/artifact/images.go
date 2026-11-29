package artifact

import (
	"bytes"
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

func renderImage(code Image, scope, title string) string {
	parcels := make([]string, 0, len(code.Bytes))
	for _, b := range code.Bytes {
		parcels = append(parcels, fmt.Sprintf("0x%02x", b))
	}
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
`, title, scope, code.Address, rows(parcels, 12), scope)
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
