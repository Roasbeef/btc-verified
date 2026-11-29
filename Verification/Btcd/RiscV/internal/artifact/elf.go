// Package artifact authenticates the pinned btcd executable and its symbols.
package artifact

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"io"
	"log"
	"os"
)

// Authenticate the executable before mapping anything. The digest pins the
// linked addresses as well as the instruction bytes. The symbol digests
// identify the components this fixture actually maps.
const ELFDigest = "58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5"

// Image holds the file-backed bytes at their linked address.
type Image struct {
	Address uint64
	Bytes   []byte
}

// Artifact is the authenticated ELF and its static symbol table.
type Artifact struct {
	file    *elf.File
	symbols []elf.Symbol
}

const (
	MapAssignName       = "runtime.mapassign"
	MapAssignDigest     = "3e0a6a0c9e8889c6d73f19c8a67bd066f089cf74eaa8a8ec7d17a1f73fc87a21"
	Equal8Name          = "runtime.memequal8"
	Equal8Digest        = "dcb0ecb240b884afed99a5c90e651cdda7e445bfed6026f3b68895f777997947"
	scriptPackage       = "github.com/btcsuite/btcd/txscript/v2."
	SuccessScanName     = scriptPackage + "ScriptHasOpSuccess"
	SuccessScanDigest   = "ab5d31b97d427aa2f897adc2b607c6bfaa061e83dfb3bfafda82af29cdcb1f73"
	TokenizerName       = scriptPackage + "(*ScriptTokenizer).Next"
	TokenizerDigest     = "9f313228062c85d4baabb0f05955e4c47c0d5f1f554becd4a712274297d4b62c"
	ReserveName         = "gcWriteBarrier"
	ReserveDigest       = "36f56ada4f8efa773a48b6dcab003a8585f269f3053905b31e6e5c3ccc4508a9"
	FinalityName        = "github.com/btcsuite/btcd/blockchain.IsFinalizedTransaction"
	FinalityDigest      = "e05e6856d27b7b0ce59c4f06b2e837bf01282e8503d7b6aa17aab9db4fea4e9e"
	CodeSeparatorName   = scriptPackage + "opcodeCodeSeparator"
	CodeSeparatorDigest = "aee711dfcaf15e9d4d49f8e6e357d4a453619c47eb8a9c6698c84f4d3304232e"
	OpcodeTableName     = scriptPackage + "opcodeArray"
	OpcodeTableDigest   = "d4022dfa79a5d8ba317490763b832584f1c14d0dca01338d62107793950f6297"
	TrampolineName      = "runtime.gcWriteBarrier3-tramp1"
	TrampolineDigest    = "085c14779bc2d84a7f2699d19e7417ed954fa2d3664e22815ea5a62d49456132"
	ThreeName           = "runtime.gcWriteBarrier3"
	ThreeDigest         = "9c399b3707c9bc3b0e3887ddb3bd5fb6365da6ee0f66573a7c3aed6188afedea"
	FlushThunkName      = "runtime.wbBufFlush.abi0"
	FlushThunkDigest    = "21625027369b45de70938c267f1f7943c129fc162d7a78c8e72157320df863b1"
	FlushName           = "runtime.wbBufFlush"
	FlushDigest         = "b3faf0526781f2e1d53d0d0ad3b4dd31287468f217463e3aced683ac29282ffb"
	SystemStackName     = "runtime.systemstack.abi0"
	SystemStackDigest   = "6b09468f07ae4ced2c112a7d19112394c1c3c592182e4a84859fe64e3712d48d"
	FlushCallbackName   = "runtime.wbBufFlush.func1"
	FlushCallbackDigest = "c0c28fa98bde31e1d5c463c68e1bae5cf362bbaed84413c2b62dce52cfda5b90"
	FlushDescriptor     = 0x661530
	GoSaveName          = "gosave_systemstack_switch"
	GoSaveDigest        = "aa7b5812e0b27596a4852ac480919bbe4677f961a6a64c926c954e6a23214724"
	SaveGName           = "runtime.save_g.abi0"
	SaveGDigest         = "11297dbe45186deedd038ae2c5d50355a413b50840ffe1201f495eab7d2ccf7f"
	Hash8Name           = "runtime.memhash8"
	Hash8Digest         = "e6b5d666ba0a5ab06f3018b90a4557b9b38dab760efff776246d5043a852eeb3"
	HashThunkName       = "runtime.memhash"
	HashThunkDigest     = "1caccf0f3d8f982fd2fd05e28b9290adb0d0a4e269d0fa73ba2f228d1d7acf8e"
	HashFallbackName    = "runtime.memhashFallback"
	HashFallbackDigest  = "28867f88f35fc84b3c3e1bc6c20cdbf3ce71772e00afb83aa0468bde1ee2335d"
	stackMarkerName     = "runtime.systemstack_switch.abi0"
	stackMarkerDigest   = "e5743d03da3ce9d8b6f9597d6378a754666c3951962b80be34b199c6e2ab6ca4"
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func require(ok bool, format string, args ...any) {
	if !ok {
		log.Fatalf(format, args...)
	}
}

// Read checks the whole-file digest before inspecting the ELF.
func Read(path string) *Artifact {
	body, err := os.ReadFile(path)
	check(err)
	require(fmt.Sprintf("%x", sha256.Sum256(body)) == ELFDigest, "unexpected whole-ELF SHA-256")
	file, err := elf.NewFile(bytes.NewReader(body))
	check(err)
	require(file.Class == elf.ELFCLASS64 && file.Data == elf.ELFDATA2LSB &&
		file.Type == elf.ET_EXEC && file.Machine == elf.EM_RISCV, "expected a little-endian RV64 executable")
	symbols, err := file.Symbols()
	check(err)

	return &Artifact{file, symbols}
}

// CgoFlag returns the address of the one-byte runtime flag. It lies wholly
// in the zero-filled tail of a writable load segment. A running process
// supplies the byte read by save_g at this address.
func (a *Artifact) CgoFlag() uint64 {
	return a.zeroGlobal("runtime.iscgo", 1)
}

// HashKeyAddress returns the linked address of Go's four per-process hash words.
func (a *Artifact) HashKeyAddress() uint64 {
	return a.zeroGlobal("runtime.hashkey", 32)
}

// ReadOnly returns the file-backed bytes and address of a read-only range.
func (a *Artifact) ReadOnly(address, size uint64) Image {
	segment := a.loadSegment(address, size, elf.PF_R)
	return Image{address, readSegment(segment, address-segment.Vaddr, size)}
}

// DeBruijnTable returns the linked initial contents of Go's writable trailing-zero table.
func (a *Artifact) DeBruijnTable() Image {
	return a.Symbol("internal/runtime/sys.deBruijn64tab",
		"3aff0b358edd53a613dcc3911f3c11855ce06c9f69e580da682ef03232d901b5",
		elf.STT_OBJECT, elf.PF_R|elf.PF_W)
}

// ReadOnlyWord reads a little-endian word from a file-backed read-only segment.
func (a *Artifact) ReadOnlyWord(address uint64) uint64 {
	return binary.LittleEndian.Uint64(a.ReadOnly(address, 8).Bytes)
}

// zeroGlobal checks both the named BSS object and its loader mapping.
func (a *Artifact) zeroGlobal(name string, size uint64) uint64 {
	for _, symbol := range a.symbols {
		if symbol.Name != name {
			continue
		}
		section := a.file.Sections[symbol.Section]
		require(elf.ST_TYPE(symbol.Info) == elf.STT_OBJECT && symbol.Size == size &&
			section.Type == elf.SHT_NOBITS && section.Flags&(elf.SHF_ALLOC|elf.SHF_WRITE) == elf.SHF_ALLOC|elf.SHF_WRITE &&
			size <= section.Size && symbol.Value >= section.Addr && symbol.Value-section.Addr <= section.Size-size, "incorrect section for %s", name)
		for _, segment := range a.file.Progs {
			if segment.Type == elf.PT_LOAD && segment.Flags == elf.PF_R|elf.PF_W && symbol.Value >= segment.Vaddr {
				offset := symbol.Value - segment.Vaddr
				if segment.Filesz <= offset && size <= segment.Memsz && offset <= segment.Memsz-size {
					return symbol.Value
				}
			}
		}
		break
	}
	log.Fatalf("%s is outside the writable zero-filled region", name)
	return 0
}

// Symbol checks the symbol type, mapping, and digest before returning its bytes.
func (a *Artifact) Symbol(name, digest string, kind elf.SymType, flags elf.ProgFlag) Image {
	file := a.file
	var found []elf.Symbol
	for _, symbol := range a.symbols {
		if symbol.Name == name && elf.ST_TYPE(symbol.Info) == kind {
			found = append(found, symbol)
		}
	}
	require(len(found) == 1, "%s: expected exactly one matching symbol", name)
	symbol := found[0]
	require(symbol.Size > 0 && int(symbol.Section) < len(file.Sections), "%s: invalid symbol", name)
	section := file.Sections[symbol.Section]

	// Both the section table and the load map must identify the same
	// file-backed bytes. Unicorn uses the program's virtual address.
	end := symbol.Value + symbol.Size
	require(section.Flags&elf.SHF_ALLOC != 0 &&
		(section.Flags&elf.SHF_EXECINSTR != 0) == (flags&elf.PF_X != 0) &&
		section.Type != elf.SHT_NOBITS && section.Addr <= symbol.Value &&
		end <= section.Addr+section.Size, "%s: invalid symbol section", name)
	segment := a.loadSegment(symbol.Value, symbol.Size, flags)
	offset := symbol.Value - segment.Vaddr
	require(segment.Off+offset == section.Offset+symbol.Value-section.Addr,
		"%s: section and load segment disagree", name)
	instructions := readSegment(segment, offset, symbol.Size)
	require(fmt.Sprintf("%x", sha256.Sum256(instructions)) == digest, "%s: unexpected symbol SHA-256", name)
	return Image{symbol.Value, instructions}
}

// Code extracts a function from the read-execute load segment.
func (a *Artifact) Code(name, digest string) Image {
	return a.Symbol(name, digest, elf.STT_FUNC, elf.PF_R|elf.PF_X)
}

func (a *Artifact) loadSegment(address, size uint64, flags elf.ProgFlag) *elf.Prog {
	var segments []*elf.Prog
	for _, program := range a.file.Progs {
		if program.Type == elf.PT_LOAD && program.Flags == flags &&
			program.Vaddr <= address && size <= program.Filesz &&
			address-program.Vaddr <= program.Filesz-size {
			segments = append(segments, program)
		}
	}
	require(len(segments) == 1, "%#x: expected one file-backed load segment", address)
	return segments[0]
}

func readSegment(segment *elf.Prog, offset, size uint64) []byte {
	body := make([]byte, size)
	_, err := io.ReadFull(io.NewSectionReader(segment, int64(offset), int64(size)), body)
	check(err)
	return body
}
