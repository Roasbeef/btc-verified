// Command finality checks the linked btcd finality function and its memory
// frame in Unicorn.
package main

import (
	"bytes"
	"encoding/binary"
	"flag"
	"fmt"
	"log"
	"math"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const (
	lockTimeThreshold = 500_000_000
	unixToInternal    = 62_135_596_800
	wallToInternal    = 59_453_308_800
	maxSequence       = math.MaxUint32

	returnPC    = 0x400002
	memoryBase  = 0x100000
	stack       = 0x101000
	transaction = 0x102000
	message     = 0x102080
	inputArray  = 0x103000
	firstInput  = 0x108000
	inputSize   = 96
	sequenceOff = 88
	lockTimeOff = 56
	inputsOff   = 8
)

type fixture struct {
	name       string
	lockTime   uint32
	height     int32
	seconds    int64
	sequences  []uint32
	packedTime bool
}

// expected follows the source rule independently of the linked instructions.
// If the lock has not expired, all inputs must have final sequences.
func (test fixture) expected() uint64 {
	cutoff := test.seconds
	if test.lockTime < lockTimeThreshold {
		cutoff = int64(test.height)
	}
	if test.lockTime == 0 || int64(test.lockTime) < cutoff {
		return 1
	}
	for _, sequence := range test.sequences {
		if sequence != maxSequence {
			return 0
		}
	}
	return 1
}

func run(image artifact.Image, test fixture) (uint64, error) {
	vm := unicorn.New()
	defer vm.Close()
	vm.MapBytes(image.Address, image.Bytes)
	vm.Map(returnPC&^4095, 4096)
	vm.Map(memoryBase, 0x30000)

	// The btcutil.Tx points to a wire.MsgTx, whose input slice contains
	// pointers to wire.TxIn records.
	put64 := func(address, value uint64) {
		var data [8]byte
		binary.LittleEndian.PutUint64(data[:], value)
		vm.Write(address, data[:])
	}
	put32 := func(address uint64, value uint32) {
		var data [4]byte
		binary.LittleEndian.PutUint32(data[:], value)
		vm.Write(address, data[:])
	}
	put64(transaction, message)
	put32(message+lockTimeOff, test.lockTime)
	put64(message+inputsOff, inputArray)
	put64(message+inputsOff+8, uint64(len(test.sequences)))
	for i, sequence := range test.sequences {
		input := uint64(firstInput + i*inputSize)
		put64(uint64(inputArray+i*8), input)
		put32(input+sequenceOff, sequence)
	}

	// time.Time stores seconds in ext without a monotonic reading, and
	// in wall when the monotonic flag is set. The latter uses ext for
	// the monotonic reading. Both encodings carry nonzero nanoseconds.
	wall, ext := uint64(123), uint64(test.seconds)+unixToInternal
	if test.packedTime {
		wall |= 1<<63 | (ext-wallToInternal)<<30
		ext = 0xfeed1234
	}
	// Go's linked ABI passes the transaction, height, and the three words
	// of time.Time in x10 through x14. The int32 height occupies only the
	// low half of x11. Distinct initial values expose register clobbers.
	var regs [32]uint64
	for i := range regs {
		regs[i] = uint64(i)
	}
	regs[1], regs[2] = returnPC, stack
	regs[10] = transaction
	regs[11] = 0xabcd123400000000 | uint64(uint32(test.height))
	regs[12], regs[13], regs[14] = wall, ext, 0x736f6d65
	vm.SetRegs(regs)

	result := vm.Run(image.Address, returnPC, 0, 0, uint64(80+15*len(test.sequences)))
	if result.PC != returnPC {
		return 0, fmt.Errorf("stopped at PC %#x, want %#x", result.PC, returnPC)
	}
	// The sole permitted store spills the time location word. The result
	// occupies x10, and the remaining allowed register changes are scratch.
	wantStore := unicorn.Store{Address: stack + 40, Size: 8, Value: regs[14]}
	if len(result.Writes) != 1 || result.Writes[0] != wantStore {
		return 0, fmt.Errorf("memory writes %v, want [%v]", result.Writes, wantStore)
	}
	for i, want := range regs {
		switch i {
		case 5, 6, 7, 8, 9, 10, 13:
			continue
		}
		if got := result.Regs[i]; got != want {
			return 0, fmt.Errorf("preserved register x%d changed from %#x to %#x", i, want, got)
		}
	}
	return result.Regs[10], nil
}

func runChecks(image artifact.Image) (int, error) {
	nonfinal := []uint32{0}
	finalInputs := make([]uint32, 1025)
	for i := range finalInputs {
		finalInputs[i] = maxSequence
	}
	lastNonfinal := slices.Clone(finalInputs)
	lastNonfinal[len(lastNonfinal)-1] = 0
	cases := []fixture{
		{"zero lock time", 0, -1, -1, nonfinal, false},
		{"height past lock", 1, 2, 0, nonfinal, false},
		{"height equals lock", 1, 1, 0, nonfinal, false},
		{"negative height", 1, -1, 0, nonfinal, false},
		{"empty inputs", 1, 1, 0, nil, false},
		{"all inputs final", 1, 1, 0, finalInputs, false},
		{"last input nonfinal", 1, 1, 0, lastNonfinal, false},
		{"largest height lock", 499_999_999, 500_000_000, -1, nonfinal, false},
		{"time equals lock", 500_000_000, 0, 500_000_000, nonfinal, false},
		{"time past lock", 500_000_000, 0, 500_000_001, nonfinal, false},
		{"negative time", 500_000_000, 0, -1, nonfinal, false},
		{"packed time equals lock", 500_000_000, 0, 500_000_000, nonfinal, true},
		{"packed time past lock", 500_000_000, 0, 500_000_001, nonfinal, true},
		{"maximum int64 time", math.MaxUint32, 0, math.MaxInt64, nonfinal, false},
		{"minimum int64 time", math.MaxUint32, 0, math.MinInt64, nonfinal, false},
	}
	for _, test := range cases {
		got, err := run(image, test)
		if err != nil {
			return 0, fmt.Errorf("%s: %w", test.name, err)
		}
		if want := test.expected(); got != want {
			return 0, fmt.Errorf("%s returned %d, want %d", test.name, got, want)
		}
	}

	// Replacing BLT a,b with BGE b,a accepts equality.
	const branchOffset = 92
	if len(image.Bytes) < branchOffset+4 ||
		binary.LittleEndian.Uint32(image.Bytes[branchOffset:]) != 0x00734963 {
		return 0, fmt.Errorf("missing strict cutoff branch")
	}
	mutant := image
	mutant.Bytes = bytes.Clone(image.Bytes)
	binary.LittleEndian.PutUint32(mutant.Bytes[branchOffset:], 0x0063d963)
	got, err := run(mutant, fixture{"mutated equality", 1, 1, 0, nonfinal, false})
	if err != nil {
		return 0, fmt.Errorf("mutated equality: %w", err)
	}
	if got != 1 {
		return 0, fmt.Errorf("mutated comparison returned %d for cutoff equality, want 1", got)
	}
	return len(cases), nil
}

func main() {
	log.SetFlags(0)
	flag.Usage = func() {
		fmt.Fprintln(flag.CommandLine.Output(), "Usage: finality <pinned-btcd-elf>")
	}
	flag.Parse()
	if flag.NArg() != 1 {
		flag.Usage()
		log.Fatal("expected one ELF path")
	}
	binary := artifact.Read(flag.Arg(0))
	count, err := runChecks(binary.Code(artifact.FinalityName, artifact.FinalityDigest))
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("%d RV64 emulator cases passed; the cutoff mutant changed the verdict.\n", count)
}
