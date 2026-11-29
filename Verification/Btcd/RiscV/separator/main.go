// Command separator checks the linked OP_CODESEPARATOR handler.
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
	engine   = 0x102000
	context  = 0x103000
	returnPC = 0x400002
)

type positions struct {
	byteAfter uint64
	ordinal   uint32
}

func run(image artifact.Image, input positions, tap bool) positions {
	vm := unicorn.New()
	defer vm.Close()
	vm.MapBytes(image.Address, image.Bytes)
	vm.Map(engine, 4096)
	vm.Map(context, 4096)
	vm.Map(returnPC&^4095, 4096)

	var regs [32]uint64
	for i := range regs {
		regs[i] = uint64(i)
	}
	regs[1], regs[14] = returnPC, engine
	vm.SetRegs(regs)

	// The engine keeps the byte position and opcode ordinal together.
	// A nonzero context pointer selects the separate tapscript field.
	var data [8]byte
	binary.LittleEndian.PutUint32(data[:4], uint32(input.byteAfter))
	binary.LittleEndian.PutUint32(data[4:], input.ordinal)
	vm.Write(engine+196, data[:])
	if tap {
		binary.LittleEndian.PutUint64(data[:], context)
		vm.Write(engine+416, data[:])
	}
	binary.LittleEndian.PutUint32(data[:4], math.MaxUint32)
	vm.Write(context+24, data[:4])

	got := vm.Run(image.Address, returnPC, 0, 0, 9)
	wantWrites := []unicorn.Store{{Address: engine + 160, Size: 8}}
	if tap {
		wantWrites = append(wantWrites, unicorn.Store{Address: context + 24, Size: 4})
	}
	// Compare the write footprint here. The values are checked by reading
	// both fields, including the untouched context in the legacy case.
	if got.PC != returnPC || !slices.EqualFunc(got.Writes, wantWrites, func(a, b unicorn.Store) bool {
		return a.Address == b.Address && a.Size == b.Size
	}) {
		log.Fatalf("separator stopped at %#x with writes %v", got.PC, got.Writes)
	}
	// The nil error interface is returned as two zero words.
	regs[10], regs[11] = 0, 0
	for i, want := range regs {
		if i != 5 && i != 6 && got.Regs[i] != want {
			log.Fatalf("x%d is %#x, want %#x", i, got.Regs[i], want)
		}
	}
	return positions{
		binary.LittleEndian.Uint64(vm.Read(engine+160, 8)),
		binary.LittleEndian.Uint32(vm.Read(context+24, 4)),
	}
}

func main() {
	log.SetFlags(0)
	flag.Parse()
	if flag.NArg() != 1 {
		log.Fatal("usage: separator <pinned-btcd-elf>")
	}
	image := artifact.Read(flag.Arg(0)).Code(artifact.CodeSeparatorName, artifact.CodeSeparatorDigest)
	for _, input := range []positions{{1, 0}, {4, 1}} {
		for _, tap := range []bool{false, true} {
			want := input
			if !tap {
				want.ordinal = math.MaxUint32
			}
			if got := run(image, input, tap); got != want {
				log.Fatalf("positions for %v (tapscript=%t): got %v, want %v", input, tap, got, want)
			}
		}
	}

	// Change LW x6,200(x14) to LW x6,196(x14) so tapscript records the
	// byte position in place of the opcode ordinal.
	const loadOffset = 16
	if binary.LittleEndian.Uint32(image.Bytes[loadOffset:]) != 0x0c872303 {
		log.Fatal("missing opcode-position load")
	}
	image.Bytes = bytes.Clone(image.Bytes)
	binary.LittleEndian.PutUint32(image.Bytes[loadOffset:], 0x0c472303)
	if got := run(image, positions{4, 1}, true); got != (positions{4, 4}) {
		log.Fatalf("mutated separator stored %v, want {4 4}", got)
	}
	fmt.Println("Four linked handler cases passed. The mutant stored ordinal 4 instead of 1.")
}
