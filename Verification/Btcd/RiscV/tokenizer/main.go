// Command tokenizer checks stopping, ordinal updates, and linked opcode
// width selection in ScriptTokenizer.Next.
package main

import (
	"bytes"
	"debug/elf"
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
	goroutine  = 0x101000
	token      = 0x102000
	stack      = 0x103800
	returnPC   = 0x400002
	frame      = stack - 168
	scriptData = goroutine + 256
	tableSlot  = 0xaf75a0

	lookupOffset     = 78
	oneByteOffset    = 136
	otherWidthOffset = 206
)

type fixture struct {
	offset  int32
	length  uint64
	err     uint64
	ordinal uint32
}

type selection struct {
	branch uint64
	record uint64
	width  uint64
}

func run(image artifact.Image, test fixture, script []byte, table artifact.Image) selection {
	vm := unicorn.New()
	defer vm.Close()
	vm.MapBytes(image.Address, image.Bytes)
	vm.Map(goroutine, 3*4096)
	vm.Map(returnPC&^4095, 4096)
	var regs [32]uint64
	for i := range regs {
		regs[i] = uint64(i)
	}
	regs[1], regs[2], regs[10], regs[27] = returnPC, stack, token, goroutine
	vm.SetRegs(regs)

	// Set the stack guard, script slice length, cursor, opcode ordinal,
	// and sticky error word before entering Next.
	put64 := func(address, value uint64) {
		var data [8]byte
		binary.LittleEndian.PutUint64(data[:], value)
		vm.Write(address, data[:])
	}
	put64(goroutine+16, stack-1024)
	put64(token+8, test.length)
	put64(token+28, uint64(uint32(test.offset))|uint64(test.ordinal)<<32)
	put64(token+72, test.err)

	var got unicorn.Observation
	if script == nil {
		got = vm.Run(image.Address, returnPC, 0, image.Address+lookupOffset, 60)
	} else {
		// The linked load first resolves the table pointer from tableSlot.
		// Stop at either width block before it starts to consume the token.
		vm.MapBytes(table.Address, table.Bytes)
		var pointer [8]byte
		binary.LittleEndian.PutUint64(pointer[:], table.Address)
		vm.MapBytes(tableSlot, pointer[:])
		put64(token, scriptData)
		vm.Write(scriptData, script)
		got = vm.Run(image.Address, returnPC, 0, image.Address+oneByteOffset, 60,
			image.Address+otherWidthOffset)
	}
	active := got.PC != returnPC
	var selected selection
	if active {
		selected.branch = got.PC - image.Address
	}
	switch {
	case !active:
	case script == nil && selected.branch == lookupOffset:
	case script != nil && (selected.branch == oneByteOffset || selected.branch == otherWidthOffset):
	default:
		log.Fatalf("unexpected tokenizer PC %#x", got.PC)
	}

	// Both paths spill the return address twice. Only the active path
	// increments the ordinal, using uint32 wraparound on the first token.
	spill := unicorn.Store{Address: frame, Size: 8, Value: returnPC}
	wantWrites := []unicorn.Store{spill, spill}
	if active {
		wantWrites = append(wantWrites, unicorn.Store{Address: token + 32, Size: 4, Value: uint64(test.ordinal + 1)})
		regs[2] = frame
	} else {
		regs[10] = 0
	}
	if !slices.Equal(got.Writes, wantWrites) {
		log.Fatalf("tokenizer writes %v, want %v", got.Writes, wantWrites)
	}

	scratch := [32]bool{5: true, 6: true, 7: true}
	if script != nil && active {
		selected.record, selected.width = got.Regs[5], got.Regs[12]
		scratch = [32]bool{5: true, 12: true}
		offset := uint64(int64(test.offset))
		regs[6], regs[7], regs[8], regs[9] = offset, test.length, offset, scriptData
		regs[13] = selected.width - 1
	}
	for i, want := range regs {
		if !scratch[i] && got.Regs[i] != want {
			log.Fatalf("x%d is %#x, want %#x", i, got.Regs[i], want)
		}
	}
	return selected
}

func withInstruction(image artifact.Image, offset int, original, replacement uint32) artifact.Image {
	if binary.LittleEndian.Uint32(image.Bytes[offset:]) != original {
		log.Fatalf("unexpected original tokenizer instruction at +%d", offset)
	}
	image.Bytes = bytes.Clone(image.Bytes)
	binary.LittleEndian.PutUint32(image.Bytes[offset:], replacement)
	return image
}

// opcodeWidth is the source-level rule. Fixed-length pushes include the
// opcode itself. The negative widths identify length-prefix sizes.
func opcodeWidth(op int) int64 {
	switch {
	case op <= 75:
		return int64(op + 1)
	case op <= 78:
		return -(1 << (op - 76))
	default:
		return 1
	}
}

func main() {
	log.SetFlags(0)
	flag.Parse()
	if flag.NArg() != 1 {
		log.Fatal("usage: tokenizer <pinned-btcd-elf>")
	}
	binary := artifact.Read(flag.Arg(0))
	image := binary.Code(artifact.TokenizerName, artifact.TokenizerDigest)

	// Include first and subsequent tokens, EOF, a cursor past EOF,
	// and a sticky error.
	cases := []struct {
		fixture
		active bool
	}{
		{fixture{0, 1, 0, math.MaxUint32}, true},
		{fixture{3, 4, 0, 0}, true},
		{fixture{4, 4, 0, 1}, false},
		{fixture{0, 0, 0, math.MaxUint32}, false},
		{fixture{5, 4, 0, 1}, false},
		{fixture{0, 4, 1, 7}, false},
	}
	for _, test := range cases {
		got := run(image, test.fixture, nil, artifact.Image{})
		if (got.branch == lookupOffset) != test.active {
			log.Fatalf("tokenizer fixture %+v selected branch +%d", test, got.branch)
		}
	}
	// Reversing the comparison accepts equality at EOF.
	mutant := withInstruction(image, 52, 0x0062c863, 0x00535863)
	if run(mutant, fixture{4, 4, 0, 1}, nil, artifact.Image{}).branch != lookupOffset {
		log.Fatal("mutant did not advance at end of script")
	}
	fmt.Println("Six tokenizer cases passed. The mutant advanced the opcode counter at EOF.")

	table := binary.Symbol(artifact.OpcodeTableName, artifact.OpcodeTableDigest,
		elf.STT_OBJECT, elf.PF_R|elf.PF_W)
	trampoline := binary.Code("runtime.gcWriteBarrier2-tramp1",
		"6e4e8c1d1b48c9bf22c3dbc716288d56151a08341077d8b434a4dccaa748f2eb")
	runDirectPushCheckpoint(image, table, trampoline)
	fmt.Println("The bounded 02 aa bb direct push reached both barrier successors; the disabled path published its record and payload slice, then returned true.")
	for op := range 256 {
		// One prior two-byte push ends at offset three with ordinal zero.
		script := []byte{2, 0xaa, 0xbb, byte(op)}
		got := run(image, fixture{3, uint64(len(script)), 0, 0}, script, table)
		width := opcodeWidth(op)
		want := selection{otherWidthOffset, table.Address + 40*uint64(op), uint64(width)}
		if width == 1 {
			want.branch = oneByteOffset
		}
		if got != want {
			log.Fatalf("opcode %#x: got %+v, want %+v", op, got, want)
		}
	}

	// Shorten the record stride so that OP_CODESEPARATOR reads a
	// different width and takes the other branch.
	mutant = withInstruction(image, 114, 0x02800693, 0x02000693)
	got := run(mutant, fixture{0, 1, 0, math.MaxUint32}, []byte{0xab}, table)
	if got.record != table.Address+32*0xab || got.branch != otherWidthOffset || got.width == 1 {
		log.Fatalf("mutated record stride selected %+v", got)
	}
	fmt.Println("All 256 opcode lookups passed. A stride of 32 sent OP_CODESEPARATOR to +206.")
}
