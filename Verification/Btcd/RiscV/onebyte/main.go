// Command onebyte replays the one-byte Script tokenizer path in the pinned
// btcd RV64 executable, including entry to Go's write-barrier flush.
//
// Start with the script 02 aa bb ab 51. The first push has left the tokenizer
// with an opcode pointer, a slice containing aa bb, and a cursor at byte 3.
// Reading ab must advance to byte 4 and replace that slice with a nil one.
// The old pointers make the write barrier observable on a real transition.
//
// Read main for the opcode and buffer cases, then replay for the registers
// and heap the Go caller supplies. The ordered store trace distinguishes a
// successful three-pointer reservation from a short buffer. On the short
// branch the runtime has saved the registers before it publishes any token
// pointers. The separate flush fixture picks up at the first flush instruction.
package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"log"
	"os"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const (
	goroutine = 0x101000
	tokenizer = 0x102000
	stack     = 0x103800
	ret       = 0x400002
	frame     = stack - 168
	script    = goroutine + 256

	machine     = 0x104000
	processor   = 0x105000
	buffer      = 0x109000
	bufferNext  = processor + 0x2550
	barrierFlag = 0xb1c310
	tableSlot   = 0xaf75a0

	spillOffset  = 68
	reloadOffset = 118
)

type scenario struct {
	opcode byte
	flag   uint64
	room   uint64
	cursor uint32
	flush  bool
}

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

// Set up the native tokenizer immediately after reading the first push. That
// leaves a pointer to the push data and an opcode record for the barrier to
// retain when the one-byte path overwrites them. Give the goroutine enough
// stack to avoid growth, and expose the synthetic M and P via Go's ABI fields.
func replay(f fixture, test scenario) {
	vm := unicorn.New()
	defer vm.Close()
	for _, im := range []artifact.Image{f.tokenizer, f.table, f.trampoline, f.three, f.reserve, f.thunk, f.flush} {
		vm.MapBytes(im.Address, im.Bytes)
	}

	entry := f.tokenizer.Address
	record := f.table.Address + 40*uint64(test.opcode)
	oldOpcode := f.table.Address + 40*2
	oldData := uint64(script + 1)
	scriptBytes := []byte{2, 0xaa, 0xbb, test.opcode, 0x51}
	scriptLength := uint64(len(scriptBytes))
	for _, field := range []struct{ address, value uint64 }{
		{tableSlot, f.table.Address}, {barrierFlag, test.flag},
		{bufferNext, buffer}, {bufferNext + 8, buffer + test.room},
		{goroutine + 16, stack - 1024}, {goroutine + 48, machine}, {machine + 208, processor},
		{tokenizer, script}, {tokenizer + 8, scriptLength}, {tokenizer + 16, scriptLength},
		{tokenizer + 40, oldOpcode}, {tokenizer + 48, oldData}, {tokenizer + 56, 2}, {tokenizer + 64, 4},
		{frame, 0}, {buffer, 0}, {ret, 0},
	} {
		vm.MapBytes(field.address, binary.LittleEndian.AppendUint64(nil, field.value))
	}
	vm.MapBytes(script, scriptBytes)
	vm.MapBytes(tokenizer+28, binary.LittleEndian.AppendUint64(nil, 3))

	regs := seededRegisters()
	regs[1], regs[2], regs[10] = ret, stack, tokenizer
	vm.SetRegs(regs)
	got := vm.Run(entry, ret, f.reserve.Address+spillOffset, f.flush.Address, 150)

	// On either path the tokenizer has committed the position and ordinal.
	// The remaining stores depend on whether the three-pointer reservation
	// succeeds before the tokenizer overwrites its opcode and data slice.
	writes := []unicorn.Store{
		{Address: frame, Size: 8, Value: ret}, {Address: frame, Size: 8, Value: ret},
		{Address: tokenizer + 32, Size: 4, Value: 1}, {Address: tokenizer + 28, Size: 4, Value: uint64(test.cursor)},
	}
	const saved = frame - 216
	if test.flag != 0 {
		writes = append(writes, unicorn.Store{Address: saved, Size: 8, Value: entry + 166}, unicorn.Store{Address: saved, Size: 8, Value: entry + 166},
			unicorn.Store{Address: saved + 192, Size: 8, Value: tokenizer}, unicorn.Store{Address: saved + 200, Size: 8, Value: 11})
	}

	wantPC := uint64(ret)
	wantNext := uint64(buffer)
	wantOpcodeAndData := [4]uint64{record, 0, 0, 0}
	if test.flush {
		// The hook at gcWriteBarrier+68 records the old endpoint before the
		// spill block writes anything. Check it separately from the actual
		// flush entry, reached after the linked call and ABI tail jump.
		regs[1], regs[2] = entry+166, saved
		regs[5], regs[6], regs[7], regs[8], regs[9] = record, oldOpcode, oldData, 3, script
		regs[10], regs[11], regs[12], regs[13] = processor, buffer+24, 1, 0
		regs[24], regs[31] = 24, buffer+test.room
		require(got.Watched && got.WatchCount == len(writes),
			"%+v: unexpected transition to gcWriteBarrier+68 after %d stores", test, got.WatchCount)
		assertRegisters(test, "gcWriteBarrier+68", got.WatchRegs, regs)

		spilled := []int{5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30}
		for i, reg := range spilled {
			writes = append(writes, unicorn.Store{Address: saved + uint64(8*(i+1)), Size: 8, Value: regs[reg]})
		}
		wantPC = f.flush.Address
		regs[1] = f.reserve.Address + reloadOffset
		wantOpcodeAndData = [4]uint64{oldOpcode, oldData, 2, 4}
	} else {
		require(!got.Watched, "%+v: reached gcWriteBarrier+68 on a return case", test)
		regs[5], regs[6], regs[7], regs[8], regs[9], regs[10] = record, 0, scriptLength, 3, script, 1
		regs[12], regs[13] = 1, 0
		if test.flag != 0 {
			wantNext += 24
			writes = append(writes, unicorn.Store{Address: bufferNext, Size: 8, Value: wantNext}, unicorn.Store{Address: buffer, Size: 8, Value: record},
				unicorn.Store{Address: buffer + 8, Size: 8, Value: oldOpcode}, unicorn.Store{Address: buffer + 16, Size: 8, Value: oldData})
			regs[6], regs[7], regs[24], regs[31] = oldOpcode, oldData, buffer, processor+0x2000
		}
		writes = append(writes, unicorn.Store{Address: tokenizer + 40, Size: 8, Value: record}, unicorn.Store{Address: tokenizer + 56, Size: 8, Value: 0},
			unicorn.Store{Address: tokenizer + 64, Size: 8, Value: 0}, unicorn.Store{Address: tokenizer + 48, Size: 8, Value: 0})
	}

	require(got.PC == wantPC, "%+v: PC %#x, want %#x", test, got.PC, wantPC)
	assertRegisters(test, "endpoint", got.Regs, regs)
	require(slices.Equal(got.Writes, writes), "%+v: stores (address, size, value)\ngot  %+x\nwant %+x", test, got.Writes, writes)
	require(bytes.Equal(vm.Read(script, len(scriptBytes)), scriptBytes), "%+v: script backing bytes changed", test)

	position := vm.Read(tokenizer+28, 8)
	require(binary.LittleEndian.Uint32(position) == test.cursor && binary.LittleEndian.Uint32(position[4:]) == 1,
		"%+v: incorrect cursor or ordinal", test)
	bounds := vm.Read(bufferNext, 16)
	require(binary.LittleEndian.Uint64(bounds) == wantNext && binary.LittleEndian.Uint64(bounds[8:]) == buffer+test.room,
		"%+v: incorrect buffer cursor or exclusive end", test)
	fields := vm.Read(tokenizer+40, 32)
	for i, want := range wantOpcodeAndData {
		require(binary.LittleEndian.Uint64(fields[8*i:]) == want, "%+v: incorrect opcode or slice word %d", test, i)
	}
}

// Seed the registers distinctly so a misplaced move or spill is visible.
func seededRegisters() [32]uint64 {
	var regs [32]uint64
	for i := range regs {
		regs[i] = uint64(i)
	}
	regs[27] = goroutine
	return regs
}

func assertRegisters(test any, point string, got, want [32]uint64) {
	for i := range got {
		require(got[i] == want[i], "%+v at %s: x%d = %#x, want %#x", test, point, i, got[i], want[i])
	}
}

func main() {
	log.SetFlags(0)
	if len(os.Args) != 2 {
		log.Fatal("usage: onebyte <pinned btcd RV64 ELF>")
	}
	f := loadFixture(os.Args[1])
	require(len(f.table.Bytes) == 256*40, "unexpected opcode table size")

	// Width one comprises OP_0 and bytes 0x4f through 0xff. Replay disabled,
	// exact-fit, and surplus-capacity barriers across the whole set. The
	// surplus case uses a flag word with a zero low byte.
	returns := 0
	for op := 0; op < 256; op++ {
		if op != 0 && op < 0x4f {
			continue
		}
		replay(f, scenario{opcode: byte(op), cursor: 4})
		replay(f, scenario{opcode: byte(op), flag: 1, room: 24, cursor: 4})
		replay(f, scenario{opcode: byte(op), flag: 0x100, room: 32, cursor: 4})
		returns += 3
	}
	replay(f, scenario{opcode: 0xab, flag: 1, room: 16, cursor: 4, flush: true})

	// Change BLTU end,candidate to BGEU candidate,end so equality flushes.
	inclusive := f
	inclusive.reserve.Bytes = bytes.Clone(f.reserve.Bytes)
	branch := inclusive.reserve.Bytes[38:]
	require(binary.LittleEndian.Uint32(branch) == 0x00bfef63, "missing unsigned buffer capacity comparison")
	binary.LittleEndian.PutUint32(branch, 0x01f5ff63)
	replay(inclusive, scenario{opcode: 0xab, flag: 1, room: 24, cursor: 4, flush: true})

	// Change C.ADDI x6,1 to the legal C.ADDI x6,2. The ordinary return still
	// publishes OP_CODESEPARATOR, but the cursor skips the following OP_1.
	skipped := f
	skipped.tokenizer.Bytes = bytes.Clone(f.tokenizer.Bytes)
	increment := skipped.tokenizer.Bytes[136:]
	require(binary.LittleEndian.Uint16(increment) == 0x0305, "missing one-byte cursor increment")
	binary.LittleEndian.PutUint16(increment, 0x0309)
	replay(skipped, scenario{opcode: 0xab, flag: 1, room: 24, cursor: 5})

	for _, dying := range []int32{0, 1, -1} {
		replayFlushBranch(f, dying)
	}
	replayFlushDiscard(f)
	replayFlushSystemstack(f, 0)
	replayFlushSystemstack(f, -1)
	replaySystemstack(f)
	replayWorkPrefix(f, 3, 0)
	replayWorkPrefix(f, 3, 1)
	replayWorkPrefix(f, 513, 0)

	fmt.Printf("%d one-byte returns passed. A short buffer reached the flush block and runtime.wbBufFlush after 23 spills.\n", returns)
	fmt.Println("The legal capacity mutation flushed an exact fit through the same entry.")
	fmt.Println("The legal cursor mutation skipped the next opcode after OP_CODESEPARATOR.")
	fmt.Println("The flush prologue selected the expected paths for g.m.dying = 0, 1, and -1.")
	fmt.Println("The discard path reset the cursor, preserved the queued pointers and script, and returned to the reload block.")
	fmt.Println("Both nonpositive cases passed the linked closure pointer to the systemstack ABI entry.")
	fmt.Println("Systemstack dispatched the linked callback from gsignal, g0, and the ordinary goroutine stack switch.")
	fmt.Println("The linked buffer processor selected both work-count branches, reset the ordinary buffer cursor, selected both shading branches, and called the linked exit target after three zero buffered words.")
}
