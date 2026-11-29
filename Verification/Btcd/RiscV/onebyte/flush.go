package main

import (
	"bytes"
	"encoding/binary"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

// Supply the reservation's stack and return address to the linked flush routine.
func setupFlush(f fixture, dying int32) (*unicorn.VM, [32]uint64) {
	vm := unicorn.New()
	regs := seededRegisters()
	regs[1], regs[2] = f.reserve.Address+reloadOffset, frame-216
	vm.MapBytes(f.flush.Address, f.flush.Bytes)
	vm.MapBytes(regs[2]-16, make([]byte, 8))
	vm.MapBytes(goroutine+48, binary.LittleEndian.AppendUint64(nil, machine))

	// Poison the adjacent word to distinguish a signed 32-bit load from a
	// 64-bit load even when the dying value itself is zero.
	field := binary.LittleEndian.AppendUint32(nil, uint32(dying))
	field = binary.LittleEndian.AppendUint32(field, 0xfeedface)
	vm.MapBytes(machine+268, field)
	vm.SetRegs(regs)
	return vm, regs
}

// Stop before either branch body executes to isolate the signed dying check
// and the flush prologue's return-address spill.
func replayFlushBranch(f fixture, dying int32) {
	vm, regs := setupFlush(f, dying)
	defer vm.Close()

	entry, spill := f.flush.Address, regs[2]-16
	discard, systemStack := entry+22, entry+56
	got := vm.Run(entry, regs[1], 0, discard, 20, systemStack)
	wantPC := systemStack
	if dying > 0 {
		wantPC = discard
	}
	require(got.PC == wantPC, "g.m.dying = %d: PC %#x, want %#x", dying, got.PC, wantPC)

	regs[2], regs[5], regs[6] = spill, machine, uint64(int64(dying))
	assertRegisters(struct{ Dying int32 }{dying}, "flush branch destination", got.Regs, regs)
	saveReturn := unicorn.Store{Address: spill, Size: 8, Value: regs[1]}
	wantWrites := []unicorn.Store{saveReturn, saveReturn}
	require(slices.Equal(got.Writes, wantWrites), "g.m.dying = %d: stores %+x, want %+x", dying, got.Writes, wantWrites)
	require(binary.LittleEndian.Uint64(vm.Read(spill, 8)) == regs[1], "g.m.dying = %d: incorrect saved return address", dying)
}

// The panic path discards pending pointers by resetting just the next
// pointer. Give the synthetic P an inline buffer as in the pinned runtime,
// with three queued pointers and a separate script backing the fixture.
func replayFlushDiscard(f fixture) {
	vm, regs := setupFlush(f, 1)
	defer vm.Close()
	const start = bufferNext + 16
	const end = start + 512*8
	spill := regs[2] - 16
	vm.MapBytes(machine+208, binary.LittleEndian.AppendUint64(nil, processor))
	vm.MapBytes(processor, []byte{0})
	bounds := binary.LittleEndian.AppendUint64(nil, start+24)
	bounds = binary.LittleEndian.AppendUint64(bounds, end)
	vm.MapBytes(bufferNext, bounds)
	queued := binary.LittleEndian.AppendUint64(nil, script+1)
	queued = binary.LittleEndian.AppendUint64(queued, f.table.Address+40*2)
	queued = binary.LittleEndian.AppendUint64(queued, f.table.Address+40*0xab)
	vm.MapBytes(start, queued)
	scriptBytes := []byte{2, 0xaa, 0xbb, 0xab, 0x51}
	vm.MapBytes(script, scriptBytes)
	vm.MapBytes(regs[1], f.reserve.Bytes[reloadOffset:])

	// Stop at the linked reload address after executing the flush's RET.
	got := vm.Run(f.flush.Address, regs[1], 0, 0, 32)
	require(got.PC == regs[1], "flush discard returned to %#x, want %#x", got.PC, regs[1])
	regs[5], regs[6], regs[31] = processor, start, processor+0x2000
	assertRegisters("flush discard", "return", got.Regs, regs)
	saveReturn := unicorn.Store{Address: spill, Size: 8, Value: regs[1]}
	wantWrites := []unicorn.Store{saveReturn, saveReturn, {Address: bufferNext, Size: 8, Value: start}}
	require(slices.Equal(got.Writes, wantWrites), "flush discard stores %+x, want %+x", got.Writes, wantWrites)
	require(binary.LittleEndian.Uint64(vm.Read(spill, 8)) == regs[1], "flush discard saved an incorrect return address")
	binary.LittleEndian.PutUint64(bounds, start)
	require(bytes.Equal(vm.Read(bufferNext, len(bounds)), bounds), "flush discard changed the end or failed to reset next")
	require(bytes.Equal(vm.Read(start, len(queued)), queued), "flush discard modified the queued pointers")
	require(bytes.Equal(vm.Read(script, len(scriptBytes)), scriptBytes), "flush discard modified the script")
}

// The ordinary path passes a pointer to the linked wbBufFlush.func1
// descriptor in the outgoing ABI slot and calls systemstack. Stop at the
// authenticated callee entry before it inspects the runtime's scheduler state.
func replayFlushSystemstack(f fixture, dying int32) {
	vm, regs := setupFlush(f, dying)
	defer vm.Close()
	callee := f.systemStack
	vm.MapBytes(callee.Address, callee.Bytes)

	descriptor := f.closure.Address
	vm.MapBytes(descriptor, f.closure.Bytes)
	spill := regs[2] - 16
	got := vm.Run(f.flush.Address, callee.Address, 0, 0, 24)
	require(got.PC == callee.Address, "g.m.dying = %d: flush called %#x, want systemstack at %#x", dying, got.PC, callee.Address)

	saveReturn := unicorn.Store{Address: spill, Size: 8, Value: regs[1]}
	slot := binary.LittleEndian.Uint64(vm.Read(spill+8, 8))
	require(slot == descriptor, "outgoing flush closure pointer %#x, want %#x", slot, descriptor)
	actualEntry := binary.LittleEndian.Uint64(vm.Read(slot, 8))
	require(actualEntry == f.callbackEntry, "closure names %#x, want %#x", actualEntry, f.callbackEntry)
	passClosure := unicorn.Store{Address: spill + 8, Size: 8, Value: descriptor}
	wantWrites := []unicorn.Store{saveReturn, saveReturn, passClosure}
	require(slices.Equal(got.Writes, wantWrites), "g.m.dying = %d: systemstack stores %+x, want %+x", dying, got.Writes, wantWrites)
	require(binary.LittleEndian.Uint64(vm.Read(spill, 8)) == regs[1],
		"g.m.dying = %d: systemstack saved an incorrect return address", dying)
	regs[1], regs[2], regs[5], regs[6] = f.flush.Address+70, spill, descriptor, uint64(int64(dying))
	assertRegisters(struct{ Dying int32 }{dying}, "systemstack ABI entry", got.Regs, regs)
}

// Check the linked buffer processor through its first work-count branch.
// Stop before either successor can modify the P-local buffer or call out.
func replayWorkPrefix(f fixture, words uint64, shadeFlag byte) {
	vm := unicorn.New()
	defer vm.Close()

	const bufferStart = processor + 0x2560
	entry := f.work.Address
	shadeAddress := entry + 78 + 0xad0000 + 0x74f
	next := bufferStart + words*8
	probe := []byte{0x81, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88}
	vm.MapBytes(entry, f.work.Bytes)
	vm.MapBytes(f.batchPut.Address, f.batchPut.Bytes)
	vm.MapBytes(processor, probe)
	vm.MapBytes(bufferNext, binary.LittleEndian.AppendUint64(nil, next))
	vm.MapBytes(shadeAddress, []byte{shadeFlag})
	vm.MapBytes(goroutine+24, binary.LittleEndian.AppendUint64(nil, stack-1024))
	vm.MapBytes(stack-96, make([]byte, 8))

	regs := seededRegisters()
	regs[1], regs[2], regs[10] = ret, stack, processor
	vm.SetRegs(regs)
	got := vm.Run(entry, 0, 0, entry+66, 40, entry+714)
	wantPC := entry + 66
	if words > 0x200 {
		wantPC = entry + 714
	}
	require(got.PC == wantPC, "processor with %d words reached %#x, want %#x", words, got.PC, wantPC)
	regs[2], regs[5], regs[6], regs[31] = stack-96, words, 0x200, processor+0x2000
	assertRegisters(words, "buffer processor work-count branch", got.Regs, regs)
	spill := unicorn.Store{Address: stack - 96, Size: 8, Value: ret}
	require(slices.Equal(got.Writes, []unicorn.Store{spill, spill}),
		"processor with %d words wrote %+x", words, got.Writes)
	require(bytes.Equal(vm.Read(processor, len(probe)), probe) &&
		binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == next,
		"processor with %d words changed its P-local input", words)

	if words != 3 {
		return
	}

	// Resume the same guest state through the ordinary successor's first
	// heap write. The first two stores save x10 and x5 on the stack; the
	// third resets P.wbBuf.next before the shading-flag read at +78.
	ordinary := vm.Run(entry+66, 0, 0, entry+78, 8)
	require(ordinary.PC == entry+78, "ordinary processor reached %#x, want %#x", ordinary.PC, entry+78)
	assertRegisters(words, "buffer processor cursor reset", ordinary.Regs, regs)
	wantOrdinary := []unicorn.Store{
		{Address: stack + 8, Size: 8, Value: processor},
		{Address: stack - 40, Size: 8, Value: words},
		{Address: bufferNext, Size: 8, Value: 0},
	}
	require(slices.Equal(ordinary.Writes, wantOrdinary),
		"ordinary processor wrote %+x, want %+x", ordinary.Writes, wantOrdinary)
	require(binary.LittleEndian.Uint64(vm.Read(stack+8, 8)) == processor &&
		binary.LittleEndian.Uint64(vm.Read(stack-40, 8)) == words &&
		binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == 0 &&
		bytes.Equal(vm.Read(processor, len(probe)), probe),
		"ordinary processor changed the saved registers or failed to reset P.wbBuf.next")

	// Resume through the actual PC-relative shading-byte load and conditional
	// branch. Both endpoints precede the branch bodies and have no new writes.
	shade := vm.Run(entry+78, 0, 0, entry+100, 8, entry+124)
	wantShadePC := entry + 100
	if shadeFlag != 0 {
		wantShadePC = entry + 124
	}
	require(shade.PC == wantShadePC,
		"shading flag %#x reached %#x, want %#x", shadeFlag, shade.PC, wantShadePC)
	regs[7], regs[11], regs[31] = uint64(shadeFlag), bufferStart, 0x2560
	assertRegisters(shadeFlag, "buffer processor shading branch", shade.Regs, regs)
	require(len(shade.Writes) == 0, "shading flag %#x wrote %+x", shadeFlag, shade.Writes)
	require(vm.Read(shadeAddress, 1)[0] == shadeFlag &&
		binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == 0 &&
		bytes.Equal(vm.Read(processor, len(probe)), probe),
		"shading branch changed its flag, P-local buffer cursor, or P input")

	if shadeFlag == 0 {
		zero := vm.Run(entry+100, 0, 0, entry+184, 12)
		require(zero.PC == entry+184, "zero-shading path reached %#x, want scan header", zero.PC)
		wantZeroWrites := []unicorn.Store{
			{Address: stack - 8, Size: 8, Value: bufferStart},
			{Address: stack - 24, Size: 8, Value: processor + 0x1258},
		}
		regs[7], regs[8], regs[9], regs[12], regs[31] = processor+0x1258, bufferStart, 0, 0, 0x1258
		assertRegisters(words, "zero-shading scan header", zero.Regs, regs)
		require(slices.Equal(zero.Writes, wantZeroWrites) &&
			binary.LittleEndian.Uint64(vm.Read(stack-8, 8)) == bufferStart &&
			binary.LittleEndian.Uint64(vm.Read(stack-24, 8)) == processor+0x1258 &&
			binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == 0,
			"zero-shading path wrote %+x, want %+x", zero.Writes, wantZeroWrites)

		require(binary.LittleEndian.Uint64(vm.Read(bufferStart, 8)) == 0,
			"zero-shading fixture's first buffered word is not zero")
		first := vm.Run(entry+184, 0, 0, 0, 6)
		regs[8], regs[12], regs[13], regs[14] = bufferStart+8, 1, 0x1000, 0
		assertRegisters(words, "first zero buffered word", first.Regs, regs)
		require(first.PC == entry+184 && len(first.Writes) == 0 &&
			binary.LittleEndian.Uint64(vm.Read(bufferStart, 8)) == 0 &&
			binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == 0,
			"first zero buffered word reached %#x with writes %+x", first.PC, first.Writes)
		for offset := uint64(8); offset <= 16; offset += 8 {
			require(binary.LittleEndian.Uint64(vm.Read(bufferStart+offset, 8)) == 0,
				"zero-shading fixture's buffered word at offset %d is not zero", offset)
		}
		complete := vm.Run(first.PC, 0, 0, 0, 13)
		regs[8], regs[12] = bufferStart+24, 3
		assertRegisters(words, "three zero buffered words", complete.Regs, regs)
		require(complete.PC == entry+648 && len(complete.Writes) == 0 &&
			binary.LittleEndian.Uint64(vm.Read(bufferNext, 8)) == 0,
			"three zero buffered words reached %#x with writes %+x", complete.PC, complete.Writes)
		call := vm.Run(complete.PC, 0, 0, f.batchPut.Address, 8)
		regs[1], regs[10], regs[12], regs[13] = entry+662, regs[7], 0, regs[6]
		assertRegisters(words, "zero-word scan exit call", call.Regs, regs)
		require(call.PC == f.batchPut.Address && len(call.Writes) == 0 &&
			binary.LittleEndian.Uint64(vm.Read(stack-8, 8)) == bufferStart &&
			binary.LittleEndian.Uint64(vm.Read(stack-24, 8)) == processor+0x1258,
			"zero-word scan exit called %#x with writes %+x", call.PC, call.Writes)
	}
}
