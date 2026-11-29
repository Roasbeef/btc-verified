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
