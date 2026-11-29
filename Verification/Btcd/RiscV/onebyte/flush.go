package main

import (
	"encoding/binary"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

// Start at the linked Go flush entry with the reservation's stack and return
// address. Stop before either branch body executes so this fixture isolates
// the signed dying check and the flush prologue's return-address spill.
func replayFlushBranch(f fixture, dying int32) {
	vm := unicorn.New()
	defer vm.Close()

	entry := f.flush.Address
	regs := seededRegisters()
	regs[1], regs[2] = f.reserve.Address+reloadOffset, frame-216
	spill := regs[2] - 16
	vm.MapBytes(entry, f.flush.Bytes)
	vm.MapBytes(spill, make([]byte, 8))
	vm.MapBytes(goroutine+48, binary.LittleEndian.AppendUint64(nil, machine))

	// Poison the adjacent word to distinguish a signed 32-bit load from a
	// 64-bit load even when the dying value itself is zero.
	field := binary.LittleEndian.AppendUint32(nil, uint32(dying))
	field = binary.LittleEndian.AppendUint32(field, 0xfeedface)
	vm.MapBytes(machine+268, field)
	vm.SetRegs(regs)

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
