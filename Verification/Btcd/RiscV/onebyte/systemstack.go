package main

import (
	"encoding/binary"
	"fmt"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

// Start at the linked ABI entry with the frame produced by wbBufFlush.
// The flush descriptor contains the authenticated callback pointer. Stop as
// soon as the native tail jump or call transfers control to that address.
func replaySystemstack(f fixture) {
	const (
		systemG       = 0x10a000
		signalG       = 0x10b000
		systemSP      = 0x10c800
		threadPointer = 0x10d000
		callerSP      = frame - 216 - 16
		frameSP       = callerSP - 8
	)
	for _, test := range []struct {
		name     string
		currentG uint64
	}{
		{"gsignal", signalG},
		{"g0", systemG},
		{"curg", goroutine},
	} {
		vm := unicorn.New()
		vm.MapBytes(f.systemStack.Address, f.systemStack.Bytes)
		vm.MapBytes(f.closure.Address, f.closure.Bytes)
		vm.MapBytes(f.callback.Address, f.callback.Bytes)
		word := func(address, value uint64) {
			vm.MapBytes(address, binary.LittleEndian.AppendUint64(nil, value))
		}

		g := test.currentG
		entry := f.systemStack.Address
		regs := seededRegisters()
		regs[1], regs[2], regs[4], regs[27] = f.flush.Address+70, callerSP, threadPointer, g
		word(frameSP, 0x1234)
		word(callerSP, f.reserve.Address+reloadOffset)
		word(callerSP+8, f.closure.Address)
		word(g+48, machine)
		word(machine, systemG)
		word(machine+72, signalG)
		word(machine+184, goroutine)
		word(systemG+56, systemSP)
		word(systemSP, 0x5678)
		word(threadPointer, 0x9abc)
		vm.SetRegs(regs)

		saveReturn := unicorn.Store{Address: frameSP, Size: 8, Value: regs[1]}
		wantWrites := []unicorn.Store{saveReturn, saveReturn}
		wantRegs := regs
		wantRegs[5], wantRegs[6], wantRegs[26] = machine, f.callbackEntry, f.closure.Address
		watch := entry + 22
		if g == goroutine {
			// A normal goroutine saves its original stack state before
			// adopting g0's stack. With cgo disabled, save_g returns
			// directly after reading its zero-initialized runtime flag.
			vm.MapBytes(f.goSave.Address, f.goSave.Bytes)
			vm.MapBytes(f.saveG.Address, f.saveG.Bytes)
			vm.MapBytes(f.iscgo, []byte{0})
			word(goroutine+56, 0x1111)
			word(goroutine+64, 0x2222)
			word(goroutine+80, 0)
			word(goroutine+88, 0x3333)
			watch = f.goSave.Address
			// The saved PC is eight bytes into the linked stack-walk marker.
			const savedPC = 0x800f8
			wantWrites = append(wantWrites,
				unicorn.Store{Address: goroutine + 64, Size: 8, Value: savedPC},
				unicorn.Store{Address: goroutine + 56, Size: 8, Value: frameSP},
				unicorn.Store{Address: goroutine + 88, Size: 8, Value: 0})
			wantRegs[1], wantRegs[2], wantRegs[5] = entry+74, systemSP, systemSP
			wantRegs[7], wantRegs[27], wantRegs[31] = goroutine, systemG, 0
		}
		got := vm.Run(entry, 0, watch, f.callbackEntry, 64)
		require(got.PC == f.callbackEntry, "systemstack %s: callback PC %#x, want %#x", test.name, got.PC, f.callbackEntry)
		assertRegisters(test.name, "callback entry", got.Regs, wantRegs)
		require(slices.Equal(got.Writes, wantWrites), "systemstack %s: stores %+x, want %+x", test.name, got.Writes, wantWrites)

		// Both equality branches tail-call the same callback. The watch
		// distinguishes the gsignal match from the subsequent g0 test.
		require(got.Watched == (g != signalG), "systemstack %s: unexpected path at watch %#x", test.name, watch)
		if got.Watched {
			require(got.WatchCount == 2, "systemstack %s: expected both frame stores before the watch", test.name)
			atWatch := regs
			atWatch[2], atWatch[5], atWatch[6], atWatch[26] = frameSP, machine, signalG, f.closure.Address
			if g == goroutine {
				atWatch[1], atWatch[6], atWatch[7] = entry+54, systemG, goroutine
			}
			assertRegisters(test.name, fmt.Sprintf("path watch %#x", watch), got.WatchRegs, atWatch)
		}
		vm.Close()
	}
}
