// Command successscan replays the linked ScriptHasOpSuccess ABI boundaries in
// Unicorn for the pinned RV64 btcd executable.
package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"log"
	"os"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const (
	scriptPackage = "github.com/btcsuite/btcd/txscript/v2."
	callerSP      = 0x103800
	frameSP       = callerSP - 224
	callerReturn  = 0x400002
	goroutine     = 0x101000
	scriptData    = 0x102000
)

func require(ok bool, message string, args ...any) {
	if !ok {
		log.Fatalf(message, args...)
	}
}

func word(vm *unicorn.VM, addr, value uint64) {
	vm.MapBytes(addr, binary.LittleEndian.AppendUint64(nil, value))
}

func setup(image artifact.Image, sp, ra uint64) (*unicorn.VM, [32]uint64) {
	vm := unicorn.New()
	vm.MapBytes(image.Address, image.Bytes)
	word(vm, callerReturn, 0)
	word(vm, frameSP, callerReturn)
	var regs [32]uint64
	for i := range regs {
		regs[i] = uint64(i)
	}
	regs[1], regs[2], regs[27] = ra, sp, goroutine
	return vm, regs
}

func assertRegs(name string, got, want [32]uint64) {
	for i := range got {
		require(got[i] == want[i], "%s: x%d = %#x, want %#x", name, i, got[i], want[i])
	}
}

func assertState(name string, got unicorn.Observation, pc uint64, regs [32]uint64, writes ...unicorn.Store) {
	require(got.PC == pc, "%s: PC %#x, want %#x", name, got.PC, pc)
	assertRegs(name, got.Regs, regs)
	require(slices.Equal(got.Writes, writes), "%s: stores %+x, want %+x", name, got.Writes, writes)
}

// The linked prologue must preserve all three incoming Go slice words when
// calling the tokenizer constructor with script version zero.
func callsConstructor(scan, ctor artifact.Image) {
	vm, regs := setup(scan, callerSP, callerReturn)
	defer vm.Close()
	vm.MapBytes(ctor.Address, ctor.Bytes)
	vm.MapBytes(scriptData, []byte{0x50, 0x4c})
	const guard = callerSP - 1024
	word(vm, goroutine+16, guard)
	regs[10], regs[11], regs[12] = scriptData, 2, 8
	vm.SetRegs(regs)
	got := vm.Run(scan.Address, 0, 0, ctor.Address, 24)
	regs[1], regs[2], regs[6], regs[7] = scan.Address+54, frameSP, guard, callerSP-96
	regs[10], regs[11], regs[12], regs[13] = 0, scriptData, 2, 8
	frame := unicorn.Store{Address: frameSP, Size: 8, Value: callerReturn}
	arg := unicorn.Store{Address: callerSP + 8, Size: 8, Value: scriptData}
	assertState("constructor call", got, ctor.Address, regs, frame, frame, arg)
}

// These fragments start just after an ABI call. Seed the high bytes of the
// incoming Boolean word so that only its low byte can determine the branch.
func checkReturn(scan artifact.Image, next, hit bool, result uint64, name string) {
	offset := uint64(226)
	if next {
		offset = 184
	}
	vm, regs := setup(scan, frameSP, scan.Address+offset)
	defer vm.Close()
	if next {
		regs[10] = 0x111100
	} else {
		regs[11] = 0x222200
		if hit {
			regs[11]++
		}
	}
	vm.SetRegs(regs)
	if !next && !hit {
		got := vm.Run(scan.Address+offset, 0, 0, scan.Address+178, 16)
		regs[5] = 0
		assertState(name, got, scan.Address+178, regs)
		return
	}
	got := vm.Run(scan.Address+offset, callerReturn, 0, 0, 16)
	regs[1], regs[2], regs[5], regs[10] = callerReturn, callerSP, 0, result
	if hit {
		regs[5] = 1
	}
	assertState(name, got, callerReturn, regs)
}

// Follow a positive Next result through the scanner and real map trampoline.
// The true runtime entry is the stopping point, so only the live map pointer
// is required here. No table lookup is simulated.
func dispatchesLookup(scan, table, thunk, lookup artifact.Image) {
	vm, regs := setup(scan, frameSP, scan.Address+184)
	defer vm.Close()
	vm.MapBytes(table.Address, table.Bytes)
	vm.MapBytes(thunk.Address, thunk.Bytes)
	vm.MapBytes(lookup.Address, lookup.Bytes)
	const (
		opcode  = 0x50
		mapSlot = 0xaf7590
		liveMap = 0x105000
		mapType = 0x4c9920
		keySlot = frameSP + 47
	)
	word(vm, frameSP+88, table.Address+40*opcode)
	word(vm, mapSlot, liveMap)
	vm.MapBytes(keySlot-1, []byte{0xaa, 0xbb, 0xcc})
	regs[10] = 0x111101
	vm.SetRegs(regs)
	got := vm.Run(scan.Address+184, 0, thunk.Address, lookup.Address, 32)
	wantStore := unicorn.Store{Address: keySlot, Size: 1, Value: opcode}
	regs[1], regs[5], regs[10], regs[11], regs[12] = scan.Address+226, opcode, mapType, liveMap, keySlot
	require(got.Watched && got.WatchCount == 1, "map lookup did not reach its trampoline after writing the key")
	assertRegs("map trampoline entry", got.WatchRegs, regs)
	regs[31] = lookup.Address + 0x658
	assertState("map runtime entry", got, lookup.Address, regs, wantStore)
	require(bytes.Equal(vm.Read(keySlot-1, 3), []byte{0xaa, opcode, 0xcc}), "map argument changed bytes around the key slot")
}

func main() {
	log.SetFlags(0)
	if len(os.Args) != 2 {
		log.Fatal("usage: successscan <pinned btcd RV64 ELF>")
	}
	a := artifact.Read(os.Args[1])
	scan := a.Code(scriptPackage+"ScriptHasOpSuccess", "ab5d31b97d427aa2f897adc2b607c6bfaa061e83dfb3bfafda82af29cdcb1f73")
	ctor := a.Code(scriptPackage+"MakeScriptTokenizer", "c8162cff916fb1cd6f1cdf1ced65a071d58f7bd8bddff4fd7a4dfc8ab84f20f5")
	table := a.Symbol(artifact.OpcodeTableName, artifact.OpcodeTableDigest, elf.STT_OBJECT, elf.PF_R|elf.PF_W)
	thunk := a.Code("runtime.mapaccess2-tramp1", "83b442ffed489398e437fba64c19e1ec5ffd646285a7f3381454adbbc5989696")
	lookup := a.Code("runtime.mapaccess2", "7a4a87957f53f4889b30b3910acbbb5382bd2ad9d618c305c1a2d25b6c5bf6a5")

	callsConstructor(scan, ctor)
	checkReturn(scan, true, false, 0, "Next false returns zero")
	checkReturn(scan, false, true, 1, "map hit returns one")
	checkReturn(scan, false, false, 0, "map miss retries")
	dispatchesLookup(scan, table, thunk, lookup)

	// Change only C.LI x10,1 at the success return to C.LI x10,0.
	mutant := scan
	mutant.Bytes = bytes.Clone(scan.Bytes)
	success := mutant.Bytes[234:]
	require(binary.LittleEndian.Uint16(success) == 0x4505, "missing success return immediate")
	binary.LittleEndian.PutUint16(success, 0x4501)
	checkReturn(mutant, false, true, 0, "mutated map hit returns zero")

	fmt.Println("Verified constructor call, Next-false return, map-hit return, map-miss retry, and positive Next handoff through the map trampoline.")
	fmt.Println("The genuine hit returned one. Changing only the success C.LI returned zero for the same initial state.")
}
