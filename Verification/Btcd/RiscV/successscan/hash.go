package main

import (
	"bytes"
	"fmt"
	"math/bits"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

// Go 1.26.11's runtime/hash64.go repeats a one-byte input in three byte
// positions. Each mix XORs the halves of the unsigned 128-bit product.
func oneByteHash(op byte, seed, key0, key1 uint64) uint64 {
	const m5 = 0x1d8e4e27c47d124f
	mix := func(a, b uint64) uint64 {
		hi, lo := bits.Mul64(a, b)
		return hi ^ lo
	}
	repeated := uint64(op) * 0x010101
	return mix(m5^1, mix(repeated^key1, seed^key0))
}

// Start at the actual mapaccess2 entry and stop after memhash8 has returned.
// The map header and per-process key are live data. The type's hasher field,
// its function descriptor and the mixing constant come from the pinned ELF.
func hashesMapKeys(a *artifact.Artifact, scan, lookup artifact.Image) {
	const (
		mapType   = 0x4c9920
		constant  = 0x664948
		liveMap   = 0x105000
		keySlot   = frameSP + 47
		mapFrame  = frameSP - 104
		hashFrame = mapFrame - 32
		guard     = hashFrame - 1024
	)
	hash8 := a.Code(artifact.Hash8Name, artifact.Hash8Digest)
	thunk := a.Code(artifact.HashThunkName, artifact.HashThunkDigest)
	fallback := a.Code(artifact.HashFallbackName, artifact.HashFallbackDigest)
	descriptor := a.ReadOnlyWord(mapType + 72)
	target := a.ReadOnlyWord(descriptor)
	require(target == hash8.Address, "map type's hasher points to %#x, want %s", target, artifact.Hash8Name)

	resume := lookup.Address + 102
	scannerLink := scan.Address + 226
	vm, regs := setup(lookup, frameSP, scannerLink)
	defer vm.Close()
	for _, image := range []artifact.Image{hash8, thunk, fallback} {
		vm.MapBytes(image.Address, image.Bytes)
	}
	word(vm, mapType+72, descriptor)
	word(vm, descriptor, target)
	word(vm, constant, a.ReadOnlyWord(constant))
	word(vm, goroutine+16, guard)
	// A single-table directory can hold the 87 success opcodes at depth
	// zero. The hash continuation precedes the first directory read.
	word(vm, liveMap, 87)
	word(vm, liveMap+16, liveMap+64)
	word(vm, liveMap+24, 1)
	vm.MapBytes(liveMap+32, []byte{0, 64, 0, 0})
	word(vm, liveMap+64, liveMap+128)
	regs[10], regs[11], regs[12] = mapType, liveMap, keySlot
	wantStores := []unicorn.Store{
		{Address: mapFrame, Size: 8, Value: scannerLink},
		{Address: mapFrame, Size: 8, Value: scannerLink},
		{Address: mapFrame + 112, Size: 8, Value: mapType},
		{Address: mapFrame + 120, Size: 8, Value: liveMap},
		{Address: mapFrame + 128, Size: 8, Value: keySlot},
		{Address: hashFrame, Size: 8, Value: resume},
		{Address: hashFrame, Size: 8, Value: resume},
	}

	hashKey := a.HashKeyAddress()
	// Set the unused key words to distinct values to catch an index error.
	word(vm, hashKey+16, 0x1111111122222222)
	word(vm, hashKey+24, 0x3333333344444444)
	params := []struct{ seed, key0, key1 uint64 }{
		{0, 0, 0},
		{^uint64(0), 0, ^uint64(0)},
		{0, 1 << 63, 1},
		{0x0123456789abcdef, 0x84da72bc10fe3569, 0x7253eb94a6f80cd1},
	}
	for _, p := range params {
		word(vm, liveMap+8, p.seed)
		word(vm, hashKey, p.key0)
		word(vm, hashKey+8, p.key1)
		for i := range 256 {
			key := []byte{0xa5, byte(i), 0x5a}
			vm.MapBytes(keySlot-1, key)
			vm.SetRegs(regs)
			got := vm.Run(lookup.Address, 0, fallback.Address, resume, 96)
			watch := got.WatchRegs
			require(got.Watched && got.WatchCount == len(wantStores) &&
				watch[1] == hash8.Address+38 && watch[2] == hashFrame &&
				watch[10] == keySlot && watch[11] == p.seed && watch[12] == 1 &&
				watch[26] == descriptor && watch[27] == goroutine,
				"byte %#02x seed %#x: wrong fallback ABI %+x", i, p.seed, watch)
			want := oneByteHash(byte(i), p.seed, p.key0, p.key1)
			require(got.PC == resume && got.Regs[1] == resume && got.Regs[2] == mapFrame &&
				got.Regs[10] == want && got.Regs[27] == goroutine,
				"byte %#02x seed %#x: got PC %#x hash %#x, want PC %#x hash %#x",
				i, p.seed, got.PC, got.Regs[10], resume, want)
			require(slices.Equal(got.Writes, wantStores) && bytes.Equal(vm.Read(keySlot-1, 3), key),
				"byte %#02x seed %#x: unexpected writes or overwritten key: %+x", i, p.seed, got.Writes)
		}
	}
	fmt.Printf("Verified all 256 byte hashes for %d seed/key combinations from mapaccess2 entry through its hasher return.\n", len(params))
}
