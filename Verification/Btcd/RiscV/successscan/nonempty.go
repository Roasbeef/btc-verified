package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/bits"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const (
	successMapSlot = 0xaf7590
	fixtureMap     = 0x105000
	directory      = 0x106000
	tableObject    = 0x107000
	groupArray     = 0x108000
	groupCount     = 16
	groupSize      = 24
	slotCount      = 8
	slotSize       = 2
	seed           = 0x123456789abcdef
	key0           = 0x1020304050607080
	key1           = 0x8877665544332211
)

// Reference hash for this table's fixed live seed and key words.
func byteHash(key byte) uint64 {
	return oneByteHash(key, seed, key0, key1)
}

func probeGroup(hash uint64) int {
	return int(hash>>7) & (groupCount - 1)
}

func probeTag(hash uint64) byte {
	return byte(hash & 127)
}

func emptyGroups() []byte {
	groups := make([]byte, groupCount*groupSize)
	for i := 0; i < groupCount; i++ {
		copy(groups[i*groupSize:], bytes.Repeat([]byte{0x80}, slotCount))
	}
	return groups
}

// An 87-key insertion hint gives one 128-slot table in the pinned runtime.
// Insert the literal keys in order using its triangular probe sequence and
// first-empty-slot rule, with a fixed seed and no deletions.
func buildGroups(keys []byte) []byte {
	groups := emptyGroups()
	for _, key := range keys {
		hash := byteHash(key)
		group := probeGroup(hash)
		for distance := 1; ; distance++ {
			require(distance <= groupCount, "fixture map ran out of slots")
			base := group * groupSize
			slot := bytes.IndexByte(groups[base:base+slotCount], 0x80)
			if slot >= 0 {
				groups[base+slot] = probeTag(hash)
				groups[base+slotCount+slotSize*slot] = key
				break
			}
			group = (group + distance) & (groupCount - 1)
		}
	}
	return groups
}

// Pick an ordinary one-byte opcode absent from the set. Its first probe
// encounters the same single H2 candidate as a resident success opcode.
// An empty slot then terminates that probe after the unequal key.
func collision(keys, groups []byte) (hit, miss byte, address uint64) {
	for op := 0x4f; op <= 0xff; op++ {
		if bytes.Contains(keys, []byte{byte(op)}) {
			continue
		}
		hash := byteHash(byte(op))
		base := probeGroup(hash) * groupSize
		ctrls := groups[base : base+slotCount]
		if !bytes.Contains(ctrls, []byte{0x80}) {
			continue
		}
		// Include the extra candidates the word-at-a-time match can admit.
		ctrl := binary.LittleEndian.Uint64(ctrls)
		xor := ctrl ^ (uint64(probeTag(hash)) * 0x0101010101010101)
		match := (xor + 0xfefefefefefefeff) &^ xor & 0x8080808080808080
		if bits.OnesCount64(match) != 1 {
			continue
		}
		slot := bits.TrailingZeros64(match) / 8
		offset := base + slotCount + slotSize*slot
		key := groups[offset]
		if ctrls[slot] == probeTag(hash) && probeGroup(byteHash(key)) == probeGroup(hash) {
			return key, byte(op), groupArray + uint64(offset)
		}
	}
	require(false, "could not find a distinct-byte H2 collision in the fixture map")
	return 0, 0, 0
}

func mapEmptyFixture(vm *unicorn.VM) {
	mapHeader := make([]byte, 48)
	binary.LittleEndian.PutUint64(mapHeader[8:], seed)
	binary.LittleEndian.PutUint64(mapHeader[16:], directory)
	binary.LittleEndian.PutUint64(mapHeader[24:], 1)
	mapHeader[33] = 64
	vm.MapBytes(fixtureMap, mapHeader)
	word(vm, directory, tableObject)

	tableHeader := make([]byte, 32)
	binary.LittleEndian.PutUint16(tableHeader[2:], groupCount*slotCount)
	binary.LittleEndian.PutUint16(tableHeader[4:], groupCount*7)
	binary.LittleEndian.PutUint64(tableHeader[16:], groupArray)
	binary.LittleEndian.PutUint64(tableHeader[24:], groupCount-1)
	vm.MapBytes(tableObject, tableHeader)
	vm.MapBytes(groupArray, emptyGroups())
	word(vm, successMapSlot, 0)
}

func scansNonempty(a *artifact.Artifact, scan, ctor, next, table, thunk, lookup artifact.Image) {
	equal := a.Code(artifact.Equal8Name, artifact.Equal8Digest)
	// Change only SLTIU x10,x5,1 to ADDI x10,x0,1. The mutated
	// function loads and compares the same bytes but ignores the result.
	alwaysEqual := equal
	alwaysEqual.Bytes = bytes.Clone(equal.Bytes)
	boolean := alwaysEqual.Bytes[12:]
	require(binary.LittleEndian.Uint32(boolean) == 0x0012b513, "missing memequal8 Boolean instruction")
	binary.LittleEndian.PutUint32(boolean, 0x00100513)
	hash8 := a.Code(artifact.Hash8Name, artifact.Hash8Digest)
	hashThunk := a.Code(artifact.HashThunkName, artifact.HashThunkDigest)
	hashFallback := a.Code(artifact.HashFallbackName, artifact.HashFallbackDigest)
	keys := a.ReadOnly(0x670cb0, 87)
	mapType := a.ReadOnly(0x4c9920, 112)
	require(binary.LittleEndian.Uint64(mapType.Bytes[80:]) == groupSize &&
		binary.LittleEndian.Uint64(mapType.Bytes[88:]) == slotSize &&
		binary.LittleEndian.Uint64(mapType.Bytes[96:]) == 1, "unexpected Go map type slot layout")
	images := []artifact.Image{ctor, next, table, thunk, lookup, hash8, hashThunk, hashFallback, keys, mapType,
		a.ReadOnly(0x490620, 48), // Key type.
		a.ReadOnly(0x660a78, 16), // Equality and hash function values.
		a.ReadOnly(0x664948, 8),  // Hash mixing constant.
		a.ReadOnly(0x664e28, 8),  // H2 byte replication constant.
		a.ReadOnly(0x664eb8, 8),  // H2 match carry constant.
		a.ReadOnly(0x6646a0, 8),  // High bit in each control byte.
		a.ReadOnly(0x664920, 8),  // De Bruijn multiplier.
		a.DeBruijnTable(),
	}
	hashKey := a.HashKeyAddress()
	groups := buildGroups(keys.Bytes)
	heap := initializeMap(a, append(slices.Clone(images), equal), keys, groups)
	images = append(images, heap...)
	hit, miss, matchAddr := collision(keys.Bytes, groups)
	require(hit == 0x89 && miss == 0x54, "fixture collision changed: hit %#x, miss %#x", hit, miss)
	setupScanner := func(equality artifact.Image) (*unicorn.VM, [32]uint64) {
		vm, regs := setup(scan, callerSP, callerReturn)
		for _, image := range images {
			vm.MapBytes(image.Address, image.Bytes)
		}
		vm.MapBytes(equality.Address, equality.Bytes)
		word(vm, goroutine+16, callerSP-1024)
		word(vm, 0xaf75a0, table.Address)
		word(vm, 0xb1c310, 0) // The write barrier is disabled.
		word(vm, hashKey, key0)
		word(vm, hashKey+8, key1)
		word(vm, 0xb1e1a0, 0) // The runtime's zeroVal is zero-filled.
		return vm, regs
	}

	for _, test := range []struct {
		script   []byte
		want     uint64
		equality artifact.Image
		label    string
	}{
		{[]byte{hit}, 1, equal, "genuine"},
		{[]byte{miss}, 0, equal, "genuine"},
		{[]byte{miss}, 1, alwaysEqual, "mutated equality"},
		{[]byte{miss, 0x6a}, 0, equal, "genuine"},
		{[]byte{miss, 0x6a}, 1, alwaysEqual, "mutated equality"},
	} {
		vm, regs := setupScanner(test.equality)
		opcode := test.script[0]
		scriptBytes := append(bytes.Clone(test.script), 0xaa, 0xbb)
		vm.MapBytes(scriptData, scriptBytes)
		regs[10], regs[11], regs[12] = scriptData, uint64(len(test.script)), uint64(len(scriptBytes))
		vm.SetRegs(regs)

		const keySlot = frameSP + 47
		afterHash := lookup.Address + 102
		hashed := vm.Run(scan.Address, 0, hashFallback.Address, afterHash, 2000)
		require(hashed.PC == afterHash && hashed.Watched &&
			hashed.WatchRegs[10] == keySlot && hashed.WatchRegs[11] == seed &&
			hashed.WatchRegs[12] == 1 && hashed.Regs[10] == byteHash(opcode),
			"opcode %#x: real byte hash did not match", opcode)
		// Resume without replacing registers or memory. Each fixture
		// compares against the exact same resident key.
		afterEqual := lookup.Address + 536
		compared := vm.Run(afterHash, 0, equal.Address, afterEqual, 2000)
		require(compared.PC == afterEqual && compared.Watched &&
			compared.WatchRegs[1] == afterEqual && compared.WatchRegs[10] == keySlot &&
			compared.WatchRegs[11] == matchAddr && compared.Regs[10] == test.want &&
			vm.Read(keySlot, 1)[0] == opcode && vm.Read(matchAddr, 1)[0] == hit,
			"%s opcode %#x: unexpected key equality call or result", test.label, opcode)

		retry := scan.Address + 178
		// A multi-token miss may retry more than once. Capture the first
		// retry, then complete the scan without another retry hook.
		got := vm.Run(afterEqual, callerReturn, 0, retry, 2000)
		writes := got.Writes
		require((got.PC == retry) == (test.want == 0), "script %x: wrong first scanner retry path", test.script)
		if got.PC == retry {
			require(got.Regs[1] == scan.Address+226 && got.Regs[2] == frameSP &&
				got.Regs[11] == 0 && got.Regs[27] == goroutine,
				"script %x: unexpected state on the first scanner retry", test.script)
			got = vm.Run(retry, callerReturn, 0, 0, 2000)
			writes = append(writes, got.Writes...)
		}
		require(got.PC == callerReturn && got.Regs[1] == callerReturn && got.Regs[2] == callerSP &&
			got.Regs[10] == test.want && got.Regs[27] == goroutine,
			"opcode %#x: unexpected scanner return PC %#x or registers %+x", opcode, got.PC, got.Regs)

		const lowestFrame = frameSP - 176
		var outside []unicorn.Store
		for _, store := range slices.Concat(hashed.Writes, compared.Writes, writes) {
			if store.Address < lowestFrame || store.Address+uint64(store.Size) > callerSP {
				outside = append(outside, store)
			}
		}
		arg := unicorn.Store{Address: callerSP + 8, Size: 8, Value: scriptData}
		require(slices.Equal(outside, []unicorn.Store{arg}) &&
			bytes.Equal(vm.Read(scriptData, len(scriptBytes)), scriptBytes) &&
			bytes.Equal(vm.Read(groupArray, len(groups)), groups),
			"opcode %#x: unexpected write outside the frames", opcode)
		fmt.Printf("Linked scanner (%s) returned %d for script %x, comparing first opcode %#02x against %#02x at shared H2 %#02x.\n",
			test.label, test.want, test.script, opcode, hit, probeTag(byteHash(opcode)))
		vm.Close()
	}

	vm, regs := setupScanner(equal)
	defer vm.Close()
	scanSingleByteTokens(vm, regs, scan.Address, keys.Bytes, groups)
}

// OP_0 and bytes 0x4f through 0xff are complete one-byte tokens. Bytes
// 0x01 through 0x4e require payload or length bytes and enter Go's error
// construction path on a one-byte script.
func scanSingleByteTokens(vm *unicorn.VM, regs [32]uint64, entry uint64, keys, groups []byte) {
	regs[10], regs[11], regs[12] = scriptData, 1, 1
	count := 0
	for opcode := range 256 {
		if opcode != 0 && opcode < 0x4f {
			continue
		}
		script := []byte{byte(opcode)}
		vm.MapBytes(scriptData, script)
		vm.SetRegs(regs)
		got := vm.Run(entry, callerReturn, 0, 0, 2000)
		want := uint64(0)
		if bytes.Contains(keys, script) {
			want = 1
		}
		require(got.PC == callerReturn && got.Regs[1] == callerReturn && got.Regs[2] == callerSP &&
			got.Regs[10] == want && got.Regs[27] == goroutine,
			"opcode %#02x: live map scan returned %#x at PC %#x, want %#x", opcode, got.Regs[10], got.PC, want)
		require(vm.Read(scriptData, 1)[0] == script[0] && bytes.Equal(vm.Read(groupArray, len(groups)), groups),
			"opcode %#02x: scanner modified the script or initialized groups", opcode)
		count++
	}
	fmt.Printf("Verified all %d complete one-byte tokens using the guest-initialized map.\n", count)
}
