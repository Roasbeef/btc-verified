package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

// Enter the package initializer at its real makemap return PC. Supply an
// empty map of the size that allocation would produce. The counted loop,
// mapassign, typed copies, and final publication all execute from the ELF.
func initializeMap(a *artifact.Artifact, images []artifact.Image, keys artifact.Image, wantGroups []byte) []artifact.Image {
	init := a.Code(scriptPackage+"map.init.2", "f3e189dd9878b6f2601269187e50846478df7a651b3d21fa255611eac6cffc21")
	assign := a.Code(artifact.MapAssignName, artifact.MapAssignDigest)
	assignThunk := a.Code("runtime.mapassign-tramp1", "82ba07c107fcec0014d736a0d57fc49b5d7f763a565e9d8be668d62d75df10a4")
	copyABI := a.Code("internal/runtime/maps.typedmemmove", "c6c58659c763d1073c76feda332ff576bbfaf2b95780b9471ab12d3314c3673e")
	copyType := a.Code("runtime.typedmemmove", "1a86e39ec93cc824d94d03f7de08530fdc0fad5a998a4f685b33fc00ec2a5081")
	copyBytes := a.Code("runtime.memmove", "eb12a2bbfdb84c308645d95943b4959c8e8c3fe974b893f7ece4862b49480ebe")

	const initFrame = callerSP - 48
	start, afterAssign := init.Address+42, init.Address+78
	vm, regs := setup(init, initFrame, start)
	defer vm.Close()
	for _, image := range slices.Concat(images, []artifact.Image{assign, assignThunk, copyABI, copyType, copyBytes}) {
		vm.MapBytes(image.Address, image.Bytes)
	}
	mapEmptyFixture(vm)
	word(vm, initFrame, callerReturn)
	word(vm, goroutine+16, callerSP-1024)
	word(vm, 0xb1c310, 0)
	hashKey := a.HashKeyAddress()
	word(vm, hashKey, key0)
	word(vm, hashKey+8, key1)
	regs[10] = fixtureMap
	vm.SetRegs(regs)

	pc := start
	for i, key := range keys.Bytes {
		// Split observations at the natural caller continuations. Every
		// instruction runs on the same VM with the same registers and heap.
		call := vm.Run(pc, 0, 0, assign.Address, 40)
		require(call.PC == assign.Address && call.Regs[1] == afterAssign && call.Regs[2] == initFrame &&
			call.Regs[10] == 0x4c9920 && call.Regs[11] == fixtureMap &&
			call.Regs[12] == keys.Address+uint64(i),
			"initializer key %d: wrong mapassign call", i)
		hashed := vm.Run(assign.Address, 0, 0, assign.Address+96, 2000)
		assignSP := uint64(initFrame - 168)
		hash := byteHash(key)
		require(hashed.PC == assign.Address+96 && hashed.Regs[1] == assign.Address+96 &&
			hashed.Regs[2] == assignSP && hashed.Regs[10] == hash &&
			hashed.Regs[27] == goroutine && vm.Read(fixtureMap+34, 1)[0] == 0,
			"initializer key %d: wrong byte hash return", i)
		selected := vm.Run(assign.Address+96, 0, 0, assign.Address+282, 200)
		require(selected.PC == assign.Address+282 && selected.Regs[2] == assignSP &&
			selected.Regs[5] == tableObject && selected.Regs[10] == hash &&
			selected.Regs[12] == fixtureMap && selected.Regs[27] == goroutine &&
			slices.Equal(selected.Writes, []unicorn.Store{
				{Address: assignSP + 88, Size: 8, Value: hash},
				{Address: fixtureMap + 34, Size: 1, Value: 1},
			}) && vm.Read(fixtureMap+34, 1)[0] == 1,
			"initializer key %d: wrong table selection", i)
		resume := assign.Address + 282
		var probeWrites []unicorn.Store
		var slotWrites []unicorn.Store
		var wrapperWrites []unicorn.Store
		var typedCopyWrites []unicorn.Store
		var memmoveWrites []unicorn.Store
		var firstMemmove unicorn.Observation
		if i == 0 {
			group := (hash >> 7) & (groupCount - 1)
			selectedGroup := groupArray + group*groupSize
			require(binary.LittleEndian.Uint64(vm.Read(selectedGroup, 8)) == 0x8080808080808080,
				"initializer first key: selected group is not empty")
			empty := vm.Run(resume, 0, 0, assign.Address+604, 300)
			require(empty.PC == assign.Address+604 && empty.Regs[2] == assignSP &&
				empty.Regs[5] == tableObject && empty.Regs[6] == 15 &&
				empty.Regs[7] == group && empty.Regs[8] == hash&127 &&
				empty.Regs[9] == keys.Address && empty.Regs[10] == hash &&
				empty.Regs[11] == 0x4c9920 && empty.Regs[13] == 0 &&
				empty.Regs[16] == 0 &&
				empty.Regs[18] == 0x8080808080808080 && empty.Regs[27] == goroutine &&
				slices.Equal(empty.Writes, []unicorn.Store{
					{Address: assignSP + 120, Size: 8, Value: tableObject},
					{Address: assignSP + 72, Size: 8, Value: 15},
					{Address: assignSP + 40, Size: 8, Value: hash & 127},
					{Address: assignSP + 56, Size: 8, Value: 0},
					{Address: assignSP + 48, Size: 8, Value: group},
					{Address: assignSP + 152, Size: 8, Value: 0},
					{Address: assignSP + 96, Size: 8, Value: 0},
					{Address: assignSP + 144, Size: 8, Value: selectedGroup},
				}),
				"initializer first key: wrong empty-group probe")
			probeWrites = empty.Writes
			resume = assign.Address + 604
			available := vm.Run(resume, 0, 0, assign.Address+820, 100)
			require(available.PC == assign.Address+820 && available.Regs[2] == assignSP &&
				available.Regs[5] == tableObject && available.Regs[6] == 112 &&
				available.Regs[13] == 0xa94ae0 && available.Regs[14] == 0 &&
				available.Regs[16] == selectedGroup &&
				available.Regs[18] == 0x8080808080808080 &&
				available.Regs[21] == 0x8080808080808080 &&
				available.Regs[22] == 0x8080808080808080 &&
				available.Regs[27] == goroutine && len(available.Writes) == 0,
				"initializer first key: wrong vacancy selection")
			heapBeforeCopy := slices.Concat(
				vm.Read(fixtureMap, 48), vm.Read(directory, 8),
				vm.Read(tableObject, 32), vm.Read(groupArray, groupCount*groupSize),
			)
			destination := selectedGroup + slotCount
			slot := vm.Run(assign.Address+820, 0, 0, copyABI.Address, 40)
			slotWrites = slot.Writes
			require(slot.PC == copyABI.Address && slot.Regs[1] == assign.Address+976 &&
				slot.Regs[2] == assignSP && slot.Regs[10] == 0x490620 &&
				slot.Regs[11] == destination && slot.Regs[12] == keys.Address &&
				slot.Regs[14] == 0 && slot.Regs[16] == selectedGroup &&
				slot.Regs[27] == goroutine && slices.Equal(slot.Writes, []unicorn.Store{
				{Address: assignSP + 80, Size: 8, Value: 0},
				{Address: assignSP + 104, Size: 8, Value: destination},
			}) && slices.Equal(heapBeforeCopy, slices.Concat(
				vm.Read(fixtureMap, 48), vm.Read(directory, 8),
				vm.Read(tableObject, 32), vm.Read(groupArray, groupCount*groupSize),
			)), "initializer first key: wrong first key-copy call")
			guard := uint64(callerSP - 1024)
			wrapperSP := assignSP - 32
			wrapper := vm.Run(copyABI.Address, 0, 0, copyType.Address, 20)
			wrapperWrites = wrapper.Writes
			require(wrapper.PC == copyType.Address && wrapper.Regs[1] == copyABI.Address+40 &&
				wrapper.Regs[2] == wrapperSP && wrapper.Regs[6] == guard &&
				wrapper.Regs[10] == 0x490620 && wrapper.Regs[11] == destination &&
				wrapper.Regs[12] == keys.Address && wrapper.Regs[27] == goroutine &&
				slices.Equal(wrapper.Writes, []unicorn.Store{
					{Address: wrapperSP, Size: 8, Value: assign.Address + 976},
					{Address: wrapperSP, Size: 8, Value: assign.Address + 976},
				}) && binary.LittleEndian.Uint64(vm.Read(wrapperSP, 8)) == assign.Address+976 &&
				slices.Equal(heapBeforeCopy, slices.Concat(
					vm.Read(fixtureMap, 48), vm.Read(directory, 8),
					vm.Read(tableObject, 32), vm.Read(groupArray, groupCount*groupSize),
				)), "initializer first key: wrong typed-copy wrapper call")
			typedSP := wrapperSP - 40
			typed := vm.Run(copyType.Address, 0, 0, copyBytes.Address, 30)
			typedCopyWrites = typed.Writes
			require(typed.PC == copyBytes.Address && typed.Regs[1] == copyType.Address+72 &&
				typed.Regs[2] == typedSP && typed.Regs[5] == 1 &&
				typed.Regs[10] == destination && typed.Regs[11] == keys.Address &&
				typed.Regs[12] == 1 && typed.Regs[27] == goroutine &&
				slices.Equal(typed.Writes, []unicorn.Store{
					{Address: typedSP, Size: 8, Value: copyABI.Address + 40},
					{Address: typedSP, Size: 8, Value: copyABI.Address + 40},
				}) && binary.LittleEndian.Uint64(vm.Read(typedSP, 8)) == copyABI.Address+40 &&
				slices.Equal(heapBeforeCopy, slices.Concat(
					vm.Read(fixtureMap, 48), vm.Read(directory, 8),
					vm.Read(tableObject, 32), vm.Read(groupArray, groupCount*groupSize),
				)), "initializer first key: wrong runtime typed-copy call")
			firstMemmove = vm.Run(copyBytes.Address, copyType.Address+72,
				copyBytes.Address, 0, 100)
			memmoveWrites = firstMemmove.Writes
			require(firstMemmove.PC == copyType.Address+72 && firstMemmove.Watched &&
				firstMemmove.WatchRegs[10] == destination &&
				firstMemmove.WatchRegs[11] == keys.Address &&
				firstMemmove.WatchRegs[12] == 1 &&
				firstMemmove.Regs[1] == copyType.Address+72 &&
				firstMemmove.Regs[2] == typedSP &&
				firstMemmove.Regs[10] == destination+1 &&
				firstMemmove.Regs[11] == keys.Address+1 &&
				firstMemmove.Regs[12] == 0 &&
				firstMemmove.Regs[14] == uint64(int64(int8(key))) &&
				firstMemmove.Regs[27] == goroutine &&
				slices.Equal(firstMemmove.Writes, []unicorn.Store{
					{Address: destination, Size: 1, Value: uint64(key)},
				}) && vm.Read(destination, 1)[0] == key &&
				vm.Read(keys.Address, 1)[0] == key,
				"initializer first key: wrong one-byte runtime memmove: pc=%#x watch=%+v regs=%+v writes=%+v key=%#x",
				firstMemmove.PC, firstMemmove.WatchRegs, firstMemmove.Regs, firstMemmove.Writes, key)
			typedReturn := vm.Run(copyType.Address+72, 0, 0,
				copyABI.Address+40, 6)
			require(typedReturn.PC == copyABI.Address+40 &&
				typedReturn.Regs[1] == copyABI.Address+40 &&
				typedReturn.Regs[2] == wrapperSP &&
				typedReturn.Regs[10] == destination+1 &&
				typedReturn.Regs[11] == keys.Address+1 &&
				typedReturn.Regs[12] == 0 &&
				typedReturn.Regs[14] == uint64(int64(int8(key))) &&
				typedReturn.Regs[27] == goroutine &&
				len(typedReturn.Writes) == 0,
				"initializer first key: wrong runtime typed-copy return: pc=%#x regs=%+v writes=%+v",
				typedReturn.PC, typedReturn.Regs, typedReturn.Writes)
			resume = copyABI.Address + 40
		}
		got := vm.Run(resume, 0, copyBytes.Address, afterAssign, 2000)
		require(got.PC == afterAssign && got.Regs[1] == afterAssign && got.Regs[2] == initFrame &&
			got.Regs[27] == goroutine, "initializer key %d: wrong mapassign return", i)
		copyWatch := got
		if i == 0 {
			copyWatch = firstMemmove
		}
		require(copyWatch.Watched && copyWatch.WatchRegs[10] == got.Regs[10]-1 &&
			copyWatch.WatchRegs[11] == keys.Address+uint64(i) && copyWatch.WatchRegs[12] == 1,
			"initializer key %d: native key copy did not receive the exact source and destination", i)
		for _, store := range slices.Concat(call.Writes, hashed.Writes, selected.Writes,
			probeWrites, slotWrites, wrapperWrites, typedCopyWrites, memmoveWrites, got.Writes) {
			require(store.Address+uint64(store.Size) <= successMapSlot || store.Address >= successMapSlot+8,
				"initializer key %d: map slot was written before publication", i)
		}
		require(vm.Read(got.Regs[10]-1, 1)[0] == key &&
			binary.LittleEndian.Uint64(vm.Read(fixtureMap, 8)) == uint64(i+1) &&
			binary.LittleEndian.Uint64(vm.Read(successMapSlot, 8)) == 0,
			"initializer key %d: map insertion did not add the key exactly once before publication", i)
		pc = afterAssign
	}

	got := vm.Run(pc, callerReturn, init.Address+132, 0, 40)
	publication := unicorn.Store{Address: successMapSlot, Size: 8, Value: fixtureMap}
	require(got.PC == callerReturn && got.Regs[1] == callerReturn && got.Regs[2] == callerSP &&
		got.Regs[27] == goroutine && got.Watched && got.WatchRegs[10] == fixtureMap &&
		slices.Equal(got.Writes, []unicorn.Store{publication}),
		"initializer: unexpected publication or return")
	require(bytes.Equal(vm.Read(groupArray, len(wantGroups)), wantGroups),
		"live control and key bytes differ from the independent placement")
	require(binary.LittleEndian.Uint16(vm.Read(tableObject, 2)) == uint16(len(keys.Bytes)) &&
		binary.LittleEndian.Uint16(vm.Read(tableObject+4, 2)) == groupCount*7-uint16(len(keys.Bytes)) &&
		vm.Read(fixtureMap+34, 1)[0] == 0, "initializer: wrong final table counters or writing flag")

	// Keep the actual writable heap image made by the guest. Reload this
	// snapshot into fresh CPUs so the genuine and mutated code see identical
	// data and no stale JIT translations.
	var heap []artifact.Image
	for _, region := range []struct {
		address uint64
		size    int
	}{{fixtureMap, 48}, {directory, 8}, {tableObject, 32}, {groupArray, len(wantGroups)}, {successMapSlot, 8}} {
		heap = append(heap, artifact.Image{Address: region.address, Bytes: vm.Read(region.address, region.size)})
	}
	fmt.Printf("Linked initializer hashed, selected the table, inserted and published all %d keys from its ELF literal. The live groups matched independent placement.\n", len(keys.Bytes))
	return heap
}
