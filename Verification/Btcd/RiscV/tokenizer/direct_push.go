package main

import (
	"bytes"
	"encoding/binary"
	"log"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const (
	directPayloadOffset = 244
	directBarrierFlag   = 0xb1c310
	directBarrierTarget = 0x282080
)

// runDirectPushCheckpoint checks the bounded direct-push block and both linked
// write-barrier successors before either path publishes the new token fields.
func runDirectPushCheckpoint(image, table, trampoline artifact.Image) {
	for _, flag := range []uint32{0, 1} {
		runDirectPushBarrierCheckpoint(image, table, trampoline, flag)
	}
}

// runDirectPushBarrierCheckpoint checks one value of the guest barrier flag.
func runDirectPushBarrierCheckpoint(image, table, trampoline artifact.Image, flag uint32) {
	vm := unicorn.New()
	defer vm.Close()
	vm.MapBytes(image.Address, image.Bytes)
	vm.MapBytes(table.Address, table.Bytes)
	vm.Map(goroutine, 3*4096)
	vm.Map(returnPC&^4095, 4096)
	if trampoline.Address != directBarrierTarget {
		log.Fatalf("direct push trampoline at %#x, want %#x", trampoline.Address,
			directBarrierTarget)
	}
	vm.MapBytes(trampoline.Address, trampoline.Bytes)

	regs := [32]uint64{}
	for i := range regs {
		regs[i] = uint64(i)
	}
	record := table.Address + 2*40
	regs[2] = frame
	regs[5] = record
	regs[6] = 0
	regs[7] = 3
	regs[8] = 0
	regs[9] = scriptData
	regs[10] = token
	regs[12] = 3
	regs[13] = 2
	vm.SetRegs(regs)

	var capacity [8]byte
	binary.LittleEndian.PutUint64(capacity[:], 3)
	vm.Write(token+16, capacity[:])
	script := []byte{0x02, 0xaa, 0xbb}
	vm.Write(scriptData, script)
	oldOpcode := table.Address + 40*0xab
	vm.Write(token+40, binary.LittleEndian.AppendUint64(nil, oldOpcode))
	vm.Write(frame, binary.LittleEndian.AppendUint64(nil, returnPC))
	vm.MapBytes(directBarrierFlag, binary.LittleEndian.AppendUint32(nil, flag))

	got := vm.Run(image.Address+otherWidthOffset, 0, 0,
		image.Address+directPayloadOffset, 20)
	if got.PC != image.Address+directPayloadOffset {
		log.Fatalf("direct push stopped at %#x, want %#x", got.PC,
			image.Address+directPayloadOffset)
	}

	wantWrites := []unicorn.Store{
		{Address: frame + 176, Size: 8, Value: token},
		{Address: frame + 72, Size: 8, Value: record},
		{Address: token + 28, Size: 4, Value: 3},
	}
	if !slices.Equal(got.Writes, wantWrites) {
		log.Fatalf("direct push stores %+x, want %+x", got.Writes, wantWrites)
	}

	wantRegs := regs
	wantRegs[6] = 3
	wantRegs[7] = 3
	wantRegs[9] = scriptData
	wantRegs[11] = 1
	wantRegs[13] = 3
	wantRegs[14] = 0
	if got.Regs != wantRegs {
		log.Fatalf("direct push registers\ngot  %+x\nwant %+x", got.Regs, wantRegs)
	}

	cursor := binary.LittleEndian.Uint32(vm.Read(token+28, 4))
	if cursor != 3 || !bytes.Equal(vm.Read(scriptData, 3), script) {
		log.Fatalf("direct push cursor %d or script %x changed", cursor,
			vm.Read(scriptData, 3))
	}
	if opcode := binary.LittleEndian.Uint64(vm.Read(token+40, 8)); opcode != oldOpcode {
		log.Fatalf("direct push changed old opcode before barrier: %#x", opcode)
	}
	if published := vm.Read(token+48, 24); !bytes.Equal(published, make([]byte, 24)) {
		log.Fatalf("direct push published payload before barrier: %x", published)
	}

	barrier := vm.Run(got.PC, 0, 0, image.Address+272, 8, directBarrierTarget)
	if len(barrier.Writes) != 0 {
		log.Fatalf("direct push barrier flag %d wrote %+v", flag, barrier.Writes)
	}
	wantBarrierRegs := wantRegs
	wantPC := image.Address + 272
	if flag == 0 {
		wantBarrierRegs[6] = 0
	} else {
		wantPC = directBarrierTarget
		wantBarrierRegs[1] = image.Address + 264
		wantBarrierRegs[6] = oldOpcode
	}
	if barrier.PC != wantPC || barrier.Regs != wantBarrierRegs {
		log.Fatalf("direct push barrier flag %d stopped at %#x with regs %+x; want PC %#x and regs %+x",
			flag, barrier.PC, barrier.Regs, wantPC, wantBarrierRegs)
	}
	if cursor := binary.LittleEndian.Uint32(vm.Read(token+28, 4)); cursor != 3 {
		log.Fatalf("direct push barrier flag %d changed cursor to %d", flag, cursor)
	}
	if opcode := binary.LittleEndian.Uint64(vm.Read(token+40, 8)); opcode != oldOpcode {
		log.Fatalf("direct push barrier flag %d changed opcode to %#x", flag, opcode)
	}
	if flag == 0 {
		published := vm.Run(barrier.PC, 0, 0, image.Address+304, 12)
		wantPublishedRegs := wantBarrierRegs
		wantPublishedRegs[5], wantPublishedRegs[6] = 2, 1
		wantPublishedWrites := []unicorn.Store{
			{Address: token + 40, Size: 8, Value: record},
			{Address: token + 56, Size: 8, Value: 2},
			{Address: token + 64, Size: 8, Value: 2},
		}
		if published.PC != image.Address+304 || published.Regs != wantPublishedRegs ||
			!slices.Equal(published.Writes, wantPublishedWrites) {
			log.Fatalf("direct push length publication stopped at %#x with regs %+x and writes %+x",
				published.PC, published.Regs, published.Writes)
		}
		if binary.LittleEndian.Uint64(vm.Read(token+40, 8)) != record ||
			binary.LittleEndian.Uint64(vm.Read(token+48, 8)) != 0 ||
			binary.LittleEndian.Uint64(vm.Read(token+56, 8)) != 2 ||
			binary.LittleEndian.Uint64(vm.Read(token+64, 8)) != 2 ||
			!bytes.Equal(vm.Read(scriptData, 3), script) {
			log.Fatal("direct push length publication changed an unexpected field or script byte")
		}
		pointer := vm.Run(published.PC, 0, 0, image.Address+340, 8)
		wantPointerRegs := wantPublishedRegs
		wantPointerRegs[5], wantPointerRegs[6] = 0, scriptData+1
		if pointer.PC != image.Address+340 || pointer.Regs != wantPointerRegs ||
			!slices.Equal(pointer.Writes, []unicorn.Store{
				{Address: token + 48, Size: 8, Value: scriptData + 1},
			}) || binary.LittleEndian.Uint64(vm.Read(token+48, 8)) != scriptData+1 {
			log.Fatalf("direct push pointer publication stopped at %#x with regs %+x and writes %+x",
				pointer.PC, pointer.Regs, pointer.Writes)
		}
		returned := vm.Run(pointer.PC, returnPC, 0, 0, 8)
		wantReturnedRegs := wantPointerRegs
		wantReturnedRegs[1], wantReturnedRegs[2], wantReturnedRegs[10] = returnPC, stack, 1
		if returned.PC != returnPC || returned.Regs != wantReturnedRegs ||
			len(returned.Writes) != 0 ||
			binary.LittleEndian.Uint64(vm.Read(frame, 8)) != returnPC ||
			!bytes.Equal(vm.Read(scriptData, 3), script) {
			log.Fatalf("direct push return reached %#x with regs %+x and writes %+x",
				returned.PC, returned.Regs, returned.Writes)
		}
	}
}
