package main

import (
	"bytes"
	"encoding/binary"
	"log"
	"slices"

	"btc-verified/verification/btcd/riscv/internal/artifact"
	"btc-verified/verification/btcd/riscv/internal/unicorn"
)

const directPayloadOffset = 244

// runDirectPushCheckpoint executes only the bounded direct-push block proved
// in Lean. It stops after publishing cursor three and before the first write
// barrier load.
func runDirectPushCheckpoint(image, table artifact.Image) {
	vm := unicorn.New()
	defer vm.Close()
	vm.MapBytes(image.Address, image.Bytes)
	vm.Map(goroutine, 3*4096)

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
	if published := vm.Read(token+40, 32); !bytes.Equal(published, make([]byte, 32)) {
		log.Fatalf("direct push published payload or opcode before barrier: %x", published)
	}
}
