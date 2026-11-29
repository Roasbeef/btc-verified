package main

import (
	"debug/elf"

	"btc-verified/verification/btcd/riscv/internal/artifact"
)

type fixture struct {
	callback                                                                      artifact.Image
	goSave, saveG                                                                 artifact.Image
	iscgo                                                                         uint64
	tokenizer, table, trampoline, three, reserve, thunk, flush, work, systemStack artifact.Image
	closure                                                                       artifact.Image
	batchPut                                                                      artifact.Image
	callbackEntry                                                                 uint64
}

func loadFixture(path string) fixture {
	a := artifact.Read(path)
	closure, callback := a.FlushClosure()
	return fixture{
		callback: a.Code(artifact.FlushCallbackName, artifact.FlushCallbackDigest),
		goSave:   a.Code(artifact.GoSaveName, artifact.GoSaveDigest),
		saveG:    a.Code(artifact.SaveGName, artifact.SaveGDigest),
		iscgo:    a.CgoFlag(),
		closure:  closure, callbackEntry: callback,
		tokenizer:   a.Code(artifact.TokenizerName, artifact.TokenizerDigest),
		table:       a.Symbol(artifact.OpcodeTableName, artifact.OpcodeTableDigest, elf.STT_OBJECT, elf.PF_R|elf.PF_W),
		trampoline:  a.Code(artifact.TrampolineName, artifact.TrampolineDigest),
		three:       a.Code(artifact.ThreeName, artifact.ThreeDigest),
		reserve:     a.Code(artifact.ReserveName, artifact.ReserveDigest),
		thunk:       a.Code(artifact.FlushThunkName, artifact.FlushThunkDigest),
		flush:       a.Code(artifact.FlushName, artifact.FlushDigest),
		work:        a.Code("runtime.wbBufFlush1", "abc8cfdfc65ab0620820a202398f4222bedbf17e786c89f44afbb120771c0e3c"),
		batchPut:    a.Code("runtime.(*gcWork).putObjBatch", "0125aebc7d2eae974e23c6274610bf70fd0bc6791a6e9b5c954da7c33acbe542"),
		systemStack: a.Code(artifact.SystemStackName, artifact.SystemStackDigest),
	}
}
