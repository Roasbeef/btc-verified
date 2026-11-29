package main

import (
	"debug/elf"

	"btc-verified/verification/btcd/riscv/internal/artifact"
)

type fixture struct {
	tokenizer, table, trampoline, three, reserve, thunk, flush, systemStack artifact.Image
	closure                                                                 artifact.Image
	callbackEntry                                                           uint64
}

func loadFixture(path string) fixture {
	a := artifact.Read(path)
	closure, callback := a.FlushClosure()
	return fixture{
		closure: closure, callbackEntry: callback,
		tokenizer:   a.Code(artifact.TokenizerName, artifact.TokenizerDigest),
		table:       a.Symbol(artifact.OpcodeTableName, artifact.OpcodeTableDigest, elf.STT_OBJECT, elf.PF_R|elf.PF_W),
		trampoline:  a.Code(artifact.TrampolineName, artifact.TrampolineDigest),
		three:       a.Code(artifact.ThreeName, artifact.ThreeDigest),
		reserve:     a.Code(artifact.ReserveName, artifact.ReserveDigest),
		thunk:       a.Code(artifact.FlushThunkName, artifact.FlushThunkDigest),
		flush:       a.Code(artifact.FlushName, artifact.FlushDigest),
		systemStack: a.Code(artifact.SystemStackName, artifact.SystemStackDigest),
	}
}
