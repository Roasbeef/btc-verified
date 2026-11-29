package main

import (
	"debug/elf"

	"btc-verified/verification/btcd/riscv/internal/artifact"
)

type fixture struct {
	tokenizer, table, trampoline, three, reserve, thunk, flush artifact.Image
}

func loadFixture(path string) fixture {
	a := artifact.Read(path)
	return fixture{
		tokenizer:  a.Code(artifact.TokenizerName, artifact.TokenizerDigest),
		table:      a.Symbol(artifact.OpcodeTableName, artifact.OpcodeTableDigest, elf.STT_OBJECT, elf.PF_R|elf.PF_W),
		trampoline: a.Code(artifact.TrampolineName, artifact.TrampolineDigest),
		three:      a.Code(artifact.ThreeName, artifact.ThreeDigest),
		reserve:    a.Code(artifact.ReserveName, artifact.ReserveDigest),
		thunk:      a.Code(artifact.FlushThunkName, artifact.FlushThunkDigest),
		flush:      a.Code(artifact.FlushName, artifact.FlushDigest),
	}
}
