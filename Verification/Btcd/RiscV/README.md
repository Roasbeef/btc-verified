# btcd finality at the RISC-V instruction level

For the Linux/riscv64 executable below, Lean proves that entering
`blockchain.IsFinalizedTransaction` with a represented transaction and
context reaches the caller’s return address in finitely many instruction
steps. The last step fetches and executes the RET encoding. Register x10 contains exactly 0 or 1, equal to the existing
`TxBody.isLockTimeSatisfied` verdict. The only memory change is the
eight-byte argument spill at `sp + 40`. The theorem covers every input
slice satisfying the heap representation, with no separate proof bound. [Headline theorem](../../../BtcVerified/Impl/Btcd/RiscV/Proof.lean) · [Machine and ABI assumptions](architecture.md)

## Rebuild and verify

From the btc-verified root, with Python 3, Go and elan available, run:

```sh
lake exe cache get
python3 -B Verification/Btcd/RiscV/replay.py
```

The replay downloads the pinned Go toolchain and modules if needed, builds
the **full btcd executable** under `.lake/btcd-riscv64/btcd`, verifies the
ELF, six linked function symbols and the opcode table, then runs Lean and
the axiom audit. The executable is a
research build of the unmodified btcd release. The function was compiled
with the stock optimizer and inlining enabled. To check an existing ELF,
supply its path with `--elf`. [Replay](replay.py) · [Extraction checks](artifact.py) · [btcd release](https://github.com/btcsuite/btcd/releases/tag/v0.26.0)

| Artifact | Pin |
| --- | --- |
| Source | `github.com/btcsuite/btcd@v0.26.0`, module sum `h1:yntnSshlG3+H7dTwIOR4LTFXDPojVBsFORBNN5y5c/c=` |
| Compiler and target | Go 1.26.11, `GOOS=linux`, `GOARCH=riscv64`, `GORISCV64=rva20u64`, `CGO_ENABLED=0` |
| Build flags | `go build -mod=readonly -trimpath -buildvcs=false -o <out> .` |
| ELF SHA-256 | `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`, 16,736,554 bytes |
| Symbol | `github.com/btcsuite/btcd/blockchain.IsFinalizedTransaction`, entry `0x2f0d50`, exclusive end `0x2f0df2`, file offset `0x2e0d50` |
| Symbol SHA-256 | `e05e6856d27b7b0ce59c4f06b2e837bf01282e8503d7b6aa17aab9db4fea4e9e`, 162 bytes, 50 instructions (19 compressed) |

## Check the strict boundary independently

```sh
elf=.lake/btcd-riscv64/btcd
python3 -B Verification/Btcd/RiscV/negative.py "$elf"
uv run --no-project --with unicorn==2.1.4 python -B Verification/Btcd/RiscV/smoke.py "$elf"
```

The first command changes the signed branch from `BLT x6,x7` to
`BGE x7,x6` in a temporary image and updates its decode annotation.
Both instructions are legal. The altered one accepts equality. The command also checks the inclusive
cursor boundary, a changed opcode-record stride, a skipped byte and the runtime buffer’s exact-fit boundary. The finality operands
decode and the original verdict proof fails. The second command runs the
actual bytes in a separate RISC-V emulator, checking the result, return PC,
preserved registers and writes. It also runs the mutant. At lock time 1,
height 1 and input sequence 0, the original returns 0 and the mutant
returns 1. The emulator is optional for replaying the theorem.
[Negative control](negative.py) · [Emulator cases](smoke.py) · [Lab notebook](../log.md)

The project’s `lake build` checks the theorem and axiom audit using the
checked-in image declaration. Run the Python replay to check that source
against the pinned ELF. The proof uses btc-verified’s Lean toolchain and
imports the same word contract and Bitcoin rule as the Goose experiment.
[ELF bytes](../../../BtcVerified/Impl/Btcd/RiscV/Image.lean) · [Source-level proof](../README.md)
