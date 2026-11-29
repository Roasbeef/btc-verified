# btcd finality at the RISC-V instruction level

[Code tour](../../../docs/code-tour.md) · [Wiki index](../../../wiki/) · [ISA models](../../../wiki/isa-models.md)

For the Linux/riscv64 executable below, Lean proves that entering
`blockchain.IsFinalizedTransaction` with a represented transaction and
context reaches the caller’s return address in finitely many instruction
steps. The last step fetches and executes the RET encoding. Register x10 contains exactly 0 or 1, equal to the existing
`TxBody.isLockTimeSatisfied` verdict. The only memory change is the
eight-byte argument spill at `sp + 40`. The theorem covers every input
slice satisfying the heap representation, with no separate proof bound. [Headline theorem](../../../BtcVerified/Impl/Btcd/RiscV/Proof.lean) · [Machine and ABI assumptions](architecture.md)

## Rebuild and verify

Run the build and proof replay from the btc-verified root with Go and elan installed.

```sh
lake exe cache get
go -C Verification/Btcd/RiscV run ./replay
```

The replay downloads the pinned Go toolchain and modules if needed, builds
the **full btcd executable** under `.lake/btcd-riscv64/btcd`, verifies the
ELF, linked instruction images, the read-only closure descriptor, loader-initialized globals and the opcode table, then runs Lean and
the axiom audit. The executable is a
research build of the unmodified btcd release. The function was compiled
with the stock optimizer and inlining enabled. To check an existing ELF,
supply its absolute path with `--elf`. [Replay](replay/) · [Extraction checks](internal/artifact/) · [btcd release](https://github.com/btcsuite/btcd/releases/tag/v0.26.0)

| Artifact | Pin |
| --- | --- |
| Source | `github.com/btcsuite/btcd@v0.26.0`, module sum `h1:yntnSshlG3+H7dTwIOR4LTFXDPojVBsFORBNN5y5c/c=` |
| Compiler and target | Go 1.26.11, `GOOS=linux`, `GOARCH=riscv64`, `GORISCV64=rva20u64`, `CGO_ENABLED=0` |
| Build flags | `go build -mod=readonly -trimpath -buildvcs=false -o <out> .` |
| ELF SHA-256 | `58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5`, 16,736,554 bytes |
| Symbol | `github.com/btcsuite/btcd/blockchain.IsFinalizedTransaction`, entry `0x2f0d50`, exclusive end `0x2f0df2`, file offset `0x2e0d50` |
| Symbol SHA-256 | `e05e6856d27b7b0ce59c4f06b2e837bf01282e8503d7b6aa17aab9db4fea4e9e`, 162 bytes, 50 instructions (19 compressed) |

The same ELF contains the tokenizer, separator handler, and Go runtime code. For a short write-barrier buffer, Lean starts at the reservation entry, checks the capacity branch and 23 register spills, then follows the ABI thunk to the flush body entry. The theorem specifies the stack writes and saved return PC. From flush entry, the [discard path](../../../BtcVerified/Impl/Btcd/RiscV/FlushDiscard.lean) resets the cursor and returns. The [ordinary path](../../../BtcVerified/Impl/Btcd/RiscV/FlushSystemStack.lean) reaches the linked system-stack routine with its function argument. On each represented runtime stack the linked switch reaches the callback. With sufficient stack the callback passes the current processor to `runtime.wbBufFlush1`. A separate processor theorem reaches the branch on its computed word count with threshold 512 and exact frame and register state. Its caller still owes cursor validity; heap writes and the retry remain open. [Processor prefix](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkPrefix.lean) · [Flush branch](../../../BtcVerified/Impl/Btcd/RiscV/BarrierFlush.lean#L122) · [Short-buffer theorem](../../../BtcVerified/Impl/Btcd/RiscV/BarrierFlush.lean#L87) · [Script VM proof](../ScriptVM/README.md#one-byte-returns-and-gos-write-barrier)

To check an existing executable or regenerate the Lean image declarations, pass the absolute path. The extractor compares the generated files by default. Use `--write` to replace those files with the authenticated images.

```sh
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./replay --elf "$elf"
go -C Verification/Btcd/RiscV run ./artifact --write "$elf"
```

## Native Unicorn setup

The emulator commands (`finality`, `separator`, `tokenizer`, `onebyte` and `successscan`) use cgo to call the host's native Unicorn 2.1.4 library. Install matching headers and library for the machine running the emulator. In the shell that runs the emulators, obtain the compiler and linker flags from its pkg-config entry.

```sh
pkg-config --exact-version=2.1.4 unicorn &&
  export CGO_CFLAGS="$(pkg-config --cflags unicorn)" \
         CGO_LDFLAGS="$(pkg-config --libs unicorn)"
```

For an installation without a pkg-config entry, set `unicorn_prefix` to the installation directory containing `include/unicorn/unicorn.h` and `lib/libunicorn` with the host library suffix. The runtime search path lets the emulator load the library from that directory.

```sh
unicorn_prefix=/absolute/path/to/unicorn-2.1.4
export CGO_CFLAGS="-I$unicorn_prefix/include"
export CGO_LDFLAGS="-L$unicorn_prefix/lib -Wl,-rpath,$unicorn_prefix/lib -lunicorn"
```

The artifact extractor, proof replay, and negative controls use the Go standard library. The linked Linux/riscv64 target itself is built with cgo disabled. [Host bindings](internal/unicorn/) · [Target build](replay/)

The `onebyte` driver also stops the real `runtime.wbBufFlush1` at its first
capacity branch. Fixtures with three and 513 buffered words check the +66 and
+714 successors, two ordered return-address stores, the register file and the
unchanged P cursor. The three-word fixture resumes the same guest state to
+78 and checks two more stack stores and the P cursor reset. The fixtures
set valid cursors; the local branch theorem itself only computes the word
count from the supplied cursor. A composed theorem checks processor entry
through the ordinary +78 reset with explicit separation premises. The guest
then checks both values of the linked shading flag: zero reaches +100 and
nonzero reaches +124 with no further memory writes. The zero case continues
to the common scan header at +184 with two exact stack stores. Three zero
buffered words then take three finite skip iterations and reach the exit
branch at +648 with no additional writes. With x9 zero, the linked exit
calls `runtime.(*gcWork).putObjBatch` at `0x3fba0`. The guest maps that
symbol from the pinned ELF and stops before its first instruction; the
callee's effects remain open.
[Replay](onebyte/flush.go) · [Branch theorem](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkPrefix.lean) · [Reset theorem](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkThroughReset.lean) · [Shading theorem](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkShadeBranch.lean) · [Zero path](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkZeroShade.lean) · [Exit call](../../../BtcVerified/Impl/Btcd/RiscV/FlushWorkZeroExit.lean)

The `tokenizer` driver replays the concrete `02 aa bb` direct-push branch
from `Next+206` to +244. It checks both frame stores, cursor three, exact
registers and unchanged script bytes. The barrier choice then reaches +272
when disabled or the linked trampoline at `0x282080` when enabled. The
disabled continuation writes the opcode record and two-byte payload length
and capacity, then the payload pointer, and returns true through the linked
epilogue. A Lean theorem composes the disabled path from the represented
width branch through RET. An entry theorem derives those post-store readbacks
from initial values and separation. The bridge
from final heap fields to the independent token remains open.
[Replay](tokenizer/direct_push.go) · [Cursor theorem](../../../BtcVerified/Impl/Btcd/RiscV/TokenizerDirectPayload.lean) · [Barrier theorem](../../../BtcVerified/Impl/Btcd/RiscV/TokenizerDirectBarrierChoice.lean) · [Entry readbacks](../../../BtcVerified/Impl/Btcd/RiscV/TokenizerDirectReadbacks.lean)

## Check the strict boundary independently

Run from the repository root after setting up Unicorn for the emulator.

```sh
elf="$PWD/.lake/btcd-riscv64/btcd"
go -C Verification/Btcd/RiscV run ./negative "$elf"
go -C Verification/Btcd/RiscV run ./finality "$elf"
go -C Verification/Btcd/RiscV run ./successscan "$elf"
```

The `successscan` driver runs the linked opcode map initializer on an empty, preallocated 128-slot table. For each of its 87 assignments, it checks the byte hash at `mapassign +96`, the table pointer and exact two writes at +282, then resumes the same guest VM through key copy and publication. On the first insertion, it also checks the empty-group branch at +604 and all eight stack writes from +282. It then checks lane-zero vacancy selection, 112 available growth slots, and unchanged memory at +820. The same guest execution reaches the first `typedmemmove` call with its key type, destination and source, exactly two stack writes, and unchanged map heap before the callee. It then resumes all 87 insertions and runs every complete one-byte script on the resulting heap. With the fixture's seed, opcodes `0x54` and `0x89` have the same seven-bit tag, `0x49`. The linked comparison rejects the former and accepts the latter. The driver changes `memequal8+12` from `SLTIU x10,x5,1` to `ADDI x10,x0,1` and reruns the same input and heap. The scanner now returns true for `0x54`. The `negative` command applies the same change to the Lean image and checks that the proof fails at byte equality. [Initializer checkpoints](successscan/initialize.go) · [Vacancy theorem](../../../BtcVerified/Impl/Btcd/RiscV/SuccessAssignVacancy.lean) · [Copy-call theorem](../../../BtcVerified/Impl/Btcd/RiscV/SuccessAssignSlot.lean) · [Nonempty replay](successscan/nonempty.go) · [Equality theorem](../../../BtcVerified/Impl/Btcd/RiscV/SuccessProbeKey.lean)

The first insertion replay also executes the authenticated
`internal/runtime/maps.typedmemmove` wrapper to the first instruction of
`runtime.typedmemmove`. It checks the stack-guard read, 32-byte frame,
argument registers, ordered return-address stores and unchanged map heap.
The guest then follows the disabled-barrier, distinct-pointer runtime path
to `runtime.memmove`, checking one-byte size, arguments, its 40-byte frame,
and unchanged map heap. The first insertion's destination is below its
source, so the guest executes the forward one-byte path through RET. The
Lean theorem and replay check its single byte store, pointer increments,
zero remaining length and return frame. The guest then checks the linked
`runtime.typedmemmove` epilogue to the wrapper return address with no new
stores; a Lean theorem composes that path. The backward address-order theorem
is separate and was not exercised by this fixture. The wrapper and map
insertion returns remain open. [Wrapper theorem](../../../BtcVerified/Impl/Btcd/RiscV/SuccessTypedCopy.lean) · [Typed-copy return](../../../BtcVerified/Impl/Btcd/RiscV/SuccessTypedCopyReturn.lean) · [Guest checkpoint](successscan/initialize.go)

The negative control changes the signed branch from `BLT x6,x7` to
`BGE x7,x6` in a temporary image and updates its decode annotation.
Both instructions are legal. The altered one accepts equality. The command also checks the inclusive
cursor boundary, a changed opcode-record stride, a skipped byte, the runtime buffer’s exact-fit boundary and both scanner return instructions. Changing the separate exhaustion instruction at +244 makes a complete empty call return true in Unicorn and breaks its Lean return proof. The finality operands
decode and the original verdict proof fails. The finality emulator runs the
actual bytes and checks the result, return PC, preserved registers and writes.
It also runs the altered bytes. At lock time 1, height 1 and input sequence 0,
the original returns 0 and the altered function returns 1.
[Negative control](negative/) · [Emulator cases](finality/) · [Lab notebook](../log.md)

The project's `lake build` checks the theorem and axiom audit using the
checked-in image declarations. The artifact replay also checks those declarations
against the pinned ELF. The proof uses btc-verified's Lean toolchain and
imports the same word contract and Bitcoin rule as the Goose experiment.
[ELF bytes](../../../BtcVerified/Impl/Btcd/RiscV/Image.lean) · [Source-level proof](../README.md)
