# Architecture of the RISC-V finality proof

[Code tour](../../../docs/code-tour.md) · [Wiki index](../../../wiki/) · [ISA models](../../../wiki/isa-models.md)

This proof connects one symbol in the pinned btcd v0.26.0 ELF to the Bitcoin
absolute finality rule at btc-verified baseline `d16a5c3`. The executable
hash and replay instructions identify the build. The paths below identify
the proof added on top of that baseline. [Artifact and replay](README.md)

```mermaid
flowchart LR
    ELF["Full btcd ELF"] -->|symbol and executable segment| Image["Pinned bytes and entry PC"]
    Image -->|Mapped| Fetch["Fetch and decode"]
    Heap["Go registers and heap"] --> Fetch
    Fetch -->|one architectural step| Trace["Finite execution through return"]
    Rule["Existing absolute lock-time rule"] -->|shared finality theorem| Verdict["x10 equals the Bitcoin verdict"]
    Trace --> Verdict
```

| Component | Responsibility |
| --- | --- |
| [Artifact extractor](internal/artifact/) | Pins the whole-file digest, checks ELF64 little-endian RISC-V, locates the function symbol, and reconciles section offsets with the executable, file-backed load segment. It byte-compares the resulting Lean source. |
| [Instruction decoder](../../../BtcVerified/Impl/Btcd/RiscV/Instruction.lean) | Reads the real 16- or 32-bit encoding. It reconstructs immediates and branch displacements, including sign extension. Compressed forms carry a two-byte fallthrough. |
| [Machine](../../../BtcVerified/Impl/Btcd/RiscV/Machine.lean) | Owns the PC, integer registers and byte-addressed memory. Instruction fetch and data accesses use the same memory. x0 always reads zero. JALR clears bit zero of its destination. |
| [Text mapping](../../../BtcVerified/Impl/Btcd/RiscV/Execution.lean) | Proves each in-range read in mapped memory equals a read of the ELF image. Each proof annotation must decode from the bytes before it can advance the machine. |
| [Go heap representation](../../../BtcVerified/Impl/Btcd/RiscV/Heap.lean) | Relates initial field and slice bytes to the input list. Each load is naturally aligned and disjoint from the writable argument spill. The disjointness lemmas preserve both text and inputs after the store. |
| [Execution proof](../../../BtcVerified/Impl/Btcd/RiscV/Proof.lean) | Follows zero-lock, height, packed time, extended time and sequence-scan paths. It composes finite instruction traces and instantiates the existing consensus equivalence theorem. |

## Entry to return

Go’s internal register ABI supplies x10 as the transaction pointer, the low
32 bits of x11 as signed height, and x12, x13 and x14 as the wall, extended
seconds/monotonic reading and location fields of `time.Time`. Register x2
holds the stack pointer. The input relation requires an even return address
in x1. For example, the live `(*BlockChain).checkBlockContext` call at
`0x2f2e9e` returns to `0x2f2ea2`, which is two-byte aligned.
[Go internal ABI](https://github.com/golang/go/blob/go1.26.11/src/cmd/compile/abi-internal.md) · [Pinned caller source](https://github.com/btcsuite/btcd/blob/280d4d2db6400136f284f121189d9c2942425a78/blockchain/validate.go#L873-L912)

| Symbol offset | What the instructions do |
| --- | --- |
| 0–16 | Spill x14 at `sp + 40`, load the message pointer from `tx + 0`, and zero-extend its four-byte lock time at `msg + 56`. Zero jumps directly to a true return. |
| 20–36 | Construct 500,000,000 and compare unsigned. For a height lock, ADDIW sign-extends the low 32 bits of x11. |
| 40–88 | Check bit 63 of the wall field. For a packed reading, extract the seconds using a left shift by 1 and logical right shift by 31, then add 59,453,308,800. Otherwise use x13. Subtract 62,135,596,800 to convert to Unix seconds, with RV64 wraparound. [Go time representation](https://github.com/golang/go/blob/go1.26.11/src/time/time.go#L140-L189) |
| 92–118 | Compare the lock and cutoff as signed 64-bit values using strict BLT. If the cutoff has yet to pass, load the slice pointer and length from `msg + 8` and `msg + 16`. The zero and past-cutoff paths have separate return sites. |
| 122–158 | The signed range test guards each pointer load. Read the four-byte sequence at `input + 88`. A nonfinal sequence returns false. A final one advances the cursor eight bytes and the signed index by one. Exhausting the slice returns true. |

For the loop induction, `Slots` describes exactly the remaining pointer array.
The signed length equals the current index plus that tail’s length.
`rangeIndex_progress` proves the increment cannot wrap while the guard is
live. Each recursive proof consumes a list element. This yields a finite
trace to return for arbitrary represented lengths, including the empty slice.
The postcondition preserves every register outside x5–x10 and x13 and
specifies the entire final memory as one eight-byte store.

The clock relation also has a direct source check. The binary and Goose
proofs use the same definition, `unixSecondsOfWords`, for x12 and x13.
`Time.unixSeconds_eq_words` proves that this value equals the seconds returned
by the translated Go method for every represented `time.Time`. Run the
source replay to check that theorem on Perennial’s Lean pin. [Shared definition](../../../BtcVerified/Impl/Btcd/Finality.lean) · [Clock bridge](../Unix.lean) · [Source replay](../README.md#replay)

## A trace that stops at a call

The write-barrier proof uses the same fetch and decode rules to specify an intermediate state. Starting at the reservation routine with a three-word request that exceeds the buffer limit, `reaches_flush_of_short` follows the capacity branch, 23 register spills, and the ABI thunk to the entry of `runtime.wbBufFlush`. Its postcondition names the exact stack writes and the return address at the reload block. Proving that the flush body returns, and that retry eventually reserves space, requires a runtime invariant. [Short-buffer theorem](../../../BtcVerified/Impl/Btcd/RiscV/BarrierFlush.lean#L87) · [Tokenizer and runtime](../ScriptVM/README.md#one-byte-returns-and-gos-write-barrier)

## Evidence and trust

The model describes a single hart executing in ordinary readable and
writable user memory, with executable mapped text and successful accesses.
It abstracts virtual-memory translation, permission faults, scheduling and
asynchronous events. The initial Go objects and the selected clock are
hypotheses. The live caller address establishes that the symbol is used;
verifying that the caller selects the BIP113 clock on every relevant block
history requires a separate theorem.

The local decoder and execution semantics for the RV64IMC instructions used
by the binary are part of the trusted ISA model. The tokenizer lookup uses
M-extension multiplication for the record stride. Lean checks each annotation against raw bytes and
proves the result from those definitions. Correspondence of this fragment to
the official Sail model has not been machine-checked. The ISA references
below define the encodings, compressed expansions and architectural effects.
The independent emulator exercises that interpretation on concrete inputs.
[Official RV64I source](https://github.com/riscv/sail-riscv/blob/e81a4367075cb8ca5c1771aeaf3b9495025c4223/model/extensions/I/base_insts.sail) · [Official multiply source](https://github.com/riscv/sail-riscv/blob/e81a4367075cb8ca5c1771aeaf3b9495025c4223/model/extensions/M/mext_insts.sail) · [Official compressed source](https://github.com/riscv/sail-riscv/blob/e81a4367075cb8ca5c1771aeaf3b9495025c4223/model/extensions/C/zca_insts.sail)

Verified Garbage makes two decisions worth carrying forward. Its SHA-256
registration pairs the target's implementation and proof with the algorithm
contract. Its RISC-V ISA and encoder identify their trusted scope explicitly.
Here the local ISA consumes instructions that stock Go has already linked,
and each binary target can reuse the Bitcoin contract. Go’s register ABI
and spill frame belong to the btcd target. [SHA-256 artifact registration](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/Artifacts/Sha256/RISCV64.lean) · [Trusted RISC-V ISA](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Isa.lean) · [Compressed instruction encoder](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Encode.lean)
