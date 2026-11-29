# Where the RISC-V instruction semantics come from

At byte offset 136 in btcd's linked tokenizer, the two bytes `05 03` advance the script cursor by one. Why can Lean say that? This project defines how to fetch and execute that instruction. Verified Garbage defines an overlapping RISC-V arithmetic operation and an encoder that can produce the same compressed instruction. The current btc-verified proof imports its own decoder and machine. The material adapted from Verified Garbage so far is the target-specific proof workflow and three repository skills. [Tokenizer step](../BtcVerified/Impl/Btcd/RiscV/TokenizerOneByte.lean#L54) · [Local machine imports](../BtcVerified/Impl/Btcd/RiscV/Machine.lean) · [Adapted skills and license](../.agents/skills/)

```mermaid
flowchart TD
    elf["btcd ELF bytes at Next + 136"] --> fetch["btc-verified step and decode16"]
    fetch --> local["execute: addi x6, x6, 1"]
    instr["Verified Garbage Instr.addi"] --> exec["exec: update the destination register"]
    instr --> encode["encode and compress"]
    encode -. "candidate byte agreement" .-> elf
    exec -. "candidate register agreement" .-> local
```

## Start from the linked bytes

The Go compiler and linker have already chosen the instruction width and placed the symbols. The artifact check establishes the identity of the whole executable and compares its symbol contents to the Lean image. The proof assumes that image is mapped at its linked address. The machine reads the low parcel at the program counter, sees a compressed instruction, and decodes `0x0305` as `addi x6, x6, 1`. It adds one to x6 modulo 2⁶⁴ and advances the program counter by two. The subsequent word store publishes the cursor in the tokenizer. Changing the parcel to `0x0309` advances by two cursor positions. Independent emulation observes the next opcode being skipped, and Lean rejects the altered proof. [ELF and replay](../Verification/Btcd/RiscV/README.md) · [Compressed decoder](../BtcVerified/Impl/Btcd/RiscV/Instruction.lean#L101) · [Per-instruction effect](../BtcVerified/Impl/Btcd/RiscV/Machine.lean#L85) · [One-byte proof](../BtcVerified/Impl/Btcd/RiscV/TokenizerOneByte.lean#L54)

The direct-push path uses three more compressed arithmetic parcels: `7d 97` is `C.SRAI x14,63`, `61 8f` is `C.AND x14,x8`, and `81 8e` is `C.SUB x13,x8`. The arithmetic shift propagates the sign of the cursor-minus-capacity difference before the code masks the cursor. The decoder expands these to the existing 64-bit operations, with a new arithmetic-right-shift case in the machine. A checked decoder theorem fixes the three exact parcels from the pinned tokenizer image. The linked push proof must still carry their effects to the cursor update and return. [Compressed ISA definition](https://docs.riscv.org/reference/isa/v20260120/unpriv/c-st-ext.html#_integer_register_immediate_operations) · [Decoder and parcel theorem](../BtcVerified/Impl/Btcd/RiscV/Instruction.lean) · [Machine effect](../BtcVerified/Impl/Btcd/RiscV/Machine.lean)

## Start from Verified Garbage's instruction

Verified Garbage writes a crypto implementation using modeled instructions. For an ordinary destination register, its `exec` case for `addi` checks that the signed immediate fits 12 bits and writes the 64-bit sum. Its encoder produces an instruction word, and its compressor can select the two-byte form when source and destination coincide and the nonzero immediate fits. Its artifact registration pairs a particular implementation with a proof of the algorithm contract for that target. The trusted encoder handles straight-line operations. The assembler and linker lay out control transfers whose displacements depend on placement. [Instruction semantics](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Isa.lean#L384-L403) · [Encoder and compression](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Encode.lean#L281-L312) · [RISC-V SHA-256 registration](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/Artifacts/Sha256/RISCV64.lean)

After subtracting two unsigned key bytes, `runtime.memequal8` uses `SLTIU x10,x5,1` to test whether the difference is zero. Our RV64 machine uses the sign-extended immediate and an unsigned comparison. It produces one exactly when the keys are equal. Replacing the instruction with `ADDI x10,x0,1` leaves the loads and subtraction intact but returns one for every pair. Lean rejects the changed byte-equality claim, and the executable scanner observes it on a real tag collision. [Equality proof](../BtcVerified/Impl/Btcd/RiscV/SuccessProbeKey.lean) · [Replay and full-spend comparisons](../Verification/Btcd/log.md#2026-11-29--probing-the-opcode-map)

## Where a Go frame changes the comparison

| Boundary | Verified Garbage at the inspected revision | btc-verified on the pinned Go binary |
| --- | --- | --- |
| Registers and stack | Ordinary modeled registers use psABI names. The stack pointer is separate. Frame operations maintain 16-byte alignment. | x2 is an architectural register. The write-barrier helper first stores its return address below the incoming stack pointer and then executes `addi x2, x2, -216`. The caller proof accounts for the actual spill addresses and restoration. |
| Memory | A load must be in a readable region, a store in a writable one, and alignment is checked. An invalid access can fault. | Instruction fetch and data share a byte-addressed memory. Proofs assume successful ordinary accesses and prove from separation hypotheses that writes preserve live code and data. |
| Calls | The model describes calls and returns for the crypto routines it emits under the RISC-V ELF psABI. | The proof follows linked jumps, Go's register ABI, and any runtime calls on the path. A return theorem identifies the fetched return instruction, its destination, the result and the caller-visible memory. |

The 216-byte reservation frame gives a concrete limit on reuse. Subtracting 216 changes the stack pointer's residue modulo 16, while the upstream frame abstraction preserves it. To use that abstraction for this path one would need a new relation for the intermediate Go stack states. Both projects identify their ISA definitions as trusted. The official Sail RISC-V model provides another reference for checking selected instructions. Agreement with Sail is still a proof obligation. [Go prologue](../BtcVerified/Impl/Btcd/RiscV/WriteBarrier.lean#L123) · [Local memory assumptions](../Verification/Btcd/RiscV/architecture.md#evidence-and-trust) · [Upstream model assumptions](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Isa.lean#L15-L66)

## A multiplication in the real scanner path

Go hashes the current opcode byte before probing the map. Its linked fallback executes `MUL` for the low half of an unsigned product and `MULHU` for the high half, then combines the halves with XOR. The Lean hash specification instead forms a 128-bit product and takes its two halves. Equality for arbitrary operands connects the specification directly to the executed instructions. This calculation gives us a concrete multiplication to compare with Verified Garbage. The current hash proof uses the local machine. [Linked hash and arithmetic lemma](../BtcVerified/Impl/Btcd/RiscV/SuccessByteHash.lean) · [Machine operations](../BtcVerified/Impl/Btcd/RiscV/Machine.lean)

## What would count as semantic reuse?

A small first theorem could use the actual x6 increment above. Relate the named upstream register to architectural x6, encode and compress the upstream instruction, and prove that our decoder recovers that operation and width from the emitted bytes. Then quantify over the **initial register value** and prove that both steps produce the same 64-bit sum, preserve other ordinary registers and memory, and that our machine advances the PC by two. The address-stride multiplication in the same tokenizer provides a second real case. This is a proposed experiment. The current evidence is source-level agreement on the arithmetic, plus checked local execution and concrete emulator cases. [Linked multiply](../BtcVerified/Impl/Btcd/RiscV/TokenizerLookup.lean#L84) · [Upstream multiply](https://github.com/pyca/verified-garbage/blob/9065d61be416eaa2193499f392c024e72dc6944b/lean/VerifiedGarbage/TCB/RISCV64/Isa.lean#L392)

The architecture-independent part is the Bitcoin rule. A future amd64 btcd proof can use that same rule and many of the same test inputs. It needs an amd64 executable, a binding to its code and data, the amd64 Go calling convention and a separate execution proof. The same applies when comparing with Bitcoin Core. [Target matrix](../reports/Bitcoin%20consensus%20verification%20roadmap.md) · [Code tour](../docs/code-tour.md) · [Wiki index](README.md)
