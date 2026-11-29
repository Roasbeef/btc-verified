"""Check Next stopping, ordinal updates and all 256 opcode width branches in Unicorn 2.1.4."""

import argparse
from pathlib import Path
import struct

from unicorn import Uc, UC_ARCH_RISCV, UC_HOOK_CODE, UC_HOOK_MEM_WRITE, UC_MODE_RISCV64
from unicorn.riscv_const import UC_RISCV_REG_PC, UC_RISCV_REG_X0

from artifact import OPCODE_TABLE, OPCODE_TABLE_SHA256, TOKENIZER, TOKENIZER_SHA256, extract

GOROUTINE, TOKEN, SP, RETURN = 0x101000, 0x102000, 0x103800, 0x400002
FRAME = SP - 168
LOOKUP = 78
WIDTH_BRANCHES = (136, 206)
TABLE_SLOT = 0xaf75a0
DATA = GOROUTINE + 256
MASK64 = (1 << 64) - 1


def run(entry, code, offset, length, error, ordinal, *, script=None, table=None):
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(entry & ~4095, 8192)
    vm.mem_write(entry, code)
    vm.mem_map(GOROUTINE, 3 * 4096)
    vm.mem_map(RETURN & ~4095, 4096)
    registers = list(range(32))
    registers[1], registers[2], registers[10], registers[27] = RETURN, SP, TOKEN, GOROUTINE
    for i, value in enumerate(registers):
        vm.reg_write(UC_RISCV_REG_X0 + i, value)
    vm.mem_write(GOROUTINE + 16, struct.pack("<Q", SP - 1024))
    vm.mem_write(TOKEN + 8, struct.pack("<Q", length))
    vm.mem_write(TOKEN + 28, struct.pack("<iI", offset, ordinal))
    vm.mem_write(TOKEN + 72, struct.pack("<Q", error))
    writes = []
    vm.hook_add(UC_HOOK_MEM_WRITE, lambda _, __, addr, size, value, ___:
                writes.append((addr, size, value)))
    stops = (LOOKUP,)
    if script is not None:
        base, records = table
        page = base & ~4095
        limit = max(TABLE_SLOT + 8, base + len(records))
        vm.mem_map(page, (limit - page + 4095) & ~4095)
        vm.mem_write(base, records)
        vm.mem_write(TABLE_SLOT, struct.pack("<Q", base))
        vm.mem_write(TOKEN, struct.pack("<Q", DATA))
        vm.mem_write(DATA, script)
        stops = WIDTH_BRANCHES
    for off in stops:
        vm.hook_add(UC_HOOK_CODE, lambda cpu, addr, size, _: cpu.emu_stop(),
                    begin=entry + off, end=entry + off)
    vm.emu_start(entry, RETURN, count=60)
    pc = vm.reg_read(UC_RISCV_REG_PC)
    active = pc != RETURN
    if active and pc - entry not in stops:
        raise ValueError(f"unexpected PC {pc:#x}")
    expected = [(FRAME, 8, RETURN)] * 2
    if active:
        expected.append((TOKEN + 32, 4, (ordinal + 1) & 0xffffffff))
        registers[2] = FRAME
    else:
        registers[10] = 0
    if writes != expected:
        raise ValueError(f"unexpected memory writes {writes}")
    scratch = {5, 6, 7}
    if script is not None and active:
        word = vm.reg_read(UC_RISCV_REG_X0 + 12)
        record = vm.reg_read(UC_RISCV_REG_X0 + 5)
        scratch = {5, 12}
        registers[6:10] = [offset, length, offset, DATA]
        registers[13] = (word - 1) & MASK64
    for i in set(range(32)) - scratch:
        if vm.reg_read(UC_RISCV_REG_X0 + i) != registers[i]:
            raise ValueError(f"unexpected x{i}")
    if script is not None and active:
        return pc - entry, record, word
    return active


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    binary = parser.parse_args().elf.read_bytes()
    entry, code = extract(binary, TOKENIZER, TOKENIZER_SHA256)
    # Include successful first and subsequent attempts, EOF and a sticky error.
    cases = [(0, 1, 0, 0xffffffff, True), (3, 4, 0, 0, True),
             (4, 4, 0, 1, False), (0, 0, 0, 0xffffffff, False),
             (5, 4, 0, 1, False), (0, 4, 1, 7, False)]
    for offset, length, error, ordinal, active in cases:
        if run(entry, code, offset, length, error, ordinal) != active:
            raise ValueError("tokenizer selected the wrong basic block")
    # Replace BLT x5,x6 with BGE x6,x5, taking the opcode path on equality.
    mutant = bytearray(code)
    if struct.unpack_from("<I", code, 52) != (0x0062c863,):
        raise ValueError("missing strict cursor comparison")
    struct.pack_into("<I", mutant, 52, 0x00535863)
    if not run(entry, bytes(mutant), 4, 4, 0, 1):
        raise ValueError("mutant did not advance at end of script")
    print("Six tokenizer cases passed. The mutant advanced the opcode counter at EOF.")

    table = extract(binary, OPCODE_TABLE, OPCODE_TABLE_SHA256, symbol_type=1, flags=6)
    for op in range(256):
        # One prior two-byte push ends at offset three and has ordinal zero.
        script = bytes([2, 0xaa, 0xbb, op])
        actual = run(entry, code, 3, len(script), 0, 0, script=script, table=table)
        width = op + 1 if op <= 75 else {76: -1, 77: -2, 78: -4}.get(op, 1)
        expected = (136 if width == 1 else 206, table[0] + 40 * op, width & MASK64)
        if actual != expected:
            raise ValueError(f"opcode {op:#x}: observed {actual}, expected {expected}")
    # Shorten the record stride and inspect a byte for which the branch changes.
    mutant = bytearray(code)
    if struct.unpack_from("<I", code, 114) != (0x02800693,):
        raise ValueError("missing 40-byte record stride")
    struct.pack_into("<I", mutant, 114, 0x02000693)
    script = bytes([0xab])
    branch, record, word = run(entry, bytes(mutant), 0, 1, 0, 0xffffffff,
                               script=script, table=table)
    if record != table[0] + 32 * 0xab or branch != 206 or word == 1:
        raise ValueError("mutated stride did not change the OP_CODESEPARATOR width branch")
    print("All 256 opcode lookups passed. A stride of 32 sent OP_CODESEPARATOR to +206.")


if __name__ == "__main__":
    main()
