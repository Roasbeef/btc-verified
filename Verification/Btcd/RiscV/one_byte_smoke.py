"""Execute Next through its one-byte return, including the non-flushing Go write barrier."""

import argparse
from pathlib import Path
import struct

from unicorn import Uc, UC_ARCH_RISCV, UC_HOOK_CODE, UC_HOOK_MEM_WRITE, UC_MODE_RISCV64
from unicorn.riscv_const import UC_RISCV_REG_PC, UC_RISCV_REG_X0

from artifact import BARRIER_IMAGES, OPCODE_TABLE, OPCODE_TABLE_SHA256, TOKENIZER, TOKENIZER_SHA256, extract
from tokenizer_smoke import DATA, FRAME, GOROUTINE, RETURN, SP, TABLE_SLOT, TOKEN

FLAG = 0xb1c310
M, P, BUF = 0x104000, 0x105000, 0x109000
NEXT = P + 0x2550


def run(code, table, runtime, op, flag, capacity):
    entry = code[0]
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    pages = set()

    def map_bytes(addr, buf):
        for page in range(addr & ~4095, addr + len(buf), 4096):
            if page not in pages:
                vm.mem_map(page, 4096)
                pages.add(page)
        vm.mem_write(addr, buf)

    def word(addr, value):
        map_bytes(addr, struct.pack("<Q", value))

    for addr, buf in [code, table, *runtime]:
        map_bytes(addr, buf)
    record = table[0] + 40 * op
    old_op = table[0] + 2 * 40
    old_data = DATA + 1
    script = bytes([2, 0xaa, 0xbb, op, 0x51])
    for addr, value in [(TABLE_SLOT, table[0]), (FLAG, flag), (NEXT, BUF), (NEXT + 8, BUF + capacity),
                        (GOROUTINE + 16, SP - 1024), (GOROUTINE + 48, M), (M + 208, P),
                        (TOKEN, DATA), (TOKEN + 8, len(script)), (TOKEN + 16, len(script)),
                        (TOKEN + 40, old_op), (TOKEN + 48, old_data), (TOKEN + 56, 2),
                        (TOKEN + 64, 4), (FRAME, 0), (BUF, 0), (RETURN, 0)]:
        word(addr, value)
    map_bytes(DATA, script)
    map_bytes(TOKEN + 28, struct.pack("<iI", 3, 0))
    regs = list(range(32))
    regs[1], regs[2], regs[10], regs[27] = RETURN, SP, TOKEN, GOROUTINE
    for i, value in enumerate(regs):
        vm.reg_write(UC_RISCV_REG_X0 + i, value)
    writes = []
    vm.hook_add(UC_HOOK_MEM_WRITE, lambda _, __, addr, size, value, ___:
                writes.append((addr, size, value)))
    flush = runtime[-1][0] + 68
    vm.hook_add(UC_HOOK_CODE, lambda cpu, *_: cpu.emu_stop(), begin=flush, end=flush)
    vm.emu_start(entry, RETURN, count=150)
    pc = vm.reg_read(UC_RISCV_REG_PC)
    cursor, ordinal = struct.unpack("<II", vm.mem_read(TOKEN + 28, 8))
    expected = [(FRAME, 8, RETURN)] * 2 + [(TOKEN + 32, 4, 1), (TOKEN + 28, 4, cursor)]
    if flag:
        saved = FRAME - 216
        expected += [(saved, 8, entry + 166)] * 2 + [(saved + 192, 8, TOKEN), (saved + 200, 8, 11)]
        if pc == flush:
            if writes != expected or (cursor, ordinal) != (4, 1):
                raise ValueError("incorrect transition to the flush block")
            return pc, cursor
        expected += [(NEXT, 8, BUF + 24), (BUF, 8, record), (BUF + 8, 8, old_op),
                     (BUF + 16, 8, old_data)]
        regs[24], regs[31] = BUF, P + 0x2000
    expected += [(TOKEN + 40, 8, record), (TOKEN + 56, 8, 0),
                 (TOKEN + 64, 8, 0), (TOKEN + 48, 8, 0)]
    regs[5:11] = [record, old_op if flag else 0, old_data if flag else len(script), 3, DATA, 1]
    regs[12:14] = [1, 0]
    if pc != RETURN or ordinal != 1 or writes != expected:
        raise ValueError(f"unexpected return or stores: PC {pc:#x}, ordinal {ordinal}, {writes}")
    actual = [vm.reg_read(UC_RISCV_REG_X0 + i) for i in range(32)]
    if actual != regs or struct.unpack("<4Q", vm.mem_read(TOKEN + 40, 32)) != (record, 0, 0, 0):
        raise ValueError("incorrect returned registers, opcode, or slice")
    next_free, limit = struct.unpack("<2Q", vm.mem_read(NEXT, 16))
    if (next_free, limit) != (BUF + (24 if flag else 0), BUF + capacity):
        raise ValueError("incorrect buffer cursor or exclusive end after publication")
    if bytes(vm.mem_read(DATA, len(script))) != script:
        raise ValueError("script backing bytes changed")
    return pc, cursor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    binary = parser.parse_args().elf.read_bytes()
    entry, code = extract(binary, TOKENIZER, TOKENIZER_SHA256)
    table = extract(binary, OPCODE_TABLE, OPCODE_TABLE_SHA256, symbol_type=1, flags=6)
    runtime = [extract(binary, name, digest) for name, digest, _ in BARRIER_IMAGES]
    for op in [0, *range(0x4f, 256)]:
        for flag, room in [(0, 0), (1, 24), (0x100, 32)]:
            if run((entry, code), table, runtime, op, flag, room) != (RETURN, 4):
                raise ValueError(f"wrong next position for opcode {op:#x}")
    flush = runtime[-1][0] + 68
    if run((entry, code), table, runtime, 0xab, 1, 16) != (flush, 4):
        raise ValueError("short reservation did not reach the flush path")
    # Changing the unsigned capacity comparison sends an exact fit to the flush path.
    reserve, original = runtime[-1]
    inclusive = bytearray(original)
    if struct.unpack_from("<I", original, 38) != (0x00bfef63,):
        raise ValueError("missing unsigned buffer capacity comparison")
    struct.pack_into("<I", inclusive, 38, 0x01f5ff63)
    altered = [*runtime[:-1], (reserve, bytes(inclusive))]
    if run((entry, code), table, altered, 0xab, 1, 24) != (flush, 4):
        raise ValueError("altered capacity comparison did not flush the exact fit")
    # Change C.ADDI x6,1 to the legal C.ADDI x6,2.
    mutant = bytearray(code)
    if struct.unpack_from("<H", code, 136) != (0x0305,):
        raise ValueError("missing one-byte cursor increment")
    struct.pack_into("<H", mutant, 136, 0x0309)
    if run((entry, bytes(mutant)), table, runtime, 0xab, 1, 24) != (RETURN, 5):
        raise ValueError("changed instruction did not skip the following opcode")
    print("534 one-byte returns passed. A short buffer reached the flush block.")
    print("The legal cursor mutation skipped the next opcode after OP_CODESEPARATOR.")


if __name__ == "__main__":
    main()
