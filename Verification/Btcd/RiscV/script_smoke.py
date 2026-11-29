"""Execute the linked OP_CODESEPARATOR with both context representations."""

import argparse
from pathlib import Path
import struct

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV64, UC_HOOK_MEM_WRITE
from unicorn.riscv_const import UC_RISCV_REG_PC, UC_RISCV_REG_X0

from artifact import CODE_SEPARATOR, SEPARATOR_SHA256, extract

ENGINE, CTX, RETURN = 0x102000, 0x103000, 0x400002


def run(entry, code, byte_after, ordinal, tap):
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    for page in [entry & ~4095, ENGINE, CTX, RETURN & ~4095]:
        vm.mem_map(page, 4096)
    vm.mem_write(entry, code)
    regs = list(range(32))
    regs[1], regs[14] = RETURN, ENGINE
    for index, value in enumerate(regs):
        vm.reg_write(UC_RISCV_REG_X0 + index, value)
    vm.mem_write(ENGINE + 196, struct.pack("<II", byte_after, ordinal))
    vm.mem_write(ENGINE + 416, struct.pack("<Q", CTX if tap else 0))
    vm.mem_write(CTX + 24, b"\xff" * 4)
    writes = []
    vm.hook_add(UC_HOOK_MEM_WRITE, lambda _, __, addr, size, value, ___:
                writes.append((addr, size)))
    vm.emu_start(entry, RETURN, count=9)
    expected_writes = [(ENGINE + 160, 8)] + ([(CTX + 24, 4)] if tap else [])
    if writes != expected_writes or vm.reg_read(UC_RISCV_REG_PC) != RETURN:
        raise ValueError("incorrect field write or return")
    regs[10] = regs[11] = 0
    for index in set(range(32)) - {5, 6}:
        if vm.reg_read(UC_RISCV_REG_X0 + index) != regs[index]:
            raise ValueError(f"unexpected x{index}")
    return (int.from_bytes(vm.mem_read(ENGINE + 160, 8), "little"),
            int.from_bytes(vm.mem_read(CTX + 24, 4), "little"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    entry, code = extract(parser.parse_args().elf.read_bytes(), CODE_SEPARATOR, SEPARATOR_SHA256)
    for byte_after, ordinal in [(1, 0), (4, 1)]:
        for tap in [False, True]:
            want = (byte_after, ordinal if tap else 0xffffffff)
            if run(entry, code, byte_after, ordinal, tap) != want:
                raise ValueError("saved positions disagree with the executed separator")
    # Change LW x6,200(x14) at +16 to LW x6,196(x14).
    mutant = bytearray(code)
    if struct.unpack_from("<I", code, 16) != (0x0c872303,):
        raise ValueError("missing opcode-position load")
    struct.pack_into("<I", mutant, 16, 0x0c472303)
    if run(entry, bytes(mutant), 4, 1, True) != (4, 4):
        raise ValueError("the mutant failed to substitute the byte offset for the opcode ordinal")
    print("Four linked handler cases passed. The mutant stored ordinal 4 instead of 1.")


if __name__ == "__main__":
    main()
