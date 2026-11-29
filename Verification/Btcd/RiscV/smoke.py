"""Exercise the pinned instruction bytes and the memory frame in Unicorn 2.1.4."""

import argparse
from pathlib import Path
import struct

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV64, UC_HOOK_MEM_WRITE
from unicorn.riscv_const import UC_RISCV_REG_PC, UC_RISCV_REG_X0

from artifact import extract

MAX = 0xffffffff
MASK = 2**64 - 1
EPOCH = 62135596800
WALL_BASE = 59453308800
RETURN = 0x400002
STACK = 0x101000
TX, MSG, ARRAY, INPUT = 0x102000, 0x102080, 0x103000, 0x108000


def run(entry, code, lock, height, seconds, seqs, packed=False):
    emulator = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    emulator.mem_map(entry & ~4095, 4096)
    emulator.mem_write(entry, code)
    emulator.mem_map(RETURN & ~4095, 4096)
    emulator.mem_map(0x100000, 0x30000)
    wall = (1 << 63) | ((seconds + EPOCH - WALL_BASE) << 30) | 123 if packed else 123
    ext = 0xfeed1234 if packed else seconds + EPOCH
    regs = [0, RETURN, STACK, *range(3, 10), TX, 0xabcd123400000000 | (height & MAX),
            wall, ext & MASK, 0x736f6d65, *range(15, 32)]
    for i, value in enumerate(regs):
        emulator.reg_write(UC_RISCV_REG_X0 + i, value)
    emulator.mem_write(TX, struct.pack("<Q", MSG))
    emulator.mem_write(MSG + 56, struct.pack("<I", lock))
    emulator.mem_write(MSG + 8, struct.pack("<QQ", ARRAY, len(seqs)))
    for i, seq in enumerate(seqs):
        ptr = INPUT + i * 96
        emulator.mem_write(ARRAY + 8 * i, struct.pack("<Q", ptr))
        emulator.mem_write(ptr + 88, struct.pack("<I", seq))
    writes = []
    emulator.hook_add(UC_HOOK_MEM_WRITE, lambda _, __, addr, size, value, ___:
                      writes.append((addr, size, value)))
    emulator.emu_start(entry, RETURN, count=80 + 15 * len(seqs))
    if emulator.reg_read(UC_RISCV_REG_PC) != RETURN or writes != [(STACK + 40, 8, regs[14])]:
        raise ValueError("unexpected return PC or memory write")
    for i in set(range(32)) - {5, 6, 7, 8, 9, 10, 13}:
        if emulator.reg_read(UC_RISCV_REG_X0 + i) != regs[i]:
            raise ValueError(f"changed preserved register x{i}")
    return emulator.reg_read(UC_RISCV_REG_X0 + 10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    entry, code = extract(parser.parse_args().elf.read_bytes())
    cases = [
        (0, -1, -1, [0], False), (1, 2, 0, [0], False), (1, 1, 0, [0], False),
        (1, -1, 0, [0], False), (1, 1, 0, [], False), (1, 1, 0, [MAX] * 1025, False),
        (1, 1, 0, [MAX] * 1024 + [0], False), (499999999, 500000000, -1, [0], False),
        (500000000, 0, 500000000, [0], False), (500000000, 0, 500000001, [0], False),
        (500000000, 0, -1, [0], False), (500000000, 0, 500000000, [0], True),
        (500000000, 0, 500000001, [0], True), (MAX, 0, 2**63 - 1, [0], False),
        (MAX, 0, -(2**63), [0], False),
    ]
    for lock, height, seconds, seqs, packed in cases:
        expected = lock == 0 or lock < (height if lock < 500000000 else seconds) or all(
            s == MAX for s in seqs)
        if run(entry, code, lock, height, seconds, seqs, packed) != int(expected):
            raise ValueError(f"incorrect verdict for lock={lock}, height={height}, time={seconds}")
    # Replacing BLT a,b with BGE b,a accepts equality.
    mutant = bytearray(code)
    original, = struct.unpack_from("<I", code, 92)
    if original != 0x00734963:
        raise ValueError("missing strict cutoff branch")
    struct.pack_into("<I", mutant, 92, 0x0063d963)
    if run(entry, bytes(mutant), 1, 1, 0, [0]) != 1:
        raise ValueError("mutated comparison failed to distinguish cutoff equality")
    print(f"{len(cases)} RV64 emulator cases passed; the cutoff mutant changed the verdict.")


if __name__ == "__main__":
    main()
