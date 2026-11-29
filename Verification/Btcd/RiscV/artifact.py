"""Bind the proved instruction images and opcode metadata to the pinned ELF."""

import argparse
import hashlib
from pathlib import Path
import struct

SYMBOL = b"github.com/btcsuite/btcd/blockchain.IsFinalizedTransaction"
ELF_SHA256 = "58bdb794f95c2457032324fda5c4a92ee9740222de6a2e687c39bdb4d0c4eaa5"
SYMBOL_SHA256 = "e05e6856d27b7b0ce59c4f06b2e837bf01282e8503d7b6aa17aab9db4fea4e9e"
CODE_SEPARATOR = b"github.com/btcsuite/btcd/txscript/v2.opcodeCodeSeparator"
SEPARATOR_SHA256 = "aee711dfcaf15e9d4d49f8e6e357d4a453619c47eb8a9c6698c84f4d3304232e"
TOKENIZER = b"github.com/btcsuite/btcd/txscript/v2.(*ScriptTokenizer).Next"
TOKENIZER_SHA256 = "9f313228062c85d4baabb0f05955e4c47c0d5f1f554becd4a712274297d4b62c"
OPCODE_TABLE = b"github.com/btcsuite/btcd/txscript/v2.opcodeArray"
OPCODE_TABLE_SHA256 = "d4022dfa79a5d8ba317490763b832584f1c14d0dca01338d62107793950f6297"
ROOT = Path(__file__).resolve().parents[3]
TARGET = ROOT / "BtcVerified/Impl/Btcd/RiscV/Image.lean"
# Each runtime entry executes on the enabled, non-flushing Go write-barrier path.
BARRIER_IMAGES = [
    (b"runtime.gcWriteBarrier3-tramp1", "085c14779bc2d84a7f2699d19e7417ed954fa2d3664e22815ea5a62d49456132", "Trampoline"),
    (b"runtime.gcWriteBarrier3", "9c399b3707c9bc3b0e3887ddb3bd5fb6365da6ee0f66573a7c3aed6188afedea", "Three"),
    (b"gcWriteBarrier", "36f56ada4f8efa773a48b6dcab003a8585f269f3053905b31e6e5c3ccc4508a9", "Reserve"),
]



def file_offset(data, addr, length, flags):
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    phoff, stride, count = header[5], header[9], header[10]
    segments = (struct.unpack_from("<IIQQQQQQ", data, phoff + stride * i) for i in range(count))
    offsets = [off + addr - va for typ, perm, off, va, _, filesz, _, _ in segments
               if typ == 1 and perm == flags and va <= addr and addr + length <= va + filesz]
    offset, = offsets
    return offset


def extract(data, symbol=SYMBOL, digest=SYMBOL_SHA256, *, symbol_type=2, flags=5):
    if hashlib.sha256(data).hexdigest() != ELF_SHA256:
        raise ValueError("unexpected whole-ELF SHA-256")
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    ident, kind, machine, _, _, _, shoff, _, _, _, _, shsize, shnum, _ = header
    if ident[:7] != b"\x7fELF\x02\x01\x01" or (kind, machine) != (2, 243):
        raise ValueError("expected a little-endian RV64 executable")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + shsize * i) for i in range(shnum)]
    matches = []
    for _, typ, _, _, off, size, link, _, _, stride in sections:
        if typ != 2:
            continue
        strings = sections[link]
        names = data[strings[4]:strings[4] + strings[5]]
        for pos in range(off, off + size, stride):
            name, info, _, section, addr, length = struct.unpack_from("<IBBHQQ", data, pos)
            if info & 15 == symbol_type and names[name:names.index(b"\0", name)] == symbol:
                matches.append((section, addr, length))
    (section, addr, length), = matches
    section_info = sections[section]
    offset = file_offset(data, addr, length, flags)
    if (not section_info[2] & 2 or bool(section_info[2] & 4) != bool(flags & 1)
            or not section_info[3] <= addr <= addr + length <= section_info[3] + section_info[5]
            or offset != section_info[4] + addr - section_info[3]):
        raise ValueError("symbol section and load segment disagree")
    body = data[offset:offset + length]
    if hashlib.sha256(body).hexdigest() != digest:
        raise ValueError("unexpected symbol SHA-256")
    return addr, body


def check_file(target, source, write):
    expected = source.encode()
    if write:
        target.write_bytes(expected)
    elif target.read_bytes() != expected:
        raise SystemExit(f"pinned ELF and {target.name} differ")


def check_opcode_table(data, separator_entry, write):
    addr, table = extract(data, OPCODE_TABLE, OPCODE_TABLE_SHA256, symbol_type=1, flags=6)
    if len(table) != 256 * 40:
        raise ValueError("unexpected Go opcode record count or size")
    widths = []
    for op in range(256):
        length, = struct.unpack_from("<q", table, op * 40 + 24)
        widths.append(str(length) if length >= 0 else f"({length})")
        expected = op + 1 if op <= 75 else {76: -1, 77: -2, 78: -4}.get(op, 1)
        if (table[op * 40], length) != (op, expected):
            raise ValueError(f"incorrect opcode or length at table index {op:#x}")
    descriptor, = struct.unpack_from("<Q", table, 0xab * 40 + 32)
    target, = struct.unpack_from("<Q", data, file_offset(data, descriptor, 8, flags=4))
    if target != separator_entry:
        raise ValueError("opcode 0xab does not refer to the proved function")
    rows = [", ".join(widths[i:i + 16]) for i in range(0, 256, 16)]
    source = f"""import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # Linked btcd opcode lengths

  Generated from each record's eight little-endian length bytes in the
  authenticated ELF data segment by Verification/Btcd/RiscV/artifact.py.
-/

namespace BtcVerified.Impl.Btcd.RiscV.OpcodeTable

/-- Address of the first Go opcode record in the pinned ELF. -/
def base : Word := 0x{addr:x}

/-- The 256 machine words loaded from record offset 24, in opcode order. -/
def widths : Array Word := #[
    """ + ",\n    ".join(rows) + "]\n\nend BtcVerified.Impl.Btcd.RiscV.OpcodeTable\n"
    check_file(TARGET.parent / "OpcodeTableImage.lean", source, write)
    print(f"Verified 256 linked opcode lengths at {addr:#x}; 0xab targets {target:#x}.")


def render(entry, body, namespace="BtcVerified.Impl.Btcd.RiscV", title="Linked btcd finality image"):
    rows = [", ".join(f"0x{b:02x}" for b in body[i:i + 12]) for i in range(0, len(body), 12)]
    return f'''import BtcVerified.Impl.Btcd.RiscV.Machine

/-!
  # {title}

  Generated by Verification/Btcd/RiscV/artifact.py from the ELF symbol and
  its executable load segment. The bytes are in increasing address order.
-/

namespace {namespace}

/-- Virtual entry address of the linked Go function. -/
def entry : Word := 0x{entry:x}

/-- All file-backed bytes of the linked symbol, including compressed instructions. -/
def image : Array (BitVec 8) := #[
    ''' + ",\n    ".join(rows) + ''']

end ''' + namespace + '''
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = args.elf.read_bytes()
    symbols = [
        (SYMBOL, SYMBOL_SHA256, TARGET, "BtcVerified.Impl.Btcd.RiscV", "Linked btcd finality image"),
        (CODE_SEPARATOR, SEPARATOR_SHA256,
         TARGET.parent / "CodeSeparatorImage.lean", "BtcVerified.Impl.Btcd.RiscV.CodeSeparator",
         "Linked OP_CODESEPARATOR handler"),
        (TOKENIZER, TOKENIZER_SHA256, TARGET.parent / "TokenizerImage.lean",
         "BtcVerified.Impl.Btcd.RiscV.Tokenizer", "Linked btcd Script tokenizer"),
    ]
    for symbol, digest, name in BARRIER_IMAGES:
        symbols.append((symbol, digest, TARGET.parent / f"Barrier{name}Image.lean",
                        f"BtcVerified.Impl.Btcd.RiscV.WriteBarrier.{name}", symbol.decode()))
    for symbol, digest, target, namespace, title in symbols:
        entry, body = extract(data, symbol, digest)
        if symbol == CODE_SEPARATOR:
            check_opcode_table(data, entry, args.write)
        check_file(target, render(entry, body, namespace, title), args.write)
        print(f"Verified {symbol.decode()} at {entry:#x}, {len(body)} bytes in ELF {ELF_SHA256}.")


if __name__ == "__main__":
    main()
