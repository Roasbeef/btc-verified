"""Check that boundary and record-stride mutations decode but fail their Lean proofs."""

import argparse
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import artifact

PACKAGE = Path("BtcVerified/Impl/Btcd/RiscV")


def mutate(body, offset, expected, replacement, fmt="<I"):
    if struct.unpack_from(fmt, body, offset) != (expected,):
        raise ValueError(f"unexpected instruction at symbol offset {offset}")
    changed = bytearray(body)
    struct.pack_into(fmt, changed, offset, replacement)
    return changed


def annotated(module, old, new, package=PACKAGE):
    source = (artifact.ROOT / package / f"{module}.lean").read_text()
    if source.count(old) != 1:
        raise ValueError(f"missing or ambiguous {module} proof annotation")
    return source.replace(old, new)


def compile_module(root, env, module, source, failure_region=None, package=PACKAGE):
    dst = root / package / f"{module}.lean"
    dst.write_text(source)
    cmd = ["lean", f"--root={root}", "-o", str(dst.with_suffix(".olean")), str(dst)]
    result = subprocess.run(cmd, cwd=artifact.ROOT, env=env, capture_output=True, text=True)
    if failure_region is None:
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        return
    # The first error must be in the intended semantic check. A failure
    # to decode the mutation or elaborate its prerequisites fails this test.
    lines = source.splitlines()
    start, end = (next(i for i, line in enumerate(lines, 1) if marker in line)
                  for marker in failure_region)
    failure = re.search(rf"{module}\.lean:(\d+):\d+: error(?:\([^)]*\))?:", result.stdout)
    if result.returncode != 1 or not failure or not start < int(failure[1]) < end:
        raise RuntimeError("unexpected negative-control result:\n" + result.stdout + result.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    binary = parser.parse_args().elf.read_bytes()
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=artifact.ROOT, text=True).strip()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        # Lean resolves each top-level package in one directory. Keep the
        # altered images and recompiled dependents in this private copy.
        shutil.copytree(artifact.ROOT / ".lake/build/lib/lean/BtcVerified", root / "BtcVerified")
        env = dict(os.environ, LEAN_PATH=f"{root}{os.pathsep}{path}")

        entry, body = artifact.extract(binary, artifact.TOKENIZER, artifact.TOKENIZER_SHA256)
        mutant = mutate(body, 52, 0x0062c863, 0x00535863)
        compile_module(root, env, "TokenizerImage", artifact.render(
            entry, mutant, "BtcVerified.Impl.Btcd.RiscV.Tokenizer", "Mutated tokenizer image"))
        comparison = "token_step 52 4 (.bge 6 5 16)"
        source = annotated("Tokenizer", "token_step 52 4 (.blt 5 6 16)", comparison)
        compile_module(root, env, "Tokenizer", source, (comparison, "theorem returns_false_of_stopped"))
        print("Mutated BGE decoded. The tokenizer stopping proof failed as expected.")

        mutant = mutate(body, 114, 0x02800693, 0x02000693)
        compile_module(root, env, "TokenizerImage", artifact.render(
            entry, mutant, "BtcVerified.Impl.Btcd.RiscV.Tokenizer", "Mutated tokenizer image"))
        compile_module(root, env, "Tokenizer", (artifact.ROOT / PACKAGE / "Tokenizer.lean").read_text())
        stride = "token_step 114 4 (.addi 13 0 32)"
        source = annotated("TokenizerLookup", "token_step 114 4 (.addi 13 0 40)", stride)
        compile_module(root, env, "TokenizerLookup", source, ("have width : readLE", "token_step 128"))
        print("Mutated 32-byte stride decoded. The linked record width proof failed as expected.")

        mutant = mutate(body, 136, 0x0305, 0x0309, "<H")
        compile_module(root, env, "TokenizerImage", artifact.render(
            entry, mutant, "BtcVerified.Impl.Btcd.RiscV.Tokenizer", "Mutated tokenizer image"))
        for module in ["Tokenizer", "TokenizerLookup"]:
            compile_module(root, env, module, (artifact.ROOT / PACKAGE / f"{module}.lean").read_text())
        increment = "token_step 136 2 (.addi 6 6 2)"
        source = annotated("TokenizerOneByte", "token_step 136 2 (.addi 6 6 1)", increment)
        # The altered store still preserves disjoint code and the flag. Check it
        # against the original cursor contract after the legal instruction decodes.
        left = source.index("  have next := mapped.afterStore")
        right = source.index("  have addr :", left)
        source = source[:left] + source[left:right].replace("(r 6 + 1)", "(r 6 + 2)") + source[right:]
        compile_module(root, env, "TokenizerOneByte", source, ("by_cases disabled", "theorem oneByte_fills_barrier"))
        print("Mutated C.ADDI decoded. The one-byte cursor proof failed as expected.")

        name, digest, suffix = next(item for item in artifact.BARRIER_IMAGES if item[2] == "Reserve")
        reserve, instructions = artifact.extract(binary, name, digest)
        mutant = mutate(instructions, 38, 0x00bfef63, 0x01f5ff63)
        compile_module(root, env, "BarrierReserveImage", artifact.render(reserve, mutant,
                       f"BtcVerified.Impl.Btcd.RiscV.WriteBarrier.{suffix}", "Mutated reservation"))
        capacity = "38 4 (.bgeu 11 31 30)"
        source = annotated("WriteBarrier", "38 4 (.bltu 31 11 30)", capacity)
        compile_module(root, env, "WriteBarrier", source, (capacity, "42 2 (.lui"))
        print("The altered buffer check decoded. The exact-fit reservation proof failed as expected.")

        entry, body = artifact.extract(binary)
        mutant = mutate(body, 92, 0x00734963, 0x0063d963)
        compile_module(root, env, "Image", artifact.render(entry, mutant))
        for module in ["Execution", "Heap"]:
            compile_module(root, env, module, (artifact.ROOT / PACKAGE / f"{module}.lean").read_text())
        comparison = "rv 92 4 (.bge 7 6 18)"
        source = annotated("Proof", "rv 92 4 (.blt 6 7 18)", comparison)
        compile_module(root, env, "Proof", source, (comparison, "private theorem epochBlock"))
        print("Mutated BGE decoded. The finality cutoff proof failed as expected.")

        # A change to the Lean parser must also break agreement with the unchanged ELF.
        script = Path("BtcVerified/Script")
        source = annotated("Token", "op.toNat ≤ 75", "op.toNat ≤ 74", package=script)
        compile_module(root, env, "Token", source, package=script)
        source = (artifact.ROOT / PACKAGE / "OpcodeTable.lean").read_text()
        compile_module(root, env, "OpcodeTable", source, ("theorem width_eq", "have bound := op.toNat_lt"))
        print("The altered Lean parser compiled. The unchanged ELF table rejected its push cutoff.")



if __name__ == "__main__":
    main()
