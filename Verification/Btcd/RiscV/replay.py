"""Rebuild and verify the pinned Linux/riscv64 btcd executable."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import artifact

BTCD = "github.com/btcsuite/btcd"
VERSION = "v0.26.0"
SUM = "h1:yntnSshlG3+H7dTwIOR4LTFXDPojVBsFORBNN5y5c/c="


def rebuild(out):
    env = dict(os.environ, GOENV="off", GOFLAGS="", GOEXPERIMENT="", GOWORK="off",
               GOTOOLCHAIN="go1.26.11", GOOS="linux", GOARCH="riscv64",
               GORISCV64="rva20u64", CGO_ENABLED="0")
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "go.mod").write_text(f"module proof.local/replay\n\ngo 1.26.11\n\nrequire {BTCD} {VERSION}\n")
        module = json.loads(subprocess.check_output(
            ["go", "mod", "download", "-json", f"{BTCD}@{VERSION}"], cwd=root, env=env))
        if module["Sum"] != SUM:
            raise ValueError("unexpected btcd module digest")
        for directory in [root, module["Dir"]]:
            subprocess.run(["go", "mod", "verify"], cwd=directory, env=env, check=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["go", "build", "-mod=readonly", "-trimpath", "-buildvcs=false",
                        "-o", str(out), "."], cwd=module["Dir"], env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, help="check an existing ELF instead of cross-compiling")
    args = parser.parse_args()
    binary = args.elf or artifact.ROOT / ".lake/btcd-riscv64/btcd"
    if not args.elf:
        rebuild(binary)
    subprocess.run([sys.executable, str(Path(__file__).with_name("artifact.py")), binary], check=True)
    subprocess.run(["lake", "build", "BtcVerified.Impl.Btcd.RiscV.Proof",
                    "BtcVerified.Impl.Btcd.RiscV.CodeSeparator",
                    "BtcVerified.Impl.Btcd.RiscV.TokenizerBarrier", "Tests.AxiomAudit"],
                   cwd=artifact.ROOT, check=True)


if __name__ == "__main__":
    main()
