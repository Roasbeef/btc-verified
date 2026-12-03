#!/usr/bin/env python3
"""Fetch historical mainnet spends as asset entries for the full run.

The vector files exercise several consensus corners only with synthetic
transactions. This script turns a short list of real mainnet spends into
entries in `generate.py`'s tab-separated asset format, so that
`Tests/ScriptSpend/FullRun.lean --assets-only --assets FILE` checks each
recorded spend under the flags Bitcoin Core v28.0 applies at its block
height (`GetBlockScriptFlags`: P2SH, WITNESS and TAPROOT everywhere outside
the two exception blocks, none of which is used here; DERSIG from 363,725,
CHECKLOCKTIMEVERIFY from 388,381, CHECKSEQUENCEVERIFY from 419,328,
NULLDUMMY from 481,824). The flags come from the Lean definition
`ScriptFlagParams.mainnet` (`BtcLean/Consensus/Activation/ScriptFlags.lean`),
which `Tests/ScriptSpend/BlockFlags.lean` prints; this script keeps no flag
table of its own. Each entry has only a `success` side: the
scriptSig and witness the chain recorded, which must verify. The spends in
`FAILS` are also run once more as a `failure` side under a later rule they
predate, under which the same recorded data must fail.

Transactions are public chain data, so nothing is committed but the list
below. On first run the raw bytes of each spending transaction and of every
transaction it spends from are fetched from an esplora instance and cached
under `Tests/fixtures/mainnet_spends/` (gitignored). Every raw transaction
is authenticated against its txid: the double SHA-256 of its witness-free
serialization must equal the txid requested, so the spend, its outputs and
the outputs it spends cannot differ from the chain's. The block height,
which selects the flags, is taken from esplora's confirmation status and is
not authenticated, so each spend's expected height is written in `SPENDS` and
the script exits if the fetched height differs from it.

Usage (from the repository root):

    python3 -I Tests/ScriptSpend/mainnet_spends.py
    ulimit -s unlimited
    lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean \\
        --assets-only --assets Tests/fixtures/mainnet_spends.tsv

Every check must agree, and the counts must be those `main` prints at the end
(`assets: N entries, M checks, M agree`). The hybrid-key spend gets one more
run, with `--hybrid-only --hybrid-key TXID:INDEX` added, that prints
`hybrid key: K checks, K agree`.
"""

import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.request

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate import asset_line  # noqa: E402

API = os.environ.get("ESPLORA", "https://blockstream.info/api")
CACHE = os.path.join("Tests", "fixtures", "mainnet_spends")
OUT = os.path.join("Tests", "fixtures", "mainnet_spends.tsv")

# (txid, input index, expected block height, what the input exercises). Every
# txid was fetched and decoded; the first five are the mainnet transactions
# `tx_valid.json` names. The height selects the flags, and esplora's answer is
# not authenticated, so `main` rejects a fetched height that differs from the
# one written here. The heights below were read on December 2, 2026 from two
# independent explorers (blockstream.info and mempool.space), which agreed on
# every height and block hash; neither was checked against a node. A height
# of `None` would mean no source has been established: that entry is not
# checked and `main` says so.
SPENDS = [
    ("f7fdd091fa6d8f5e7a8c2458f5c38faffff2d3f1406b6e4fe2c99dcc0d2d1cbb", 0, 156401,
     "pre-BIP66 P2PKH, signature R is a negative DER integer (not strict DER)"),
    ("c99c49da4c38af669dea436d3e73780dfdb6c1ecf9958baa52960e8baee30e73", 0, 110300,
     "P2PKH signature with hash type 0x00"),
    ("23b397edccd3740a74adb603c9756370fafcde9bcc4483eb271ecad09a94dd63", 0, 165084,
     "bare 1-of-n CHECKMULTISIG"),
    ("afd9c17f8913577ec3509520bd6e5d63e9c0fd2a5f70c787993b097ba6ca9fae", 2, 238797,
     "legacy SIGHASH_SINGLE, input 2 of 3 outputs"),
    ("cc60b1f899ec0a69b7c3f25ddf32c4524096a9c5b01cbd84c6d0312a0c478984", 0, 268932,
     "nonstandard scriptPubKey relying on CHECKSIG of an empty signature"),
    ("9a3bfa40cb5bcd89a6e72f0678b17838fd01bfbf6475887d43a37ec31d461058", 0, 760000,
     "P2SH 2-of-n multisig"),
    ("9a3bfa40cb5bcd89a6e72f0678b17838fd01bfbf6475887d43a37ec31d461058", 1, 760000,
     "P2WSH 2-of-n multisig beside a P2SH input"),
    ("cbdf311e5d8b59513a4fba4c291d763debcaa983098fa8e5129baaf6d5d9cc03", 0, 709640,
     "P2WSH 2-of-3 multisig"),
    ("51cb9979fc6f4b9178297ed12c854f73cbcff2404689c71a49dd2a5871556532", 0, 760000,
     "Taproot key path"),
    ("5eb38bf5c738e5c6d496540e7aa82f9b2c2fea7e1fbfa3ceab3ea4e330054513", 0, 780001,
     "Taproot script path (CHECKSIG then an OP_FALSE OP_IF envelope)"),
    # Hybrid-encoded public key. The 1-of-2 redeem script holds the compressed key
    # 03 78d430... and the 65-byte key 07 78d430... a15180...; both encode one
    # point (the hybrid y is odd, as prefix 07 requires). Either key verifies the
    # recorded signature, so the spend passing does not by itself show that hybrid
    # keys are accepted. `HYBRID_SPEND` below is the direct check: `FullRun.lean`
    # asks the Lean rule's own ECDSA checker about the signature under the hybrid
    # key alone. Found in rust-bitcoin issue 2333.
    ("71d5c755efc891cd9273e4e889358d5f897f1e0e0e01dca7549c51d707f9fe49", 0, 329370,
     "P2SH 1-of-2 multisig whose second key is hybrid-encoded (prefix 07)"),
    # The SIGHASH_SINGLE bug: the input's index is not below the output count, so
    # the signed digest is the constant 1. Each spend below has 2 inputs and
    # 1 output and spends input 1 with a hash-type-3 signature.
    ("315ac7d4c26d69668129cc352851d9389b4a6868f1509c6c8b66bead11e2619f", 1, 247939,
     "SIGHASH_SINGLE bug: P2PKH input 1 of 2 with 1 output (bitcointalk 260595)"),
    ("5df1375ffe61ac35ca178ebb0cab9ea26dedbd0e96005dfcee7e379fa513232f", 1, 290329,
     "SIGHASH_SINGLE bug: P2SH multisig input 1 of 2 with 1 output "
     "(`tx_valid.json` carries this transaction as a row, a FindAndDelete example, and "
     "this entry adds the real block's flags)"),
    ("ded7ff51d89a4e1ec48162aee5a96447214d93dfb3837946af2301a28f65dbea", 1, 290333,
     "SIGHASH_SINGLE bug: bare 2-of-3 multisig input 1 of 2 with 1 output "
     "(`tx_valid.json` carries this transaction as a row beside the P2SH one, and "
     "this entry adds the real block's flags)"),
    # BIP 17 (OP_CHECKHASHVERIFY) spends: the scriptPubKey is `<hash> NOP2 DROP`
    # and the scriptSig carries the script, whose first opcode is
    # OP_CODESEPARATOR. This is a code separator in a scriptSig, not in the
    # spent scriptPubKey, so it is not the kind the README lists as missing.
    ("4d932e00d5e20e31211136651f1665309a11908e438bb4c30799154d26812491", 0, 164676,
     "OP_CODESEPARATOR executed in the scriptSig (BIP 17 era 2-of-3 multisig)"),
    ("4d932e00d5e20e31211136651f1665309a11908e438bb4c30799154d26812491", 1, 164676,
     "OP_CODESEPARATOR executed in the scriptSig (BIP 17 era 3-of-3 multisig)"),
    # A P2WSH spend whose 2,205-byte witness script holds 10 OP_CODESEPARATORs
    # between 41 signature checks (40 CHECKSIGVERIFY and 1 CHECKSIG), with
    # OP_SIZE checks forcing short signatures (the witness items are 58 to 60
    # bytes long, plus one of 72 bytes and ten of 1 byte); the witness has 52
    # items. Each signature commits (BIP143) to the script code after the
    # last executed code separator. This is OP_CODESEPARATOR executed in a
    # segwit v0 witness script, not in a legacy scriptPubKey. Supplied by the
    # user; height and block hash read from blockstream.info and mempool.space.
    ("aa73b4816285c47069c989753a756c0afe24924a7140fd4456d8c1459e3bc8b7", 0, 978456,
     "OP_CODESEPARATOR executed in a P2WSH witness script (BIP143 script code), "
     "41 signature checks"),
]

# (txid, input index, flags, why the recorded spend must fail under them).
FAILS = [
    ("f7fdd091fa6d8f5e7a8c2458f5c38faffff2d3f1406b6e4fe2c99dcc0d2d1cbb", 0,
     "P2SH,DERSIG,WITNESS,TAPROOT", "the same spend under BIP66, which rejects its signature"),
]


def fetch(path):
    for attempt in range(5):
        try:
            with urllib.request.urlopen(API + path, timeout=30) as response:
                return response.read()
        except OSError:
            time.sleep(2 + 3 * attempt)
    sys.exit(f"fetch failed: {path}")


class Reader:
    def __init__(self, raw):
        self.raw, self.pos = raw, 0

    def take(self, n):
        if self.pos + n > len(self.raw):
            sys.exit("truncated transaction")
        out = self.raw[self.pos:self.pos + n]
        self.pos += n
        return out

    def compact(self):
        first = self.take(1)[0]
        if first < 0xfd:
            return first
        return int.from_bytes(self.take({0xfd: 2, 0xfe: 4, 0xff: 8}[first]), "little")

    def counted(self):
        return self.take(self.compact())


def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b"\xfd" + n.to_bytes(2, "little")
    if n <= 0xffffffff:
        return b"\xfe" + n.to_bytes(4, "little")
    return b"\xff" + n.to_bytes(8, "little")


def parse_tx(raw):
    """Inputs (prev txid in display order, vout, scriptSig), output bytes,
    witness stacks, and the witness-free serialization."""
    r = Reader(raw)
    version = r.take(4)
    segwit = raw[4] == 0 and raw[5] == 1
    if segwit:
        r.take(2)
    inputs, ins_raw = [], b""
    for _ in range(r.compact()):
        start = r.pos
        prev, vout = r.take(32), int.from_bytes(r.take(4), "little")
        script_sig = r.counted()
        r.take(4)
        inputs.append((prev[::-1].hex(), vout, script_sig))
        ins_raw += raw[start:r.pos]
    outputs, outs_raw = [], b""
    for _ in range(r.compact()):
        start = r.pos
        r.take(8)
        r.counted()
        outputs.append(raw[start:r.pos])
        outs_raw += raw[start:r.pos]
    witnesses = [[] for _ in inputs]
    if segwit:
        for stack in witnesses:
            for _ in range(r.compact()):
                stack.append(r.counted())
    locktime = r.take(4)
    if r.pos != len(raw):
        sys.exit("trailing bytes after transaction")
    stripped = (version + compact(len(inputs)) + ins_raw + compact(len(outputs)) + outs_raw
                + locktime)
    return inputs, outputs, witnesses, stripped


def raw_tx(txid):
    """The authenticated raw bytes of a transaction, cached."""
    path = os.path.join(CACHE, f"{txid}.hex")
    if not os.path.exists(path):
        hex_text = fetch(f"/tx/{txid}/hex").decode().strip()
        os.makedirs(CACHE, exist_ok=True)
        with open(path, "w") as f:
            f.write(hex_text + "\n")
    raw = bytes.fromhex(open(path).read().strip())
    stripped = parse_tx(raw)[3]
    got = hashlib.sha256(hashlib.sha256(stripped).digest()).digest()[::-1].hex()
    if got != txid:
        sys.exit(f"{txid}: fetched bytes hash to {got}")
    return raw


def height(txid):
    path = os.path.join(CACHE, f"{txid}.height")
    if not os.path.exists(path):
        status = json.loads(fetch(f"/tx/{txid}/status"))
        if not status.get("confirmed"):
            sys.exit(f"{txid}: not confirmed")
        os.makedirs(CACHE, exist_ok=True)
        with open(path, "w") as f:
            f.write(f"{status['block_height']}\n")
    return int(open(path).read())


# The heights of the two blocks in `script_flag_exceptions` (read from
# blockstream.info and mempool.space, which agreed). `BlockFlags.lean` takes
# no block hash, so a spend in either block would get the wrong flags.
EXCEPTION_HEIGHTS = {170060, 692261}


def block_flags(heights):
    """The flag names of each height, from `ScriptFlagParams.mainnet` in
    `BtcLean/Consensus/Activation/ScriptFlags.lean` (via `BlockFlags.lean`)."""
    heights = sorted(set(heights))
    clash = EXCEPTION_HEIGHTS.intersection(heights)
    if clash:
        sys.exit(f"heights {sorted(clash)} hold an exception block")
    cmd = ["lake", "env", "lean", "--run", "Tests/ScriptSpend/BlockFlags.lean"]
    run = subprocess.run(cmd + [str(h) for h in heights], capture_output=True, text=True)
    if run.returncode != 0:
        sys.stderr.write(run.stderr)
        sys.exit("BlockFlags.lean failed")
    table = {}
    for line in run.stdout.splitlines():
        h, names = line.split("\t")
        table[int(h)] = names
    if sorted(table) != heights:
        sys.exit(f"BlockFlags.lean printed {len(table)} heights, expected {len(heights)}")
    return table


def entry(txid, index, flag_text, comment, side):
    """An asset entry whose `side` is the input's recorded scriptSig and witness."""
    raw = raw_tx(txid)
    inputs, _, witnesses, _ = parse_tx(raw)
    prevouts = [parse_tx(raw_tx(prev))[1][vout].hex() for prev, vout, _ in inputs]
    print(f"{txid}:{index} {side} flags {flag_text}: {comment}")
    return {"tx": raw.hex(), "prevouts": prevouts, "index": index, "flags": flag_text,
            "comment": f"{txid}:{index}: {comment}",
            side: {"scriptSig": inputs[index][2].hex(),
                   "witness": [w.hex() for w in witnesses[index]]}}


# The spend whose hybrid key is checked on its own, as `txid:index`, and the
# number of checks `hybridKeyChecks` (`AssetTests.lean`) makes on it.
HYBRID_SPEND = f"{SPENDS[10][0]}:{SPENDS[10][1]}"
assert "hybrid-encoded" in SPENDS[10][3]
EXPECTED_HYBRID_CHECKS = 5

# The run must produce exactly these: one success check per spend, and for
# each failing spend the check under its own flags plus the one under every
# flag (`runAssetRow` in `AssetTests.lean`; `final` is false in `generate.py`'s
# `asset_line` rows and none of the `FAILS` flag sets is the full set).
EXPECTED_ENTRIES = 18
EXPECTED_CHECKS = 19
assert EXPECTED_ENTRIES == len(SPENDS) + len(FAILS)
assert EXPECTED_CHECKS == len(SPENDS) + 2 * len(FAILS)


def main():
    entries = []
    unpinned = []
    spends = []
    for txid, index, expected, comment in SPENDS:
        h = height(txid)
        if expected is None:
            unpinned.append(f"{txid}:{index}")
        elif h != expected:
            sys.exit(f"{txid}: esplora says height {h}, expected {expected}")
        spends.append((txid, index, h, comment))
    flags = block_flags(h for _, _, h, _ in spends)
    for txid, index, h, comment in spends:
        entries.append(entry(txid, index, flags[h], f"height {h}, {comment}", "success"))
    for txid, index, flag_text, comment in FAILS:
        entries.append(entry(txid, index, flag_text, comment, "failure"))
    for u in unpinned:
        print(f"warning: height of {u} is not pinned")
    lines = [asset_line(n, e) for n, e in enumerate(entries)]
    with open(OUT, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"wrote {len(lines)} entries to {OUT}")
    # Run the entries through the Lean rule and require the exact totals, so
    # a dropped row or a disagreement fails this script.
    cmd = ("ulimit -s unlimited 2>/dev/null || ulimit -s \"$(ulimit -Hs)\"; "
           "lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean "
           f"--assets-only --assets {OUT}")
    run = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
    sys.stdout.write(run.stdout)
    want = (f"assets: {EXPECTED_ENTRIES} entries, {EXPECTED_CHECKS} checks, "
            f"{EXPECTED_CHECKS} agree")
    if run.returncode != 0 or want not in run.stdout.splitlines():
        sys.stderr.write(run.stderr)
        sys.exit(f"expected the run to report '{want}'")
    # The hybrid key of the one spend, checked alone through the Lean rule's
    # ECDSA checker (`FullRun.lean --hybrid-key`).
    cmd = ("ulimit -s unlimited 2>/dev/null || ulimit -s \"$(ulimit -Hs)\"; "
           "lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean "
           f"--assets-only --hybrid-only --assets {OUT} --hybrid-key {HYBRID_SPEND}")
    run = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
    sys.stdout.write(run.stdout)
    want = f"hybrid key: {EXPECTED_HYBRID_CHECKS} checks, {EXPECTED_HYBRID_CHECKS} agree"
    if run.returncode != 0 or want not in run.stdout.splitlines():
        sys.stderr.write(run.stderr)
        sys.exit(f"expected the run to report '{want}'")


if __name__ == "__main__":
    main()
