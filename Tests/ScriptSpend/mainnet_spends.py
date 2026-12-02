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
NULLDUMMY from 481,824). Each entry has only a `success` side: the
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
not authenticated.

Usage (from the repository root):

    python3 -I Tests/ScriptSpend/mainnet_spends.py
    ulimit -s unlimited
    lake env lean --tstack=4000000 --run Tests/ScriptSpend/FullRun.lean \\
        --assets-only --assets Tests/fixtures/mainnet_spends.tsv

Every check must agree (`assets: N entries, N checks, N agree`).
"""

import hashlib
import json
import os
import sys
import time
import urllib.request

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate import asset_line  # noqa: E402

API = os.environ.get("ESPLORA", "https://blockstream.info/api")
CACHE = os.path.join("Tests", "fixtures", "mainnet_spends")
OUT = os.path.join("Tests", "fixtures", "mainnet_spends.tsv")

# (txid, input index, what the input exercises). Every txid was fetched and
# decoded; the first six are the mainnet transactions `tx_valid.json` names.
SPENDS = [
    ("f7fdd091fa6d8f5e7a8c2458f5c38faffff2d3f1406b6e4fe2c99dcc0d2d1cbb", 0,
     "pre-BIP66 P2PKH, signature R is a negative DER integer (not strict DER)"),
    ("c99c49da4c38af669dea436d3e73780dfdb6c1ecf9958baa52960e8baee30e73", 0,
     "P2PKH signature with hash type 0x00"),
    ("23b397edccd3740a74adb603c9756370fafcde9bcc4483eb271ecad09a94dd63", 0,
     "bare 1-of-n CHECKMULTISIG"),
    ("afd9c17f8913577ec3509520bd6e5d63e9c0fd2a5f70c787993b097ba6ca9fae", 2,
     "legacy SIGHASH_SINGLE, input 2 of 3 outputs"),
    ("cc60b1f899ec0a69b7c3f25ddf32c4524096a9c5b01cbd84c6d0312a0c478984", 0,
     "nonstandard scriptPubKey relying on CHECKSIG of an empty signature"),
    ("9a3bfa40cb5bcd89a6e72f0678b17838fd01bfbf6475887d43a37ec31d461058", 0,
     "P2SH 2-of-n multisig"),
    ("9a3bfa40cb5bcd89a6e72f0678b17838fd01bfbf6475887d43a37ec31d461058", 1,
     "P2WSH 2-of-n multisig beside a P2SH input"),
    ("cbdf311e5d8b59513a4fba4c291d763debcaa983098fa8e5129baaf6d5d9cc03", 0,
     "P2WSH 2-of-3 multisig"),
    ("51cb9979fc6f4b9178297ed12c854f73cbcff2404689c71a49dd2a5871556532", 0,
     "Taproot key path"),
    ("5eb38bf5c738e5c6d496540e7aa82f9b2c2fea7e1fbfa3ceab3ea4e330054513", 0,
     "Taproot script path (CHECKSIG then an OP_FALSE OP_IF envelope)"),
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
        with open(path, "w") as f:
            f.write(f"{status['block_height']}\n")
    return int(open(path).read())


def flags(h):
    names = ["P2SH"]
    names += ["DERSIG"] if h >= 363725 else []
    names += ["CHECKLOCKTIMEVERIFY"] if h >= 388381 else []
    names += ["CHECKSEQUENCEVERIFY"] if h >= 419328 else []
    names += ["WITNESS"]
    names += ["NULLDUMMY"] if h >= 481824 else []
    names += ["TAPROOT"]
    return ",".join(names)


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


def main():
    entries = []
    for txid, index, comment in SPENDS:
        h = height(txid)
        entries.append(entry(txid, index, flags(h), f"height {h}, {comment}", "success"))
    for txid, index, flag_text, comment in FAILS:
        entries.append(entry(txid, index, flag_text, comment, "failure"))
    lines = [asset_line(n, e) for n, e in enumerate(entries)]
    with open(OUT, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"wrote {len(lines)} entries to {OUT}")


if __name__ == "__main__":
    main()
