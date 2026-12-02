#!/usr/bin/env python3
"""Derive fixed signed vectors for the key-dependent verify-side cases of
Bitcoin Core v28.0's C++ unit tests, and write Tests/CoreCpp/Vectors.lean.

Core's tests (`script_p2sh_tests.cpp` `sign`, `multisig_tests.cpp`
`multisig_verify`, `script_tests.cpp` `script_CHECKMULTISIG12` and
`script_CHECKMULTISIG23`) draw fresh random keys on every run and sign inside
the test. The Lean tree has no signer, so this script follows the same
construction with fixed keys: private key i is SHA-256("btclean core-cpp key i")
reduced into [1, n-1], and every signature is deterministic (RFC 6979 nonce,
low S). The vectors are therefore ours, built the way Core builds them; they
are not bytes taken from Core. The expected results are the ones Core's
assertions state (a script error name, or only pass/fail where Core checks
only a Boolean); they are never read back from the Lean rule.

Run from the repository root:  python3 -I Tests/CoreCpp/generate.py [OUT]
Standard library only (RIPEMD-160 comes from OpenSSL through hashlib).
"""
import hashlib
import hmac
import sys

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def point_mul(k, pt):
    acc = None
    while k:
        if k & 1:
            acc = point_add(acc, pt)
        pt = point_add(pt, pt)
        k >>= 1
    return acc


def sha256(b):
    return hashlib.sha256(b).digest()


def dsha(b):
    return sha256(sha256(b))


def hash160(b):
    return hashlib.new("ripemd160", sha256(b)).digest()


def rfc6979(priv, h):
    x = priv.to_bytes(32, "big")
    v = b"\x01" * 32
    k = b"\x00" * 32
    k = hmac.new(k, v + b"\x00" + x + h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v + b"\x01" + x + h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        c = int.from_bytes(v, "big")
        if 1 <= c < N:
            return c
        k = hmac.new(k, v + b"\x00", hashlib.sha256).digest()
        v = hmac.new(k, v, hashlib.sha256).digest()


def der_int(i):
    b = i.to_bytes((i.bit_length() + 7) // 8 or 1, "big")
    if b[0] & 0x80:
        b = b"\x00" + b
    return b"\x02" + bytes([len(b)]) + b


def sign(priv, h):
    k = rfc6979(priv, h)
    r = point_mul(k, G)[0] % N
    s = pow(k, -1, N) * (int.from_bytes(h, "big") + r * priv) % N
    if s > N // 2:
        s = N - s
    body = der_int(r) + der_int(s)
    return b"\x30" + bytes([len(body)]) + body


class Key:
    def __init__(self, index, compressed=True):
        self.priv = int.from_bytes(
            sha256(b"btclean core-cpp key %d" % index), "big") % (N - 1) + 1
        self.compressed = compressed
        x, y = point_mul(self.priv, G)
        if compressed:
            self.pub = bytes([2 + (y & 1)]) + x.to_bytes(32, "big")
        else:
            self.pub = b"\x04" + x.to_bytes(32, "big") + y.to_bytes(32, "big")


def compact(n):
    assert n < 0xFD
    return bytes([n])


def push(data):
    n = len(data)
    assert n < 0x4C
    return bytes([n]) + data


def small(n):
    return b"\x00" if n == 0 else bytes([0x50 + n])


OP_CHECKSIG, OP_CHECKMULTISIG = b"\xac", b"\xae"
OP_DUP, OP_HASH160, OP_EQUAL, OP_EQUALVERIFY = b"\x76", b"\xa9", b"\x87", b"\x88"


def p2pk(key):
    return push(key.pub) + OP_CHECKSIG


def p2pkh(key):
    return OP_DUP + OP_HASH160 + push(hash160(key.pub)) + OP_EQUALVERIFY + OP_CHECKSIG


def p2sh(script):
    return OP_HASH160 + push(hash160(script)) + OP_EQUAL


def multisig(m, keys):
    return (small(m) + b"".join(push(k.pub) for k in keys) + small(len(keys))
            + OP_CHECKMULTISIG)


def le(n, width):
    return (n % (1 << (8 * width))).to_bytes(width, "little")


def tx_bytes(version, ins, outs, locktime=0):
    """ins: (prevout hash, index, scriptSig, sequence); outs: (value, script)."""
    out = le(version, 4) + compact(len(ins))
    for h, i, s, seq in ins:
        out += h + le(i, 4) + compact(len(s)) + s + le(seq, 4)
    out += compact(len(outs))
    for value, script in outs:
        out += le(value, 8) + compact(len(script)) + script
    return out + le(locktime, 4)


def legacy_sighash_all(tx_ins, outs, index, script_code, version=1):
    """SignatureHash for SIGHASH_ALL, lock time 0."""
    ins = [(h, i, script_code if n == index else b"", seq)
           for n, (h, i, _, seq) in enumerate(tx_ins)]
    return dsha(tx_bytes(version, ins, outs) + le(1, 4))


def sig_push(key, h):
    return push(sign(key.priv, h) + b"\x01")


FINAL = 0xFFFFFFFF
# A default `CMutableTransaction` has `CTransaction::CURRENT_VERSION`, which is 2
# in v28.0 (`primitives/transaction.h`). `p2sh sign` and `multisig_verify` build
# theirs that way; `BuildCreditingTransaction` and `BuildSpendingTransaction`
# (`script_tests.cpp`) set version 1.
DEFAULT_VERSION = 2
rows = []  # (name, spk, tx, amount, flags, expected)


def add(name, spk, tx, amount, flags, expected):
    rows.append((name, spk.hex(), tx.hex(), amount, flags, expected))


def p2sh_sign():
    """script_p2sh_tests `sign`: every spend of the 8 outputs with every one of
    the 8 signed scriptSigs; only the matching pair verifies."""
    k = [Key(i) for i in range(4)]
    standard = [p2pk(k[0]), p2pkh(k[1]), p2pk(k[1]), p2pkh(k[2])]
    signers = [k[0], k[1], k[1], k[2]]
    eval_scripts = [p2sh(s) for s in standard]
    coin = 100_000_000
    vouts = [(coin, s) for s in eval_scripts] + [(coin, s) for s in standard]
    # The funding transaction has no inputs, as in Core's test.
    from_hash = dsha(tx_bytes(DEFAULT_VERSION, [], vouts))
    outs = [(1, b"")]
    sigs = []
    for i in range(8):
        inner = standard[i % 4]
        h = legacy_sighash_all([(from_hash, i, b"", FINAL)], outs, 0, inner,
                               DEFAULT_VERSION)
        key = signers[i % 4]
        s = sig_push(key, h)
        script_sig = s if i % 4 in (0, 2) else s + push(key.pub)
        if i < 4:
            script_sig += push(inner)
        sigs.append(script_sig)
    for i in range(8):
        for j in range(8):
            tx = tx_bytes(DEFAULT_VERSION, [(from_hash, i, sigs[j], FINAL)], outs)
            add(f"p2sh sign: output {i} spent with scriptSig {j}", vouts[i][1], tx,
                coin, "P2SH,STRICTENC", "OK" if i == j else "FAIL")


def multisig_verify():
    """multisig_tests `multisig_verify`."""
    k = [Key(10 + i) for i in range(4)]
    a_and_b = multisig(2, k[0:2])
    a_or_b = multisig(1, k[0:2])
    escrow = multisig(2, k[0:3])
    spks = [a_and_b, a_or_b, escrow]
    from_hash = dsha(tx_bytes(DEFAULT_VERSION, [], [(2**64 - 1, s) for s in spks]))
    outs = [(1, b"")]

    def spend(which, script_sig):
        return tx_bytes(DEFAULT_VERSION, [(from_hash, which, script_sig, FINAL)], outs)

    def signed(which, keys):
        h = legacy_sighash_all([(from_hash, which, b"", FINAL)], outs, 0, spks[which],
                               DEFAULT_VERSION)
        return b"\x00" + b"".join(sig_push(key, h) for key in keys)

    flags = "P2SH,STRICTENC"

    def row(name, which, script_sig, expected):
        add("multisig_verify: " + name, spks[which], spend(which, script_sig), 0,
            flags, expected)

    row("a and b, keys 0 1", 0, signed(0, [k[0], k[1]]), "OK")
    for i in range(4):
        row(f"a and b, one signature, key {i}", 0, signed(0, [k[i]]),
            "INVALID_STACK_OPERATION")
        row(f"a and b, keys 1 {i}", 0, signed(0, [k[1], k[i]]), "EVAL_FALSE")
    for i in range(4):
        row(f"a or b, key {i}", 1, signed(1, [k[i]]),
            "OK" if i in (0, 1) else "EVAL_FALSE")
    row("a or b, scriptSig OP_0 OP_1", 1, b"\x00\x51", "SIG_DER")
    for i in range(4):
        for j in range(4):
            row(f"escrow, keys {i} {j}", 2, signed(2, [k[i], k[j]]),
                "OK" if i < j and i < 3 and j < 3 else "EVAL_FALSE")


def credit_and_spend(spk, script_sig, value_out=0):
    """BuildCreditingTransaction and BuildSpendingTransaction."""
    credit = tx_bytes(1, [(b"\x00" * 32, FINAL, b"\x00\x00", FINAL)], [(0, spk)])
    credit_hash = dsha(credit)
    return credit_hash, tx_bytes(1, [(credit_hash, 0, script_sig, FINAL)],
                                 [(value_out, b"")])


def checkmultisig():
    """script_tests `script_CHECKMULTISIG12` and `script_CHECKMULTISIG23`."""
    key1, key2, key3, key4 = Key(20), Key(21, False), Key(22), Key(23, False)
    flags = "P2SH,STRICTENC"

    def sig_script(spk, keys, value_out):
        credit_hash, _ = credit_and_spend(spk, b"")
        h = legacy_sighash_all([(credit_hash, 0, b"", FINAL)], [(value_out, b"")], 0, spk)
        return b"\x00" + b"".join(sig_push(key, h) for key in keys)

    def row(name, spk, keys, value_out, expected, sig_value_out=None):
        script_sig = sig_script(
            spk, keys, value_out if sig_value_out is None else sig_value_out)
        _, tx = credit_and_spend(spk, script_sig, value_out)
        add("script_" + name, spk, tx, 0, flags, expected)

    s12 = multisig(1, [key1, key2])
    row("CHECKMULTISIG12: good signature 1", s12, [key1], 0, "OK")
    # Core signs goodsig1 over the original spend, then sets the output value to 2.
    row("CHECKMULTISIG12: good signature 1 after the output value changed", s12,
        [key1], 2, "EVAL_FALSE", sig_value_out=0)
    row("CHECKMULTISIG12: good signature 2 (uncompressed key)", s12, [key2], 2, "OK")
    row("CHECKMULTISIG12: bad signature 1 (key not in the script)", s12, [key3], 2,
        "EVAL_FALSE")

    s23 = multisig(2, [key1, key2, key3])
    row("CHECKMULTISIG23: good signature 1 (keys 1 2)", s23, [key1, key2], 0, "OK")
    row("CHECKMULTISIG23: good signature 2 (keys 1 3)", s23, [key1, key3], 0, "OK")
    row("CHECKMULTISIG23: good signature 3 (keys 2 3)", s23, [key2, key3], 0, "OK")
    row("CHECKMULTISIG23: bad signature 1 (key 2 twice)", s23, [key2, key2], 0,
        "EVAL_FALSE")
    row("CHECKMULTISIG23: bad signature 2 (keys 2 1)", s23, [key2, key1], 0,
        "EVAL_FALSE")
    row("CHECKMULTISIG23: bad signature 3 (keys 3 2)", s23, [key3, key2], 0,
        "EVAL_FALSE")
    row("CHECKMULTISIG23: bad signature 4 (keys 4 2)", s23, [key4, key2], 0,
        "EVAL_FALSE")
    row("CHECKMULTISIG23: bad signature 5 (keys 1 4)", s23, [key1, key4], 0,
        "EVAL_FALSE")
    row("CHECKMULTISIG23: bad signature 6 (no signatures)", s23, [], 0,
        "INVALID_STACK_OPERATION")


p2sh_sign()
multisig_verify()
checkmultisig()

expected_counts = {"p2sh sign": 64, "multisig_verify": 30,
                   "script_CHECKMULTISIG12": 4, "script_CHECKMULTISIG23": 9}
for prefix, n in expected_counts.items():
    got = sum(1 for r in rows if r[0].startswith(prefix))
    assert got == n, (prefix, got, n)

lines = "\n".join("\t".join(str(c) for c in r) for r in rows)
lean = f'''/-!
  # Signed vectors for Core's key-dependent C++ verify tests (generated)

  Generated by `Tests/CoreCpp/generate.py`; do not edit by hand. These are
  our own vectors, built the way Bitcoin Core v28.0 builds them with fixed
  keys and deterministic (RFC 6979, low S) signatures instead of the fresh
  random keys Core draws on each run. They are not bytes taken from Core.
  The expected results are the ones the C++ assertions state.

  {len(rows)} rows: 64 from `script_p2sh_tests` `sign`, 30 from `multisig_tests`
  `multisig_verify`, 4 from `script_CHECKMULTISIG12` and 9 from
  `script_CHECKMULTISIG23`. One line per row: name, spent scriptPubKey,
  spending transaction, spent amount, flags, expected result (`OK`, a Core
  error name, or `FAIL` where Core asserts only that verification is false).
-/

namespace Tests.CoreCpp.Vectors

/-- The number of rows. -/
def rowCount : Nat := {len(rows)}

/-- The rows, verbatim and tab-separated. -/
def rawEntries : String := r#"
{lines}
"#

end Tests.CoreCpp.Vectors
'''
out = sys.argv[1] if len(sys.argv) > 1 else "Tests/CoreCpp/Vectors.lean"
with open(out, "w") as f:
    f.write(lean)
print(f"wrote {len(rows)} rows to {out}")
