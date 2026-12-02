#!/usr/bin/env python3
"""Generate the vector data of Tests/Taproot.lean from BIP341's wallet vectors.

Usage:
    curl -sSfL -o wallet-test-vectors.json \
      https://raw.githubusercontent.com/bitcoin/bitcoin/v28.0/src/test/data/bip341_wallet_vectors.json
    python3 -I Tests/taproot_vectors.py wallet-test-vectors.json Tests/Taproot.lean

The script refuses a file whose SHA-256 is not the pinned one and rewrites the region of the Lean file
between the `-- BEGIN GENERATED` and `-- END GENERATED` markers. Every byte
string is copied from the JSON; nothing is computed here.
"""

import hashlib
import json
import sys

PINNED_SHA256 = "403e19fb81dd1f31e745699216308f61fb403774b2aafa87b631b8f7c042d37f"
BEGIN = "-- BEGIN GENERATED (Tests/taproot_vectors.py)"
END = "-- END GENERATED"


def hexlit(s, indent):
    """A Lean string literal for a hex string, wrapped with string gaps."""
    if s is None:
        raise ValueError("null hex")
    width = 64
    if len(s) <= width:
        return '"%s"' % s
    chunks = [s[i:i + width] for i in range(0, len(s), width)]
    pad = " " * indent
    return '"' + ("\\\n" + pad).join(chunks) + '"'


def opt(s, indent):
    return "none" if s is None else "some " + hexlit(s, indent)


def tree(t, indent):
    pad = " " * indent
    if t is None:
        return "none"
    return "some (" + tree_node(t, indent + 2) + ")"


def tree_node(t, indent):
    pad = " " * indent
    if isinstance(t, dict):
        return ".leaf %d %d %s" % (t["id"], t["leafVersion"], hexlit(t["script"], indent + 4))
    if isinstance(t, list) and len(t) == 2:
        return (".branch\n" + pad + "(" + tree_node(t[0], indent + 2) + ")\n" + pad + "("
                + tree_node(t[1], indent + 2) + ")")
    raise ValueError("unexpected script tree shape")


def hexlist(xs, indent):
    pad = " " * indent
    if not xs:
        return "[]"
    return "[\n" + ",\n".join(pad + "  " + hexlit(x, indent + 4) for x in xs) + "]"


def main():
    src, dst = sys.argv[1], sys.argv[2]
    raw = open(src, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    print("sha256", digest)
    if digest != PINNED_SHA256:
        sys.exit(f"unexpected sha256 {digest}")
    data = json.loads(raw)
    out = []
    names = []
    for i, v in enumerate(data["scriptPubKey"]):
        g, m, e = v["given"], v["intermediary"], v["expected"]
        name = "scriptPubKeyVector%d" % i
        names.append(name)
        out.append("/-- BIP341 wallet vector `scriptPubKey[%d]`. -/" % i)
        out.append("def %s : ScriptPubKeyVector where" % name)
        out.append("  internalPubkey := %s" % hexlit(g["internalPubkey"], 4))
        out.append("  tree := %s" % tree(g["scriptTree"], 4))
        out.append("  leafHashes := %s" % hexlist(m.get("leafHashes", []), 2))
        out.append("  merkleRoot := %s" % opt(m["merkleRoot"], 4))
        out.append("  tweak := %s" % hexlit(m["tweak"], 4))
        out.append("  tweakedPubkey := %s" % hexlit(m["tweakedPubkey"], 4))
        out.append("  scriptPubKey := %s" % hexlit(e["scriptPubKey"], 4))
        out.append("  controlBlocks := %s" % hexlist(e.get("scriptPathControlBlocks", []), 2))
        out.append("")
    out.append("/-- Every `scriptPubKey` vector of the BIP341 wallet vectors, in file order. -/")
    out.append("def scriptPubKeyVectors : List ScriptPubKeyVector :=")
    out.append("  [" + ", ".join(names) + "]")
    out.append("")
    tx_names = []
    for i, k in enumerate(data["keyPathSpending"]):
        g, m = k["given"], k["intermediary"]
        name = "keyPathVector%d" % i
        tx_names.append(name)
        out.append("/-- BIP341 wallet vector `keyPathSpending[%d]`. -/" % i)
        out.append("def %s : KeyPathVector where" % name)
        out.append("  rawUnsignedTx :=\n    %s" % hexlit(g["rawUnsignedTx"], 4))
        out.append("  utxosSpent := [")
        out.append(",\n".join("    (%s, %d)" % (hexlit(u["scriptPubKey"], 6), u["amountSats"])
                              for u in g["utxosSpent"]) + "]")
        for key in ["hashAmounts", "hashOutputs", "hashPrevouts", "hashScriptPubkeys",
                    "hashSequences"]:
            out.append("  %s := %s" % (key, hexlit(m[key], 4)))
        out.append("  inputs := [")
        rows = []
        for s in k["inputSpending"]:
            sg, sm, se = s["given"], s["intermediary"], s["expected"]
            if len(se["witness"]) != 1:
                raise ValueError("key-path witness with more than one element")
            rows.append("\n".join([
                "    { index := %d" % sg["txinIndex"],
                "      internalPubkey := %s" % hexlit(sm["internalPubkey"], 8),
                "      merkleRoot := %s" % opt(sg["merkleRoot"], 8),
                "      hashType := %d" % sg["hashType"],
                "      tweak := %s" % hexlit(sm["tweak"], 8),
                "      sigMsg :=\n        %s" % hexlit(sm["sigMsg"], 8),
                "      sigHash := %s" % hexlit(sm["sigHash"], 8),
                "      signature :=\n        %s }" % hexlit(se["witness"][0], 8),
            ]))
        out.append(",\n".join(rows) + "]")
        out.append("")
    out.append("/-- Every `keyPathSpending` vector of the BIP341 wallet vectors. -/")
    out.append("def keyPathVectors : List KeyPathVector :=")
    out.append("  [" + ", ".join(tx_names) + "]")
    text = open(dst).read()
    head, rest = text.split(BEGIN + "\n", 1)
    _, tail = rest.split(END, 1)
    open(dst, "w").write(head + BEGIN + "\n\n" + "\n".join(out) + "\n\n" + END + tail)


if __name__ == "__main__":
    main()
