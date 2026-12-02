"""Regenerate the Goose snapshot of the secp256k1 code under the fork's
`scriptcrypto` leaves.

Seven functions of the btcd fork's `txscript/internal/scriptcrypto` call
btcec/v2 and, through it, decred's `dcrd/dcrec/secp256k1/v4`; the txscript
snapshot (`generate_txscript.py`) keeps their names but not their bodies.
This generator translates, with the Goose of the pinned Perennial checkout:

* the declarations of SECP_FILES of `secp256k1/v4` (field and scalar
  arithmetic, the curve, public keys and errors), of `secp256k1/v4/ecdsa`
  (SECP_ECDSA_DECLS: the signature type and its verifier) and of
  `secp256k1/v4/schnorr` (SECP_SCHNORR_FILES: the error kinds), as
  txscript's go.mod replaces it: the Roasbeef/dcrd fork's
  `secp256k1-goose` branch (v4.4.1 with the changes that let Goose translate
  the verify path), read from the module cache;
* the declarations of BTCEC_FILES of `btcec/v2`, of `btcec/v2/ecdsa`
  (BTCEC_ECDSA_DECLS) and of `btcec/v2/schnorr` (BTCEC_SCHNORR_FILES and
  BTCEC_SCHNORR_DECLS), at the version txscript's go.mod requires, read from
  the module cache;
* the bodies of the seven scriptcrypto functions SCRIPTCRYPTO_BODIES, from the
  fork at the txscript snapshot's commit (`generate_txscript.FORK`).

Not translated, each for the reason given in UNTRANSLATED: Goose's model check
rejects the initialisers of `jacobianG` and `ecdsa.orderAsFieldVal` (a call
in a package variable's initialiser, whose result gc may build in place).
Goose then declares the two names without initialisers; the named functions
they call, `makeJacobianG` and `ecdsa.makeOrderAsFieldVal`, are translated,
and proofs take the variables' values as package state. `inverseCandidate`
computes a candidate scalar inverse with `math/big`, which has no model; it is
declared without a body, and the proofs assume only that it returns 32 bytes,
since the translated `inverseValChecked` checks the candidate.

A declaration is dropped when it names a package that has no Lean model here
(neither translated below or by the txscript snapshot, nor a Perennial `Code`
module in BUILT_STDLIB), or a dropped declaration. A function or method
whose body would be dropped is instead left untranslated and the generator
runs Goose again: a type's `TypeAssumptions` names every translated method
body of the type, so one dropped body would drop the type's assumptions. The
names left untranslated this way are listed in `Dropped.txt`, with the name
that caused it. Package initialisation (`initialize'`, the variables'
`init`) is not translated.

Layout (under `Verification/Btcd/Txscript/Crypto/Secp/Goose/`): one module per
package (`Secp*`, `Btcec*`), the secp256k1/v4 package split into `SecpBase`
(names, types, constants), one module of bodies per Go file and `SecpTypes`
(structures and per-type assumptions); `Scriptcrypto.lean` (the seven bodies);
`Proof.lean` (proofgen's struct instances); `Dropped.txt`.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from generate import PERENNIAL, run
from generate_txscript import (FORK, DECLNAMES_GO, STRUCTURAL, HEAD, QUALIFIED, TOKEN,
                               commands, body_line, lean_ns, block)

HERE = Path(__file__).resolve().parent
OUT = HERE / "Txscript" / "Crypto" / "Secp" / "Goose"
MODULE = "Txscript.Crypto.Secp.Goose"

SECP = "github.com/decred/dcrd/dcrec/secp256k1/v4"
SECP_ECDSA = SECP + "/ecdsa"
SECP_SCHNORR = SECP + "/schnorr"
BTCEC = "github.com/btcsuite/btcd/btcec/v2"
BTCEC_ECDSA = BTCEC + "/ecdsa"
BTCEC_SCHNORR = BTCEC + "/schnorr"
SCRIPTCRYPTO = "github.com/btcsuite/btcd/txscript/v2/internal/scriptcrypto"

# secp256k1/v4: the field (10x26-bit limbs), the scalars modulo n (8x32-bit
# limbs), the Jacobian group law, scalar multiplication with its precomputed
# table, public keys and the error type. Not translated: the `math/big`
# adaptor, nonces, private keys, ECDH and the table generator.
SECP_FILES = ["field.go", "modnscalar.go", "curve.go", "curve_precompute.go",
              "loadprecomputed.go", "pubkey.go", "error.go"]
SECP_ECDSA_DECLS = ["Signature", "NewSignature", "Signature.R", "Signature.S",
                    "Signature.Verify", "modNScalarToField", "orderAsFieldVal",
                    "makeOrderAsFieldVal"]
SECP_SCHNORR_FILES = ["error.go"]
BTCEC_FILES = ["pubkey.go", "field.go", "modnscalar.go", "curve.go", "error.go"]
BTCEC_ECDSA_DECLS = ["Signature", "NewSignature"]
BTCEC_SCHNORR_FILES = ["pubkey.go", "error.go"]
BTCEC_SCHNORR_DECLS = ["SignatureSize", "scalarSize", "Signature", "NewSignature",
                       "ParseSignature", "schnorrVerify", "Signature.Verify"]
SCRIPTCRYPTO_BODIES = ["ECDSAPubKeyParses", "ECDSAVerifyRS", "SchnorrPubKeyParse",
                       "SchnorrSignatureParse", "SchnorrVerify", "TaprootOutputKey",
                       "taprootOutputKeyFromTweak"]

# Declared without a body or an initialiser (see the module doc string).
UNTRANSLATED = {
    SECP: {"jacobianG": "makeJacobianG() called in the initialiser; gc may build the result "
                        "in place (Goose model check)",
           "inverseCandidate": "math/big ModInverse, which has no model here; its result is "
                               "checked by inverseValChecked, so its contract claims only that "
                               "it returns 32 bytes"},
    SECP_ECDSA: {"orderAsFieldVal": "makeOrderAsFieldVal() called in the initialiser; gc may "
                                    "build the result in place (Goose model check)"},
}

# Perennial `Code` modules built in the shared package directory, the only
# standard-library models a translated declaration may use here.
BUILT_STDLIB = {"bytes", "cmp", "errors", "fmt", "hash", "io", "iter", "maps", "math",
                "reflect", "slices", "strconv", "strings", "sync", "time", "unsafe",
                "crypto.sha256", "crypto.sha1", "crypto.fips140", "math.bits"}

# Packages, in dependency order: (module name, Go package, translate list source).
PACKAGES = [("Secp", SECP), ("SecpSchnorr", SECP_SCHNORR), ("SecpEcdsa", SECP_ECDSA),
            ("Btcec", BTCEC), ("BtcecEcdsa", BTCEC_ECDSA), ("BtcecSchnorr", BTCEC_SCHNORR)]
# Packages modelled by the txscript snapshot that these refer to.
TXSCRIPT_SNAPSHOT = {"github_com.btcsuite.btcd.chainhash.v2": "TxscriptGoose.Chainhash",
                     "github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto":
                         "TxscriptGoose.Scriptcrypto"}
# secp256k1/v4's bodies, one module per Go file.
SECP_BODY_MODULES = {"field.go": "SecpField", "modnscalar.go": "SecpScalar",
                     "curve.go": "SecpCurve", "curve_precompute.go": "SecpCurve",
                     "loadprecomputed.go": "SecpCurve", "pubkey.go": "SecpPubKey",
                     "error.go": "SecpPubKey"}

# proofgen's struct instances retained, per package: (struct, fields).
PROOF_STRUCTS = {
    SECP: [("FieldVal", ["n"]), ("ModNScalar", ["n"]), ("JacobianPoint", ["X", "Y", "Z"]),
           ("PublicKey", ["x", "y"])],
    SECP_ECDSA: [("Signature", ["r", "s"])],
    BTCEC_SCHNORR: [("Signature", ["r", "s"])],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("perennial", type=Path)
    parser.add_argument("btcd", type=Path, help="clone of the btcd fork containing FORK")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    repo = args.perennial.resolve()
    fork = args.btcd.resolve()
    if run(["git", "rev-parse", "HEAD"], repo) != PERENNIAL or run(
        ["git", "status", "--porcelain", "--untracked-files=normal"], repo
    ):
        parser.error("use a clean checkout of Perennial at " + PERENNIAL)
    if run(["git", "rev-parse", FORK + "^{commit}"], fork) != FORK:
        parser.error("the btcd checkout does not contain commit " + FORK)
    env = dict(os.environ, GOTOOLCHAIN="go1.26.11", CGO_ENABLED="0", GOFLAGS="", GOEXPERIMENT="")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        goose, proofgen, declnames = work / "goose", work / "proofgen", work / "declnames"
        for tool, path in [(goose, "./goose/cmd/goose"), (proofgen, "./goose/cmd/proofgen")]:
            run(["go", "build", "-o", str(tool), path], repo,
                dict(env, GOWORK=str(repo / "go.work")))
        env["GOWORK"] = "off"
        (work / "declnames-src").mkdir()
        (work / "declnames-src/main.go").write_text(DECLNAMES_GO)
        (work / "declnames-src/go.mod").write_text("module declnames\n\ngo 1.24\n")
        run(["go", "build", "-o", str(declnames), "."], work / "declnames-src", env)
        # `chainhash` too: txscript's go.mod replaces `chainhash/v2` with
        # the fork's `../chainhash`.
        archive = subprocess.run(["git", "archive", FORK, "txscript", "chainhash"], cwd=fork,
                                 check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(work)], input=archive, check=True)
        module = work / "txscript"
        run(["go", "mod", "verify"], module, env)
        translate = translate_lists(module, env, declnames)
        secp_version = run(["go", "list", "-m", "-f",
                            "{{with .Replace}}{{.Path}} {{.Version}}{{else}}{{.Path}} "
                            "{{.Version}}{{end}}", SECP], module, env)
        untranslated = {pkg: dict(names) for pkg, names in UNTRANSLATED.items()}
        while True:
            sources, proof = translate_all(work, module, env, goose, proofgen, translate,
                                           untranslated)
            parsed, dropped = resolve_drops(repo, sources)
            more = bodies_to_leave_out(parsed, translate, untranslated)
            if not more:
                break
            for pkg, name, why in more:
                untranslated.setdefault(pkg, {})[name] = "its body names " + why
    results = snapshot(parsed, dropped, untranslated, proof, secp_version)
    for name, text in results.items():
        output = OUT / name
        if args.write:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(text.encode("utf-8"))
        elif not output.exists() or text.encode("utf-8") != output.read_bytes():
            raise SystemExit("Goose output differs from " + name)
    stale = {p.name for p in OUT.glob("*")} - set(results)
    if stale:
        raise SystemExit("stale snapshot files: " + ", ".join(sorted(stale)))
    print(f"Matched the Goose snapshot of secp256k1 and btcec under scriptcrypto at {FORK}.")


def translate_lists(module, env, declnames):
    """The declarations to translate, per Go package."""
    def mod_dir(path):
        return Path(run(["go", "list", "-m", "-f", "{{.Dir}}", path], module, env))
    secp_dir, btcec_dir = mod_dir(SECP), mod_dir(BTCEC)

    def names(directory, files):
        return json.loads(run([str(declnames), *files], directory, env))
    return {
        SECP: names(secp_dir, SECP_FILES),
        SECP_ECDSA: SECP_ECDSA_DECLS,
        SECP_SCHNORR: names(secp_dir / "schnorr", SECP_SCHNORR_FILES),
        BTCEC: names(btcec_dir, BTCEC_FILES),
        BTCEC_ECDSA: BTCEC_ECDSA_DECLS,
        BTCEC_SCHNORR: sorted(set(names(btcec_dir / "schnorr", BTCEC_SCHNORR_FILES))
                              | set(BTCEC_SCHNORR_DECLS)),
        SCRIPTCRYPTO: SCRIPTCRYPTO_BODIES,
    }


def translate_all(work, module, env, goose, proofgen, translate, untranslated):
    config, generated, proofdir = work / "config", work / "generated", work / "proof"
    for d in (config, generated, proofdir):
        subprocess.run(["rm", "-rf", str(d)], check=True)
    for package, names in translate.items():
        left_out = set(untranslated.get(package, {}))
        path = config / (package.replace(".", "_") + ".toml")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("translate = " + json.dumps(sorted(set(names) - left_out)) + "\n")
    packages = list(translate)
    run([str(goose), "-tags", "purego", "-dir", str(module), "-configdir", str(config),
         "-out", str(generated), *packages], module, env)
    run([str(proofgen), "-tags", "purego", "-dir", str(module), "-configdir", str(config),
         "-out", str(proofdir), *PROOF_STRUCTS], module, env)
    sources = {pkg: (generated / (pkg.replace(".", "_") + ".lean")).read_text()
               for pkg in packages}
    proof = {pkg: (proofdir / (pkg.replace(".", "_") + ".lean")).read_text()
             for pkg in PROOF_STRUCTS}
    return sources, proof


def stdlib_module(parts):
    """The built Perennial `Code` namespace that a qualified name falls in, if any."""
    for k in range(len(parts) - 1, 0, -1):
        ns = ".".join(parts[:k])
        if ns in BUILT_STDLIB:
            return ns
    return None


def resolve_drops(repo, sources):
    """Parse Goose's output and drop what cannot elaborate here (see the
    module doc string). Returns the parsed items per package and the report."""
    code = repo / "Perennial" / "Code"
    namespaces = {pkg: lean_ns(pkg) for pkg in sources}
    modelled = set(namespaces.values())
    stdlib_text = {}

    def stdlib_has(ns, rest):
        if ns not in stdlib_text:
            stdlib_text[ns] = (code / (ns.replace(".", "/") + ".lean")).read_text()
        return re.search(r"(def|abbrev|structure|class|opaque|instance|theorem) " +
                         re.escape(rest) + r"(?![A-Za-z0-9_'.])", stdlib_text[ns]) is not None

    snapshot_text = {}

    def snapshot_has(ns, rest):
        mod = TXSCRIPT_SNAPSHOT[ns]
        if mod not in snapshot_text:
            snapshot_text[mod] = (HERE / (mod.replace(".", "/") + ".lean")).read_text()
        return re.search(r"(def|abbrev|structure|class|opaque|instance|theorem) " +
                         re.escape(rest) + r"(?![A-Za-z0-9_'.])", snapshot_text[mod]) is not None

    parsed = {}
    for pkg, src in sources.items():
        ns = namespaces[pkg]
        items = []
        for text, in_pkg in commands(src):
            first = body_line(text)
            if STRUCTURAL.match(first):
                continue
            m = HEAD.match(first)
            defined = m.group(2) if m else None
            if in_pkg and defined:
                defined = "pkg_id." + defined
            items.append({"text": text, "defined": defined, "ns": ns, "keep": True,
                          "pkg": in_pkg, "package": pkg})
        parsed[pkg] = items
    defined = {}
    for items in parsed.values():
        for it in items:
            if it["defined"]:
                full = it["defined"] if it["defined"].startswith("pkg_id.") \
                    else it["ns"] + "." + it["defined"]
                defined[full] = it

    def resolve(full):
        parts = full.split(".")
        if parts[0] == "pkg_id":
            if full in defined:
                return defined[full]
            rest = ".".join(parts[1:])
            if rest in TXSCRIPT_SNAPSHOT:
                return True
            return True if rest in BUILT_STDLIB else None
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k])
            if cand in defined:
                return defined[cand]
        for ns in modelled:
            if full.startswith(ns + ".") or full == ns:
                return None
        for ns in TXSCRIPT_SNAPSHOT:
            if full.startswith(ns + "."):
                rest = full[len(ns) + 1:]
                return True if snapshot_has(ns, rest) or \
                    snapshot_has(ns, rest.rsplit(".", 1)[0]) else None
        ns = stdlib_module(parts)
        if ns is not None:
            rest = ".".join(parts[len(ns.split(".")):])
            return True if stdlib_has(ns, rest) or stdlib_has(ns, rest.rsplit(".", 1)[0]) \
                else None
        return None

    def references(it):
        refs = set()
        text = re.sub(r"/--.*?-/", " ", it["text"], flags=re.DOTALL)
        text = re.sub(r'"(?:[^"\\]|\\.)*"', " ", text)
        for q in QUALIFIED.findall(text):
            refs.add(q.rstrip("."))
        for tok in TOKEN.findall(QUALIFIED.sub(" ", text)):
            if tok.startswith("pkg_id."):
                refs.add(tok)
            else:
                refs.add(it["ns"] + "." + tok)
        return refs

    for items in parsed.values():
        for it in items:
            local = []
            for r in references(it):
                if r.startswith(it["ns"] + "."):
                    if isinstance(resolve(r), dict):
                        local.append(r)
                    continue
                local.append(r)
            it["refs"] = sorted(set(local))
    # Package initialisation is never translated.
    for items in parsed.values():
        for it in items:
            d = it["defined"] or ""
            if d == "initialize'" or d.endswith(".init") or d.endswith("'init") or \
                    d == "Assumptions" or d.startswith("Assumptions.") or \
                    body_line(it["text"]).startswith("attribute [instance] Assumptions"):
                it["keep"] = False
                it["why"] = "package initialisation"
    # A type's assumptions are split into their fields, each kept or dropped
    # on its own (see CLASS_FIELDS).
    for items in parsed.values():
        for it in items:
            if CLASS_HEAD.match(body_line(it["text"])):
                head, fields = class_fields(it["text"])
                it["head"] = head
                it["fields"] = [{"name": n, "text": t, "keep": True, "ns": it["ns"],
                                 "refs": sorted(r for r in references({"text": t, "ns": it["ns"]})
                                                if not r.startswith(it["ns"] + ".") or
                                                isinstance(resolve(r), dict))}
                                for n, t in fields]
                it["refs"] = []
    changed = True
    while changed:
        changed = False
        for items in parsed.values():
            for it in items:
                if not it["keep"]:
                    continue
                for f in it.get("fields", []):
                    if not f["keep"]:
                        continue
                    for r in f["refs"]:
                        hit = resolve(r)
                        if hit is None or (isinstance(hit, dict) and not hit["keep"]):
                            f["keep"] = False
                            f["why"] = r
                            changed = True
                            break
                for r in it["refs"]:
                    hit = resolve(r)
                    if hit is None or (isinstance(hit, dict) and not hit["keep"]):
                        if isinstance(hit, dict) and hit is it:
                            continue
                        it["keep"] = False
                        it["why"] = r
                        changed = True
                        break
    report = []
    for pkg, items in parsed.items():
        classes = {}
        for it in items:
            if not it["keep"]:
                report.append(f"{it['ns']}: {it['defined'] or body_line(it['text'])[:60]}"
                              f" (needs {it['why']})")
                continue
            if "fields" in it:
                kept = [f for f in it["fields"] if f["keep"]]
                for f in it["fields"]:
                    if not f["keep"]:
                        report.append(f"{it['ns']}: {it['defined']}.{f['name']} "
                                      f"(field; needs {f['why']})")
                it["text"] = "\n".join([it["head"]] + [f["text"] for f in kept])
                classes[it["defined"]] = {f["name"] for f in kept}
        for it in items:
            m = ATTRIBUTE_HEAD.match(body_line(it["text"]))
            if it["keep"] and m and m.group(1) in classes:
                names = re.findall(re.escape(m.group(1)) + r"\.([A-Za-z0-9_']+)", it["text"])
                kept = [n for n in names if n in classes[m.group(1)]]
                it["text"] = ("attribute [instance] " +
                              "\n  ".join(f"{m.group(1)}.{n}" for n in kept))
    return parsed, report


# A type's assumptions: `class T.TypeAssumptions ... : Prop where` and one field
# per line (a field's value may continue on lines that start with `(`).
# CLASS_FIELDS: Goose's class lists the type's method set, which names the
# types of every method's signature, and the body of every translated method.
# The fields that name a type or body with no model here are left out (the
# class then assumes less); the rest are kept verbatim.
CLASS_HEAD = re.compile(r"^class ([A-Za-z0-9_'.]+)\.TypeAssumptions ")
ATTRIBUTE_HEAD = re.compile(r"^attribute \[instance\] ([A-Za-z0-9_'.]+\.TypeAssumptions)\.")
FIELD = re.compile(r"^  ([A-Za-z0-9_']+) : ")


def class_fields(text):
    lines = text.splitlines()
    i = next(k for k, ln in enumerate(lines) if CLASS_HEAD.match(ln))
    head = "\n".join(lines[:i + 1])
    fields = []
    for ln in lines[i + 1:]:
        m = FIELD.match(ln)
        if m:
            fields.append([m.group(1), ln])
        else:
            fields[-1][1] += "\n" + ln
    return head, [tuple(f) for f in fields]


def bodies_to_leave_out(parsed, translate, untranslated):
    """Translated functions and methods whose body is dropped (they are then
    left untranslated, see the module doc string)."""
    out = []
    for pkg, items in parsed.items():
        if pkg == SCRIPTCRYPTO:
            continue
        for it in items:
            d = it["defined"] or ""
            if not it["keep"] and d.endswith(".impl") and it["why"] != "package initialisation":
                name = d[:-len(".impl")]
                if name in translate[pkg] and name not in untranslated.get(pkg, {}):
                    out.append((pkg, name, it["why"]))
    return out


def snapshot(parsed, dropped, untranslated, proof, secp_version):
    results = {}
    lines = [f"# Goose declarations dropped from the secp256k1 snapshot (fork {FORK},",
             f"# secp256k1/v4 from {secp_version})",
             "# Left untranslated (declared without a body or an initialiser):"]
    for pkg in sorted(untranslated):
        for name, why in sorted(untranslated[pkg].items()):
            lines.append(f"{lean_ns(pkg)}: {name} ({why})")
    lines.append("# Dropped: each names a package without a Lean model here, or a dropped "
                 "declaration.")
    lines += dropped
    results["Dropped.txt"] = "\n".join(lines) + "\n"
    namespaces = {pkg: lean_ns(pkg) for pkg in parsed}
    order = [pkg for _, pkg in PACKAGES]
    mod_of = {pkg: name for name, pkg in PACKAGES}
    for name, pkg in PACKAGES:
        items = [it for it in parsed[pkg] if it["keep"]]
        deps = package_imports(pkg, items, order, namespaces, mod_of)
        if pkg != SECP:
            results[name + ".lean"] = module_text(name, namespaces[pkg], items, deps)
            continue
        first = next(i for i, it in enumerate(items) if (it["defined"] or "").endswith(".impl"))
        last = max(i for i, it in enumerate(items) if (it["defined"] or "").endswith(".impl"))
        base, bodies, types = items[:first], items[first:last + 1], items[last + 1:]
        stray = [it for it in bodies if not (it["defined"] or "").endswith(".impl")]
        if stray:
            raise SystemExit("non-body declarations among the bodies: " +
                             ", ".join(str(it["defined"]) for it in stray))
        results["SecpBase.lean"] = module_text("SecpBase", namespaces[pkg], base, deps)
        by_file = {}
        for it in bodies:
            m = re.search(r"go: ([a-z_0-9]+\.go):", it["text"])
            f = m.group(1) if m else None
            if f not in SECP_BODY_MODULES:
                raise SystemExit(f"body {it['defined']} is not from a translated file ({f})")
            by_file.setdefault(SECP_BODY_MODULES[f], []).append(it)
        for mod, its in by_file.items():
            results[mod + ".lean"] = module_text(mod, namespaces[pkg], its, [f"{MODULE}.SecpBase"])
        results["SecpTypes.lean"] = module_text(
            "SecpTypes", namespaces[pkg], types, [f"{MODULE}.{m}" for m in sorted(by_file)])
    crypto = [it for it in parsed[SCRIPTCRYPTO]
              if it["keep"] and (it["defined"] or "") in {b + ".impl" for b in SCRIPTCRYPTO_BODIES}]
    if len(crypto) != len(SCRIPTCRYPTO_BODIES):
        raise SystemExit("not every scriptcrypto body was translated")
    results["Scriptcrypto.lean"] = module_text(
        "Scriptcrypto", namespaces[SCRIPTCRYPTO], crypto,
        ["TxscriptGoose.Scriptcrypto", f"{MODULE}.BtcecSchnorr", f"{MODULE}.BtcecEcdsa"])
    sections = [PROOF_HEADER]
    for pkg, structs in PROOF_STRUCTS.items():
        ns = namespaces[pkg]
        assumptions = " ".join(f"[{s}.TypeAssumptions]" for s, _ in structs)
        if pkg != SECP:
            # The fields' own struct types (FieldVal, ModNScalar) need theirs.
            assumptions = " ".join(f"[_root_.Perennial.{lean_ns(SECP)}.{s}.TypeAssumptions]"
                                   for s, _ in PROOF_STRUCTS[SECP]) + "\n" + \
                "variable " + assumptions
        sections.append(PROOF_SECTION.format(ns=ns, assumptions=assumptions))
        for s, fields in structs:
            heads = [f"noncomputable instance {s}_typed_pointsto",
                     f"noncomputable instance {s}_into_val_typed"]
            heads += [f"noncomputable instance {s}_access_{kind}_{f}"
                      for f in fields for kind in ["load", "store"]]
            sections += [block(proof[pkg], h) for h in heads]
        sections += ["end", "end " + ns]
    sections.append("end\nend Perennial\n")
    results["Proof.lean"] = "\n\n".join(sections)
    results["../Goose.lean"] = UMBRELLA.format(fork=FORK, secp=secp_version)
    return results


def package_imports(pkg, items, order, namespaces, mod_of):
    text = "\n".join(it["text"] for it in items)
    deps = []
    for other in order[:order.index(pkg)]:
        if "_root_.Perennial." + namespaces[other] + "." in text:
            deps.append(f"{MODULE}.{'SecpTypes' if other == SECP else mod_of[other]}")
    for ns, mod in TXSCRIPT_SNAPSHOT.items():
        if "_root_.Perennial." + ns + "." in text:
            deps.append(mod)
    found = set()
    for q in QUALIFIED.findall(text):
        ns = stdlib_module(q.split("."))
        if ns is not None:
            found.add("Perennial.Code." + ns)
    return deps + sorted(found)


def module_text(name, ns, items, deps):
    lines = ["import Perennial.Golang.Defn"] + [f"import {d}" for d in deps]
    doc = (f"/-!\n  # Goose snapshot: `{ns}` ({name})\n\n"
           f"  Generated by generate_secp.py (txscript at fork commit\n"
           f"  {FORK}). Declarations are Goose's, verbatim and in\n"
           f"  Goose's order; see `Dropped.txt` for what was left out.\n-/")
    body = "\n\n".join(it["text"] for it in items if not it.get("pkg"))
    ids = [it["text"] for it in items if it.get("pkg")]
    pkg_block = "namespace pkg_id\n" + "\n".join(ids) + "\nend pkg_id\n\n" if ids else ""
    return ("\n".join(lines) + "\n\n" + doc + "\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 100000\n"
            "set_option maxHeartbeats 0\nset_option linter.all false\n\n"
            "namespace Perennial\nnoncomputable section\n\n"
            + pkg_block + f"namespace {ns}\n\n" + body + f"\n\nend {ns}\n\nend\nend Perennial\n")


UMBRELLA = """import Txscript.Crypto.Secp.Goose.Scriptcrypto
import Txscript.Crypto.Secp.Goose.Proof

/-!
  # Goose snapshot of the secp256k1 code under the `scriptcrypto` leaves

  Generated by generate_secp.py: decred's `dcrd/dcrec/secp256k1/v4` as
  {secp},
  btcec/v2 at the version txscript's go.mod requires, and the bodies of the
  seven `scriptcrypto` functions that call them, from the btcd fork at commit
  {fork}.
-/
"""

PROOF_HEADER = """import Txscript.Crypto.Secp.Goose.Scriptcrypto
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Goose proofgen instances for the secp256k1 structs

  Generated by generate_secp.py with Goose's `proofgen` from the same packages
  as the snapshot. Only the struct instances the proofs use are retained,
  verbatim, stated under the type assumptions of the structs they cover.
-/

namespace Perennial
open Iris Iris.BI
noncomputable section"""

PROOF_SECTION = """namespace {ns}

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {{hlc : HasLC}} {{GF : BundledGFunctors}} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {assumptions}"""


if __name__ == "__main__":
    main()
