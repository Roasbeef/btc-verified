"""Regenerate the Goose snapshot of the btcd fork's per-input script check.

The source is the root module of the btcd fork (branch `script-verify` of
github.com/Roasbeef/btcd) at the commit FORK below, read with `git archive`
so the checkout's HEAD does not matter. FORK is the commit of the
`TxscriptGoose` snapshot (generate_txscript.py's FORK), so both snapshots
translate one tree of the fork. The root `go.mod` replaces
`txscript/v2` by the fork's own `txscript/` directory; the generator checks
that the directive is present (adding it with `go mod edit -replace` if it is
not), so the Go types the translation is checked against are those of the
script engine the `TxscriptGoose` snapshot translates.

Translated (Goose `translate` lists):
* from `blockchain`: the work item `txValidateItem`, the utxo view types
  `UtxoEntry` (with `txoFlags`) and `UtxoViewpoint`, the accessors
  `UtxoEntry.Amount` and `UtxoEntry.PkScript`, the view's `LookupEntry` and
  `FetchPrevOutput`, the per-input check `validateInput`, its two error
  builders, the item builder `txValidateItems`, the sequential checks
  `validateItems` and `validateTxInputs`, the flag word
  `blockScriptFlags`, the goroutine validator `txValidator` with its methods
  `sendResult`, `validateHandler` and `Validate` and its constructor
  `newTxValidator`, the two callers `checkBlockScripts` (dropped: it logs
  through `btclog`) and `ValidateTransactionScripts`, and `RuleError`,
  `ErrorCode`, `ruleError` and the three error codes `validateInput` returns;
* from `btcutil/v2`: `Tx` with its `MsgTx`, `Hash` and `HasWitness`
  accessors, and `Block` with `MsgBlock`, `Hash` and `Transactions`.

Perennial's `Code` tree does not translate every standard-library function
a kept declaration calls. The names in EXTERNAL (`runtime.NumCPU`) are
emitted in `BlockchainGoose/External.lean` as names without a body, so the
declarations calling them are kept; no `FuncUnfold` instance is given, and a
theorem about a caller takes the call's behaviour as a hypothesis.

`txscript/v2`, `wire/v2` and `chainhash/v2` are not translated again: the
generated modules import the `TxscriptGoose` snapshot, whose declarations
they name. As in generate_txscript.py, Goose's declarations are kept
verbatim and in order, and a declaration is dropped when it names a package
with no Lean model here (no Perennial `Code` module, not in `TxscriptGoose`,
not translated here) or a dropped declaration; `BlockchainGoose/Dropped.txt`
lists each with the first missing name.

Layout (all under `Verification/Btcd/`):
* `BlockchainGoose/Btcutil.lean`: the kept `btcutil/v2` declarations;
* `BlockchainGoose/Blockchain.lean`: the kept `blockchain` declarations;
* `BlockchainGoose/External.lean`: the EXTERNAL names;
* `BlockchainGoose/Dropped.txt`, and the umbrella `BlockchainGoose.lean`,
  which records FORK.
"""

import argparse
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from generate import PERENNIAL, run
from generate_txscript import (FORK, HEAD, QUALIFIED, STRUCTURAL, TOKEN, body_line,
                               commands, lean_ns, pkg_id_block)

HERE = Path(__file__).resolve().parent
BLOCKCHAIN = "github.com/btcsuite/btcd/blockchain"
BTCUTIL = "github.com/btcsuite/btcd/btcutil/v2"
TXSCRIPT = "github.com/btcsuite/btcd/txscript/v2"
BLOCKCHAIN_DECLS = ["txValidateItem", "UtxoEntry", "txoFlags", "UtxoViewpoint",
                    "UtxoEntry.Amount", "UtxoEntry.PkScript", "UtxoViewpoint.LookupEntry",
                    "UtxoViewpoint.FetchPrevOutput", "validateInput", "missingInputError",
                    "inputScriptError", "RuleError", "ErrorCode", "ruleError",
                    "ErrMissingTxOut", "ErrScriptMalformed", "ErrScriptValidation",
                    "txValidateItems", "validateItems", "validateTxInputs",
                    "blockScriptFlags", "txValidator", "txValidator.sendResult",
                    "txValidator.validateHandler", "txValidator.Validate", "newTxValidator", "checkBlockScripts", "ValidateTransactionScripts"]
BTCUTIL_DECLS = ["Tx", "Tx.MsgTx", "Tx.Hash", "Tx.HasWitness", "Block", "Block.Transactions", "Block.Hash", "Block.MsgBlock"]
# Standard-library functions Perennial's `Code` tree does not translate, given a
# name only (`BlockchainGoose/External.lean`): a declaration calling one is kept,
# and a theorem about it states what it assumes the call returns.
EXTERNAL = ["runtime.NumCPU"]
# Generated packages, in dependency order, with their module names.
TRANSLATED = [("Btcutil", BTCUTIL), ("Blockchain", BLOCKCHAIN)]


def snapshot_names():
    """The names the `TxscriptGoose` snapshot defines, fully qualified."""
    names = set()
    for path in sorted((HERE / "TxscriptGoose").glob("*.lean")):
        ns = None
        for text, pkg in commands(path.read_text()):
            first = body_line(text)
            m = re.match(r"^namespace (\S+)$", first)
            if m and m.group(1) != "pkg_id":
                ns = m.group(1)
            if STRUCTURAL.match(first):
                continue
            h = HEAD.match(first)
            if not h:
                continue
            names.add("pkg_id." + h.group(2) if pkg else f"{ns}.{h.group(2)}")
    return names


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
        goose = work / "goose"
        run(["go", "build", "-o", str(goose), "./goose/cmd/goose"], repo,
            dict(env, GOWORK=str(repo / "go.work")))
        env["GOWORK"] = "off"
        module = work / "btcd"
        module.mkdir()
        archive = subprocess.run(["git", "archive", FORK], cwd=fork,
                                 check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(module)], input=archive, check=True)
        replaces = json.loads(run(["go", "mod", "edit", "-json"], module, env)).get("Replace") or []
        if not any(r["Old"]["Path"] == TXSCRIPT and r["New"]["Path"] == "./txscript"
                   for r in replaces):
            run(["go", "mod", "edit", "-replace", TXSCRIPT + "=./txscript"], module, env)
        config = work / "config"
        for package, names in [(BLOCKCHAIN, BLOCKCHAIN_DECLS), (BTCUTIL, BTCUTIL_DECLS)]:
            path = config / (package.replace("github.com", "github_com") + ".toml")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("translate = " + json.dumps(names) + "\n")
        run([str(goose), "-tags", "purego", "-dir", str(module), "-configdir", str(config),
             "-out", str(work / "generated"), BLOCKCHAIN, BTCUTIL], module, env)
        sources = {name: (work / "generated" / (pkg.replace("github.com", "github_com") + ".lean"))
                   .read_text() for name, pkg in TRANSLATED}
    results = snapshot(repo, sources)
    for name, result in results.items():
        output = HERE / name
        if args.write:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(result.encode("utf-8"))
        elif not output.exists() or result.encode("utf-8") != output.read_bytes():
            raise SystemExit("Goose output differs from " + name)
    stale = {p.relative_to(HERE).as_posix() for p in (HERE / "BlockchainGoose").glob("*")} \
        - set(results)
    if stale:
        raise SystemExit("stale snapshot files: " + ", ".join(sorted(stale)))
    print(f"Matched the Goose snapshot of the btcd fork's per-input check at {FORK}.")


def snapshot(repo, sources):
    namespaces = {name: lean_ns(pkg) for name, pkg in TRANSLATED}
    known = snapshot_names()
    code = repo / "Perennial" / "Code"
    stdlib_text = {}

    def stdlib_has(ns, rest):
        path = code / (ns.replace(".", "/") + ".lean")
        if ns not in stdlib_text:
            stdlib_text[ns] = path.read_text() if path.exists() else None
        text = stdlib_text[ns]
        if text is None:
            return False
        return re.search(r"(def|abbrev|structure|class|opaque|instance|theorem) " +
                         re.escape(rest) + r"(?![A-Za-z0-9_'.])", text) is not None

    parsed = {}
    for name, src in sources.items():
        ns = namespaces[name]
        items = []
        for text, pkg in commands(src):
            first = body_line(text)
            if STRUCTURAL.match(first):
                continue
            m = HEAD.match(first)
            defined = m.group(2) if m else None
            if pkg and defined:
                defined = "pkg_id." + defined
            items.append({"text": text, "defined": defined, "ns": ns, "keep": True, "pkg": pkg})
        parsed[name] = items

    defined = {}
    for items in parsed.values():
        for it in items:
            if it["defined"]:
                full = it["defined"] if it["defined"].startswith("pkg_id.") \
                    else it["ns"] + "." + it["defined"]
                defined[full] = it

    snapshot_ns = sorted({n.rsplit(".", 1)[0] for n in known if not n.startswith("pkg_id.")},
                         key=len, reverse=True)

    def resolve(full):
        """The item defining `full`, True if the txscript snapshot or Perennial has it, None
        if missing."""
        if full in EXTERNAL:
            return True
        parts = full.split(".")
        if parts[0] == "pkg_id":
            if full in defined:
                return defined[full]
            if full in known:
                return True
            return True if (code / ("/".join(parts[1:]) + ".lean")).exists() else None
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k])
            if cand in defined:
                return defined[cand]
        for k in range(len(parts), 0, -1):
            if ".".join(parts[:k]) in known:
                return True
        for ns in list(namespaces.values()) + snapshot_ns:
            if full.startswith(ns + ".") or full == ns:
                return None
        for k in range(len(parts) - 1, 0, -1):
            ns, rest = ".".join(parts[:k]), ".".join(parts[k:])
            if (code / (ns.replace(".", "/") + ".lean")).exists():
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
                if r.startswith("pkg_id."):
                    local.append(r)
                elif r.startswith(it["ns"] + "."):
                    # an unqualified token is a reference only if it names a declaration here
                    if isinstance(resolve(r), dict):
                        local.append(r)
                else:
                    local.append(r)
            it["refs"] = sorted(set(local))
    changed = True
    while changed:
        changed = False
        for items in parsed.values():
            for it in items:
                if not it["keep"]:
                    continue
                for r in it["refs"]:
                    hit = resolve(r)
                    if hit is it:
                        continue
                    if hit is None or (isinstance(hit, dict) and not hit["keep"]):
                        it["keep"] = False
                        it["why"] = r
                        changed = True
                        break
    results = {}
    report = []
    for name, items in parsed.items():
        for it in items:
            if not it["keep"]:
                report.append(f"{it['ns']}: {it['defined'] or body_line(it['text'])[:60]}"
                              f" (needs {it['why']})")
    results["BlockchainGoose/Dropped.txt"] = (
        f"# Goose declarations dropped from the snapshot at {FORK}\n"
        "# Each names a package without a Lean model here, or a dropped declaration.\n"
        + "\n".join(report) + "\n")
    results["BlockchainGoose/External.lean"] = external_text()
    previous = ["BlockchainGoose.External"]
    for name, _ in TRANSLATED:
        kept = [it for it in parsed[name] if it["keep"]]
        deps = ["TxscriptGoose"] + previous + stdlib_imports(kept, code)
        results[f"BlockchainGoose/{name}.lean"] = module_text(name, namespaces[name], kept, deps)
        previous.append(f"BlockchainGoose.{name}")
    results["BlockchainGoose.lean"] = UMBRELLA.format(fork=FORK)
    return results


def external_text():
    lines = ["import Perennial.Golang.Defn", "",
             "/-!\n  # Names of untranslated standard-library functions\n\n"
             "  Generated by generate_blockchain.py. Perennial's `Code` tree does not\n"
             "  translate these functions; the snapshot names them so the declarations\n"
             "  that call them are kept. A call resolves only through a `FuncUnfold`\n"
             "  instance, which no module here provides: a theorem about a caller\n"
             "  takes the call's behaviour as a hypothesis.\n-/", "",
             "namespace Perennial", "noncomputable section", ""]
    for full in EXTERNAL:
        ns, name = full.rsplit(".", 1)
        lines += [f"namespace {ns}", "",
                  f"noncomputable def {name} [GooseExts] [GoGlobalContext] : GoString :=",
                  f"  go!\"{full}\"", "", f"end {ns}", ""]
    lines += ["end", "end Perennial", ""]
    return "\n".join(lines)


def stdlib_imports(items, code):
    found = set()
    for it in items:
        for q in QUALIFIED.findall(it["text"]):
            if q in EXTERNAL:
                continue
            parts = q.split(".")
            for k in range(len(parts) - 1, 0, -1):
                ns = ".".join(parts[:k])
                if (code / (ns.replace(".", "/") + ".lean")).exists():
                    found.add("Perennial.Code." + ns)
                    break
    return sorted(found)


def module_text(name, ns, items, deps):
    lines = ["import Perennial.Golang.Defn"] + [f"import {d}" for d in deps]
    doc = (f"/-!\n  # Goose snapshot: `{ns}` ({name})\n\n"
           f"  Generated by generate_blockchain.py from the btcd fork at commit\n"
           f"  {FORK}. Declarations are Goose's, verbatim and in\n"
           f"  Goose's order; see `BlockchainGoose/Dropped.txt` for what was left out.\n-/")
    body = "\n\n".join(it["text"] for it in items if not it.get("pkg"))
    return ("\n".join(lines) + "\n\n" + doc + "\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 100000\n"
            "set_option maxHeartbeats 0\nset_option linter.all false\n\n"
            "namespace Perennial\nnoncomputable section\n\n"
            + pkg_id_block(items) +
            f"namespace {ns}\n\n" + body + f"\n\nend {ns}\n\nend\nend Perennial\n")


UMBRELLA = """import BlockchainGoose.Blockchain

/-!
  # Goose snapshot of the btcd fork's per-input script check

  Generated by generate_blockchain.py from the root module of the btcd fork
  at commit
  {fork},
  the commit of the `TxscriptGoose` snapshot. The root `go.mod`'s
  `replace` directive builds the root module against the fork's in-tree
  `txscript/` directory, the engine `TxscriptGoose` translates. `BlockchainGoose/Btcutil.lean` holds
  `btcutil.Tx` and its `MsgTx` accessor, `BlockchainGoose/Blockchain.lean`
  the work item, the utxo view, its lookups and `validateInput`.
-/
"""


if __name__ == "__main__":
    main()
