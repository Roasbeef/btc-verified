"""Regenerate the Goose snapshot of the btcd fork's Script spend path.

The source is the nested `txscript/v2` module of the btcd fork (branch
`script-verify` of github.com/Roasbeef/btcd) at the commit FORK below, read
with `git archive` so the checkout's HEAD does not matter, and translated by
the Goose of the pinned Perennial checkout.

Translated:
* every top-level declaration of the spend-path files SPEND_PATH_FILES of
  `txscript/`, and the declarations SPEND_PATH_DECLS of three more of its
  files that the spend path calls or names;
* every top-level declaration of `txscript/internal/scriptcrypto`, the
  cryptographic boundary;
* the declarations of `wire/v2` and `chainhash/v2` that the spend path names;
* every top-level declaration of `golang.org/x/crypto/ripemd160` (RIPEMD160_FILES,
  at the version txscript's go.mod requires), which `scriptcrypto.Ripemd160` calls;
* the package initialisation the spend path needs: the functions of
  INIT_FUNCS, which the generator writes into its copy of the module (not
  the fork) and into its copy of `golang.org/x/crypto` (not the module
  cache) from the variables' own initialiser expressions, and the
  allocation steps of ALLOC_VARS, copied from Goose's `initialize'`.

Goose emits one Lean file per package. The snapshot keeps its declarations
verbatim, in Goose's order, and drops exactly those that cannot elaborate in
this workspace: a declaration is dropped when it names a package that has no
Lean model here (no Perennial `Code` module and not translated below), or a
declaration that was itself dropped. `TxscriptGoose/Dropped.txt` lists every
dropped declaration with the first missing name it refers to. The
`scriptcrypto` function bodies that call btcec or secp256k1, which
have no model, lose their bodies and keep their names: the proofs attach
trusted contracts to `#(functions scriptcrypto.F [])`. The package's plain-Go
functions (the hashes over `crypto/sha256`, the scalar checks and the lax DER
parser of `ecdsalax.go`) keep their bodies.

Layout (all under `Verification/Btcd/`):
* `TxscriptGoose/Wire.lean`, `Chainhash.lean`, `Ripemd160.lean`,
  `Scriptcrypto.lean`: the dependency packages;
* `TxscriptGoose/Base.lean`: txscript's names, type descriptors, constants
  and globals, everything Goose emits before the first function body;
* `TxscriptGoose/<GoFile>.lean`: the function bodies of one Go file;
* `TxscriptGoose/Types.lean`: the Lean structures and per-type assumptions
  (which name the bodies through `MethodUnfold`);
* `TxscriptGoose/Alloc.lean`: per package, `spendPathAlloc`;
* `TxscriptGoose.lean`: the umbrella;
* `TxscriptGooseProof.lean`: proofgen instances the proofs use (txscript's
  `Error`, scriptcrypto's `laxSignature`, ripemd160's `digest`).
"""

import argparse
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from generate import PERENNIAL, run

HERE = Path(__file__).resolve().parent
FORK = "4024e5693afc1284a35e3e4107b7e490ab2a666c"
TXSCRIPT = "github.com/btcsuite/btcd/txscript/v2"
SCRIPTCRYPTO = TXSCRIPT + "/internal/scriptcrypto"
WIRE = "github.com/btcsuite/btcd/wire/v2"
CHAINHASH = "github.com/btcsuite/btcd/chainhash/v2"
HEX = "encoding/hex"
SPEND_PATH_FILES = ["engine.go", "opcode.go", "opcode_dispatch.go", "stack.go", "scriptnum.go",
                    "tokenizer.go", "script.go", "sigvalidate.go", "taproot_verify.go",
                    "sighash.go", "hashcache.go", "error.go", "findanddelete.go"]
# The declarations of other txscript files that the spend path calls or
# names, with their callees: the script-template tests of `standard.go` and
# its fixed P2PKH template, the witness-program lengths of `pkscript.go`, the
# lock-time threshold of `consensus.go`, and the leaf-version type and
# control-block sizes of `taproot.go`. The rest of
# those files (address, policy and signing code) is not translated.
SPEND_PATH_DECLS = {
    "standard.go": ["extractScriptHash", "isScriptHashScript", "extractWitnessPubKeyHash",
                    "isWitnessPubKeyHashScript", "extractWitnessV1KeyBytes",
                    "isWitnessTaprootScript", "extractWitnessProgramInfo",
                    "isWitnessProgramScript", "isAnnexedWitness", "extractAnnex",
                    "payToPubKeyHashScript"],
    "pkscript.go": ["witnessV0PubKeyHashLen", "witnessV1TaprootLen"],
    "consensus.go": ["LockTimeThreshold"],
    "taproot.go": ["TapscriptLeafVersion", "BaseLeafVersion", "ControlBlockBaseSize",
                   "ControlBlockNodeSize", "ControlBlockMaxNodeCount", "ControlBlockMaxSize"],
}
# The wire and chainhash declarations the spend path names (types, called
# functions and methods), the body of `VarIntSerializeSize`, which
# `TxWitness.SerializeSize` calls, and the serialization workers the
# sighash code reaches through `WriteTxOut`, `WriteOutPoint` and
# `WriteVarBytes`, with wire's package variable `littleEndian` they use; and
# the bodies of `chainhash.NewHash` and `Hash.SetBytes`, which `TaggedHash`
# calls, with the constant `HashSize` that `SetBytes` compares against.
WIRE_DECLS = ["OutPoint", "TxIn", "TxOut", "TxWitness", "MsgTx", "MsgTx.SerializeNoWitness",
              "MsgTx.TxHash", "TxWitness.SerializeSize", "WriteOutPoint", "WriteTxOut",
              "WriteVarBytes", "VarIntSerializeSize", "WriteVarIntBuf", "WriteVarBytesBuf",
              "writeOutPointBuf", "WriteTxOutBuf", "littleEndian", "BaseEncoding",
              "WitnessEncoding", "TxFlagMarker", "WitnessFlag", "MsgTx.BtcEncode",
              "MsgTx.btcEncode", "writeTxInBuf", "MessageEncoding"]
CHAINHASH_DECLS = ["Hash", "DoubleHashH", "DoubleHashRaw", "HashB", "HashH", "TaggedHash",
                   "TagTapBranch", "TagTapLeaf", "TagTapSighash", "HashSize", "NewHash",
                   "Hash.SetBytes"]
# The non-test Go files of the cryptographic boundary package.
SCRIPTCRYPTO_FILES = ["internal/scriptcrypto/scriptcrypto.go", "internal/scriptcrypto/ecdsalax.go"]
# RIPEMD-160, which scriptcrypto's `Ripemd160` calls: every top-level
# declaration of the two Go files of `golang.org/x/crypto/ripemd160` (the
# module version txscript's go.mod requires), read from the module cache.
# Its `init` (`crypto.RegisterHash`) names `crypto`, which has no model, and
# is dropped like any such declaration.
RIPEMD160 = "golang.org/x/crypto/ripemd160"
RIPEMD160_FILES = ["ripemd160.go", "ripemd160block.go"]
# proofgen's instances for its `digest` struct, retained as for `laxSignature`.
RIPEMD160_PROOF_RETAINED = [
    "noncomputable instance digest_typed_pointsto",
    "noncomputable instance digest_into_val_typed",
] + [f"noncomputable instance digest_access_{kind}_{field}"
     for field in ["s", "x", "nx", "tc"] for kind in ["load", "store"]]
# Packages with a Lean model: Perennial's Code modules (checked to exist) and
# the packages translated here, in dependency order.
TRANSLATED = [("Hex", HEX), ("Chainhash", CHAINHASH), ("Wire", WIRE),
              ("Ripemd160", RIPEMD160), ("Scriptcrypto", SCRIPTCRYPTO), ("Txscript", TXSCRIPT)]
DEPENDENCIES = ["Hex", "Chainhash", "Wire", "Ripemd160", "Scriptcrypto"]
# Perennial has no model of encoding/hex; the spend path's debug printers name these.
HEX_DECLS = ["Dump", "EncodeToString"]
BODY_MODULES = {f: "".join(w.capitalize() for w in f[:-3].split("_"))
                for f in SPEND_PATH_FILES + list(SPEND_PATH_DECLS) + ["spendpath_init.go"]}

# Paragraphs retained from Goose's proofgen output: the points-to and typed-value
# instances for the structs the proofs allocate.
PROOF_RETAINED = [
    "noncomputable instance Error_typed_pointsto",
    "noncomputable instance Error_into_val_typed",
]
# The same for scriptcrypto's `laxSignature` (the result of `parseDERLax`), with
# the field access instances its field loads and stores go through.
CRYPTO_PROOF_RETAINED = [
    "noncomputable instance laxSignature_typed_pointsto",
    "noncomputable instance laxSignature_into_val_typed",
] + [f"noncomputable instance laxSignature_access_{kind}_{field}"
     for field in ["r", "s", "parsed"] for kind in ["load", "store"]]

DECLNAMES_GO = r'''package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"sort"
)

func recv(e ast.Expr) string {
	switch t := e.(type) {
	case *ast.StarExpr:
		return recv(t.X)
	case *ast.Ident:
		return t.Name
	case *ast.IndexExpr:
		return recv(t.X)
	}
	return ""
}

func main() {
	seen := map[string]bool{}
	fs := token.NewFileSet()
	for _, path := range os.Args[1:] {
		f, err := parser.ParseFile(fs, path, nil, 0)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				name := d.Name.Name
				if d.Recv != nil && len(d.Recv.List) > 0 {
					name = recv(d.Recv.List[0].Type) + "." + name
				}
				if d.Name.Name != "init" {
					seen[name] = true
				}
			case *ast.GenDecl:
				for _, s := range d.Specs {
					switch s := s.(type) {
					case *ast.TypeSpec:
						seen[s.Name.Name] = true
					case *ast.ValueSpec:
						for _, n := range s.Names {
							if n.Name != "_" {
								seen[n.Name] = true
							}
						}
					}
				}
			}
		}
	}
	names := []string{}
	for n := range seen {
		names = append(names, n)
	}
	sort.Strings(names)
	out, _ := json.Marshal(names)
	fmt.Println(string(out))
}
'''

# The package variables the spend path reads, by package, function and file,
# whose initialiser expressions the generator copies, verbatim, into
# functions of the translated copy of the module (in a file it adds there,
# never to the fork). The four RIPEMD-160 tables of `x/crypto/ripemd160` get
# the same treatment in a copy of the `golang.org/x/crypto` module, which
# the translated copy's go.mod replaces the module with (after `go mod
# verify`), so the module cache is never written. Goose translates them like any other function, without
# the calls into the initialisers of imported packages that make each
# package's own `initialize'` untranslatable here. `opcodeArrayRef` is set by
# `tokenizer.go`'s `init`, whose body is checked to be exactly that
# assignment. chainhash's `spendPathVarsInit` stores the seven tags and then
# the tag cache `precomputedTags`, whose map literal hashes each tag with
# `sha256.Sum256`. The order of the variables below and the `crypto/sha256`
# import in `INIT_IMPORTS` are a typed list that matches `hash.go`'s `var` block
# and imports today; they are not read from it. The two 256-entry
# tables get functions of their own. The
# opcode table's literal `[256]opcode{K: {...}, ...}` lists every one of its
# 256 keys (checked), so `spendPathOpcodeInit` stores it entry by entry,
# `opcodeArray[K] = opcode{...}` with each key and element copied verbatim,
# into the zero-valued variable: the same array, one short statement each.
INIT_FUNCS = {
    TXSCRIPT: {
        "spendPathVarsInit": {
            "engine.go": ["halfOrder"], "sigvalidate.go": ["errECDSAParse"],
            "sighash.go": ["errSigHashInputIndex", "errInvalidTaprootSigHashType",
                           "errSigHashSingleNoOutput"]},
        "spendPathSuccessInit": {"opcode.go": ["successOpcodes"]},
        "spendPathOpcodeInit": {"opcode.go": ["opcodeArray"]}},
    SCRIPTCRYPTO: {
        "spendPathVarsInit": {
            "internal/scriptcrypto/scriptcrypto.go": ["groupOrder", "ErrTapTweakOutOfRange",
                                                     "ErrTapTweakInfinity"],
            "internal/scriptcrypto/ecdsalax.go": ["halfOrder"]}},
    RIPEMD160: {
        "spendPathVarsInit": {"ripemd160block.go": ["_n", "_r", "n_", "r_"]}},
    CHAINHASH: {
        "spendPathVarsInit": {
            "hash.go": ["TagBIP0340Challenge", "TagBIP0340Aux", "TagBIP0340Nonce",
                        "TagTapSighash", "TagTapLeaf", "TagTapBranch", "TagTapTweak",
                        "precomputedTags"]}},
}
# The imports of each generated `spendpath_init.go`.
INIT_IMPORTS = {TXSCRIPT: ['"errors"'], SCRIPTCRYPTO: ['"errors"'], RIPEMD160: [],
                CHAINHASH: ['"crypto/sha256"']}
# The allocations, copied from each package's Goose `initialize'`, of the
# variables `spendPathVarsInit` writes and of wire's `littleEndian`, emitted as
# one `spendPathAlloc` per package (`TxscriptGoose/Alloc.lean`).
ALLOC_VARS = [("Wire", ["littleEndian"]),
              ("Chainhash", ["TagBIP0340Challenge", "TagBIP0340Aux", "TagBIP0340Nonce",
                             "TagTapSighash", "TagTapLeaf", "TagTapBranch", "TagTapTweak",
                             "precomputedTags"]),
              ("Scriptcrypto", ["groupOrder", "halfOrder", "ErrTapTweakOutOfRange",
                                "ErrTapTweakInfinity"]),
              ("Txscript", ["opcodeArray", "opcodeArrayRef", "successOpcodes", "halfOrder",
                            "errECDSAParse", "errSigHashInputIndex",
                            "errInvalidTaprootSigHashType", "errSigHashSingleNoOutput"]),
              ("Ripemd160", ["_n", "_r", "n_", "r_"])]
TOKENIZER_INIT = "func init() {\n\topcodeArrayRef = &opcodeArray\n}"

INITEXPRS_GO = r'''package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
)

// Usage: initexprs [-keyed] FILE NAME... prints {NAME: initialiser source}
// for the package-level variables NAME of FILE, each declared alone with one
// value. With -keyed, each initialiser must be a composite literal whose
// elements are all keyed, and it prints {NAME: [[key, element]...]}, the
// source of each key and element in order.
func main() {
	keyed := len(os.Args) > 1 && os.Args[1] == "-keyed"
	if keyed {
		os.Args = append(os.Args[:1], os.Args[2:]...)
	}
	src := func(fs *token.FileSet, n ast.Node) string {
		var b bytes.Buffer
		if err := format.Node(&b, fs, n); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		return b.String()
	}
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, os.Args[1], nil, parser.ParseComments)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	want := map[string]bool{}
	for _, n := range os.Args[2:] {
		want[n] = true
	}
	out := map[string]string{}
	elems := map[string][][2]string{}
	for _, d := range f.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok || g.Tok != token.VAR {
			continue
		}
		for _, s := range g.Specs {
			v := s.(*ast.ValueSpec)
			for i, n := range v.Names {
				if !want[n.Name] {
					continue
				}
				if len(v.Names) != 1 || len(v.Values) != 1 || i != 0 {
					fmt.Fprintln(os.Stderr, "not a single-value declaration:", n.Name)
					os.Exit(1)
				}
				out[n.Name] = src(fs, v.Values[0])
				if !keyed {
					continue
				}
				lit, ok := v.Values[0].(*ast.CompositeLit)
				if !ok {
					fmt.Fprintln(os.Stderr, "not a composite literal:", n.Name)
					os.Exit(1)
				}
				elems[n.Name] = [][2]string{}
				for _, e := range lit.Elts {
					kv, ok := e.(*ast.KeyValueExpr)
					if !ok {
						fmt.Fprintln(os.Stderr, "an element without a key:", n.Name)
						os.Exit(1)
					}
					elems[n.Name] = append(elems[n.Name],
						[2]string{src(fs, kv.Key), src(fs, kv.Value)})
				}
			}
		}
	}
	for n := range want {
		if _, ok := out[n]; !ok {
			fmt.Fprintln(os.Stderr, "no initialiser for", n)
			os.Exit(1)
		}
	}
	var j []byte
	if keyed {
		j, _ = json.Marshal(elems)
	} else {
		j, _ = json.Marshal(out)
	}
	fmt.Println(string(j))
}
'''

STRUCTURAL = re.compile(r"^(module|public import|@\[expose\] public section|set_option|namespace|end|"
                        r"noncomputable section|--)")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|private\s+)*"
                  r"(def|abbrev|structure|class|opaque|instance|theorem)\s+([^\s\[\(:]+)")
QUALIFIED = re.compile(r"_root_\.Perennial\.([A-Za-z0-9_.']+)")
TOKEN = re.compile(r"(?<![A-Za-z0-9_.'])([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)")


def commands(source):
    """Split a Goose file into its top-level commands, each with its doc comment,
    marking those inside `namespace pkg_id`."""
    out, cur, doc, in_doc = [], None, [], False
    in_pkg = False
    for line in source.splitlines():
        if line == "namespace pkg_id" or line == "end pkg_id":
            if cur is not None:
                out.append((cur, in_pkg))
                cur = None
            in_pkg = line == "namespace pkg_id"
            continue
        if in_doc:
            doc.append(line)
            if "-/" in line:
                in_doc = False
            continue
        if line.startswith("/--"):
            if cur is not None:
                out.append((cur, in_pkg))
                cur = None
            doc = [line]
            in_doc = "-/" not in line[3:]
            continue
        if line and not line[0].isspace() and not line.startswith("("):
            if cur is not None:
                out.append((cur, in_pkg))
            cur = doc + [line]
            doc = []
            continue
        if cur is not None:
            cur.append(line)
    if cur is not None:
        out.append((cur, in_pkg))
    result = []
    for lines, pkg in out:
        while lines and not lines[-1].strip():
            lines.pop()
        result.append(("\n".join(lines), pkg))
    return result


def body_line(text):
    """The first line of a command after its doc comment."""
    lines = text.splitlines()
    i = 0
    if lines[0].startswith("/--"):
        while "-/" not in lines[i]:
            i += 1
        i += 1
    return lines[i]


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
        (work / "initexprs-src").mkdir()
        (work / "initexprs-src/main.go").write_text(INITEXPRS_GO)
        (work / "initexprs-src/go.mod").write_text("module initexprs\n\ngo 1.24\n")
        initexprs = work / "initexprs"
        run(["go", "build", "-o", str(initexprs), "."], work / "initexprs-src", env)
        (work / "declnames-src").mkdir()
        (work / "declnames-src/main.go").write_text(DECLNAMES_GO)
        (work / "declnames-src/go.mod").write_text("module declnames\n\ngo 1.24\n")
        run(["go", "build", "-o", str(declnames), "."], work / "declnames-src", env)
        # Translate the committed tree, whatever the checkout's HEAD or work tree.
        # `chainhash` too: since 28648f33 txscript's go.mod replaces
        # `chainhash/v2` with the fork's `../chainhash`.
        archive = subprocess.run(["git", "archive", FORK, "txscript", "chainhash"], cwd=fork,
                                 check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(work)], input=archive, check=True)
        module = work / "txscript"
        run(["go", "mod", "verify"], module, env)
        spend = json.loads(run([str(declnames), *SPEND_PATH_FILES], module, env))
        for path, names in SPEND_PATH_DECLS.items():
            missing = set(names) - set(json.loads(run([str(declnames), path], module, env)))
            if missing:
                raise SystemExit(f"{path} does not declare " + ", ".join(sorted(missing)))
            spend = sorted(set(spend) | set(names))
        crypto = json.loads(run([str(declnames), *SCRIPTCRYPTO_FILES], module, env))
        ripemd = ripemd160_decls(module, env, declnames)
        ripemd_dir = replace_xcrypto(module, env, work)
        write_init_functions(module, env, initexprs, ripemd_dir)
        spend = sorted(set(spend) | set(INIT_FUNCS[TXSCRIPT]))
        crypto = sorted(set(crypto) | set(INIT_FUNCS[SCRIPTCRYPTO]))
        ripemd = sorted(set(ripemd) | set(INIT_FUNCS[RIPEMD160]))
        chainhash = sorted(set(CHAINHASH_DECLS) | set(INIT_FUNCS[CHAINHASH])
                           | {n for files in INIT_FUNCS[CHAINHASH].values()
                              for names in files.values() for n in names})
        config = work / "config"
        for package, names in [(TXSCRIPT, spend), (SCRIPTCRYPTO, crypto), (WIRE, WIRE_DECLS),
                               (CHAINHASH, chainhash), (HEX, HEX_DECLS),
                               (RIPEMD160, ripemd)]:
            path = config / (package.replace(".", "_") + ".toml")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("translate = " + json.dumps(names) + "\n")
        packages = [TXSCRIPT, SCRIPTCRYPTO, WIRE, CHAINHASH, HEX, RIPEMD160]
        run([str(goose), "-tags", "purego", "-dir", str(module), "-configdir", str(config),
             "-out", str(work / "generated"), *packages], module, env)
        run([str(proofgen), "-tags", "purego", "-dir", str(module), "-configdir", str(config),
             "-out", str(work / "proof"), TXSCRIPT, SCRIPTCRYPTO, RIPEMD160], module, env)
        sources = {name: (work / "generated" / (pkg.replace(".", "_") + ".lean"))
                   .read_text() for name, pkg in TRANSLATED}
        proof = {pkg: (work / "proof" / (pkg.replace(".", "_") + ".lean"))
                 .read_text() for pkg in [TXSCRIPT, SCRIPTCRYPTO, RIPEMD160]}
    results = snapshot(repo, sources, proof)
    for name, result in results.items():
        output = HERE / name
        if args.write:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(result.encode("utf-8"))
        elif not output.exists() or result.encode("utf-8") != output.read_bytes():
            raise SystemExit("Goose output differs from " + name)
    stale = {p.relative_to(HERE).as_posix() for p in (HERE / "TxscriptGoose").glob("*")} - set(results)
    if stale:
        raise SystemExit("stale snapshot files: " + ", ".join(sorted(stale)))
    print(f"Matched the Goose snapshot of the btcd fork's txscript at {FORK}.")


def ripemd160_decls(module, env, declnames):
    """The top-level declarations of RIPEMD160_FILES, read from the module
    cache at the version txscript's go.mod requires."""
    crypto_dir = Path(run(["go", "list", "-m", "-f", "{{.Dir}}", "golang.org/x/crypto"],
                          module, env))
    return json.loads(run([str(declnames), *RIPEMD160_FILES], crypto_dir / "ripemd160", env))


def replace_xcrypto(module, env, work):
    """Copy the `golang.org/x/crypto` module the translated copy requires
    into `work` and replace it there, so INIT_FUNCS can add a file to
    `ripemd160` without writing the module cache. Returns the copy's
    `ripemd160` directory."""
    source = Path(run(["go", "list", "-m", "-f", "{{.Dir}}", "golang.org/x/crypto"], module, env))
    copy = work / "xcrypto"
    shutil.copytree(source, copy)
    for path in [copy, *copy.rglob("*")]:
        path.chmod(path.stat().st_mode | 0o200)
    with open(module / "go.mod", "a") as f:
        f.write(f"\nreplace golang.org/x/crypto => {copy}\n")
    return copy / "ripemd160"


def write_init_functions(module, env, initexprs, ripemd_dir):
    """Write the functions of INIT_FUNCS into the translated copies of
    txscript, scriptcrypto, ripemd160 and chainhash: the initialiser expressions,
    copied verbatim (see INIT_FUNCS)."""
    def exprs(directory, path, names):
        return json.loads(run([str(initexprs), path, *names], directory, env))
    tokenizer = (module / "tokenizer.go").read_text()
    if TOKENIZER_INIT not in tokenizer:
        raise SystemExit("tokenizer.go's init is not the opcodeArrayRef assignment")
    chainhash_dir = Path(run(["go", "list", "-m", "-f", "{{.Dir}}", CHAINHASH], module, env))
    dirs = {TXSCRIPT: (module, module, "txscript"),
            SCRIPTCRYPTO: (module, module / "internal/scriptcrypto", "scriptcrypto"),
            RIPEMD160: (ripemd_dir, ripemd_dir, "ripemd160"),
            CHAINHASH: (chainhash_dir, chainhash_dir, "chainhash")}
    for package, funcs in INIT_FUNCS.items():
        source, directory, name = dirs[package]
        imports = INIT_IMPORTS[package]
        text = []
        for func, files in funcs.items():
            stmts = []
            for path, names in files.items():
                values = exprs(source, path, names)
                if func == "spendPathOpcodeInit":
                    stmts += opcode_entries(module, env, initexprs, path, names, values)
                    continue
                stmts += [f"\t{n} = {values[n]}" for n in names]
            if func == "spendPathOpcodeInit":
                stmts.append("\topcodeArrayRef = &opcodeArray")
            text.append(f"// {func} stores the initial values of package variables the spend\n"
                        "// path reads (generated by generate_txscript.py).\n"
                        f"func {func}() {{\n" + "\n".join(stmts) + "\n}\n")
        header = (f"import (\n" + "".join(f"\t{i}\n" for i in imports) + ")\n\n"
                  if imports else "")
        (directory / "spendpath_init.go").write_text(
            f"package {name}\n\n" + header + "\n".join(text))

def opcode_entries(module, env, initexprs, path, names, values):
    """The opcode table's literal as one assignment per keyed element, in the
    literal's order (see INIT_FUNCS)."""
    if names != ["opcodeArray"] or not values["opcodeArray"].startswith("[256]opcode{"):
        raise SystemExit("the opcode table is not a [256]opcode literal")
    keyed = json.loads(run([str(initexprs), "-keyed", path, *names], module, env))
    entries = keyed["opcodeArray"]
    if len(entries) != 256 or any(not v.startswith("{") or "\n" in k + v for k, v in entries):
        raise SystemExit("the opcode table literal does not list 256 one-line entries")
    return [f"\topcodeArray[{k}] = opcode{v}" for k, v in entries]


def alloc_module(sources, namespaces):
    """`TxscriptGoose/Alloc.lean`: per package, `spendPathAlloc`, the
    `go.GlobalAlloc` steps of ALLOC_VARS, copied from Goose's `initialize'`."""
    out = [ALLOC_HEADER.format(fork=FORK)]
    for name, names in ALLOC_VARS:
        lines = []
        for var in names:
            found = [ln.strip() for ln in sources[name].splitlines()
                     if f"(go.GlobalAlloc {var} " in ln]
            if len(found) != 1:
                raise SystemExit(f"{name}: no single allocation of {var}")
            m = re.search(r"\(App \(Val \(go\.GlobalAlloc .*\)\) \(Val #\(\)\)\)", found[0])
            if not m:
                raise SystemExit(f"{name}: unexpected allocation line for {var}")
            lines.append(m.group(0))
        body = "".join(f"  (Seq {ln}\n" for ln in lines) + "  (Val #())" + ")" * len(lines)
        out.append(f"namespace {namespaces[name]}\n\n"
                   f"/-- The allocation of the package variables {', '.join(names)}, as\n"
                   "Goose's `initialize'` performs it. -/\n"
                   "noncomputable def spendPathAlloc [GooseExts] [GoGlobalContext] : val :=\n"
                   f"  (LamV BAnon\n{body})\n\nend {namespaces[name]}\n")
    out.append("end\nend Perennial\n")
    return "\n".join(out)


def lean_ns(package):
    """Goose's Lean namespace for a Go package path."""
    first, *rest = package.split("/")
    return ".".join([first.replace(".", "_"), *[p.replace(".", "_") for p in rest]])


def snapshot(repo, sources, proof):
    namespaces = {name: lean_ns(pkg) for name, pkg in TRANSLATED}
    modelled = set(namespaces.values())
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

    # Parse every package's commands.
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

    defined = {}  # full name -> item
    for items in parsed.values():
        for it in items:
            if it["defined"]:
                full = it["ns"] + "." + it["defined"]
                if it["defined"].startswith("pkg_id."):
                    full = it["defined"]
                defined[full] = it

    def resolve(full):
        """The item defining `full` (longest defined prefix), True if Perennial has it, None if missing."""
        parts = full.split(".")
        if parts[0] == "pkg_id":
            if full in defined:
                return defined[full]
            return True if (code / ("/".join(parts[1:]) + ".lean")).exists() else None
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k])
            if cand in defined:
                return defined[cand]
        for ns in modelled:
            if full.startswith(ns + ".") or full == ns:
                return None
        # Perennial stdlib: longest namespace with a Code module.
        for k in range(len(parts) - 1, 0, -1):
            ns, rest = ".".join(parts[:k]), ".".join(parts[k:])
            if (code / (ns.replace(".", "/") + ".lean")).exists():
                return True if stdlib_has(ns, rest) or stdlib_has(ns, rest.rsplit(".", 1)[0]) else None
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

    # Only references that are names of the package or of other packages count.
    for items in parsed.values():
        for it in items:
            local = []
            for r in references(it):
                if r.startswith("pkg_id."):
                    local.append(r)
                    continue
                if any(r.startswith(ns + ".") for ns in modelled) and \
                        not r.startswith(it["ns"] + "."):
                    local.append(r)
                    continue
                if r.startswith(it["ns"] + "."):
                    tail = r[len(it["ns"]) + 1:]
                    # an unqualified token is a reference only if it names a declaration here
                    hit = resolve(r)
                    if isinstance(hit, dict):
                        local.append(r)
                    continue
                local.append(r)
            it["refs"] = sorted(set(local))
    # Qualified references to other packages are also collected above; resolve to fixpoint.
    dropped = []
    changed = True
    while changed:
        changed = False
        for items in parsed.values():
            for it in items:
                if not it["keep"]:
                    continue
                for r in it["refs"]:
                    hit = resolve(r)
                    if hit is None or (isinstance(hit, dict) and not hit["keep"]):
                        if isinstance(hit, dict) and hit is it:
                            continue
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
    results["TxscriptGoose/Dropped.txt"] = (
        f"# Goose declarations dropped from the snapshot at {FORK}\n"
        "# Each names a package without a Lean model here, or a dropped declaration.\n"
        + "\n".join(report) + "\n")
    for name in DEPENDENCIES:
        results[f"TxscriptGoose/{name}.lean"] = module_text(
            name, namespaces[name], [it for it in parsed[name] if it["keep"]],
            imports(name, parsed, namespaces) + stdlib_imports(parsed[name], code))
    tx = [it for it in parsed["Txscript"] if it["keep"]]
    first_body = next(i for i, it in enumerate(tx) if (it["defined"] or "").endswith(".impl"))
    last_body = max(i for i, it in enumerate(tx) if (it["defined"] or "").endswith(".impl"))
    base, bodies, types = tx[:first_body], tx[first_body:last_body + 1], tx[last_body + 1:]
    stray = [it for it in bodies if not (it["defined"] or "").endswith(".impl")]
    if stray:
        raise SystemExit("non-body declarations among the bodies: " +
                         ", ".join(str(it["defined"]) for it in stray))
    ns = namespaces["Txscript"]
    dep_imports = [f"TxscriptGoose.{d}" for d in DEPENDENCIES] \
        + stdlib_imports(parsed["Txscript"], code)
    results["TxscriptGoose/Base.lean"] = module_text("Base", ns, base, dep_imports)
    by_file = {}
    for it in bodies:
        m = re.search(r"go: ([a-z_0-9]+\.go):", it["text"])
        f = m.group(1) if m else None
        if f not in BODY_MODULES:
            raise SystemExit(f"body {it['defined']} is not from a spend-path file ({f})")
        by_file.setdefault(BODY_MODULES[f], []).append(it)
    for mod, items in by_file.items():
        results[f"TxscriptGoose/{mod}.lean"] = module_text(mod, ns, items, ["TxscriptGoose.Base"])
    results["TxscriptGoose/Types.lean"] = module_text(
        "Types", ns, types, [f"TxscriptGoose.{m}" for m in sorted(by_file)])
    results["TxscriptGoose/Alloc.lean"] = alloc_module(sources, namespaces)
    results["TxscriptGoose.lean"] = UMBRELLA.format(fork=FORK)
    sections = [PROOF_HEADER] + [block(proof[TXSCRIPT], head) for head in PROOF_RETAINED]
    sections += ["end", "end " + ns, CRYPTO_PROOF_HEADER]
    sections += [block(proof[SCRIPTCRYPTO], head) for head in CRYPTO_PROOF_RETAINED]
    sections += ["end", "end " + namespaces["Scriptcrypto"], RIPEMD160_PROOF_HEADER]
    sections += [block(proof[RIPEMD160], head) for head in RIPEMD160_PROOF_RETAINED]
    sections += ["end", "end " + namespaces["Ripemd160"], "end\nend Perennial\n"]
    results["TxscriptGooseProof.lean"] = "\n\n".join(sections)
    return results


def stdlib_imports(items, code):
    found = set()
    for it in items:
        if not it["keep"]:
            continue
        for q in QUALIFIED.findall(it["text"]):
            parts = q.split(".")
            for k in range(len(parts) - 1, 0, -1):
                ns = ".".join(parts[:k])
                if (code / (ns.replace(".", "/") + ".lean")).exists():
                    found.add("Perennial.Code." + ns)
                    break
    return sorted(found)


def imports(name, parsed, namespaces):
    order = DEPENDENCIES
    mine = order.index(name)
    deps = []
    text = "\n".join(it["text"] for it in parsed[name] if it["keep"])
    for other in order[:mine]:
        if "_root_.Perennial." + namespaces[other] + "." in text:
            deps.append("TxscriptGoose." + other)
    return deps


def module_text(name, ns, items, deps):
    lines = ["import Perennial.Golang.Defn"] + [f"import {d}" for d in deps]
    doc = (f"/-!\n  # Goose snapshot: `{ns}` ({name})\n\n"
           f"  Generated by generate_txscript.py from the btcd fork at commit\n"
           f"  {FORK}. Declarations are Goose's, verbatim and in\n"
           f"  Goose's order; see `TxscriptGoose/Dropped.txt` for what was left out.\n-/")
    body = "\n\n".join(it["text"] for it in items if not it.get("pkg"))
    return ("\n".join(lines) + "\n\n" + doc + "\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 100000\n"
            "set_option maxHeartbeats 0\nset_option linter.all false\n\n"
            "namespace Perennial\nnoncomputable section\n\n"
            + pkg_id_block(items) +
            f"namespace {ns}\n\n" + body + f"\n\nend {ns}\n\nend\nend Perennial\n")


def pkg_id_block(items):
    ids = [it["text"] for it in items if it.get("pkg")]
    return "namespace pkg_id\n" + "\n".join(ids) + "\nend pkg_id\n\n" if ids else ""


UMBRELLA = """import TxscriptGoose.Alloc

/-!
  # Goose snapshot of the btcd fork's Script spend path

  Generated by generate_txscript.py from the nested module
  `github.com/btcsuite/btcd/txscript/v2` (directory `txscript/`) of the btcd
  fork at commit
  {fork}.
  This is the one place the fork commit is recorded for the Lean side; the
  generator's `FORK` constant is the source. Modules under `TxscriptGoose/`
  hold the dependency packages, txscript's names and types, one module per
  Go file of function bodies, and the per-type assumptions.
-/
"""

ALLOC_HEADER = """import TxscriptGoose.Types

/-!
  # The allocation of the spend path's package variables

  Generated by generate_txscript.py from the btcd fork at commit
  {fork}.
  Each package's Goose `initialize'` first allocates every package
  variable (`go.GlobalAlloc`), then runs the initialisers of the packages it
  imports, then stores the variables' initial values. The snapshot drops the
  `initialize'` functions (`Dropped.txt`). `spendPathAlloc` keeps, for each
  package, the allocation steps of the variables the spend path reads,
  verbatim; the `spendPath…Init` functions (txscript, scriptcrypto, ripemd160,
  chainhash) hold their stores.
-/

set_option autoImplicit false
set_option linter.all false

namespace Perennial
noncomputable section
"""

PROOF_HEADER = """import TxscriptGoose
import Perennial.Proof.ProofPrelude
import Perennial.Golang.Theory

/-!
  # Goose proofgen instances for the btcd fork's Script helpers

  Generated by generate_txscript.py with Goose's `proofgen` from the same
  packages (txscript and its internal scriptcrypto) and commit as
  `TxscriptGoose.lean`. Only the instances the proofs
  use are retained, verbatim. proofgen states them under the whole package's
  `Assumptions`; this file states them under the type assumptions of the
  structs it covers.
-/

namespace Perennial
open Iris Iris.BI
noncomputable section

namespace github_com.btcsuite.btcd.txscript.v2

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [ErrorCode.TypeAssumptions] [Error.TypeAssumptions]
"""

CRYPTO_PROOF_HEADER = """namespace github_com.btcsuite.btcd.txscript.v2.internal.scriptcrypto

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [laxSignature.TypeAssumptions]
"""


RIPEMD160_PROOF_HEADER = """namespace golang_org.x.crypto.ripemd160

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [digest.TypeAssumptions]
"""


def block(source, head):
    """The unique generated paragraph that starts with `head`, without its doc comment."""
    pattern = r"^" + re.escape(head) + r"(?= |\n).*?(?=\n\n)"
    matches = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"expected one paragraph starting {head!r}, found {len(matches)}")
    return matches[0]


if __name__ == "__main__":
    main()
