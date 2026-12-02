#!/usr/bin/env python3
"""Generate BtcLean/Script/Interpreter/CoreOpcodeTable.lean from Bitcoin Core.

Sources (Bitcoin Core v28.0, src/script/; each refused unless its sha256
matches the pin below):

  script.h         `enum opcodetype` (every opcode name and byte)
  script.cpp       `IsOpSuccess`
  interpreter.cpp  the disabled-opcode test and the `switch (opcode)` of
                   `EvalScript`

Usage (from the repository root; DIR holds the three files, and when it is
omitted they are fetched with `gh api` into a temporary directory):

    python3 -I Tests/ScriptSpend/generate_opcodes.py [DIR]
    python3 -I Tests/ScriptSpend/generate_opcodes.py --check [DIR]

The first form writes the module; `--check` regenerates it in memory and exits
non-zero if the checked-in file differs.

Each table has 256 entries, one per opcode byte:

  names      every name the enum gives the byte (aliases included), in order
  opSuccess  `IsOpSuccess` evaluated at the byte
  disabled   the byte is one of the opcodes of the `DISABLED_OPCODE` test
  hasCase    the byte has a `case` label directly in the `EvalScript` switch
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile

TAG = "v28.0"
PINNED = {
    "script.h": "1d459a15d5f41f3aee3a3e8300fa85b768d500a462f684481a209c4ef689ce7c",
    "script.cpp": "c9fb34fbf1a36fdd5ceccdfc6df8189887e1c10ca4f858f93b31c616af762bfc",
    "interpreter.cpp": "d20ad9c1ecc24e9ebc570db0cafad2517fddb4ec34c079372944ec3777c7b6c8",
}
OUT = os.path.join("BtcLean", "Script", "Interpreter", "CoreOpcodeTable.lean")


def fetch(directory):
    for name in PINNED:
        raw = subprocess.run(
            ["gh", "api", "-H", "Accept: application/vnd.github.raw",
             f"repos/bitcoin/bitcoin/contents/src/script/{name}?ref={TAG}"],
            check=True, capture_output=True).stdout
        with open(os.path.join(directory, name), "wb") as f:
            f.write(raw)


def load(directory):
    sources = {}
    for name, pin in PINNED.items():
        raw = open(os.path.join(directory, name), "rb").read()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != pin:
            sys.exit(f"{name}: unexpected sha256 {digest}")
        sources[name] = raw.decode("utf-8")
    return sources


def strip_comments(text):
    """Blank out comments, keeping every newline so line numbers survive."""
    def blank(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    return re.sub(r"//[^\n]*|/\*.*?\*/", blank, text, flags=re.S)


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def parse_enum(header):
    text = strip_comments(header)
    start = text.index("enum opcodetype")
    body = text[text.index("{", start) + 1:text.index("};", start)]
    values = {}
    names = [[] for _ in range(256)]
    for m in re.finditer(r"(OP_\w+)\s*=\s*(0x[0-9a-fA-F]+|OP_\w+)\s*,", body):
        name, rhs = m.groups()
        if name in values:
            sys.exit(f"duplicate enum name {name}")
        value = int(rhs, 16) if rhs.startswith("0x") else values[rhs]
        values[name] = value
        names[value].append(name)
    return values, names, line_of(text, start)


def parse_op_success(source):
    text = strip_comments(source)
    start = text.index("bool IsOpSuccess(")
    body = text[text.index("{", start) + 1:text.index("}", start)]
    m = re.fullmatch(r"\s*return\s+([^;]*);\s*", body)
    if not m:
        sys.exit("IsOpSuccess: unexpected shape")
    expr = m.group(1)
    if not re.fullmatch(r"[\sopcde0-9=<>()|&]*", expr):
        sys.exit("IsOpSuccess: unexpected token in the expression")
    expr = " ".join(expr.split()).replace("||", " or ").replace("&&", " and ")
    return [bool(eval(expr, {"__builtins__": {}}, {"opcode": b})) for b in range(256)]


def parse_disabled(source, values):
    text = strip_comments(source)
    end = text.index("SCRIPT_ERR_DISABLED_OPCODE")
    start = text.rindex("if (opcode ==", 0, end)
    test = text[start:text.index("return", start)]
    if re.search(r"[;{}]", test):
        sys.exit("disabled test: unexpected shape")
    table = [False] * 256
    found = re.findall(r"opcode\s*==\s*(OP_\w+)", test)
    for name in found:
        table[values[name]] = True
    if len(found) != len(set(found)):
        sys.exit("disabled test: repeated opcode")
    return table, line_of(text, start)


def parse_cases(source, values):
    text = strip_comments(source)
    fn = text.index("bool EvalScript(")
    switch = text.index("switch (opcode)", fn)
    depth = 0
    table = [False] * 256
    default_line = None
    for m in re.finditer(r"\{|\}|case\s+(\w+)\s*:|default\s*:", text[switch:]):
        tok = m.group(0)
        if tok == "{":
            depth += 1
        elif tok == "}":
            depth -= 1
            if depth == 0:
                end = switch + m.end()
                break
        elif depth == 1:
            if tok.startswith("default"):
                default_line = line_of(text, switch + m.start())
            else:
                table[values[m.group(1)]] = True
    else:
        sys.exit("EvalScript switch: unbalanced braces")
    if default_line is None:
        sys.exit("EvalScript switch: no default arm")
    return table, line_of(text, switch), line_of(text, end), default_line


def rows(entries, fmt):
    """Lay the entries out comma-separated, wrapped within 96 columns."""
    lines, line = [], "   "
    for i, e in enumerate(entries):
        piece = " " + fmt(e) + ("," if i < len(entries) - 1 else "")
        if len(line) + len(piece) > 96:
            lines.append(line)
            line = "   "
        line += piece
    lines.append(line)
    return "\n".join(lines)


def render(sources):
    values, names, enum_line = parse_enum(sources["script.h"])
    success = parse_op_success(sources["script.cpp"])
    disabled, disabled_line = parse_disabled(sources["interpreter.cpp"], values)
    cases, sw_start, sw_end, default_line = parse_cases(sources["interpreter.cpp"], values)
    bools = lambda t: rows(t, lambda b: "true" if b else "false")
    namelists = rows(names, lambda ns: "[" + ", ".join(f'"{n}"' for n in ns) + "]")
    pins = "\n".join(f"  * `{n}`: `{h}`" for n, h in PINNED.items())
    return f"""/-!
  # Bitcoin Core's opcode tables

  GENERATED by `Tests/ScriptSpend/generate_opcodes.py`; do not edit by hand.
  Regenerate from the repository root with

      python3 -I Tests/ScriptSpend/generate_opcodes.py [DIR]

  where `DIR` holds the three source files below (omitted, they are fetched
  with `gh api`); `--check` regenerates in memory and fails if this file
  differs.

  Parsed from Bitcoin Core {TAG}, `src/script/`, each file pinned by sha256:
{pins}

  Four tables with one entry per opcode byte `0x00..0xff`:
  * `names`: the names `enum opcodetype` gives the byte, aliases included
    (`script.h:{enum_line}`); direct pushes `0x01..0x4b` and the bytes
    from `0xbb` to `0xfe` have none.
  * `opSuccess`: `IsOpSuccess` evaluated at the byte (`script.cpp`).
  * `disabled`: the byte is tested by the `DISABLED_OPCODE` check
    (`interpreter.cpp:{disabled_line}`).
  * `hasCase`: the byte has a `case` label directly in the `EvalScript`
    `switch (opcode)` (`interpreter.cpp:{sw_start}-{sw_end}`); bytes without
    one reach the `default:` arm (line {default_line}), `BAD_OPCODE`.

  `pushDataMax` is the byte of `OP_PUSHDATA4`, the last byte of the
  `0 <= opcode <= OP_PUSHDATA4` push test.
-/

namespace BtcLean.Script.Interpreter.CoreOpcodeTable

/-- The names `enum opcodetype` gives each byte, aliases included. -/
def names : List (List String) := [
{namelists}]

/-- `IsOpSuccess` at each byte. -/
def opSuccess : List Bool := [
{bools(success)}]

/-- Whether the `DISABLED_OPCODE` test names each byte. -/
def disabled : List Bool := [
{bools(disabled)}]

/-- Whether the `EvalScript` switch has a `case` label for each byte. -/
def hasCase : List Bool := [
{bools(cases)}]

/-- The byte of `OP_PUSHDATA4`. -/
def pushDataMax : Nat := {values["OP_PUSHDATA4"]}

end BtcLean.Script.Interpreter.CoreOpcodeTable
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true",
                        help="fail if the checked-in module differs from a fresh generation")
    parser.add_argument("dir", nargs="?", help="directory holding the three Core sources")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = args.dir
        if directory is None:
            directory = tmp
            fetch(directory)
        text = render(load(directory))
    if args.check:
        current = open(OUT).read() if os.path.exists(OUT) else None
        if current != text:
            sys.exit(f"{OUT} is out of date; regenerate it")
        print(f"{OUT} is up to date")
    else:
        with open(OUT, "w") as f:
            f.write(text)
        print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
