# 1. Getting started

This chapter imports LeanScript from another Lake project, compiles one
condition to script bytes and reads off the facts the library proves about
it.

## Importing the library

`LeanScript` is a `lean_lib` of the `btclean` package. It depends on
`BtcLean` for the interpreter, signature hashes, Taproot and secp256k1. A
downstream project requires the package and imports the library alone:

```lean4
-- lakefile.lean
require btclean from git "https://github.com/Roasbeef/btclean" @ "<commit>"
```

```lean4
import LeanScript
open LeanScript
```

Two things follow from how the package is set up (see `lakefile.lean`):

- The package pins Lean to `leanprover/lean4:v4.34.1` (`lean-toolchain`) and
  requires Mathlib `v4.34.1` and Perennial. Your project must use the same
  toolchain. Only the separate `GoProof` library imports Perennial, so
  `import LeanScript` does not build it.
- `lake build LeanScript` builds only this library. The repository's own
  examples are checked by `Tests/LeanScript.lean` and
  `Tests/LeanScriptMachine.lean`, which `lake build` elaborates.

## A first condition

A vault: `cold` may spend at any time, `hot` may spend once the input's
relative lock time reaches `delay` blocks. The code is
`LeanScript/Examples/Vault.lean`:

```lean4
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot
```

A `policy` block has a name, parameters, and one line per branch. A branch
has a name (`cold`, `hot`) and a list of requirements separated by commas;
a spend through the branch must meet all of them, in order. The spender
chooses the branch. The requirements here are `sig k` (a signature by the
x-only key `k`) and `older n` (the input's relative lock time is at least
`n`). Chapter 2 lists the rest.

The block defines `vault` as a term of the core language, `Policy .bool`:
a condition over the standard primitives that leaves one Boolean on the
stack. It is the term you would write by hand, and `vault_eq_core` proves
the two equal by `rfl`:

```lean4
theorem vault_eq_core (cold hot : List UInt8) (delay : Nat) :
    vault cold hot delay =
      .orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot)) := rfl
```

The constructors are `orIf` (choose a branch with a selector item) and
`andThen` (both parts must hold); `Policy.pk` and `Policy.older` are the
primitives. Every theorem in the library is stated about this core form,
so it applies to `vault` unchanged.

## Read it back

Two commands print what a block means. `#explain` reads each branch off
the elaborated term as a sentence. `#script` prints the opcodes the
compiler emits, with the parameters left as names. From
`Tests/LeanScriptSurface.lean`, where the same vault is defined:

```lean4
/--
info: cold: cold signs
hot: the input's relative lock time is at least delay; hot signs
-/
#guard_msgs in
#explain vault

/--
info: script: OP_IF <cold> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot> OP_CHECKSIG OP_ENDIF
branch cold: <cold> OP_CHECKSIG
branch hot: <delay> OP_CHECKSEQUENCEVERIFY OP_DROP <hot> OP_CHECKSIG
-/
#guard_msgs in
#script vault
```

The first line of `#script` is the whole script; the others are each
branch's own fragment.

## Compile it

With 32-byte keys:

```lean4
open LeanScript LeanScript.Examples

def k₁ : List UInt8 := List.replicate 32 1
def k₂ : List UInt8 := List.replicate 32 2

#eval (vault k₁ k₂ 144).compile   -- the tapscript bytes
#eval (vault k₁ k₂ 144).size      -- 76

#guard (vault k₁ k₂ 144).size == (vault k₁ k₂ 144).compile.length
```

The compiled script is

```
OP_IF <cold> OP_CHECKSIG OP_ELSE <delay> OP_CHECKSEQUENCEVERIFY OP_DROP
<hot> OP_CHECKSIG OP_ENDIF
```

`size` is computed by recursion on the condition and does not run the
compiler. `Policy.size_eq` proves that it equals the compiled length for
every policy.

## Read the proved bounds

Three quantities are computed by recursion on the term: `size` (bytes),
`sigChecks` (signature checks on any one path) and `peak` (stack elements the
script needs above its witness). For a concrete policy the kernel closes
statements about them. `vault_bounds` in `Tests/LeanScript.lean` does so:

```lean4
theorem vault_bounds :
    (vault k₁ k₂ 144).size = 76 ∧ (vault k₁ k₂ 144).sigChecks = 1 ∧
      (vault k₁ k₂ 144).peak = 1 := by
  decide +kernel
```

Why these three matter: a tapscript run may spend at most 50 validation
weight per signature check (`Policy.weight_le_of_accepted`), and a run never
hits the 1,000-element stack limit when `w.length + c.peak ≤ 1000` for a
witness `w` (`Cond.run_complete`).

## The theorem behind it

For a well-formed `.bool` policy `c`, `Policy.executeWitnessScript_iff`
says: `executeWitnessScript flags .tapscript checker weight c.compile w =
.ok ()` if and only if `c.Eval (Env.tapscript checker) w true`. Here
`executeWitnessScript` is Core's `ExecuteWitnessScript` as written in
`BtcLean`. The side conditions are explicit hypotheses:

| Hypothesis | Meaning |
|---|---|
| `hwf : c.wellFormed = true` | Keys are 32 bytes and lock times are below `2 ^ 31` |
| `flags.checkLockTimeVerify = true`, `flags.checkSequenceVerify = true` | `OP_CHECKLOCKTIMEVERIFY` (CLTV, BIP65) and `OP_CHECKSEQUENCEVERIFY` (CSV, BIP112) are active |
| `(Env.tapscript checker).SignatureSize` | Every signature the checker accepts is 50 to 520 bytes |
| `w.length + c.peak ≤ 1000` | The run fits the stack limit |
| `weightOf w ≤ weight` | The validation weight covers the witness bytes |

`Eval` says which witness items the script consumes and what it yields. A
second meaning, `Holds`, ignores the stack. Chapter 2 explains both and why
the library has two.

## Check the whole thing on a real spend

`Tests/LeanScript.lean` puts the vault into a single-leaf Taproot output,
signs a spend with real BIP340 signatures, and runs `verifyScript` with every
consensus flag. For example, the cold key spends at any time and the hot key
only once the sequence reaches 144:

```lean4
#guard run theVault [11] [] "feffffff" "00000000" == some true
#guard run theVault [12] [] "90000000" "00000000" == some true
#guard run theVault [12] [] "8f000000" "00000000" == none
```

The last line returns `none` because the satisfier finds no witness, which is
the correct outcome for a premature hot spend.

Next: [2. Conditions](02-conditions.md).
