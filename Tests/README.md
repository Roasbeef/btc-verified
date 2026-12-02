# Tests

Golden vectors, fixtures and Bitcoin Core's own test data, run against the
Lean definitions. Most checks are `#guard`s that run while the file builds
(`lake build Tests`); checks that need the network or minutes of runtime run
under `lake test` or by hand. Files over a few kilobytes are fetched, never
committed: they are cached under the gitignored `Tests/fixtures/` and every read by `lake test` and by `Tests/ScriptSpend/full-run.sh` is checked against
a SHA-256 written next to the URL that names it. Running `FullRun.lean`
directly reads the cached asset file as it is.

## Core vector files

Every JSON file under Bitcoin Core `v28.0` `src/test/data/` that concerns
scripts or signatures, plus `script_assets_test.json`, which lives in
`bitcoin-core/qa-assets` rather than in Core. "Rows run" counts test rows
(comment rows excluded); each count is asserted by a `#guard` or by the
`lake test` driver, which exits non-zero if it differs.

| File | Pinned hash (SHA-256) | Rows run | Where | Command |
| --- | --- | --- | --- | --- |
| `script_tests.json` | `195d1ae4c1701ffa4e4b0ac14ba2b451da0e73fb22292656cd0f2196a78010db` | 1,207 of 1,207 (all, with flags, witnesses and error names); `Tests/ScriptInterpreter.lean` also runs its 767 selected legacy rows | build | `lake build Tests.ScriptSpend Tests.ScriptInterpreter` |
| `tx_valid.json` | `a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90` | 120 of 120, plus Core's flag-maximality neighbours | build | `lake build Tests.ScriptSpend` |
| `tx_invalid.json` | `0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52` | 93 of 93: 84 through the script rule (plus flag-minimality neighbours), 9 `BADTX` rows through the stateless transaction rules, all nine rejected | build | `lake build Tests.ScriptSpend` |
| `sighash.json` | `52cf23c2076e7f129c71d5508631d3e5ae3be1b1cb0585c0e23bbb4bb373e924` | 500 of 500 (12 of them also inline in `Tests/Sighash.lean`) | `lake test` | `lake test` |
| `bip341_wallet_vectors.json` | `403e19fb81dd1f31e745699216308f61fb403774b2aafa87b631b8f7c042d37f` | all: 7 `scriptPubKey` vectors (12 control blocks) and 1 key-path transaction (7 inputs); embedded by `Tests/taproot_vectors.py`, which refuses any other hash | build | `lake build Tests.Taproot` |
| `script_assets_test.json` (`bitcoin-core/qa-assets` commit `b33d85102d169b54d966ea315ad81a636680aefa`) | `cd789a58ec45916e1721cdd14e82ca4c93100959f1cef4e229b22e3bf539f095` | build: a 22-entry sample (42 checks) of 2,244 entries; manual: all 2,244 entries | build and manual | sample: `lake build Tests.ScriptSpend`; full: `Tests/ScriptSpend/full-run.sh` |

Other pinned files outside Core: the Wycheproof secp256k1 ECDSA files
(`C2SP/wycheproof` commit `12fd3aaf33eb5fa1f52e026912ee00c054f9d984`,
`testvectors_v1/`), run by `lake test` through `Tests/WycheproofEcdsa.lean`:

| File | Pinned hash (SHA-256) | Rows run |
| --- | --- | --- |
| `ecdsa_secp256k1_sha256_test.json` | `43db761c0a2eae71fb0755d355d5130e28ce64a5b07846cf27e7072082597a81` | 476 of 476 |
| `ecdsa_secp256k1_sha256_bitcoin_test.json` | `d3729ce83ff9740c45e74921009a4061eff6c09185b8dd1225ccd06ac57048a4` | 464 of 464 |

The `base58_encode_decode.json`, `blockfilters.json` and `key_io_*.json` files
in the same Core directory do not concern scripts or signatures and are not
run.

`bip341_wallet_vectors.json` at `v28.0` is byte-identical to BIP341's
`wallet-test-vectors.json` (same SHA-256), which is the file `Tests/Taproot.lean`
was first generated from.

## The full `script_assets_test.json` run

`Tests/ScriptSpend/full-run.sh [SHARDS]` (default 12) reproduces the full run
from a clean checkout with one command. It fetches the four pinned source
files (`curl`, falling back to `gh api`) into `Tests/fixtures/` unless they
are already cached there, and on every run has `Tests/ScriptSpend/generate.py`
verify their hashes and write `Tests/fixtures/script_assets_test.tsv`, so the
run never reads a TSV that was not just derived from the pinned files. It builds
`Tests.ScriptSpend.FullRun`, then runs the embedded sets once and the 2,244
asset entries in parallel shards (entry index modulo the shard count), with
logs in `$LOGDIR` (a fresh temporary directory by default). It exits 0 only
if no check disagrees with Core and all 2,244 entries ran. Single-threaded it
takes about 1.5 hours; a shard count near the core count divides that.
Last full run, 2026-12-02, `Tests/ScriptSpend/full-run.sh 12`, recorded by
commit `f467c37` on this branch (its check count corrected by `a288778`). The
run was made on a working branch whose commits were then cherry-picked here, so
its own commit hashes are not in this history; its tree differs from this
branch's only in `Tests/WycheproofEcdsa.lean`, which the run does not load.
Result: 2,244 of 2,244
asset entries, 4,252 checks, 4,252 agree with Core; also 1,207 of 1,207
`script_tests.json` verdicts and error names, 204 of 204 selected
`tx_valid`/`tx_invalid` rows, and the 9 `BADTX` rows rejected by the stateless
rules. Wall time 1,993 s (33 minutes) on a 16-core machine that was also
running other builds (load average near 70).

## Differential runs against Bitcoin Core

The spend rule's agreement with Bitcoin Core otherwise rests on Core's
checked-in vector files. `script_assets_test.json` is itself one dump of
Core's `test/functional/feature_taproot.py --dumptests`, which builds
random Taproot, SegWit and legacy spends, mines them on a regtest node, and
writes every spend it tries, with a satisfying and (mostly) a failing
scriptSig and witness, one JSON file per spend. A differential run makes a
new dump under a fresh random seed and runs every entry through the Lean
rule, so that Core, not a fixed file, produces the cases.

`Tests/ScriptSpend/core_diff.py` does the whole run for one seed:

1. runs `feature_taproot.py --dumptests --randomseed=SEED` against the
   given Core tree with `TEST_DUMP_DIR` pointing at a fresh directory;
2. reads every dump file, checks it has the keys of a
   `script_assets_test.json` entry and that its flags have WITNESS imply
   P2SH (which the flag-extreme argument of `AssetTests.lean` needs), and
   writes the entries in `generate.py`'s tab-separated asset format;
3. runs `Tests/ScriptSpend/FullRun.lean --assets-only --assets FILE`
   sharded with `--every N --rem R` over N processes, each entry checked as
   in `AssetTests.lean`: `success` under the entry's flags (and under every
   flag when the entry is `final`), `failure` under the entry's flags and
   under every flag;
4. prints the entry and check counts and every disagreement, writes
   `summary.json`, and exits 1 on any disagreement or any shard that does
   not finish.

Core must be built in place, with the wallet (the test funds its spends
from it; SQLite is enough). For v28.0, from a checkout of the tag:

    ./autogen.sh
    ./configure --without-gui --disable-bench --disable-tests \
        --disable-fuzz-binary --without-bdb --with-sqlite=yes \
        --without-miniupnpc --without-natpmp --disable-zmq
    make -j16 -C src bitcoind bitcoin-cli

Then, from the repository root:

    lake build Tests.ScriptSpend.FullRun
    python3 -I Tests/ScriptSpend/core_diff.py --core CORE --seed SEED \
        --work DIR --jobs 16

`DIR` (default `$TMPDIR/btclean-core-diff`) gets `seed-SEED/` with the
dumps, the test's log, the TSV, one log per shard and the summary; keep it
outside the repository. Nothing from a run is committed. The shards raise
the stack limit as far as the shell allows (`ulimit -s unlimited`, else
the hard limit); a shard that overflows exits nonzero and fails the run.

A seed fixes the framework's PRNG, which picks the test's keys, the
spends, their combination into transactions and the amounts. The spends
are funded from the node's wallet, which the seed does not fix, so a
rerun under the same seed gives a dump of the same shape but different
transactions (checked once: none of 1,362 transactions recurred). A
disagreement is reproduced from the dump entry itself, not by rerunning
the seed.

A run with one seed makes 2,751 entries and 5,435 checks; dumping takes
one to two minutes, and the Lean side took 21 to 25 minutes on 16 cores
with three seeds running at once. The shards end unevenly: the one holding
the `tapscript/bigmulti` entry (a witness of about 200 KB) runs well after
the others finish. Results are logged in
[`Verification/Btcd/log.md`](../Verification/Btcd/log.md).

Historical mainnet spends run through the same entry point.
`Tests/ScriptSpend/mainnet_spends.py` holds a short list of real spends
that hit rules the vectors cover only synthetically (a pre-BIP66
signature that is not strict DER, hash type 0x00, legacy
`SIGHASH_SINGLE`, a CHECKSIG of an empty signature in a nonstandard
scriptPubKey, bare, P2SH and P2WSH multisig, Taproot key and script
paths). It fetches each spending transaction and every transaction it
spends from out of an esplora instance, checks each against its txid,
caches them under `Tests/fixtures/mainnet_spends/`, and writes
`Tests/fixtures/mainnet_spends.tsv` with each recorded spend as a
`success` side under the flags Core applies at its height, and the
non-DER spend once more as a `failure` side under DERSIG. The flags of a
height come from the Lean definition `ScriptFlagParams.mainnet`
(`BtcLean/Consensus/Activation/ScriptFlags.lean`), which
`Tests/ScriptSpend/BlockFlags.lean` prints; the script has no flag table of
its own, and refuses the heights of the two exception blocks.
`Tests/BlockScriptFlags.lean` checks in the build that the Lean definition
agrees with the table the script carried before, at the spends' 8 distinct
heights and on both sides of each of the four activation heights (16 of 16
heights). Each spend's block
height is written beside its txid and the script rejects a fetched height
that differs. It then runs the entries through `FullRun.lean` itself and
exits non-zero unless the run reports the expected totals:

    python3 -I Tests/ScriptSpend/mainnet_spends.py
