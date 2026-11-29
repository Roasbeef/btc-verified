# OP_SUCCESS cross-checks

Run from the repository root. The default scan checks the Lean result against
btcd's OP_SUCCESS query and a separate tokenizer pass.

```sh
GOWORK=off go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly .
```

The optional spend check verifies each deterministic Taproot leaf using btcd
and a native libbitcoinkernel build. Both clients deserialize the same funding
and spending transactions, and each script has its own matching Taproot
commitment. The fixtures use consensus verification flags. They check
script-path spends without connecting transactions to a live chainstate.

The native run was checked against Bitcoin Core revision
`cf0368fb76e4ee07fc1a461d73eaff3e4ddb5e6b`. The build directory's
generated `src/bitcoin-build-info.h` records the matching prefix
`cf0368fb76e4`.

On macOS, use the existing oracle checkout and archive:

```sh
oracle=/Users/roasbeef/codez/bitcoin-btcd-oracle
GOWORK=off CGO_ENABLED=1 \
  CGO_CFLAGS="-I$oracle/src/kernel" \
  CGO_LDFLAGS="$oracle/build-btcd-consensus-oracle/lib/libbitcoinkernel.a -lc++" \
  go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly -tags=coreoracle ./cmd/spends
```
