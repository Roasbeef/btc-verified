import Tests.GoldenVectors
import BtcLean.Crypto.Sha256
/-!
  # Pinned downloaded fixtures

  Upstream test-vector files that are too large to commit (Bitcoin Core's
  `sighash.json`, the Wycheproof ECDSA files) are fetched on first use into
  the gitignored `Tests/fixtures/` directory and checked against a SHA-256
  digest written beside the URL that names them. The digest is checked on
  every read, cached or fresh, so a stale or tampered cache fails the test
  instead of changing what it proves. The URLs name a release tag or a
  commit, never a branch.

  Fetching is `IO`, so the checks that use these files run in the `tests`
  executable (`lake test`), not as elaboration-time `#guard`s.
-/

namespace Tests.PinnedFixture

/-- The lower-case hexadecimal digits of a byte string. -/
def toHex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b =>
    [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

set_option linter.hashCommand false in
#guard toHex [0x00, 0xab, 0x1f] == "00ab1f"

/-- The SHA-256 digest of a file's bytes, as lower-case hexadecimal. -/
def sha256Hex (bytes : ByteArray) : String :=
  toHex (BtcLean.Sha256.sha256 bytes.toList)

/-- Fetch `url` into `Tests/fixtures/<name>` unless it is already cached, then
return the bytes, refusing any file whose SHA-256 is not `expectedSha256`. -/
def fetchPinned (name url expectedSha256 : String) : IO ByteArray := do
  let path := System.FilePath.mk "Tests" / "fixtures" / name
  unless ← path.pathExists do
    IO.FS.createDirAll (System.FilePath.mk "Tests" / "fixtures")
    IO.println s!"fetching {url}\n  into {path}"
    let out ← IO.Process.output {
      cmd := "curl"
      args := #["--silent", "--show-error", "--fail", "--location",
                "--max-time", "120", "--output", path.toString, url] }
    unless out.exitCode == 0 do
      throw <| IO.userError s!"could not fetch {url} (is the network up?): {out.stderr}"
  let bytes ← IO.FS.readBinFile path
  let actual := sha256Hex bytes
  unless actual == expectedSha256 do
    throw <| IO.userError
      s!"{path}: sha256 {actual} is not the pinned {expectedSha256}; delete the cached file"
  return bytes

end Tests.PinnedFixture
