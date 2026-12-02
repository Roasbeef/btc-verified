import BtcLean.Crypto.Hash256
import BtcLean.Script.Interpreter.VerifyFlags
/-!
  # The script flags of a block

  Bitcoin Core v28.0 chooses the script verification flags a block's inputs
  are checked under in `GetBlockScriptFlags` (`src/validation.cpp:2361-2400`).
  It starts from P2SH, WITNESS and TAPROOT; if the block's hash is a key of
  the chain's `script_flag_exceptions` map, that entry's flags replace them.
  It then adds DERSIG, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and NULLDUMMY
  when the BIP66, BIP65, CSV and segwit deployments are active at the block.

  In v28.0 all four are buried deployments (`DEPLOYMENT_DERSIG`,
  `DEPLOYMENT_CLTV`, `DEPLOYMENT_CSV` and `DEPLOYMENT_SEGWIT`,
  `src/consensus/params.h:22-30`). For a buried deployment
  `DeploymentActiveAt` is `index.nHeight >= params.DeploymentHeight(dep)`
  (`src/deploymentstatus.h:27-31`): it reads the block's own height and
  nothing of the previous block index. Only a version-bits deployment would
  consult the previous block index, and `GetBlockScriptFlags` uses none.
  The flags of a block are therefore a function of its height and its hash,
  which is how `ScriptFlagParams.blockScriptFlags` takes them.

  `ScriptFlagParams` carries what the function reads from Core's
  `Consensus::Params`: the four heights and the exception map, a list here
  whose first matching entry wins (Core's `std::map` has one entry per key).
  `ScriptFlagParams.mainnet` holds the values of `CMainParams`
  (`src/kernel/chainparams.cpp:88-97`): BIP66 at 363,725, BIP65 at 388,381,
  CSV at 419,328, segwit at 481,824, and two exceptions. The BIP16 exception
  block `00000000000002dc…4f9c22` is checked under no flag, the Taproot
  exception block `0000000000000000000f14c3…e395ad` under P2SH and WITNESS
  only. A hash is stored in wire order, the reverse of its display hex.

  Only the consensus flags are chosen here, so the result is a `Flags`; the
  policy flags of the word Core returns are all clear. Flag sets are compared
  as `VerifyFlags.ofConsensus` values under the order `VerifyFlags.Le`.

  Checked claims:
  * `ScriptFlagParams.blockScriptFlags_of_lookup_eq_none`,
    `ScriptFlagParams.blockScriptFlags_of_lookup_eq_some`: outside the
    exceptions a block's flags are its height's flags; an exception entry
    replaces the starting flags, and the deployment flags are still added.
  * `ScriptFlagParams.heightFlags_p2sh`, `ScriptFlagParams.heightFlags_witness`,
    `ScriptFlagParams.heightFlags_taproot`: outside the exceptions P2SH,
    WITNESS and TAPROOT are on at every height.
  * `ScriptFlagParams.addBuried_mono`, `ScriptFlagParams.blockScriptFlags_mono`,
    `ScriptFlagParams.heightFlags_mono`: for a fixed hash (in or out of the
    exceptions), a later height has at least the flags of an earlier one.
  * `ScriptFlagParams.mainnet_blockScriptFlags_of_ne`: on mainnet, a hash
    other than the two exception hashes takes its height's flags.
  * `ScriptFlagParams.mainnet_heightFlags_of_lt_derSig`,
    `ScriptFlagParams.mainnet_heightFlags_derSig`,
    `ScriptFlagParams.mainnet_heightFlags_checkLockTimeVerify`,
    `ScriptFlagParams.mainnet_heightFlags_checkSequenceVerify`,
    `ScriptFlagParams.mainnet_heightFlags_of_segwit_le`: the exact flag set in
    each of the five mainnet height intervals.
  * `ScriptFlagParams.mainnet_blockScriptFlags_bip16Exception`,
    `ScriptFlagParams.mainnet_blockScriptFlags_taprootException`: the BIP16
    exception hash below 363,725 gets no flag, and the Taproot exception hash
    from 481,824 gets every consensus flag but TAPROOT.
-/

namespace BtcLean.Consensus

open BtcLean.Script

/-- The consensus parameters Core's `GetBlockScriptFlags` reads: the heights
of the four buried script deployments and the script flag exceptions. -/
structure ScriptFlagParams where
  /-- The first height at which DERSIG is on (`BIP66Height`). -/
  derSigHeight : Nat
  /-- The first height at which CHECKLOCKTIMEVERIFY is on (`BIP65Height`). -/
  checkLockTimeVerifyHeight : Nat
  /-- The first height at which CHECKSEQUENCEVERIFY is on (`CSVHeight`). -/
  checkSequenceVerifyHeight : Nat
  /-- The first height at which NULLDUMMY is on (`SegwitHeight`). -/
  segwitHeight : Nat
  /-- Block hashes whose starting flags are replaced, with the flags that
  replace them (`script_flag_exceptions`); the first matching entry wins. -/
  exceptions : List (Hash256 × Flags)

namespace ScriptFlagParams

/-- The starting flags of every block outside the exceptions: P2SH, WITNESS
and TAPROOT (`validation.cpp:2373`). -/
def defaultFlags : Flags := { Flags.none with p2sh := true, witness := true, taproot := true }

/-- Add the flag of each buried deployment active at `height` to `base`. -/
def addBuried (p : ScriptFlagParams) (height : Nat) (base : Flags) : Flags :=
  { base with
    derSig := base.derSig || decide (p.derSigHeight ≤ height)
    checkLockTimeVerify := base.checkLockTimeVerify || decide (p.checkLockTimeVerifyHeight ≤ height)
    checkSequenceVerify := base.checkSequenceVerify || decide (p.checkSequenceVerifyHeight ≤ height)
    nullDummy := base.nullDummy || decide (p.segwitHeight ≤ height) }

/-- The flags of a block at `height` whose hash is not an exception. -/
def heightFlags (p : ScriptFlagParams) (height : Nat) : Flags := p.addBuried height defaultFlags

/-- The script flags of the block at `height` with hash `hash`
(`GetBlockScriptFlags`, `validation.cpp:2361-2400`). -/
def blockScriptFlags (p : ScriptFlagParams) (height : Nat) (hash : Hash256) : Flags :=
  p.addBuried height ((p.exceptions.lookup hash).getD defaultFlags)

/-- A block whose hash has no exception entry has its height's flags. -/
theorem blockScriptFlags_of_lookup_eq_none (p : ScriptFlagParams) (height : Nat) {hash : Hash256}
    (h : p.exceptions.lookup hash = none) :
    p.blockScriptFlags height hash = p.heightFlags height := by
  simp [blockScriptFlags, heightFlags, h]

/-- A block whose hash has the exception entry `flags` has `flags` with the
active deployments' flags added. -/
theorem blockScriptFlags_of_lookup_eq_some (p : ScriptFlagParams) (height : Nat) {hash : Hash256}
    {flags : Flags} (h : p.exceptions.lookup hash = some flags) :
    p.blockScriptFlags height hash = p.addBuried height flags := by
  simp [blockScriptFlags, h]

/-- P2SH is on at every height outside the exceptions. -/
theorem heightFlags_p2sh (p : ScriptFlagParams) (height : Nat) :
    (p.heightFlags height).p2sh = true := rfl

/-- WITNESS is on at every height outside the exceptions. -/
theorem heightFlags_witness (p : ScriptFlagParams) (height : Nat) :
    (p.heightFlags height).witness = true := rfl

/-- TAPROOT is on at every height outside the exceptions. -/
theorem heightFlags_taproot (p : ScriptFlagParams) (height : Nat) :
    (p.heightFlags height).taproot = true := rfl

/-- Adding the deployment flags at a later height gives at least the flags
added at an earlier one. -/
theorem addBuried_mono (p : ScriptFlagParams) (base : Flags) {height height' : Nat}
    (hle : height ≤ height') :
    VerifyFlags.ofConsensus (p.addBuried height base) ≤
      VerifyFlags.ofConsensus (p.addBuried height' base) := by
  have step (b : Bool) (k : Nat) (hb : (b || decide (k ≤ height)) = true) :
      (b || decide (k ≤ height')) = true := by
    cases b <;> simp_all
    omega
  intro f hf
  cases f <;> first | exact step _ _ hf | exact hf

/-- For a fixed hash, the block flags at a later height include those at an
earlier height. -/
theorem blockScriptFlags_mono (p : ScriptFlagParams) (hash : Hash256) {height height' : Nat}
    (hle : height ≤ height') :
    VerifyFlags.ofConsensus (p.blockScriptFlags height hash) ≤
      VerifyFlags.ofConsensus (p.blockScriptFlags height' hash) :=
  p.addBuried_mono _ hle

/-- The flags at a later height include those at an earlier height, outside
the exceptions. -/
theorem heightFlags_mono (p : ScriptFlagParams) {height height' : Nat} (hle : height ≤ height') :
    VerifyFlags.ofConsensus (p.heightFlags height) ≤
      VerifyFlags.ofConsensus (p.heightFlags height') :=
  p.addBuried_mono _ hle

/-- The mainnet BIP16 exception block,
`00000000000002dc756eebf4f49723ed8d30cc28a5f108eb94b1ba88ac4f9c22`, in wire
order. -/
def bip16ExceptionHash : Hash256 :=
  ⟨[0x22, 0x9c, 0x4f, 0xac, 0x88, 0xba, 0xb1, 0x94, 0xeb, 0x08, 0xf1, 0xa5, 0x28, 0xcc, 0x30, 0x8d,
    0xed, 0x23, 0x97, 0xf4, 0xf4, 0xeb, 0x6e, 0x75, 0xdc, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The mainnet Taproot exception block,
`0000000000000000000f14c35b2d841e986ab5441de8c585d5ffe55ea1e395ad`, in wire
order. -/
def taprootExceptionHash : Hash256 :=
  ⟨[0xad, 0x95, 0xe3, 0xa1, 0x5e, 0xe5, 0xff, 0xd5, 0x85, 0xc5, 0xe8, 0x1d, 0x44, 0xb5, 0x6a, 0x98,
    0x1e, 0x84, 0x2d, 0x5b, 0xc3, 0x14, 0x0f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- Bitcoin Core v28.0's mainnet values (`CMainParams`,
`kernel/chainparams.cpp:88-97`). -/
def mainnet : ScriptFlagParams where
  derSigHeight := 363725
  checkLockTimeVerifyHeight := 388381
  checkSequenceVerifyHeight := 419328
  segwitHeight := 481824
  exceptions :=
    [(bip16ExceptionHash, Flags.none),
      (taprootExceptionHash, { Flags.none with p2sh := true, witness := true })]

/-- On mainnet, a block whose hash is neither exception hash has its
height's flags. -/
theorem mainnet_blockScriptFlags_of_ne (height : Nat) {hash : Hash256}
    (h₁ : hash ≠ bip16ExceptionHash) (h₂ : hash ≠ taprootExceptionHash) :
    mainnet.blockScriptFlags height hash = mainnet.heightFlags height := by
  have e₁ : (hash == bip16ExceptionHash) = false := beq_false_of_ne h₁
  have e₂ : (hash == taprootExceptionHash) = false := beq_false_of_ne h₂
  exact mainnet.blockScriptFlags_of_lookup_eq_none height (by simp [mainnet, List.lookup, e₁, e₂])

/-- Below 363,725 the mainnet flags outside the exceptions are P2SH, WITNESS
and TAPROOT. -/
theorem mainnet_heightFlags_of_lt_derSig {height : Nat} (h : height < 363725) :
    mainnet.heightFlags height = defaultFlags := by
  have : ¬363725 ≤ height := by omega
  have : ¬388381 ≤ height := by omega
  have : ¬419328 ≤ height := by omega
  have : ¬481824 ≤ height := by omega
  simp [heightFlags, addBuried, mainnet, defaultFlags, Flags.none, *]

/-- From 363,725 below 388,381 the mainnet flags outside the exceptions are
P2SH, DERSIG, WITNESS and TAPROOT. -/
theorem mainnet_heightFlags_derSig {height : Nat} (h₁ : 363725 ≤ height) (h₂ : height < 388381) :
    mainnet.heightFlags height = { defaultFlags with derSig := true } := by
  have : ¬388381 ≤ height := by omega
  have : ¬419328 ≤ height := by omega
  have : ¬481824 ≤ height := by omega
  simp [heightFlags, addBuried, mainnet, defaultFlags, Flags.none, *]

/-- From 388,381 below 419,328 the mainnet flags outside the exceptions are
P2SH, DERSIG, CHECKLOCKTIMEVERIFY, WITNESS and TAPROOT. -/
theorem mainnet_heightFlags_checkLockTimeVerify {height : Nat} (h₁ : 388381 ≤ height)
    (h₂ : height < 419328) :
    mainnet.heightFlags height =
      { defaultFlags with derSig := true, checkLockTimeVerify := true } := by
  have : 363725 ≤ height := by omega
  have : ¬419328 ≤ height := by omega
  have : ¬481824 ≤ height := by omega
  simp [heightFlags, addBuried, mainnet, defaultFlags, Flags.none, *]

/-- From 419,328 below 481,824 the mainnet flags outside the exceptions are
every consensus flag but NULLDUMMY. -/
theorem mainnet_heightFlags_checkSequenceVerify {height : Nat} (h₁ : 419328 ≤ height)
    (h₂ : height < 481824) :
    mainnet.heightFlags height = { Flags.all with nullDummy := false } := by
  have : 363725 ≤ height := by omega
  have : 388381 ≤ height := by omega
  have : ¬481824 ≤ height := by omega
  simp [heightFlags, addBuried, mainnet, defaultFlags, Flags.none, Flags.all, *]

/-- From 481,824 on, the mainnet flags outside the exceptions are every
consensus flag. -/
theorem mainnet_heightFlags_of_segwit_le {height : Nat} (h : 481824 ≤ height) :
    mainnet.heightFlags height = Flags.all := by
  have : 363725 ≤ height := by omega
  have : 388381 ≤ height := by omega
  have : 419328 ≤ height := by omega
  simp [heightFlags, addBuried, mainnet, defaultFlags, Flags.none, Flags.all, *]

/-- On mainnet, the BIP16 exception hash at a height below 363,725 gets no
flag. -/
theorem mainnet_blockScriptFlags_bip16Exception {height : Nat} (h : height < 363725) :
    mainnet.blockScriptFlags height bip16ExceptionHash = Flags.none := by
  have : ¬363725 ≤ height := by omega
  have : ¬388381 ≤ height := by omega
  have : ¬419328 ≤ height := by omega
  have : ¬481824 ≤ height := by omega
  simp [blockScriptFlags, addBuried, mainnet, Flags.none, *]

/-- On mainnet, the Taproot exception hash at a height from 481,824 on gets
every consensus flag but TAPROOT. -/
theorem mainnet_blockScriptFlags_taprootException {height : Nat} (h : 481824 ≤ height) :
    mainnet.blockScriptFlags height taprootExceptionHash = { Flags.all with taproot := false } := by
  have : 363725 ≤ height := by omega
  have : 388381 ≤ height := by omega
  have : 419328 ≤ height := by omega
  have hl : mainnet.exceptions.lookup taprootExceptionHash =
      some { Flags.none with p2sh := true, witness := true } := by decide
  rw [blockScriptFlags_of_lookup_eq_some _ _ hl]
  simp [addBuried, mainnet, Flags.none, Flags.all, *]

end ScriptFlagParams

end BtcLean.Consensus
