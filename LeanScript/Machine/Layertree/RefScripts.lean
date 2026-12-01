import LeanScript.Machine.Layertree.JoinScript

/-!
  # The reference taptree's `JOINK_2` and `UPDATE` scripts, generated

  **The opcodes are proposals, not consensus** (`BtcLean/Script/Ext/README.md`).

  layertree's reference option set (`script.CCVReferenceOptions`) compiles
  a dense tree's taptree to `EXIT_1`, `JOIN_0`, `JOINK_2`, `UPDATE`,
  `EVICT_SUBTREE_1` and `EVICT_SUBTREE_2`. This module transcribes two more
  of them from the Go builders (`script/ccv.go`, `script/mid.go`):

  * `joinKTokens` is `CCV0JoinScript(depth, 0, key, false, k)`: `k` joins
    in one spend, each after the first checking that its old root is the
    previous join's new root (`checkPrev`).
  * `updateTokens` is `CCV0UpdateScript(depth, key, false)`: a cooperative
    rewrite of one leaf, signed by the operator and by the leaf's owner,
    ending in `ccv0FinalSel` (`finalSel`).

  `Tests/LeanScriptMachine.lean` checks their bytes against layertree's
  assembled scripts at depths 2 and 4. Nothing is proved about them yet.
-/

namespace LeanScript.Layertree

open BtcLean.Script BtcLean.Script.Ext

/-- `midCheckPrev` (dense): the old root of a join is the previous join's
new root, parked on the altstack. -/
def checkPrev : List Token := [op 0x72, op 0x6c, op 0x9d, op 0x6c, op 0x88]

/-- `CCV0JoinScript depth 0 key false k` as tokens, given the empty leaf's
hash and the empty tree's root hash. -/
def joinKTokens (depth : Nat) (key emptyLeaf emptyRoot : List UInt8) (k : Nat) : List Token :=
  [ltPush key, op 0xad] ++ joinBlock depth 0 emptyLeaf ++ checkOld ++
    (List.replicate (k - 1)
      ([op 0x7c, op 0x6b, op 0x6b, op 0x75] ++ joinBlock depth 0 emptyLeaf ++ checkPrev)).flatten ++
    final emptyRoot

/-- `ccv0FinalSel`: as `final`, with output 0's CCV mode chosen by a
witness flag (2, deduct, when set; 0, default, otherwise). -/
def finalSel (emptyRoot : List UInt8) : List Token :=
  [op 0x7b, op 0x75, op 0x78, ltPush emptyRoot, op 0x87, op 0x63, op 0x6d, op 0x6d, op 0x75,
   op 0x51, op 0x67] ++ roll 3 2 ++ le64 ++
    [op 0x6b, op 0x7c, op 0x63, ltNum 2, op 0x67, op 0x00, op 0x68, op 0x00, ltPush [],
     ltPush [0x81], ltNum 3, op 0x7a, op 0xc1, op 0x6c, op 0x00, ltNum selOutSingle, op 0xbf,
     op 0x75, op 0x88, op 0x51, op 0x68]

/-- `CCV0UpdateScript depth key false` as tokens, given the empty tree's
root hash. -/
def updateTokens (depth : Nat) (key emptyRoot : List UInt8) : List Token :=
  [ltPush key, op 0xad, ltNum 18, op 0x79, op 0xad] ++ leafJoin ++ [op 0x6b] ++ leafJoin ++
    tagged leafPrefix ++ [op 0x6c, op 0x6c, op 0x6c, op 0x7c] ++ tagged leafPrefix ++
    [op 0x7c, ltPush nodePrefix] ++ roll 4 4 ++ levels depth ++ checkOld ++ finalSel emptyRoot

end LeanScript.Layertree
