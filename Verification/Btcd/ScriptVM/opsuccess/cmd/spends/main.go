//go:build coreoracle

// Command spends compares pinned btcd and Bitcoin Core verification of
// deterministic, independently committed Taproot script-path spends.
package main

import (
	"bytes"
	"fmt"
	"log"

	"github.com/btcsuite/btcd/btcec/v2"
	"github.com/btcsuite/btcd/chainhash/v2"
	"github.com/btcsuite/btcd/txscript/v2"
	"github.com/btcsuite/btcd/wire/v2"
)

const consensusFlags = txscript.ScriptBip16 | txscript.ScriptVerifyDERSignatures |
	txscript.ScriptStrictMultiSig | txscript.ScriptVerifyCheckLockTimeVerify |
	txscript.ScriptVerifyCheckSequenceVerify | txscript.ScriptVerifyWitness | txscript.ScriptVerifyTaproot

type example struct {
	name       string
	version    txscript.TapscriptLeafVersion
	script     []byte
	accept     bool
	rejectWith txscript.ErrorCode
}

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func serialize(tx *wire.MsgTx) []byte {
	var buf bytes.Buffer
	check(tx.Serialize(&buf))
	return buf.Bytes()
}

// Commit each candidate script to its own Taproot output. Every spend has a
// valid control block for that leaf, so rejection cannot be attributed to
// keeping the old commitment when an opcode changes.
func transactions(test example) (funding, spend []byte) {
	_, internalKey := btcec.PrivKeyFromBytes([]byte{1})
	leaf := txscript.NewTapLeaf(test.version, test.script)
	tree := txscript.AssembleTaprootScriptTree(leaf)
	control := tree.LeafMerkleProofs[0].ToControlBlock(internalKey)
	controlBytes, err := control.ToBytes()
	check(err)
	root := tree.RootNode.TapHash()
	outputKey := txscript.ComputeTaprootOutputKey(internalKey, root[:])
	pkScript, err := txscript.PayToTaprootScript(outputKey)
	check(err)

	parent := wire.NewMsgTx(2)
	parent.AddTxIn(wire.NewTxIn(&wire.OutPoint{Hash: chainhash.Hash{1}, Index: 1}, nil, nil))
	parent.AddTxOut(wire.NewTxOut(50_000, pkScript))

	child := wire.NewMsgTx(2)
	input := wire.OutPoint{Hash: parent.TxHash(), Index: 0}
	witness := wire.TxWitness{test.script, controlBytes}
	child.AddTxIn(wire.NewTxIn(&input, nil, witness))
	child.AddTxOut(wire.NewTxOut(49_000, []byte{txscript.OP_1}))
	return serialize(parent), serialize(child)
}

func executeBtcd(funding, spend []byte) error {
	// Deserialize the same byte slices that the native Core verifier sees.
	var parent, child wire.MsgTx
	check(parent.Deserialize(bytes.NewReader(funding)))
	check(child.Deserialize(bytes.NewReader(spend)))
	input := child.TxIn[0].PreviousOutPoint
	if input.Hash != parent.TxHash() || input.Index != 0 || len(parent.TxOut) != 1 {
		log.Fatal("spend does not reference the fixture prevout")
	}
	prev := parent.TxOut[0]
	fetcher := txscript.NewCannedPrevOutputFetcher(prev.PkScript, prev.Value)
	sigHashes := txscript.NewTxSigHashes(&child, fetcher)
	engine, err := txscript.NewEngine(prev.PkScript, &child, 0, consensusFlags, nil, sigHashes, prev.Value, fetcher)
	check(err)
	return engine.Execute()
}

func main() {
	log.SetFlags(0)
	const base = txscript.BaseLeafVersion
	const hit = txscript.OP_RESERVED
	cases := []example{
		{"ordinary true", base, []byte{txscript.OP_1}, true, 0},
		{"OP_SUCCESS before malformed suffix", base, []byte{hit, txscript.OP_PUSHDATA1}, true, 0},
		{"recommitted OP_RETURN before same malformed suffix", base, []byte{txscript.OP_RETURN, txscript.OP_PUSHDATA1}, false, txscript.ErrMalformedPush},
		{"ordinary OP_RETURN executes and fails", base, []byte{txscript.OP_RETURN}, false, txscript.ErrEarlyReturn},
		{"OP_4 OP_RETURN committed leaf", base, []byte{txscript.OP_4, txscript.OP_RETURN}, false, txscript.ErrEarlyReturn},
		{"OP_SUCCESS 0x89 OP_RETURN committed leaf", base, []byte{txscript.OP_RESERVED1, txscript.OP_RETURN}, true, 0},
		{"pushed OP_SUCCESS followed by false", base, []byte{1, hit, txscript.OP_DROP, txscript.OP_0}, false, txscript.ErrEvalFalse},
		{"OP_SUCCESS inside false branch", base, []byte{txscript.OP_0, txscript.OP_IF, hit, txscript.OP_ENDIF, txscript.OP_0}, true, 0},
		{"unknown leaf version upgrade", 0xc2, []byte{txscript.OP_RETURN, txscript.OP_PUSHDATA1}, true, 0},
	}
	for _, test := range cases {
		funding, spend := transactions(test)
		btcdErr := executeBtcd(funding, spend)
		core, err := verifyCore(funding, spend)
		check(err)
		if (btcdErr == nil) != test.accept || core != test.accept ||
			(!test.accept && !txscript.IsErrorCode(btcdErr, test.rejectWith)) {
			log.Fatalf("%s: want accept=%t, btcd=%v, Core accept=%t", test.name, test.accept, btcdErr, core)
		}
		if test.accept {
			fmt.Printf("%s: accepted by btcd and Core\n", test.name)
		} else {
			fmt.Printf("%s: rejected by btcd and Core (btcd %s)\n", test.name, test.rejectWith)
		}
	}
}
