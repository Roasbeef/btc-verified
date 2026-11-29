// Command opsuccess compares Lean's OP_SUCCESS scan with the pinned btcd
// implementation and its script tokenizer.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"log"
	"os"
	"os/exec"
	"path/filepath"

	"github.com/btcsuite/btcd/txscript/v2"
)

type example struct {
	name   string
	script []byte
}

func corpus() []example {
	cases := make([]example, 0, 256*2+24)
	for opcode := range 256 {
		// Exercise every byte at an opcode boundary in isolation, even when
		// that byte needs additional push operands and fails to parse.
		cases = append(cases, example{fmt.Sprintf("isolated_%02x", opcode), []byte{byte(opcode)}})

		// Exercise the same byte after a complete push. Where the opcode
		// requires length or payload bytes, supply a complete token.
		script := []byte{txscript.OP_DATA_2, txscript.OP_RESERVED, txscript.OP_VER, byte(opcode)}
		switch {
		case opcode >= txscript.OP_DATA_1 && opcode <= txscript.OP_DATA_75:
			script = append(script, bytes.Repeat([]byte{txscript.OP_RESERVED}, opcode)...)
		case opcode == txscript.OP_PUSHDATA1:
			script = append(script, 1, txscript.OP_RESERVED)
		case opcode == txscript.OP_PUSHDATA2:
			script = append(script, 1, 0, txscript.OP_RESERVED)
		case opcode == txscript.OP_PUSHDATA4:
			script = append(script, 1, 0, 0, 0, txscript.OP_RESERVED)
		}
		cases = append(cases, example{fmt.Sprintf("after_valid_push_%02x", opcode), script})
	}

	const success = txscript.OP_RESERVED
	return append(cases,
		example{"empty", nil},
		example{"direct_payload_truncated", []byte{3, success, txscript.OP_VER}},
		example{"pushdata1_missing_size", []byte{txscript.OP_PUSHDATA1}},
		example{"pushdata2_short_size", []byte{txscript.OP_PUSHDATA2, success}},
		example{"pushdata4_short_size", []byte{txscript.OP_PUSHDATA4, 0, success, txscript.OP_VER}},
		example{"pushdata1_short_payload", []byte{txscript.OP_PUSHDATA1, 2, success}},
		example{"pushdata2_short_payload", []byte{txscript.OP_PUSHDATA2, 3, 0, success}},
		example{"pushdata4_short_payload", []byte{txscript.OP_PUSHDATA4, 2, 0, 0, 0, success}},
		example{"pushdata4_high_bit_in_size", []byte{txscript.OP_PUSHDATA4, 0, 0, 0, 0x80, success}},
		example{"pushdata4_max_size", []byte{txscript.OP_PUSHDATA4, 0xff, 0xff, 0xff, 0xff, success}},
		example{"all_push_widths_hide_payloads", []byte{
			1, success, txscript.OP_PUSHDATA1, 1, success, txscript.OP_PUSHDATA2, 1, 0, success,
			txscript.OP_PUSHDATA4, 1, 0, 0, 0, success, txscript.OP_DROP,
		}},
		example{"zero_length_push_then_success", []byte{txscript.OP_PUSHDATA2, 0, 0, success}},
		example{"success_in_false_if", []byte{txscript.OP_0, txscript.OP_IF, success, txscript.OP_ENDIF}},
		example{"success_in_unterminated_conditional", []byte{txscript.OP_IF, success}},
		example{"success_after_return", []byte{txscript.OP_RETURN, success}},
		example{"success_before_malformed_suffix", []byte{success, txscript.OP_PUSHDATA2, 1}},
		example{"conditional_success_before_malformed_suffix", []byte{txscript.OP_0, txscript.OP_IF, success, 2, 0}},
		example{"success_hidden_then_malformed", []byte{1, success, txscript.OP_PUSHDATA1}},
		example{"legacy_disabled_cat_is_success", []byte{txscript.OP_CAT}},
		example{"legacy_reserved_ver_is_success", []byte{txscript.OP_VER}},
		example{"active_checksigadd", []byte{txscript.OP_CHECKSIGADD}},
		example{"first_opcode_after_checksigadd", []byte{txscript.OP_CHECKSIGADD + 1}},
		example{"invalid_opcode_is_not_success", []byte{txscript.OP_INVALIDOPCODE}},
	)
}

type comparison struct {
	Name     string `json:"name"`
	Script   []int  `json:"script"`
	Expected string `json:"expected"`
}

// btcd's scan exposes only the hit bit. An independent tokenizer pass
// supplies the distinction between a fully parsed script and a truncated
// push. A tokenizer error after a hit does not override btcd's early result.
func compareWithBtcd(cases []example) ([]comparison, int) {
	checks := make([]comparison, 0, len(cases))
	hitsWithMalformedSuffix := 0
	for _, test := range cases {
		parser := txscript.MakeScriptTokenizer(0, test.script)
		for parser.Next() {
		}
		expected := "exhausted"
		if parser.Err() != nil {
			expected = "malformed"
		}
		if txscript.ScriptHasOpSuccess(test.script) {
			if expected == "malformed" {
				hitsWithMalformedSuffix++
			}
			expected = "found"
		}
		octets := make([]int, 0, len(test.script))
		for _, octet := range test.script {
			octets = append(octets, int(octet))
		}
		checks = append(checks, comparison{test.name, octets, expected})
	}
	return checks, hitsWithMalformedSuffix
}

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func main() {
	log.SetFlags(0)
	if len(os.Args) != 1 {
		log.Fatal("usage: go -C Verification/Btcd/ScriptVM/opsuccess run -mod=readonly .")
	}
	workingDir, err := os.Getwd()
	check(err)
	driver := filepath.Join(workingDir, "Main.lean")
	root := filepath.Clean(filepath.Join(workingDir, "../../../.."))
	checks, hitsWithMalformedSuffix := compareWithBtcd(corpus())

	run := func(input []byte, args ...string) {
		cmd := exec.Command("lake", args...)
		cmd.Dir = root
		cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
		cmd.Stdin = bytes.NewReader(input)
		if err := cmd.Run(); err != nil {
			log.Fatalf("lake %v: %v", args, err)
		}
	}
	run(nil, "build", "BtcVerified.Script.OpSuccess")
	input, err := json.Marshal(checks)
	check(err)
	run(input, "env", "lean", "--run", driver)

	fmt.Printf("%d btcd hits had malformed suffixes in the separate full tokenizer pass.\n", hitsWithMalformedSuffix)
}
