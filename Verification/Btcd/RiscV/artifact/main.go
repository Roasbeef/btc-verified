// Command artifact checks or regenerates Lean images for the pinned btcd ELF.
package main

import (
	"fmt"
	"log"
	"os"
	"strings"

	"btc-verified/verification/btcd/riscv/internal/artifact"
)

func main() {
	log.SetFlags(0)
	path, write := imageArgs(os.Args[1:])
	artifact.CheckImages(artifact.Root(), path, write)
}

const usage = "usage: artifact [--write] <pinned btcd RV64 ELF>"

// imageArgs retains the Python command's support for --write either before
// or after the one ELF path.
func imageArgs(args []string) (path string, write bool) {
	for _, arg := range args {
		switch {
		case arg == "--write" || arg == "-write":
			write = true
		case arg == "-h" || arg == "--help":
			fmt.Println(usage)
			os.Exit(0)
		default:
			if path != "" || strings.HasPrefix(arg, "-") {
				log.Fatal(usage)
			}
			path = arg
		}
	}
	if path == "" {
		log.Fatal(usage)
	}
	return path, write
}
