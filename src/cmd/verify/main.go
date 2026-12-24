// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Command verify is the Go formal verification tool invoked by "go verify".
//
// Usage:
//
//	go tool verify [-V=full] verify.cfg
package main

import (
	"cmd/internal/objabi"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
)

// Config is the JSON configuration passed by "go verify" for a single package.
type Config struct {
	PkgPath         string
	Mode            string
	RunPattern      string
	VIRPath         string
	TransparentVIRs map[string]string
	DepVSums        map[string]string
	CertPaths       []string
	GenCerts        bool
	AssumeLock      string
	TCBReport       bool
	JSON            bool
	OutVSum         string
}

type vsumStub struct {
	PkgPath string `json:"pkgPath"`
	Mode    string `json:"mode"`
	Status  string `json:"status"`
}

func main() {
	objabi.AddVersionFlag()
	flag.Usage = func() {
		fmt.Fprintf(os.Stderr, "usage: verify [-V=full] verify.cfg\n")
		flag.PrintDefaults()
	}
	flag.Parse()

	if flag.NArg() != 1 {
		flag.Usage()
		os.Exit(2)
	}

	cfgPath := flag.Arg(0)
	data, err := os.ReadFile(cfgPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "verify: read config %s: %v\n", cfgPath, err)
		os.Exit(1)
	}

	var cfg Config
	if err := json.Unmarshal(data, &cfg); err != nil {
		fmt.Fprintf(os.Stderr, "verify: decode config %s: %v\n", cfgPath, err)
		os.Exit(1)
	}
	if cfg.PkgPath == "" {
		fmt.Fprintf(os.Stderr, "verify: config %s: missing PkgPath\n", cfgPath)
		os.Exit(1)
	}
	if cfg.Mode == "" {
		cfg.Mode = "all"
	}
	switch cfg.Mode {
	case "prove", "check", "all":
	default:
		fmt.Fprintf(os.Stderr, "verify: invalid mode %q (want prove, check, or all)\n", cfg.Mode)
		os.Exit(1)
	}

	res := vsumStub{
		PkgPath: cfg.PkgPath,
		Mode:    cfg.Mode,
		Status:  "stub",
	}

	if cfg.OutVSum != "" {
		if err := os.MkdirAll(filepath.Dir(cfg.OutVSum), 0o777); err != nil {
			fmt.Fprintf(os.Stderr, "verify: mkdir for %s: %v\n", cfg.OutVSum, err)
			os.Exit(1)
		}
		out, err := json.MarshalIndent(res, "", "  ")
		if err != nil {
			fmt.Fprintf(os.Stderr, "verify: marshal vsum: %v\n", err)
			os.Exit(1)
		}
		out = append(out, '\n')
		if err := os.WriteFile(cfg.OutVSum, out, 0o666); err != nil {
			fmt.Fprintf(os.Stderr, "verify: write vsum %s: %v\n", cfg.OutVSum, err)
			os.Exit(1)
		}
	}

	if cfg.JSON {
		out, err := json.Marshal(res)
		if err != nil {
			fmt.Fprintf(os.Stderr, "verify: marshal output: %v\n", err)
			os.Exit(1)
		}
		fmt.Printf("%s\n", out)
	}
}
