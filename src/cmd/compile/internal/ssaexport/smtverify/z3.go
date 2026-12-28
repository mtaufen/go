// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"bytes"
	"fmt"
	"os/exec"
	"strings"
)

// Status represents the outcome of a Z3 verification query.
type Status int

const (
	Unknown Status = iota
	Proved
	Counterexample
)

func (s Status) String() string {
	switch s {
	case Proved:
		return "Proved"
	case Counterexample:
		return "Counterexample"
	default:
		return "Unknown"
	}
}

// Result holds the outcome and diagnostic output from Z3.
type Result struct {
	Status    Status
	Model     string
	RawOutput string
	SMT       string
}

// HasZ3 reports whether the z3 executable is available on PATH.
func HasZ3() bool {
	_, err := exec.LookPath("z3")
	return err == nil
}

// RunZ3 executes z3 on an SMT-LIB2 script (which should end with (check-sat)
// and optionally (get-model)) and parses the result.
func RunZ3(smt string) (Result, error) {
	z3Path, err := exec.LookPath("z3")
	if err != nil {
		return Result{Status: Unknown, SMT: smt}, fmt.Errorf("z3 not found in PATH: %w", err)
	}
	cmd := exec.Command(z3Path, "-smt2", "-in")
	cmd.Stdin = strings.NewReader(smt)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	runErr := cmd.Run()
	outStr := stdout.String()
	errStr := stderr.String()
	raw := outStr
	if errStr != "" {
		if raw != "" && !strings.HasSuffix(raw, "\n") {
			raw += "\n"
		}
		raw += "stderr:\n" + errStr
	}

	lines := strings.Split(strings.TrimSpace(outStr), "\n")
	if len(lines) == 0 || strings.TrimSpace(lines[0]) == "" {
		if runErr != nil {
			return Result{Status: Unknown, RawOutput: raw, SMT: smt}, fmt.Errorf("z3 failed: %w\n%s", runErr, raw)
		}
		return Result{Status: Unknown, RawOutput: raw, SMT: smt}, fmt.Errorf("z3 produced empty stdout\n%s", raw)
	}

	first := strings.TrimSpace(lines[0])
	switch first {
	case "unsat":
		return Result{Status: Proved, RawOutput: raw, SMT: smt}, nil
	case "sat":
		model := strings.TrimSpace(strings.Join(lines[1:], "\n"))
		return Result{Status: Counterexample, Model: model, RawOutput: raw, SMT: smt}, nil
	case "unknown":
		return Result{Status: Unknown, RawOutput: raw, SMT: smt}, nil
	default:
		return Result{Status: Unknown, RawOutput: raw, SMT: smt}, fmt.Errorf("z3 error (%v): %s", runErr, raw)
	}
}
