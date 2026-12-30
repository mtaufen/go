// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"strings"
	"time"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
)

// Options controls automated certificate synthesis in ProveObligations.
type Options struct {
	Timeout    time.Duration
	MaxSteps   int
	SMTCommand string
	SMTArgs    []string
}

// ObligationStatus records the automated proof outcome for a single
// specification obligation.
type ObligationStatus struct {
	Name       string        `json:"name"`
	Proved     bool          `json:"proved"`
	Engine     string        `json:"engine"`
	FailingVCs []string      `json:"failingVCs,omitempty"`
	Duration   time.Duration `json:"duration"`
}

// Result bundles the synthesized kernel-checkable certificate (nil if any
// obligation failed) with per-obligation status records.
type Result struct {
	Cert     *kernel.Certificate
	Statuses []ObligationStatus
}

// ProveObligations extracts verification conditions for each obligation in
// specs, rejects buggy programs and Trap #8 violations with structured
// FailingVCs, and synthesizes a single zero-DeclAxiom kernel.Certificate
// proving all obligations.
//
// Before returning Proved: true, the generated certificate is verified directly
// against env using kernel.VerifyCert, checking alpha-equivalence with each
// spec.Prop and confirming zero user axioms.
func ProveObligations(env *kernel.Env, prog *coreir.Program, specs []elab.SpecObligation, opts Options) (*Result, error) {
	if env == nil {
		return nil, fmt.Errorf("auto: nil kernel environment")
	}
	if prog == nil {
		return nil, fmt.Errorf("auto: nil coreir program")
	}

	maxSteps := opts.MaxSteps
	if maxSteps <= 0 {
		maxSteps = 1024
	}
	var deadline time.Time
	if opts.Timeout > 0 {
		deadline = time.Now().Add(opts.Timeout)
	}

	cb := NewCertBuilder()
	es := newExecSynth(cb, env)
	es.deadline = deadline

	statuses := make([]ObligationStatus, len(specs))
	var firstErr error
	allProved := true

	for i, spec := range specs {
		start := time.Now()
		st := ObligationStatus{
			Name:   spec.Name,
			Engine: "opsem",
		}

		// 1. Check timeout budget before starting this obligation.
		if !deadline.IsZero() && time.Now().After(deadline) {
			err := fmt.Errorf("auto: obligation %q exceeded timeout %v", spec.Name, opts.Timeout)
			st.FailingVCs = []string{err.Error()}
			st.Duration = time.Since(start)
			statuses[i] = st
			allProved = false
			if firstErr == nil {
				firstErr = err
			}
			continue
		}

		// 2. Enforce Trap #8: never bypass 1-trace AssumeContract rejection on
		// k-safety or hyper-refinement obligations.
		if err := checkTrap8(spec); err != nil {
			st.Engine = "tcb"
			st.FailingVCs = []string{err.Error()}
			st.Duration = time.Since(start)
			statuses[i] = st
			allProved = false
			if firstErr == nil {
				firstErr = err
			}
			continue
		}

		// 3. Extract modular VCs and catch obvious static defects immediately.
		vcs, vcErr := ExtractVCs(prog, spec)
		if vcErr != nil {
			st.FailingVCs = []string{vcErr.Error()}
			st.Duration = time.Since(start)
			statuses[i] = st
			allProved = false
			if firstErr == nil {
				firstErr = vcErr
			}
			continue
		}
		var staticFails []string
		for _, vc := range vcs {
			if !vc.Discharged && isFatalStaticVC(vc) {
				staticFails = append(staticFails, fmt.Sprintf("%s (%s): %s", vc.Name, vc.Kind, vc.Message))
			}
		}
		if len(staticFails) > 0 {
			err := fmt.Errorf("auto: obligation %q failed static VC checks: %s", spec.Name, strings.Join(staticFails, "; "))
			st.FailingVCs = staticFails
			st.Duration = time.Since(start)
			statuses[i] = st
			allProved = false
			if firstErr == nil {
				firstErr = err
			}
			continue
		}

		// 4. Synthesize a genuine zero-DeclAxiom DTT proof term for spec.Prop.
		proof, synthErr := es.synthesizeObligationProof(i, spec, maxSteps)
		if synthErr != nil {
			failMsg := synthErr.Error()
			st.FailingVCs = collectFailingVCs(vcs, failMsg)
			st.Duration = time.Since(start)
			statuses[i] = st
			allProved = false
			if firstErr == nil {
				firstErr = fmt.Errorf("auto: obligation %q: %w", spec.Name, synthErr)
			}
			continue
		}

		// Emit the theorem into the certificate with the exact elaborated spec.Prop.
		cb.AddTheorem(spec.Name, spec.Prop, proof, nil)
		st.Proved = true
		st.Engine = engineLabelForSpec(spec, vcs)
		st.Duration = time.Since(start)
		statuses[i] = st
	}

	if !allProved {
		return &Result{Cert: nil, Statuses: statuses}, firstErr
	}

	cert := cb.BuildCert(kernel.KernelHash())
	if len(specs) == 0 {
		return &Result{Cert: cert, Statuses: statuses}, nil
	}

	if !deadline.IsZero() && time.Now().After(deadline) {
		err := fmt.Errorf("auto: synthesis exceeded timeout %v before kernel verification", opts.Timeout)
		for i := range statuses {
			statuses[i].Proved = false
			statuses[i].FailingVCs = append(statuses[i].FailingVCs, err.Error())
		}
		return &Result{Cert: nil, Statuses: statuses}, err
	}

	// 5. Independently verify the synthesized certificate through the TCB kernel
	// before reporting Proved: true.
	verified, err := kernel.VerifyCert(env, *cert)
	if err != nil {
		for i := range statuses {
			statuses[i].Proved = false
			statuses[i].FailingVCs = append(statuses[i].FailingVCs, fmt.Sprintf("kernel verification failed: %v", err))
		}
		return &Result{Cert: nil, Statuses: statuses}, fmt.Errorf("auto: synthesized certificate failed kernel verification: %w", err)
	}

	byName := make(map[string]kernel.Theorem, len(verified))
	for _, th := range verified {
		byName[th.Name()] = th
	}
	for i, spec := range specs {
		th, ok := byName[spec.Name]
		if !ok {
			for j := range statuses {
				statuses[j].Proved = false
			}
			err := fmt.Errorf("auto: missing verified theorem %q in certificate", spec.Name)
			statuses[i].FailingVCs = append(statuses[i].FailingVCs, err.Error())
			return &Result{Cert: nil, Statuses: statuses}, err
		}
		if !kernel.TermsAlphaEq(th.Prop(), spec.Prop) {
			for j := range statuses {
				statuses[j].Proved = false
			}
			err := fmt.Errorf("auto: theorem %q proposition is not alpha-equivalent to specification", spec.Name)
			statuses[i].FailingVCs = append(statuses[i].FailingVCs, err.Error())
			return &Result{Cert: nil, Statuses: statuses}, err
		}
		if axioms := th.UserAxioms(); len(axioms) > 0 {
			for j := range statuses {
				statuses[j].Proved = false
			}
			err := fmt.Errorf("auto: theorem %q unexpectedly depends on user axioms %v", spec.Name, axioms)
			statuses[i].FailingVCs = append(statuses[i].FailingVCs, err.Error())
			return &Result{Cert: nil, Statuses: statuses}, err
		}
	}

	return &Result{Cert: cert, Statuses: statuses}, nil
}

// isFatalStaticVC returns true for VCs that statically guarantee unprovability
// (such as liveness without a fairness assumption).
func isFatalStaticVC(vc VC) bool {
	if vc.Kind == "liveness" && strings.Contains(vc.Message, "NoFairness") {
		return true
	}
	return false
}

// collectFailingVCs builds a concise list of failing VC descriptions for an
// obligation whose synthesis failed.
func collectFailingVCs(vcs []VC, synthFailure string) []string {
	var fails []string
	if synthFailure != "" {
		fails = append(fails, synthFailure)
	}
	for _, vc := range vcs {
		if !vc.Discharged {
			fails = append(fails, fmt.Sprintf("%s (%s): %s", vc.Name, vc.Kind, vc.Message))
		}
	}
	if len(fails) == 0 {
		fails = append(fails, "automated proof synthesis failed")
	}
	return fails
}

// engineLabelForSpec summarizes which engines contributed to proving spec.
func engineLabelForSpec(spec elab.SpecObligation, vcs []VC) string {
	seen := map[string]bool{"opsem": true}
	order := []string{"opsem"}
	for _, vc := range vcs {
		if vc.Discharged && vc.Engine != "" && !seen[vc.Engine] {
			seen[vc.Engine] = true
			order = append(order, vc.Engine)
		}
	}
	switch spec.Class {
	case elab.Rung3Liveness:
		if !seen["live"] {
			order = append(order, "live")
		}
	case elab.Rung123KSafety:
		if !seen["2safety"] {
			order = append(order, "2safety")
		}
	case elab.Rung3HyperRefines:
		if !seen["refines"] {
			order = append(order, "refines")
		}
	}
	return strings.Join(order, "+")
}
