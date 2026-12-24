// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package elab

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"strings"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/logic/rel"
	"cmd/verify/internal/tcb"
)

// Diagnostic is a structured verification diagnostic suitable for JSON output.
type Diagnostic struct {
	Kind         string   `json:"kind"`
	Message      string   `json:"message"`
	PkgPath      string   `json:"pkgPath,omitempty"`
	FuncSym      string   `json:"funcSym,omitempty"`
	Anchor       string   `json:"anchor,omitempty"`
	MissingIndex int      `json:"missingIndex,omitempty"`
	ActualCount  int      `json:"actualCount,omitempty"`
	Available    []string `json:"available,omitempty"`
}

// RefinementParadoxError reports a Trap #8 violation where a 1-trace
// AssumeContract is referenced by a k-safety or hyper-refinement obligation.
type RefinementParadoxError struct {
	Obligation string
	Class      RungClass
	Symbol     string
	Reason     string
}

func (e *RefinementParadoxError) Error() string {
	return fmt.Sprintf("elab: refinement paradox rejected for %s obligation %q (%s): %s", e.Class, e.Obligation, e.Symbol, e.Reason)
}

// DefaultLogicEnv creates a fresh kernel environment populated with Phase 1
// operational semantics, CSL, relational, and liveness logic libraries.
func DefaultLogicEnv() (*kernel.Env, error) {
	env := kernel.NewEnv()
	if err := opsem.Register(env); err != nil {
		return nil, fmt.Errorf("elab: register opsem: %w", err)
	}
	if err := csl.Register(env); err != nil {
		return nil, fmt.Errorf("elab: register csl: %w", err)
	}
	if err := rel.Register(env); err != nil {
		return nil, fmt.Errorf("elab: register rel: %w", err)
	}
	if err := live.Register(env); err != nil {
		return nil, fmt.Errorf("elab: register live: %w", err)
	}
	return env, nil
}

// ValidateAnchors resolves every structural proof anchor referenced by specs
// against prog. Any failure returns a *coreir.AnchorMismatchError (no line numbers).
func ValidateAnchors(prog *coreir.Program, specs []SpecObligation) error {
	for _, s := range specs {
		for _, ak := range s.Anchors {
			if _, err := coreir.ResolveAnchor(prog, ak); err != nil {
				return err
			}
		}
	}
	return nil
}

// DiagnosticFromError converts a verification error into a structured Diagnostic.
func DiagnosticFromError(err error) Diagnostic {
	if err == nil {
		return Diagnostic{}
	}
	var amErr *coreir.AnchorMismatchError
	if errors.As(err, &amErr) {
		return Diagnostic{
			Kind:         "anchor_mismatch",
			Message:      amErr.Error(),
			PkgPath:      amErr.Key.PkgPath,
			FuncSym:      amErr.Key.FuncSym,
			Anchor:       fmt.Sprintf("%s[%s][%d]", amErr.Key.Kind, amErr.Key.Name, amErr.Key.Index),
			MissingIndex: amErr.MissingIndex,
			ActualCount:  amErr.ActualCount,
			Available:    amErr.Available,
		}
	}
	var rpErr *RefinementParadoxError
	if errors.As(err, &rpErr) {
		return Diagnostic{
			Kind:    "trap8_refinement_paradox",
			Message: rpErr.Error(),
		}
	}
	var uErr *coreir.UnsupportedError
	if errors.As(err, &uErr) {
		return Diagnostic{
			Kind:    "unsupported_construct",
			Message: uErr.Error(),
		}
	}
	msg := err.Error()
	kind := "error"
	if strings.Contains(msg, "assume-lock mismatch") {
		kind = "assume_lock_mismatch"
	} else if strings.Contains(msg, "certificate") || strings.Contains(msg, "cert ") {
		kind = "cert_error"
	}
	return Diagnostic{
		Kind:    kind,
		Message: msg,
	}
}

// CheckCertificates strictly decodes and kernel-verifies all certificates at
// certPaths against a fresh clone of env for each certificate, enforcing Trap #8
// (rejecting any 1-trace AssumeContract used inside Rung123KSafety or
// Rung3HyperRefines obligations).
func CheckCertificates(env *kernel.Env, specs []SpecObligation, certPaths []string) ([]kernel.Theorem, error) {
	if env == nil {
		return nil, fmt.Errorf("elab: nil kernel environment")
	}

	// Enforce Trap #8 on elaborated spec assumptions before checking certs.
	relationalSpecs := make(map[string]RungClass)
	for _, s := range specs {
		if s.Class == Rung123KSafety || s.Class == Rung3HyperRefines {
			relationalSpecs[s.Name] = s.Class
			for _, a := range s.Assumptions {
				if a.Kind == tcb.KindAssumeContract {
					return nil, &RefinementParadoxError{
						Obligation: s.Name,
						Class:      s.Class,
						Symbol:     a.Symbol,
						Reason:     "1-trace AssumeContract is forbidden in k-safety/refinement proofs; use AssumeRelContract, verified code, or RefModel",
					}
				}
			}
		}
	}

	forbidden1TraceConsts := map[string]bool{
		rel.Assume1Contract:    true,
		rel.Assume1ContractMk:  true,
		rel.Assume1ContractRec: true,
		rel.Apply1Contract:     true,
	}

	var allTheorems []kernel.Theorem
	for _, path := range certPaths {
		data, err := os.ReadFile(path)
		if err != nil {
			return nil, fmt.Errorf("elab: read certificate %s: %w", path, err)
		}
		cert, err := kernel.DecodeCert(data)
		if err != nil {
			if isProofDraftJSON(data) {
				return nil, fmt.Errorf("elab: certificate %s is an unverified proof.Builder draft JSON lacking kernel proof terms; static CI proof checking requires a kernel.Certificate (.vcert) with matching kernel_hash", path)
			}
			return nil, fmt.Errorf("elab: decode certificate %s: %w", path, err)
		}

		if err := checkCertTrap8(cert, relationalSpecs, forbidden1TraceConsts); err != nil {
			return nil, err
		}

		thms, err := kernel.VerifyCert(env, cert)
		if err != nil {
			return nil, fmt.Errorf("elab: verify certificate %s: %w", path, err)
		}
		allTheorems = append(allTheorems, thms...)
	}
	return allTheorems, nil
}

func isProofDraftJSON(data []byte) bool {
	var probe struct {
		Version    int    `json:"version"`
		PkgPath    string `json:"pkg_path"`
		Invariants []any  `json:"invariants"`
		Theorems   []any  `json:"theorems"`
	}
	if err := json.Unmarshal(data, &probe); err != nil {
		return false
	}
	return probe.Version > 0 && probe.PkgPath != "" && (probe.Invariants != nil || probe.Theorems != nil)
}

func checkCertTrap8(cert kernel.Certificate, relationalSpecs map[string]RungClass, forbidden map[string]bool) error {
	if len(relationalSpecs) == 0 {
		return nil
	}
	// Index DeclDef bodies so aliases hiding Rel.Assume1Contract are also caught.
	defs := make(map[string]kernel.Term, len(cert.Decls))
	for _, d := range cert.Decls {
		if d.Kind == kernel.DeclDef && d.Val != nil {
			defs[d.Name] = d.Val
		}
	}

	for _, th := range cert.Theorems {
		cls, isRel := relationalSpecs[th.Name]
		if !isRel {
			continue
		}
		seenDefs := make(map[string]bool)
		if hit, ok := termUsesForbidden(th.Prop, forbidden, defs, seenDefs); ok {
			return &RefinementParadoxError{
				Obligation: th.Name,
				Class:      cls,
				Symbol:     hit,
				Reason:     "theorem statement references 1-trace contract primitive; use AssumeRelContract, verified code, or RefModel",
			}
		}
		if hit, ok := termUsesForbidden(th.Proof, forbidden, defs, seenDefs); ok {
			return &RefinementParadoxError{
				Obligation: th.Name,
				Class:      cls,
				Symbol:     hit,
				Reason:     "theorem proof references 1-trace contract primitive; use AssumeRelContract, verified code, or RefModel",
			}
		}
	}
	return nil
}

func termUsesForbidden(t kernel.Term, forbidden map[string]bool, defs map[string]kernel.Term, seenDefs map[string]bool) (string, bool) {
	if t == nil {
		return "", false
	}
	switch t := t.(type) {
	case kernel.ConstTerm:
		if forbidden[t.Name] {
			return t.Name, true
		}
		if val, ok := defs[t.Name]; ok && !seenDefs[t.Name] {
			seenDefs[t.Name] = true
			return termUsesForbidden(val, forbidden, defs, seenDefs)
		}
	case kernel.AppTerm:
		if hit, ok := termUsesForbidden(t.Fn, forbidden, defs, seenDefs); ok {
			return hit, true
		}
		return termUsesForbidden(t.Arg, forbidden, defs, seenDefs)
	case kernel.LamTerm:
		if hit, ok := termUsesForbidden(t.Type, forbidden, defs, seenDefs); ok {
			return hit, true
		}
		return termUsesForbidden(t.Body, forbidden, defs, seenDefs)
	case kernel.PiTerm:
		if hit, ok := termUsesForbidden(t.Type, forbidden, defs, seenDefs); ok {
			return hit, true
		}
		return termUsesForbidden(t.Body, forbidden, defs, seenDefs)
	case kernel.LetTerm:
		if hit, ok := termUsesForbidden(t.Type, forbidden, defs, seenDefs); ok {
			return hit, true
		}
		if hit, ok := termUsesForbidden(t.Val, forbidden, defs, seenDefs); ok {
			return hit, true
		}
		return termUsesForbidden(t.Body, forbidden, defs, seenDefs)
	}
	return "", false
}
