// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package elab

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"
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
// certPaths against a fresh clone of env for each certificate, enforcing:
//   - Trap #8: rejects any 1-trace AssumeContract used inside Rung123KSafety
//     or Rung3HyperRefines obligations (including aliases via DeclDef,
//     DeclAxiom, and DeclInductive).
//   - Obligation completeness: every SpecObligation must have a matching
//     verified kernel.Theorem by name.
//   - Proposition equivalence: each matched theorem's Prop must be
//     alpha-equivalent (kernel.TermsAlphaEq) to the obligation's Prop.
//   - Axiom soundness: every verified theorem's FoundationAxioms must belong to
//     tcb.StandardFoundations, and any UserAxioms not explicitly declared in the
//     obligation's assumptions (or spec assumptions for helper lemmas) fail.
func CheckCertificates(env *kernel.Env, specs []SpecObligation, certPaths []string) ([]kernel.Theorem, error) {
	if env == nil {
		return nil, fmt.Errorf("elab: nil kernel environment")
	}

	// Enforce Trap #8 on elaborated spec assumptions before checking certs.
	relationalSpecs := make(map[string]RungClass)
	allDeclaredUserAxioms := make(map[string]bool)
	for _, s := range specs {
		for _, a := range s.Assumptions {
			if a.Kind == tcb.KindAssume || a.Kind == tcb.KindAssumeContract || a.Kind == tcb.KindAssumeRelContract || a.Kind == tcb.KindOpSemExt {
				allDeclaredUserAxioms[a.Symbol] = true
			}
		}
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
	standardFoundations := make(map[string]bool, len(tcb.StandardFoundations))
	for _, f := range tcb.StandardFoundations {
		standardFoundations[f] = true
	}

	var allTheorems []kernel.Theorem
	theoremsByName := make(map[string]kernel.Theorem)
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
		for _, th := range thms {
			if err := checkTheoremAxioms(th, standardFoundations, allDeclaredUserAxioms); err != nil {
				return nil, err
			}
			if prev, dup := theoremsByName[th.Name()]; dup {
				if !kernel.TermsAlphaEq(prev.Prop(), th.Prop()) {
					return nil, fmt.Errorf("elab: conflicting duplicate theorem %q across certificates", th.Name())
				}
			} else {
				theoremsByName[th.Name()] = th
			}
			allTheorems = append(allTheorems, th)
		}
	}

	// Enforce obligation completeness, exact proposition matching, and per-spec
	// user-axiom accounting.
	for _, spec := range specs {
		th, ok := theoremsByName[spec.Name]
		if !ok {
			return nil, fmt.Errorf("elab: missing verified theorem for obligation %q (%s)", spec.Name, spec.Class)
		}
		if spec.Prop == nil {
			return nil, fmt.Errorf("elab: obligation %q (%s) has nil proposition", spec.Name, spec.Class)
		}
		if !kernel.TermsAlphaEq(th.Prop(), spec.Prop) {
			return nil, fmt.Errorf("elab: theorem %q proposition mismatch:\n  got:  %s\n  want: %s", spec.Name, th.Prop(), spec.Prop)
		}
		specAllowed := make(map[string]bool)
		for _, a := range spec.Assumptions {
			if a.Kind == tcb.KindAssume || a.Kind == tcb.KindAssumeContract || a.Kind == tcb.KindAssumeRelContract || a.Kind == tcb.KindOpSemExt {
				specAllowed[a.Symbol] = true
			}
		}
		if err := checkTheoremAxioms(th, standardFoundations, specAllowed); err != nil {
			return nil, err
		}
	}

	return allTheorems, nil
}

func checkTheoremAxioms(th kernel.Theorem, standardFoundations map[string]bool, allowedUserAxioms map[string]bool) error {
	for _, fa := range th.FoundationAxioms() {
		if !standardFoundations[fa] {
			return fmt.Errorf("elab: theorem %q uses non-standard foundation axiom %q", th.Name(), fa)
		}
	}
	var unaccounted []string
	for _, ua := range th.UserAxioms() {
		if !allowedUserAxioms[ua] {
			unaccounted = append(unaccounted, ua)
		}
	}
	if len(unaccounted) > 0 {
		slices.Sort(unaccounted)
		return fmt.Errorf("elab: theorem %q uses unaccounted user axiom(s): %v", th.Name(), unaccounted)
	}
	return nil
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

	// Build a transitive taint map across DeclDef (Type + Val), DeclAxiom (Type),
	// and DeclInductive (Type + all Ctor Types) so aliases hiding 1-trace
	// contract primitives anywhere in a declaration are caught.
	tainted := make(map[string]string)
	for n := range forbidden {
		tainted[n] = n
	}

	// Collect all terms belonging to each declaration name.
	declTerms := make(map[string][]kernel.Term, len(cert.Decls))
	for _, d := range cert.Decls {
		switch d.Kind {
		case kernel.DeclAxiom:
			if d.Type != nil {
				declTerms[d.Name] = append(declTerms[d.Name], d.Type)
			}
		case kernel.DeclDef:
			if d.Type != nil {
				declTerms[d.Name] = append(declTerms[d.Name], d.Type)
			}
			if d.Val != nil {
				declTerms[d.Name] = append(declTerms[d.Name], d.Val)
			}
		case kernel.DeclInductive:
			if d.Inductive != nil {
				name := d.Name
				if name == "" {
					name = d.Inductive.Name
				}
				if d.Inductive.Type != nil {
					declTerms[name] = append(declTerms[name], d.Inductive.Type)
				}
				for _, ct := range d.Inductive.Ctors {
					if ct.Type != nil {
						declTerms[name] = append(declTerms[name], ct.Type)
						// Also propagate taint to constructor names themselves.
						declTerms[ct.Name] = append(declTerms[ct.Name], ct.Type)
					}
					if d.Inductive.Type != nil {
						declTerms[ct.Name] = append(declTerms[ct.Name], d.Inductive.Type)
					}
				}
				if name != "" {
					recName := name + ".rec"
					if d.Inductive.Type != nil {
						declTerms[recName] = append(declTerms[recName], d.Inductive.Type)
					}
					for _, ct := range d.Inductive.Ctors {
						if ct.Type != nil {
							declTerms[recName] = append(declTerms[recName], ct.Type)
						}
					}
				}
			}
		}
	}

	for changed := true; changed; {
		changed = false
		for name, terms := range declTerms {
			if _, already := tainted[name]; already {
				continue
			}
			for _, tm := range terms {
				if hit, ok := termUsesTainted(tm, tainted); ok {
					tainted[name] = hit
					changed = true
					break
				}
			}
		}
	}

	for _, th := range cert.Theorems {
		cls, isRel := relationalSpecs[th.Name]
		if !isRel {
			continue
		}
		if hit, ok := termUsesTainted(th.Prop, tainted); ok {
			return &RefinementParadoxError{
				Obligation: th.Name,
				Class:      cls,
				Symbol:     hit,
				Reason:     "theorem statement references 1-trace contract primitive; use AssumeRelContract, verified code, or RefModel",
			}
		}
		if hit, ok := termUsesTainted(th.Proof, tainted); ok {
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

func termUsesTainted(t kernel.Term, tainted map[string]string) (string, bool) {
	if t == nil {
		return "", false
	}
	switch t := t.(type) {
	case kernel.ConstTerm:
		if _, ok := tainted[t.Name]; ok {
			return t.Name, true
		}
	case kernel.AppTerm:
		if hit, ok := termUsesTainted(t.Fn, tainted); ok {
			return hit, true
		}
		return termUsesTainted(t.Arg, tainted)
	case kernel.LamTerm:
		if hit, ok := termUsesTainted(t.Type, tainted); ok {
			return hit, true
		}
		return termUsesTainted(t.Body, tainted)
	case kernel.PiTerm:
		if hit, ok := termUsesTainted(t.Type, tainted); ok {
			return hit, true
		}
		return termUsesTainted(t.Body, tainted)
	case kernel.LetTerm:
		if hit, ok := termUsesTainted(t.Type, tainted); ok {
			return hit, true
		}
		if hit, ok := termUsesTainted(t.Val, tainted); ok {
			return hit, true
		}
		return termUsesTainted(t.Body, tainted)
	}
	return "", false
}
