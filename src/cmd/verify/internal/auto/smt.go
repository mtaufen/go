// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"bytes"
	"context"
	"fmt"
	"os/exec"
	"slices"
	"sort"
	"strconv"
	"strings"

	"cmd/verify/internal/elab"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/opsem"
)

// SMTKind identifies the theory fragment of an SMTQuery.
type SMTKind string

const (
	SMTKindEUF SMTKind = "euf"
	SMTKindSAT SMTKind = "sat"
	SMTKindLIA SMTKind = "lia"
)

// SMTQuery describes a single SMT-LIB2 obligation to be exported to an
// untrusted external proof-producing solver and replayed into a kernel-checked
// DTT proof term.
type SMTQuery struct {
	Kind  SMTKind
	Logic string // optional SMT-LIB2 logic override (e.g., "QF_UF", "QF_LIA")

	// EUF query fields (Kind == SMTKindEUF).
	CC           *CCGoal
	TermBindings map[string]kernel.Term // optional SMT symbol -> kernel.Term mapping

	// Propositional CNF query fields (Kind == SMTKindSAT).
	CNF       *CNFGoal
	AtomNames []string // optional names for CNF.Atoms (defaults to p1, p2, ...)

	// Linear Nat arithmetic query fields (Kind == SMTKindLIA).
	LIAVars     []string
	LIAPremises []NatIneq
	LIAGoal     *NatIneq // nil for refutation (P1 -> ... -> Pm -> False)

	// Optional kernel environment used by RunExternalSMT during proof replay.
	// If nil, elab.DefaultLogicEnv() is used.
	Env *kernel.Env
}

// -----------------------------------------------------------------------------
// SMT-LIB2 Query Emitter
// -----------------------------------------------------------------------------

// EmitSMTLIB2 serializes query into an SMT-LIB2 script requesting proof
// production (`:produce-proofs true`, `(check-sat)`, `(get-proof)`).
func EmitSMTLIB2(query SMTQuery) (string, error) {
	switch query.Kind {
	case SMTKindEUF:
		return emitSMTLIB2EUF(query)
	case SMTKindSAT:
		return emitSMTLIB2SAT(query)
	case SMTKindLIA:
		return emitSMTLIB2LIA(query)
	default:
		return "", fmt.Errorf("auto/smt: unsupported SMT query kind %q", query.Kind)
	}
}

func emitSMTLIB2EUF(query SMTQuery) (string, error) {
	if query.CC == nil {
		return "", fmt.Errorf("auto/smt: EUF query requires non-nil CCGoal")
	}
	logic := query.Logic
	if logic == "" {
		logic = "QF_UF"
	}

	// Build reverse map from TermKey -> SMT symbol name if TermBindings is provided.
	keyToSym := make(map[string]string, len(query.TermBindings))
	for _, sym := range sortedMapKeys(query.TermBindings) {
		keyToSym[TermKey(query.TermBindings[sym])] = sym
	}

	// Collect all atomic heads and their arities.
	arities := make(map[string]int)
	var renderTerm func(t kernel.Term) string
	renderTerm = func(t kernel.Term) string {
		if sym, ok := keyToSym[TermKey(t)]; ok {
			if _, exists := arities[sym]; !exists {
				arities[sym] = 0
			}
			return sym
		}
		fn, args := AppSpine(t)
		headSym := eufHeadSymbol(fn, keyToSym)
		if len(args) == 0 {
			if _, exists := arities[headSym]; !exists {
				arities[headSym] = 0
			}
			return headSym
		}
		if prev, exists := arities[headSym]; !exists || len(args) > prev {
			arities[headSym] = len(args)
		}
		parts := make([]string, 0, 1+len(args))
		parts = append(parts, headSym)
		for _, a := range args {
			parts = append(parts, renderTerm(a))
		}
		return "(" + strings.Join(parts, " ") + ")"
	}

	type eqAssertion struct {
		name string
		lhs  string
		rhs  string
	}
	assertions := make([]eqAssertion, 0, len(query.CC.Premises))
	for i, p := range query.CC.Premises {
		name := p.Name
		if name == "" {
			name = fmt.Sprintf("h%d", i)
		}
		assertions = append(assertions, eqAssertion{
			name: name,
			lhs:  renderTerm(p.LHS),
			rhs:  renderTerm(p.RHS),
		})
	}
	goalLHS := renderTerm(query.CC.LHS)
	goalRHS := renderTerm(query.CC.RHS)

	var b strings.Builder
	b.WriteString("(set-option :produce-proofs true)\n")
	fmt.Fprintf(&b, "(set-logic %s)\n", logic)
	b.WriteString("(declare-sort U 0)\n")
	for _, sym := range sortedIntMapKeys(arities) {
		ar := arities[sym]
		if ar == 0 {
			fmt.Fprintf(&b, "(declare-const %s U)\n", sym)
		} else {
			argSorts := make([]string, ar)
			for i := range argSorts {
				argSorts[i] = "U"
			}
			fmt.Fprintf(&b, "(declare-fun %s (%s) U)\n", sym, strings.Join(argSorts, " "))
		}
	}
	for _, a := range assertions {
		fmt.Fprintf(&b, "(assert (! (= %s %s) :named %s))\n", a.lhs, a.rhs, a.name)
	}
	fmt.Fprintf(&b, "(assert (not (= %s %s)))\n", goalLHS, goalRHS)
	b.WriteString("(check-sat)\n")
	b.WriteString("(get-proof)\n")
	b.WriteString("(exit)\n")
	return b.String(), nil
}

func eufHeadSymbol(t kernel.Term, keyToSym map[string]string) string {
	if sym, ok := keyToSym[TermKey(t)]; ok {
		return sym
	}
	switch v := t.(type) {
	case kernel.ConstTerm:
		return sanitizeSMTSymbol(v.Name)
	case kernel.VarTerm:
		return fmt.Sprintf("v%d", v.Index)
	default:
		return sanitizeSMTSymbol(t.String())
	}
}

func sanitizeSMTSymbol(s string) string {
	if s == "" {
		return "sym"
	}
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '-' {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	out := b.String()
	if out[0] >= '0' && out[0] <= '9' {
		return "s_" + out
	}
	return out
}

func satAtomNames(query SMTQuery) []string {
	n := len(query.CNF.Atoms)
	names := make([]string, n)
	for i := 0; i < n; i++ {
		if i < len(query.AtomNames) && query.AtomNames[i] != "" {
			names[i] = query.AtomNames[i]
		} else {
			names[i] = fmt.Sprintf("p%d", i+1)
		}
	}
	return names
}

func emitSMTLIB2SAT(query SMTQuery) (string, error) {
	if query.CNF == nil {
		return "", fmt.Errorf("auto/smt: SAT query requires non-nil CNFGoal")
	}
	logic := query.Logic
	if logic == "" {
		logic = "QF_UF"
	}
	names := satAtomNames(query)

	var b strings.Builder
	b.WriteString("(set-option :produce-proofs true)\n")
	fmt.Fprintf(&b, "(set-logic %s)\n", logic)
	for _, name := range names {
		fmt.Fprintf(&b, "(declare-const %s Bool)\n", name)
	}
	for i, cl := range query.CNF.Clauses {
		if len(cl) == 0 {
			fmt.Fprintf(&b, "(assert (! false :named c%d))\n", i)
			continue
		}
		lits := make([]string, len(cl))
		for j, lit := range cl {
			v := absInt(lit)
			if v < 1 || v > len(names) {
				return "", fmt.Errorf("auto/smt: clause %d literal %d out of range [1..%d]", i, lit, len(names))
			}
			if lit > 0 {
				lits[j] = names[v-1]
			} else {
				lits[j] = "(not " + names[v-1] + ")"
			}
		}
		if len(lits) == 1 {
			fmt.Fprintf(&b, "(assert (! %s :named c%d))\n", lits[0], i)
		} else {
			fmt.Fprintf(&b, "(assert (! (or %s) :named c%d))\n", strings.Join(lits, " "), i)
		}
	}
	b.WriteString("(check-sat)\n")
	b.WriteString("(get-proof)\n")
	b.WriteString("(exit)\n")
	return b.String(), nil
}

func renderSMTLinearExpr(e LinearExpr) string {
	var parts []string
	varNames := make([]string, 0, len(e.Coeffs))
	for v, c := range e.Coeffs {
		if c != 0 {
			varNames = append(varNames, v)
		}
	}
	sort.Strings(varNames)
	for _, v := range varNames {
		c := e.Coeffs[v]
		if c == 1 {
			parts = append(parts, v)
		} else {
			parts = append(parts, fmt.Sprintf("(* %d %s)", c, v))
		}
	}
	if e.Const != 0 || len(parts) == 0 {
		parts = append(parts, strconv.Itoa(e.Const))
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return "(+ " + strings.Join(parts, " ") + ")"
}

func renderSMTNatIneq(in NatIneq) string {
	op := "<="
	if in.Strict {
		op = "<"
	}
	return fmt.Sprintf("(%s %s %s)", op, renderSMTLinearExpr(in.LHS), renderSMTLinearExpr(in.RHS))
}

func emitSMTLIB2LIA(query SMTQuery) (string, error) {
	logic := query.Logic
	if logic == "" {
		logic = "QF_LIA"
	}
	var b strings.Builder
	b.WriteString("(set-option :produce-proofs true)\n")
	fmt.Fprintf(&b, "(set-logic %s)\n", logic)
	for _, v := range query.LIAVars {
		fmt.Fprintf(&b, "(declare-const %s Int)\n", v)
	}
	for _, v := range query.LIAVars {
		fmt.Fprintf(&b, "(assert (>= %s 0))\n", v)
	}
	for i, p := range query.LIAPremises {
		fmt.Fprintf(&b, "(assert (! %s :named h%d))\n", renderSMTNatIneq(p), i)
	}
	if query.LIAGoal != nil {
		fmt.Fprintf(&b, "(assert (! (not %s) :named hgoal))\n", renderSMTNatIneq(*query.LIAGoal))
	}
	b.WriteString("(check-sat)\n")
	b.WriteString("(get-proof)\n")
	b.WriteString("(exit)\n")
	return b.String(), nil
}

// -----------------------------------------------------------------------------
// S-Expression & Alethe/LFSC Proof Parser
// -----------------------------------------------------------------------------

// SExpr represents a parsed S-expression atom or list.
type SExpr struct {
	Atom   string
	List   []SExpr
	IsList bool
}

func (s SExpr) String() string {
	if !s.IsList {
		return s.Atom
	}
	parts := make([]string, len(s.List))
	for i, ch := range s.List {
		parts[i] = ch.String()
	}
	return "(" + strings.Join(parts, " ") + ")"
}

// ParseSExprs parses a sequence of S-expressions, skipping whitespace and ';'
// line comments.
func ParseSExprs(text string) ([]SExpr, error) {
	var tokens []string
	i := 0
	n := len(text)
	for i < n {
		c := text[i]
		if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
			i++
			continue
		}
		if c == ';' {
			for i < n && text[i] != '\n' {
				i++
			}
			continue
		}
		if c == '(' || c == ')' {
			tokens = append(tokens, string(c))
			i++
			continue
		}
		if c == '"' {
			start := i
			i++
			for i < n && text[i] != '"' {
				if text[i] == '\\' && i+1 < n {
					i += 2
					continue
				}
				i++
			}
			if i >= n {
				return nil, fmt.Errorf("auto/smt: unterminated string literal")
			}
			i++
			tokens = append(tokens, text[start:i])
			continue
		}
		if c == '|' {
			start := i
			i++
			for i < n && text[i] != '|' {
				i++
			}
			if i >= n {
				return nil, fmt.Errorf("auto/smt: unterminated quoted symbol")
			}
			i++
			tokens = append(tokens, text[start:i])
			continue
		}
		start := i
		for i < n && text[i] != ' ' && text[i] != '\t' && text[i] != '\r' && text[i] != '\n' && text[i] != '(' && text[i] != ')' && text[i] != ';' {
			i++
		}
		tokens = append(tokens, text[start:i])
	}

	pos := 0
	var parseOne func() (SExpr, error)
	parseOne = func() (SExpr, error) {
		if pos >= len(tokens) {
			return SExpr{}, fmt.Errorf("auto/smt: unexpected EOF in S-expression")
		}
		tok := tokens[pos]
		pos++
		if tok == ")" {
			return SExpr{}, fmt.Errorf("auto/smt: unexpected ')'")
		}
		if tok != "(" {
			return SExpr{Atom: tok}, nil
		}
		var list []SExpr
		for {
			if pos >= len(tokens) {
				return SExpr{}, fmt.Errorf("auto/smt: unclosed '(' in S-expression")
			}
			if tokens[pos] == ")" {
				pos++
				return SExpr{List: list, IsList: true}, nil
			}
			elem, err := parseOne()
			if err != nil {
				return SExpr{}, err
			}
			list = append(list, elem)
		}
	}

	var out []SExpr
	for pos < len(tokens) {
		expr, err := parseOne()
		if err != nil {
			return nil, err
		}
		out = append(out, expr)
	}
	return out, nil
}

// AletheStep represents a single parsed Alethe/LFSC proof step.
type AletheStep struct {
	Kind     string   // "assume" or "step"
	ID       string   // step identifier (e.g. "h0", "t1")
	Rule     string   // "assume", "refl", "symm", "trans", "cong", "resolution", "th_resolution", "la_generic", "farkas"
	Clause   []SExpr  // formulas inside (cl ...) or single formula
	Premises []string // referenced step IDs from :premises (...)
	Args     []SExpr  // rule arguments from :args (...)
}

// AletheProof is a parsed sequence of untrusted external solver proof steps.
type AletheProof struct {
	Steps []AletheStep
}

var supportedAletheRules = map[string]bool{
	"assume":        true,
	"refl":          true,
	"symm":          true,
	"trans":         true,
	"cong":          true,
	"resolution":    true,
	"th_resolution": true,
	"la_generic":    true,
	"farkas":        true,
}

// ParseAletheProof parses an Alethe/LFSC proof script into structured steps.
// It tolerates an optional leading `unsat` atom or `(unsat ...)` wrapper.
func ParseAletheProof(text string) (*AletheProof, error) {
	exprs, err := ParseSExprs(text)
	if err != nil {
		return nil, err
	}
	if len(exprs) == 0 {
		return nil, fmt.Errorf("auto/smt: empty proof")
	}

	// Unwrap leading "unsat" status atom or "(unsat <steps...>)" / "(proof <steps...>)".
	if !exprs[0].IsList && exprs[0].Atom == "unsat" {
		exprs = exprs[1:]
	}
	if len(exprs) == 1 && exprs[0].IsList && len(exprs[0].List) > 0 && !exprs[0].List[0].IsList {
		head := exprs[0].List[0].Atom
		if head == "unsat" || head == "proof" {
			exprs = exprs[0].List[1:]
		}
	}
	if len(exprs) == 0 {
		return nil, fmt.Errorf("auto/smt: proof contains no steps")
	}

	steps := make([]AletheStep, 0, len(exprs))
	seenIDs := make(map[string]bool, len(exprs))
	for idx, ex := range exprs {
		if !ex.IsList || len(ex.List) < 3 || ex.List[0].IsList {
			return nil, fmt.Errorf("auto/smt: malformed proof step %d: %s", idx, ex.String())
		}
		kind := ex.List[0].Atom
		if ex.List[1].IsList {
			return nil, fmt.Errorf("auto/smt: step %d has non-atom id: %s", idx, ex.List[1].String())
		}
		id := ex.List[1].Atom
		if seenIDs[id] {
			return nil, fmt.Errorf("auto/smt: duplicate proof step id %q", id)
		}
		seenIDs[id] = true

		switch kind {
		case "assume":
			if len(ex.List) != 3 {
				return nil, fmt.Errorf("auto/smt: assume step %q expects 3 elements, got %d", id, len(ex.List))
			}
			steps = append(steps, AletheStep{
				Kind:   "assume",
				ID:     id,
				Rule:   "assume",
				Clause: extractClauseExprs(ex.List[2]),
			})

		case "step":
			if len(ex.List) < 5 {
				return nil, fmt.Errorf("auto/smt: step %q too short: %s", id, ex.String())
			}
			st := AletheStep{
				Kind:   "step",
				ID:     id,
				Clause: extractClauseExprs(ex.List[2]),
			}
			for j := 3; j < len(ex.List); j += 2 {
				if ex.List[j].IsList || j+1 >= len(ex.List) {
					return nil, fmt.Errorf("auto/smt: step %q malformed keyword attribute at index %d", id, j)
				}
				kw := ex.List[j].Atom
				val := ex.List[j+1]
				switch kw {
				case ":rule":
					if val.IsList {
						return nil, fmt.Errorf("auto/smt: step %q :rule must be an atom", id)
					}
					st.Rule = val.Atom
				case ":premises":
					if !val.IsList {
						return nil, fmt.Errorf("auto/smt: step %q :premises must be a list", id)
					}
					for _, p := range val.List {
						if p.IsList {
							return nil, fmt.Errorf("auto/smt: step %q premise must be an atom", id)
						}
						st.Premises = append(st.Premises, p.Atom)
					}
				case ":args":
					if !val.IsList {
						return nil, fmt.Errorf("auto/smt: step %q :args must be a list", id)
					}
					st.Args = append(st.Args, val.List...)
				default:
					return nil, fmt.Errorf("auto/smt: step %q unsupported attribute %q", id, kw)
				}
			}
			if st.Rule == "" {
				return nil, fmt.Errorf("auto/smt: step %q missing :rule", id)
			}
			if !supportedAletheRules[st.Rule] {
				return nil, fmt.Errorf("auto/smt: step %q uses unsupported rule %q", id, st.Rule)
			}
			steps = append(steps, st)

		default:
			return nil, fmt.Errorf("auto/smt: unsupported proof command %q", kind)
		}
	}
	return &AletheProof{Steps: steps}, nil
}

func extractClauseExprs(ex SExpr) []SExpr {
	if ex.IsList && len(ex.List) >= 1 && !ex.List[0].IsList && ex.List[0].Atom == "cl" {
		return ex.List[1:]
	}
	return []SExpr{ex}
}

// -----------------------------------------------------------------------------
// Strictly Untrusted Alethe Proof Replayer -> Kernel-Checked DTT Proof Terms
// -----------------------------------------------------------------------------

// ReplayAletheProof parses an untrusted external solver's Alethe/LFSC proof
// text, validates every step against query, replays it into a DTT proof term
// using our pure-Go proof builders (dtt_emit.go / cc.go / sat.go / lia.go),
// and verifies the resulting closed DTT proof term directly via env.Prove.
//
// Any bogus, forged, incomplete, or unsound proof is rejected with a clear
// error and NEVER accepted.
func ReplayAletheProof(env *kernel.Env, query SMTQuery, proofText string) (kernel.Term, error) {
	if env == nil {
		return nil, fmt.Errorf("auto/smt: nil kernel environment")
	}
	proof, err := ParseAletheProof(proofText)
	if err != nil {
		return nil, err
	}
	switch query.Kind {
	case SMTKindEUF:
		return replayEUFProof(env, query, proof)
	case SMTKindSAT:
		return replaySATProof(env, query, proof)
	case SMTKindLIA:
		return replayLIAProof(env, query, proof)
	default:
		return nil, fmt.Errorf("auto/smt: unsupported SMT query kind %q", query.Kind)
	}
}

// --- EUF Replay ---

type eufFact struct {
	lhs   kernel.Term
	rhs   kernel.Term
	ty    kernel.Term
	lvl   kernel.Level
	proof kernel.Term
	isNeg bool // true for (not (= goalLHS goalRHS))
}

func replayEUFProof(env *kernel.Env, query SMTQuery, proof *AletheProof) (kernel.Term, error) {
	if query.CC == nil {
		return nil, fmt.Errorf("auto/smt/euf: missing CCGoal")
	}
	g := query.CC
	defaultLvl := g.Level
	if defaultLvl == nil {
		defaultLvl = LevelOne
	}

	// Build symbol -> kernel.Term table from TermBindings and CCGoal subterms.
	symToTerm := make(map[string]kernel.Term, len(query.TermBindings))
	for k, v := range query.TermBindings {
		symToTerm[k] = v
	}
	registerSubterms := func(t kernel.Term) {
		var walk func(cur kernel.Term)
		walk = func(cur kernel.Term) {
			if cur == nil {
				return
			}
			fn, args := AppSpine(cur)
			switch v := fn.(type) {
			case kernel.ConstTerm:
				sym := sanitizeSMTSymbol(v.Name)
				if _, ok := symToTerm[sym]; !ok {
					symToTerm[sym] = v
				}
			case kernel.VarTerm:
				sym := fmt.Sprintf("v%d", v.Index)
				if _, ok := symToTerm[sym]; !ok {
					symToTerm[sym] = v
				}
			}
			for _, a := range args {
				walk(a)
			}
		}
		walk(t)
	}
	for _, p := range g.Premises {
		registerSubterms(p.LHS)
		registerSubterms(p.RHS)
	}
	registerSubterms(g.LHS)
	registerSubterms(g.RHS)

	// Helper to decode an SMT SExpr into a kernel.Term.
	var decodeTerm func(ex SExpr) (kernel.Term, error)
	decodeTerm = func(ex SExpr) (kernel.Term, error) {
		if !ex.IsList {
			t, ok := symToTerm[ex.Atom]
			if !ok {
				return nil, fmt.Errorf("auto/smt/euf: unknown symbol %q", ex.Atom)
			}
			return t, nil
		}
		if len(ex.List) == 0 {
			return nil, fmt.Errorf("auto/smt/euf: empty term list")
		}
		head, err := decodeTerm(ex.List[0])
		if err != nil {
			return nil, err
		}
		cur := head
		for _, argEx := range ex.List[1:] {
			arg, err := decodeTerm(argEx)
			if err != nil {
				return nil, err
			}
			cur = kernel.App(cur, arg)
		}
		return cur, nil
	}

	termTypeAndLevel := func(t kernel.Term) (kernel.Term, kernel.Level) {
		if tt, ok := g.TermTypes[TermKey(t)]; ok {
			lvl := tt.Level
			if lvl == nil {
				lvl = LevelOne
			}
			return tt.Type, lvl
		}
		if tt, ok := g.TermTypes[t.String()]; ok {
			lvl := tt.Level
			if lvl == nil {
				lvl = LevelOne
			}
			return tt.Type, lvl
		}
		return g.Type, defaultLvl
	}

	// Helper to parse (= lhs rhs) or (not (= lhs rhs)).
	parseEqExpr := func(ex SExpr) (lhs, rhs kernel.Term, isNeg bool, err error) {
		if ex.IsList && len(ex.List) == 2 && !ex.List[0].IsList && ex.List[0].Atom == "not" {
			l, r, neg, e := func() (kernel.Term, kernel.Term, bool, error) {
				inner := ex.List[1]
				if !inner.IsList || len(inner.List) != 3 || inner.List[0].IsList || inner.List[0].Atom != "=" {
					return nil, nil, false, fmt.Errorf("auto/smt/euf: expected (not (= a b)), got %s", ex.String())
				}
				l, e1 := decodeTerm(inner.List[1])
				if e1 != nil {
					return nil, nil, false, e1
				}
				r, e2 := decodeTerm(inner.List[2])
				if e2 != nil {
					return nil, nil, false, e2
				}
				return l, r, true, nil
			}()
			return l, r, neg, e
		}
		if !ex.IsList || len(ex.List) != 3 || ex.List[0].IsList || ex.List[0].Atom != "=" {
			return nil, nil, false, fmt.Errorf("auto/smt/euf: expected (= a b), got %s", ex.String())
		}
		lhs, err = decodeTerm(ex.List[1])
		if err != nil {
			return nil, nil, false, err
		}
		rhs, err = decodeTerm(ex.List[2])
		if err != nil {
			return nil, nil, false, err
		}
		return lhs, rhs, false, nil
	}

	derived := make(map[string]eufFact, len(proof.Steps))
	var goalProof kernel.Term

	for _, st := range proof.Steps {
		switch st.Rule {
		case "assume":
			if len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/euf: assume %q must have 1 formula", st.ID)
			}
			lhs, rhs, isNeg, err := parseEqExpr(st.Clause[0])
			if err != nil {
				return nil, fmt.Errorf("auto/smt/euf: assume %q: %w", st.ID, err)
			}
			if isNeg {
				if !kernel.TermsAlphaEq(lhs, g.LHS) || !kernel.TermsAlphaEq(rhs, g.RHS) {
					return nil, fmt.Errorf("auto/smt/euf: assume %q negated equality does not match goal", st.ID)
				}
				derived[st.ID] = eufFact{lhs: lhs, rhs: rhs, isNeg: true}
				continue
			}
			// Must match an explicit premise in g.Premises.
			var matched *EqPremise
			for i := range g.Premises {
				p := &g.Premises[i]
				if kernel.TermsAlphaEq(p.LHS, lhs) && kernel.TermsAlphaEq(p.RHS, rhs) {
					matched = p
					break
				}
			}
			if matched == nil {
				return nil, fmt.Errorf("auto/smt/euf: assume %q claims unverified premise %s", st.ID, st.Clause[0].String())
			}
			ty := matched.Type
			if ty == nil {
				ty = g.Type
			}
			lvl := matched.Level
			if lvl == nil {
				lvl = defaultLvl
			}
			derived[st.ID] = eufFact{lhs: matched.LHS, rhs: matched.RHS, ty: ty, lvl: lvl, proof: matched.Proof}

		case "refl":
			if len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/euf: refl %q must have 1 formula", st.ID)
			}
			lhs, rhs, isNeg, err := parseEqExpr(st.Clause[0])
			if err != nil || isNeg {
				return nil, fmt.Errorf("auto/smt/euf: refl %q must be a positive equality", st.ID)
			}
			if !kernel.TermsAlphaEq(lhs, rhs) {
				return nil, fmt.Errorf("auto/smt/euf: forged refl %q: %s != %s", st.ID, lhs, rhs)
			}
			ty, lvl := termTypeAndLevel(lhs)
			derived[st.ID] = eufFact{lhs: lhs, rhs: rhs, ty: ty, lvl: lvl, proof: MkEqRefl(lvl, ty, lhs)}

		case "symm":
			if len(st.Premises) != 1 || len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/euf: symm %q requires 1 premise and 1 conclusion", st.ID)
			}
			prem, ok := derived[st.Premises[0]]
			if !ok || prem.isNeg {
				return nil, fmt.Errorf("auto/smt/euf: symm %q references unknown or negated premise %q", st.ID, st.Premises[0])
			}
			lhs, rhs, isNeg, err := parseEqExpr(st.Clause[0])
			if err != nil || isNeg {
				return nil, fmt.Errorf("auto/smt/euf: symm %q conclusion must be positive equality", st.ID)
			}
			if !kernel.TermsAlphaEq(lhs, prem.rhs) || !kernel.TermsAlphaEq(rhs, prem.lhs) {
				return nil, fmt.Errorf("auto/smt/euf: forged symm %q: conclusion does not swap premise endpoints", st.ID)
			}
			pf := MkEqSymm(prem.lvl, prem.ty, prem.lhs, prem.rhs, prem.proof)
			derived[st.ID] = eufFact{lhs: lhs, rhs: rhs, ty: prem.ty, lvl: prem.lvl, proof: pf}

		case "trans":
			if len(st.Premises) < 2 || len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/euf: trans %q requires >= 2 premises and 1 conclusion", st.ID)
			}
			lhs, rhs, isNeg, err := parseEqExpr(st.Clause[0])
			if err != nil || isNeg {
				return nil, fmt.Errorf("auto/smt/euf: trans %q conclusion must be positive equality", st.ID)
			}
			first, ok := derived[st.Premises[0]]
			if !ok || first.isNeg {
				return nil, fmt.Errorf("auto/smt/euf: trans %q unknown premise %q", st.ID, st.Premises[0])
			}
			curLHS, curRHS, curProof := first.lhs, first.rhs, first.proof
			curTy, curLvl := first.ty, first.lvl
			for _, pid := range st.Premises[1:] {
				next, ok := derived[pid]
				if !ok || next.isNeg {
					return nil, fmt.Errorf("auto/smt/euf: trans %q unknown premise %q", st.ID, pid)
				}
				if !kernel.TermsAlphaEq(curRHS, next.lhs) {
					return nil, fmt.Errorf("auto/smt/euf: forged trans %q: broken chain %s != %s", st.ID, curRHS, next.lhs)
				}
				curProof = MkEqTrans(curLvl, curTy, curLHS, curRHS, next.rhs, curProof, next.proof)
				curRHS = next.rhs
			}
			if !kernel.TermsAlphaEq(curLHS, lhs) || !kernel.TermsAlphaEq(curRHS, rhs) {
				return nil, fmt.Errorf("auto/smt/euf: forged trans %q: endpoints do not match conclusion", st.ID)
			}
			derived[st.ID] = eufFact{lhs: lhs, rhs: rhs, ty: curTy, lvl: curLvl, proof: curProof}

		case "cong":
			if len(st.Premises) < 1 || len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/euf: cong %q requires >= 1 premise and 1 conclusion", st.ID)
			}
			lhs, rhs, isNeg, err := parseEqExpr(st.Clause[0])
			if err != nil || isNeg {
				return nil, fmt.Errorf("auto/smt/euf: cong %q conclusion must be positive equality", st.ID)
			}
			// Verify strictly using ONLY the stated premises of this cong step.
			stepPremises := make([]EqPremise, 0, len(st.Premises))
			for _, pid := range st.Premises {
				p, ok := derived[pid]
				if !ok || p.isNeg {
					return nil, fmt.Errorf("auto/smt/euf: cong %q unknown premise %q", st.ID, pid)
				}
				stepPremises = append(stepPremises, EqPremise{
					Name:  pid,
					Type:  p.ty,
					Level: p.lvl,
					LHS:   p.lhs,
					RHS:   p.rhs,
					Proof: p.proof,
				})
			}
			// Verify both sides are applications with matching heads (or head equality).
			lFn, lArgs := AppSpine(lhs)
			rFn, rArgs := AppSpine(rhs)
			if len(lArgs) == 0 || len(lArgs) != len(rArgs) {
				return nil, fmt.Errorf("auto/smt/euf: forged cong %q: arity mismatch", st.ID)
			}
			if !kernel.TermsAlphaEq(lFn, rFn) {
				// Must have a premise proving lFn = rFn.
				foundHead := false
				for _, sp := range stepPremises {
					if kernel.TermsAlphaEq(sp.LHS, lFn) && kernel.TermsAlphaEq(sp.RHS, rFn) {
						foundHead = true
						break
					}
				}
				if !foundHead {
					return nil, fmt.Errorf("auto/smt/euf: forged cong %q: function head mismatch", st.ID)
				}
			}
			ty, lvl := termTypeAndLevel(lhs)
			pf, err := ProveCC(env, CCGoal{
				Type:      ty,
				Level:     lvl,
				Premises:  stepPremises,
				LHS:       lhs,
				RHS:       rhs,
				TermTypes: g.TermTypes,
			})
			if err != nil {
				return nil, fmt.Errorf("auto/smt/euf: forged cong %q: %w", st.ID, err)
			}
			derived[st.ID] = eufFact{lhs: lhs, rhs: rhs, ty: ty, lvl: lvl, proof: pf}

		case "resolution", "th_resolution":
			// Allow concluding (cl) by resolving (= goalLHS goalRHS) with (not (= goalLHS goalRHS)).
			if len(st.Clause) != 0 || len(st.Premises) != 2 {
				return nil, fmt.Errorf("auto/smt/euf: resolution %q must resolve 2 premises to empty clause", st.ID)
			}
			p0, ok0 := derived[st.Premises[0]]
			p1, ok1 := derived[st.Premises[1]]
			if !ok0 || !ok1 {
				return nil, fmt.Errorf("auto/smt/euf: resolution %q references unknown premise", st.ID)
			}
			var pos, neg eufFact
			switch {
			case !p0.isNeg && p1.isNeg:
				pos, neg = p0, p1
			case p0.isNeg && !p1.isNeg:
				pos, neg = p1, p0
			default:
				return nil, fmt.Errorf("auto/smt/euf: resolution %q requires one positive and one negated equality", st.ID)
			}
			if !kernel.TermsAlphaEq(pos.lhs, neg.lhs) || !kernel.TermsAlphaEq(pos.rhs, neg.rhs) {
				return nil, fmt.Errorf("auto/smt/euf: forged resolution %q: equalities do not match", st.ID)
			}
			goalProof = pos.proof

		default:
			return nil, fmt.Errorf("auto/smt/euf: unsupported rule %q in EUF proof", st.Rule)
		}

		if f, ok := derived[st.ID]; ok && !f.isNeg {
			if kernel.TermsAlphaEq(f.lhs, g.LHS) && kernel.TermsAlphaEq(f.rhs, g.RHS) {
				goalProof = f.proof
			}
		}
	}

	if goalProof == nil {
		return nil, fmt.Errorf("auto/smt/euf: proof did not derive target equality %s = %s", g.LHS, g.RHS)
	}

	// If the goal and proof are closed (no free de Bruijn variables), verify
	// immediately via env.Prove.
	goalProp := MkEq(defaultLvl, g.Type, g.LHS, g.RHS)
	if !termHasFreeVar(goalProp, 0) && !termHasFreeVar(goalProof, 0) {
		if _, err := env.Clone().Prove("_auto_smt_euf", goalProp, goalProof); err != nil {
			return nil, fmt.Errorf("auto/smt/euf: kernel rejected replayed proof: %w", err)
		}
	}
	return goalProof, nil
}

func termHasFreeVar(t kernel.Term, depth int) bool {
	switch v := t.(type) {
	case nil, kernel.SortTerm, kernel.ConstTerm:
		return false
	case kernel.VarTerm:
		return v.Index >= depth
	case kernel.AppTerm:
		return termHasFreeVar(v.Fn, depth) || termHasFreeVar(v.Arg, depth)
	case kernel.LamTerm:
		return termHasFreeVar(v.Type, depth) || termHasFreeVar(v.Body, depth+1)
	case kernel.PiTerm:
		return termHasFreeVar(v.Type, depth) || termHasFreeVar(v.Body, depth+1)
	case kernel.LetTerm:
		return termHasFreeVar(v.Type, depth) || termHasFreeVar(v.Val, depth) || termHasFreeVar(v.Body, depth+1)
	default:
		return false
	}
}

// --- SAT Resolution Replay ---

func replaySATProof(env *kernel.Env, query SMTQuery, proof *AletheProof) (kernel.Term, error) {
	if query.CNF == nil {
		return nil, fmt.Errorf("auto/smt/sat: missing CNFGoal")
	}
	g := query.CNF
	names := satAtomNames(query)
	nameToVar := make(map[string]int, len(names))
	for i, name := range names {
		nameToVar[name] = i + 1
	}

	parseLit := func(ex SExpr) (int, error) {
		if !ex.IsList {
			if ex.Atom == "false" {
				return 0, nil
			}
			v, ok := nameToVar[ex.Atom]
			if !ok {
				return 0, fmt.Errorf("auto/smt/sat: unknown propositional atom %q", ex.Atom)
			}
			return v, nil
		}
		if len(ex.List) == 2 && !ex.List[0].IsList && ex.List[0].Atom == "not" && !ex.List[1].IsList {
			v, ok := nameToVar[ex.List[1].Atom]
			if !ok {
				return 0, fmt.Errorf("auto/smt/sat: unknown negated atom %q", ex.List[1].Atom)
			}
			return -v, nil
		}
		return 0, fmt.Errorf("auto/smt/sat: malformed literal %s", ex.String())
	}

	parseClause := func(clauseExprs []SExpr) ([]int, error) {
		var flat []SExpr
		if len(clauseExprs) == 1 && clauseExprs[0].IsList && len(clauseExprs[0].List) >= 1 && !clauseExprs[0].List[0].IsList && clauseExprs[0].List[0].Atom == "or" {
			flat = clauseExprs[0].List[1:]
		} else {
			flat = clauseExprs
		}
		var lits []int
		for _, ex := range flat {
			lit, err := parseLit(ex)
			if err != nil {
				return nil, err
			}
			if lit != 0 {
				lits = append(lits, lit)
			}
		}
		return canonClauseLits(lits), nil
	}

	// Index input clauses by canonical literal signature.
	inputBySig := make(map[string]int, len(g.Clauses))
	for idx, cl := range g.Clauses {
		sig := clauseSig(canonClauseLits(cl))
		if _, exists := inputBySig[sig]; !exists {
			inputBySig[sig] = idx
		}
	}

	trace := &ResolutionTrace{
		NumVars:       len(g.Atoms),
		InputClauses:  g.Clauses,
		EmptyClauseID: -1,
	}
	nextID := len(g.Clauses)

	stepToClauseID := make(map[string]int, len(proof.Steps))
	clauseLitsByID := make(map[int][]int, len(g.Clauses)+len(proof.Steps))
	for idx, cl := range g.Clauses {
		clauseLitsByID[idx] = canonClauseLits(cl)
	}

	for _, st := range proof.Steps {
		claimed, err := parseClause(st.Clause)
		if err != nil {
			return nil, fmt.Errorf("auto/smt/sat: step %q: %w", st.ID, err)
		}
		switch st.Rule {
		case "assume":
			sig := clauseSig(claimed)
			inID, ok := inputBySig[sig]
			if !ok {
				return nil, fmt.Errorf("auto/smt/sat: assume %q claims clause %v not in input CNF", st.ID, claimed)
			}
			stepToClauseID[st.ID] = inID

		case "resolution", "th_resolution":
			if len(st.Premises) < 2 {
				return nil, fmt.Errorf("auto/smt/sat: resolution %q requires >= 2 premises", st.ID)
			}
			curID, ok := stepToClauseID[st.Premises[0]]
			if !ok {
				return nil, fmt.Errorf("auto/smt/sat: resolution %q unknown premise %q", st.ID, st.Premises[0])
			}
			curLits := clauseLitsByID[curID]
			for _, pid := range st.Premises[1:] {
				rhsID, ok := stepToClauseID[pid]
				if !ok {
					return nil, fmt.Errorf("auto/smt/sat: resolution %q unknown premise %q", st.ID, pid)
				}
				rhsLits := clauseLitsByID[rhsID]
				pivot, resolvent, err := binaryResolve(curLits, rhsLits)
				if err != nil {
					return nil, fmt.Errorf("auto/smt/sat: forged resolution %q: %w", st.ID, err)
				}
				resID := nextID
				nextID++
				trace.Steps = append(trace.Steps, ResolutionStep{
					ClauseID: resID,
					Left:     curID,
					Right:    rhsID,
					Pivot:    pivot,
					Lits:     resolvent,
				})
				clauseLitsByID[resID] = resolvent
				curID = resID
				curLits = resolvent
			}
			if clauseSig(curLits) != clauseSig(claimed) {
				return nil, fmt.Errorf("auto/smt/sat: forged resolution %q: derived %v but claimed %v", st.ID, curLits, claimed)
			}
			stepToClauseID[st.ID] = curID
			if len(curLits) == 0 {
				trace.EmptyClauseID = curID
			}

		default:
			return nil, fmt.Errorf("auto/smt/sat: unsupported rule %q in SAT proof", st.Rule)
		}
	}

	if trace.EmptyClauseID < 0 {
		return nil, fmt.Errorf("auto/smt/sat: proof did not derive the empty clause")
	}

	pf, err := CompileResolutionProof(*g, trace)
	if err != nil {
		return nil, fmt.Errorf("auto/smt/sat: compile resolution proof: %w", err)
	}
	prop := CNFGoalProp(*g)
	if !termHasFreeVar(prop, 0) && !termHasFreeVar(pf, 0) {
		if _, err := env.Clone().Prove("_auto_smt_sat", prop, pf); err != nil {
			return nil, fmt.Errorf("auto/smt/sat: kernel rejected replayed resolution proof: %w", err)
		}
	}
	return pf, nil
}

func canonClauseLits(lits []int) []int {
	if len(lits) == 0 {
		return nil
	}
	cp := slices.Clone(lits)
	sort.Ints(cp)
	out := cp[:0]
	for _, l := range cp {
		if len(out) == 0 || out[len(out)-1] != l {
			out = append(out, l)
		}
	}
	return out
}

func clauseSig(lits []int) string {
	if len(lits) == 0 {
		return ""
	}
	parts := make([]string, len(lits))
	for i, l := range lits {
		parts[i] = strconv.Itoa(l)
	}
	return strings.Join(parts, ",")
}

func binaryResolve(left, right []int) (pivot int, resolvent []int, err error) {
	rightSet := make(map[int]bool, len(right))
	for _, l := range right {
		rightSet[l] = true
	}
	pivots := make([]int, 0, 1)
	for _, l := range left {
		if rightSet[-l] {
			v := absInt(l)
			if !slices.Contains(pivots, v) {
				pivots = append(pivots, v)
			}
		}
	}
	if len(pivots) == 0 {
		return 0, nil, fmt.Errorf("no complementary pivot between %v and %v", left, right)
	}
	if len(pivots) > 1 {
		return 0, nil, fmt.Errorf("multiple complementary pivots %v between %v and %v", pivots, left, right)
	}
	pivot = pivots[0]
	var out []int
	for _, l := range left {
		if absInt(l) != pivot {
			out = append(out, l)
		}
	}
	for _, l := range right {
		if absInt(l) != pivot {
			out = append(out, l)
		}
	}
	return pivot, canonClauseLits(out), nil
}

// --- LIA Farkas Replay ---

func replayLIAProof(env *kernel.Env, query SMTQuery, proof *AletheProof) (kernel.Term, error) {
	if err := EnsureNatLIALemmasInEnv(env); err != nil {
		return nil, err
	}

	// Build full inequality list: premises followed by optional negated goal.
	allIneqs := make([]NatIneq, 0, len(query.LIAPremises)+1)
	allIneqs = append(allIneqs, query.LIAPremises...)
	hasGoal := query.LIAGoal != nil
	if hasGoal {
		negGoal := NatIneq{
			LHS:    query.LIAGoal.RHS,
			RHS:    query.LIAGoal.LHS,
			Strict: !query.LIAGoal.Strict,
		}
		allIneqs = append(allIneqs, negGoal)
	}

	// Index canonical SMT renderings of each inequality so `assume` steps can be
	// strictly matched against query.LIAPremises / negated LIAGoal.
	ineqSig := func(in NatIneq) string {
		return renderSMTNatIneq(in)
	}
	sigToIdx := make(map[string]int, len(allIneqs))
	for i, in := range allIneqs {
		sigToIdx[ineqSig(in)] = i
	}
	// Also allow `(not (<= a b))` or `(not (< a b))` to match the negated goal.
	negGoalNotSig := ""
	if hasGoal {
		negGoalNotSig = fmt.Sprintf("(not %s)", renderSMTNatIneq(*query.LIAGoal))
	}

	assumeIdx := make(map[string]int, len(proof.Steps))
	var farkasMults []int

	for _, st := range proof.Steps {
		switch st.Rule {
		case "assume":
			if len(st.Clause) != 1 {
				return nil, fmt.Errorf("auto/smt/lia: assume %q must have 1 formula", st.ID)
			}
			s := st.Clause[0].String()
			if idx, ok := sigToIdx[s]; ok {
				assumeIdx[st.ID] = idx
			} else if hasGoal && s == negGoalNotSig {
				assumeIdx[st.ID] = len(query.LIAPremises)
			} else {
				return nil, fmt.Errorf("auto/smt/lia: assume %q claims unverified inequality %s", st.ID, s)
			}

		case "la_generic", "farkas":
			if len(st.Premises) == 0 {
				return nil, fmt.Errorf("auto/smt/lia: %s step %q has no premises", st.Rule, st.ID)
			}
			if len(st.Args) != len(st.Premises) {
				return nil, fmt.Errorf("auto/smt/lia: %s step %q has %d multipliers for %d premises", st.Rule, st.ID, len(st.Args), len(st.Premises))
			}
			mults := make([]int, len(allIneqs))
			anyPos := false
			for j, pid := range st.Premises {
				idx, ok := assumeIdx[pid]
				if !ok {
					return nil, fmt.Errorf("auto/smt/lia: %s step %q references unknown premise %q", st.Rule, st.ID, pid)
				}
				if st.Args[j].IsList {
					return nil, fmt.Errorf("auto/smt/lia: %s step %q multiplier %d must be an integer atom", st.Rule, st.ID, j)
				}
				c, err := strconv.Atoi(st.Args[j].Atom)
				if err != nil || c < 0 {
					return nil, fmt.Errorf("auto/smt/lia: %s step %q invalid non-negative multiplier %q", st.Rule, st.ID, st.Args[j].Atom)
				}
				mults[idx] += c
				if c > 0 {
					anyPos = true
				}
			}
			if !anyPos {
				return nil, fmt.Errorf("auto/smt/lia: %s step %q has all-zero Farkas multipliers", st.Rule, st.ID)
			}
			if err := verifyFarkasMultipliers(query.LIAVars, allIneqs, mults); err != nil {
				return nil, fmt.Errorf("auto/smt/lia: forged %s step %q: %w", st.Rule, st.ID, err)
			}
			farkasMults = mults

		default:
			return nil, fmt.Errorf("auto/smt/lia: unsupported rule %q in LIA proof", st.Rule)
		}
	}

	if farkasMults == nil {
		return nil, fmt.Errorf("auto/smt/lia: proof did not contain a valid la_generic/farkas step")
	}

	// Compile the verified Farkas multipliers directly into a zero-axiom DTT
	// proof term using lia.go's proof builders and check with env.Prove.
	if !hasGoal {
		_, varTerms, varKeyToIdx, hyps := buildLIABinders(query.LIAVars, query.LIAPremises)
		sumL, sumR, hSum := scaleAndSumHyps(hyps, farkasMults)
		bodyProof, err := proveLeRefutation(sumL, sumR, hSum, varTerms, varKeyToIdx)
		if err != nil {
			return nil, fmt.Errorf("auto/smt/lia: compile refutation proof: %w", err)
		}
		prop, pf := wrapLIATelescope(query.LIAVars, query.LIAPremises, MkFalse(), bodyProof)
		if _, err := env.Clone().Prove("_auto_smt_lia_refute", prop, pf); err != nil {
			return nil, fmt.Errorf("auto/smt/lia: kernel rejected replayed refutation proof: %w", err)
		}
		return pf, nil
	}

	goal := *query.LIAGoal
	varMap, varTerms, varKeyToIdx, hyps := buildLIABinders(query.LIAVars, query.LIAPremises)
	goalProp := EncodeNatIneq(goal, varMap)
	goalL := EncodeLinearExpr(goal.LHS, varMap)
	goalR := EncodeLinearExpr(goal.RHS, varMap)
	if goal.Strict {
		goalL = kernel.App(kernel.Const(opsem.NatSucc), goalL)
	}

	m := len(query.LIAPremises)
	premMults := farkasMults[:m]
	goalMult := farkasMults[m]

	var bodyProof kernel.Term
	var err error
	switch {
	case goalMult == 0:
		sumL, sumR, hSum := scaleAndSumHyps(hyps, premMults)
		hFalse, err := proveLeRefutation(sumL, sumR, hSum, varTerms, varKeyToIdx)
		if err != nil {
			return nil, fmt.Errorf("auto/smt/lia: compile ex-falso proof: %w", err)
		}
		bodyProof = MkFalseRec(LevelZero, goalProp, hFalse)

	case goalMult == 1:
		premL, premR, hPrem := scaleAndSumHyps(hyps, premMults)
		bodyProof, err = proveLeDirect(premL, premR, hPrem, goalL, goalR, varTerms, varKeyToIdx)
		if err != nil {
			return nil, fmt.Errorf("auto/smt/lia: compile direct LIA proof: %w", err)
		}

	default:
		succGoalR := kernel.App(kernel.Const(opsem.NatSucc), goalR)
		leGoal := Apps(kernel.Const(opsem.NatLe), goalL, goalR)
		leNeg := Apps(kernel.Const(opsem.NatLe), succGoalR, goalL)

		shiftedVarTerms := make([]kernel.Term, len(varTerms))
		shiftedVarKeyToIdx := make(map[string]int, len(varTerms))
		for i, vt := range varTerms {
			sv := Shift(vt, 1, 0)
			shiftedVarTerms[i] = sv
			shiftedVarKeyToIdx[TermKey(sv)] = i
		}
		shiftedHyps := make([]natIneqHyp, m+1)
		for j, h := range hyps {
			shiftedHyps[j] = natIneqHyp{
				lhs:   Shift(h.lhs, 1, 0),
				rhs:   Shift(h.rhs, 1, 0),
				proof: Shift(h.proof, 1, 0),
			}
		}
		shiftedHyps[m] = natIneqHyp{
			lhs:   Shift(succGoalR, 1, 0),
			rhs:   Shift(goalL, 1, 0),
			proof: kernel.Var(0),
		}
		sumL, sumR, hSum := scaleAndSumHyps(shiftedHyps, farkasMults)
		hFalse, err := proveLeRefutation(sumL, sumR, hSum, shiftedVarTerms, shiftedVarKeyToIdx)
		if err != nil {
			return nil, fmt.Errorf("auto/smt/lia: compile scaled LIA refutation: %w", err)
		}
		onLeft := kernel.Lam("hg", leGoal, kernel.Var(0))
		onRight := kernel.Lam("hneg", leNeg, MkFalseRec(LevelZero, Shift(leGoal, 1, 0), hFalse))
		bodyProof = MkOrRec(leGoal, leNeg, leGoal, onLeft, onRight, Apps(kernel.Const(autoNatLeDec), goalL, goalR))
	}

	prop, pf := wrapLIATelescope(query.LIAVars, query.LIAPremises, goalProp, bodyProof)
	if _, err := env.Clone().Prove("_auto_smt_lia_goal", prop, pf); err != nil {
		return nil, fmt.Errorf("auto/smt/lia: kernel rejected replayed LIA proof: %w", err)
	}
	return pf, nil
}

// verifyFarkasMultipliers checks that the non-negative integer multipliers
// actually combine allIneqs into a contradiction over Nat (where each variable
// satisfies v >= 0):
//
//	sum_i c_i * (LHS_i + strict_i) <= sum_i c_i * RHS_i
//
// is contradictory over Nat iff for every variable v, lhsCoeff[v] >= rhsCoeff[v]
// and lhsConst > rhsConst.
func verifyFarkasMultipliers(vars []string, ineqs []NatIneq, mults []int) error {
	lhsCoeff := make(map[string]int, len(vars))
	rhsCoeff := make(map[string]int, len(vars))
	lhsConst := 0
	rhsConst := 0
	for i, in := range ineqs {
		c := mults[i]
		if c == 0 {
			continue
		}
		lhsConst += c * in.LHS.Const
		if in.Strict {
			lhsConst += c
		}
		rhsConst += c * in.RHS.Const
		for v, k := range in.LHS.Coeffs {
			lhsCoeff[v] += c * k
		}
		for v, k := range in.RHS.Coeffs {
			rhsCoeff[v] += c * k
		}
	}
	allVars := make(map[string]bool, len(vars))
	for _, v := range vars {
		allVars[v] = true
	}
	for v := range lhsCoeff {
		allVars[v] = true
	}
	for v := range rhsCoeff {
		allVars[v] = true
	}
	for v := range allVars {
		if lhsCoeff[v] < rhsCoeff[v] {
			return fmt.Errorf("variable %q has lhs coeff %d < rhs coeff %d (cannot cancel over Nat)", v, lhsCoeff[v], rhsCoeff[v])
		}
	}
	if lhsConst <= rhsConst {
		return fmt.Errorf("combined constant %d <= %d (not a contradiction)", lhsConst, rhsConst)
	}
	return nil
}

// -----------------------------------------------------------------------------
// External Solver Subprocess Execution (Strictly Untrusted)
// -----------------------------------------------------------------------------

// RunExternalSMT executes an external proof-producing SMT solver binary with
// the emitted SMT-LIB2 script on stdin, parses `(unsat ...)` + proof output,
// and strictly replays the proof through ReplayAletheProof so any invalid or
// forged solver output is rejected.
func RunExternalSMT(ctx context.Context, cmd string, args []string, query SMTQuery) (string, error) {
	proofText, _, err := runAndReplayExternalSMT(ctx, query.Env, cmd, args, query)
	return proofText, err
}

// ProveWithExternalSMT executes an external SMT solver and returns the
// kernel-verified DTT proof term replayed from the solver's proof certificate.
func ProveWithExternalSMT(ctx context.Context, env *kernel.Env, cmd string, args []string, query SMTQuery) (kernel.Term, error) {
	_, pf, err := runAndReplayExternalSMT(ctx, env, cmd, args, query)
	return pf, err
}

func runAndReplayExternalSMT(ctx context.Context, env *kernel.Env, cmd string, args []string, query SMTQuery) (string, kernel.Term, error) {
	if strings.TrimSpace(cmd) == "" {
		return "", nil, fmt.Errorf("auto/smt: empty external SMT command")
	}
	script, err := EmitSMTLIB2(query)
	if err != nil {
		return "", nil, err
	}
	if env == nil {
		var envErr error
		env, envErr = elab.DefaultLogicEnv()
		if envErr != nil {
			return "", nil, fmt.Errorf("auto/smt: default logic env: %w", envErr)
		}
	}

	c := exec.CommandContext(ctx, cmd, args...)
	c.Stdin = strings.NewReader(script)
	var stdout, stderr bytes.Buffer
	c.Stdout = &stdout
	c.Stderr = &stderr
	if err := c.Run(); err != nil {
		return "", nil, fmt.Errorf("auto/smt: external solver %q failed: %w (stderr: %s)", cmd, err, strings.TrimSpace(stderr.String()))
	}

	raw := strings.TrimSpace(stdout.String())
	if raw == "" {
		return "", nil, fmt.Errorf("auto/smt: external solver %q produced empty output", cmd)
	}
	proofText, err := extractUnsatProof(raw)
	if err != nil {
		return "", nil, err
	}
	pf, err := ReplayAletheProof(env, query, proofText)
	if err != nil {
		return "", nil, fmt.Errorf("auto/smt: external solver %q proof rejected: %w", cmd, err)
	}
	return proofText, pf, nil
}

func extractUnsatProof(output string) (string, error) {
	trimmed := strings.TrimSpace(output)
	// Handle first line "unsat" followed by proof, or "(unsat ...)".
	if strings.HasPrefix(trimmed, "sat") || strings.HasPrefix(trimmed, "(sat") {
		return "", fmt.Errorf("auto/smt: solver returned sat (goal not valid)")
	}
	if strings.HasPrefix(trimmed, "unknown") || strings.HasPrefix(trimmed, "(unknown") {
		return "", fmt.Errorf("auto/smt: solver returned unknown")
	}
	if strings.HasPrefix(trimmed, "unsat") {
		rest := strings.TrimSpace(strings.TrimPrefix(trimmed, "unsat"))
		if rest == "" {
			return "", fmt.Errorf("auto/smt: solver returned unsat without a proof certificate (untrusted solver claims are never accepted without replayable proofs)")
		}
		return rest, nil
	}
	if strings.HasPrefix(trimmed, "(unsat") {
		return trimmed, nil
	}
	return "", fmt.Errorf("auto/smt: unexpected solver output (expected unsat + proof): %q", trimmed)
}

func sortedMapKeys(m map[string]kernel.Term) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func sortedIntMapKeys(m map[string]int) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
