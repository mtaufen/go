// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package elab implements the split static specification elaborator and
// kernel-backed certificate checker for cmd/verify.
//
// Per Decision 2A, spec elaboration unfolds VerifyXxx functions and user
// helpers purely statically from lowered Core Go IR (*coreir.Program) with zero
// code generation and zero execution of untrusted Go proof code.
package elab

import (
	"fmt"
	"slices"
	"strings"
	"sync"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/kernel"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/tcb"
)

// RungClass classifies the proof/logic rung required by a specification
// obligation. Higher rungs are never silently downgraded to lower rungs.
type RungClass string

const (
	Rung123Safety     RungClass = "Rung123Safety"
	Rung123KSafety    RungClass = "Rung123KSafety"
	Rung3Liveness     RungClass = "Rung3Liveness"
	Rung3HyperRefines RungClass = "Rung3HyperRefines"
)

func rungRank(c RungClass) int {
	switch c {
	case Rung123Safety:
		return 1
	case Rung123KSafety:
		return 2
	case Rung3Liveness:
		return 3
	case Rung3HyperRefines:
		return 4
	default:
		return 0
	}
}

func promoteClass(cur, next RungClass) RungClass {
	if rungRank(next) > rungRank(cur) {
		return next
	}
	return cur
}

func fairnessRank(f string) int {
	switch f {
	case "StrongFair":
		return 2
	case "WeakFair":
		return 1
	default:
		return 0
	}
}

func strongestFairness(a, b string) string {
	if fairnessRank(b) > fairnessRank(a) {
		return b
	}
	return a
}

// SpecObligation is a single statically elaborated verification obligation.
type SpecObligation struct {
	Name              string
	Class             RungClass
	Fairness          string
	Prop              kernel.Term
	EntryFuncID       int
	ModelEntryFuncID  int
	Declassifications []string
	Assumptions       []tcb.Entry
	RefModels         []tcb.Entry
	Anchors           []coreir.AnchorKey
}

// EmbeddedProgram holds the closed CoreGo.Program term containing both target
// production functions and synthesized VerifyXxx workload entry functions,
// along with per-obligation entry function IDs.
type EmbeddedProgram struct {
	Term          kernel.Term
	EntryFuncIDs  map[string]int
	ModelEntryIDs map[string]int
	FuncIDs       map[string]int
}

// ToSpecMeta projects s into tcb.SpecMeta for manifest construction.
func (s SpecObligation) ToSpecMeta() tcb.SpecMeta {
	return tcb.SpecMeta{
		Name:              s.Name,
		Fairness:          s.Fairness,
		Declassifications: slices.Clone(s.Declassifications),
		Assumptions:       slices.Clone(s.Assumptions),
		RefModels:         slices.Clone(s.RefModels),
	}
}

type envSummary struct {
	concurrent bool
	sequential bool
	fairness   string
	crashable  bool
}

func (e envSummary) merge(other envSummary) envSummary {
	out := e
	if other.sequential {
		out.sequential = true
	}
	if other.concurrent {
		out.concurrent = true
		out.fairness = strongestFairness(out.fairness, other.fairness)
	}
	if other.crashable {
		out.crashable = true
	}
	return out
}

type specCollector struct {
	prog      *coreir.Program
	depVSums  map[string]*tcb.VSum
	contracts map[string]tcb.ContractSummary

	obName            string
	class             RungClass
	kTraces           int
	hasEnv            bool
	env               envSummary
	declassifications []string
	assumptions       []tcb.Entry
	refModels         []tcb.Entry
	anchors           []coreir.AnchorKey
	visited           map[string]bool
	seenDecls         map[string]bool
	seenAssumes       map[tcb.Entry]bool
	seenRefModels     map[tcb.Entry]bool
	seenAnchors       map[coreir.AnchorKey]bool
}

func newSpecCollector(prog *coreir.Program, depVSums map[string]*tcb.VSum, contracts map[string]tcb.ContractSummary, name string) *specCollector {
	return &specCollector{
		prog:          prog,
		depVSums:      depVSums,
		contracts:     contracts,
		obName:        name,
		visited:       make(map[string]bool),
		seenDecls:     make(map[string]bool),
		seenAssumes:   make(map[tcb.Entry]bool),
		seenRefModels: make(map[tcb.Entry]bool),
		seenAnchors:   make(map[coreir.AnchorKey]bool),
	}
}

func (c *specCollector) addDeclass(d string) {
	if d == "" || c.seenDecls[d] {
		return
	}
	c.seenDecls[d] = true
	c.declassifications = append(c.declassifications, d)
}

func (c *specCollector) addAssume(e tcb.Entry) {
	if e.Symbol == "" {
		e.Symbol = c.obName
	}
	if c.seenAssumes[e] {
		return
	}
	c.seenAssumes[e] = true
	c.assumptions = append(c.assumptions, e)
}

func (c *specCollector) addRefModel(e tcb.Entry) {
	if e.Kind == "" {
		e.Kind = tcb.KindRefModel
	}
	if e.Symbol == "" {
		e.Symbol = c.obName
	}
	if c.seenRefModels[e] {
		return
	}
	c.seenRefModels[e] = true
	c.refModels = append(c.refModels, e)
}

func (c *specCollector) addAnchor(a coreir.AnchorKey) {
	if c.seenAnchors[a] {
		return
	}
	c.seenAnchors[a] = true
	c.anchors = append(c.anchors, a)
}

// ElaborateSpecs statically unfolds all VerifyXxx functions and any helper
// functions/closures they call in prog, returning deterministic SpecObligations.
// No Go code is generated or executed.
func ElaborateSpecs(prog *coreir.Program, depVSums map[string]*tcb.VSum) ([]SpecObligation, error) {
	_, specs, err := ElaborateProgram(prog, depVSums)
	return specs, err
}

// ElaborateProgram statically unfolds all VerifyXxx functions, synthesizes
// workload entry functions (lowering r.Assert -> StmtAssert, r.Observe ->
// StmtObserve, unwrapping verify.Declassify while preserving Declassifications,
// stripping r.Requires and compile-time spec annotations), embeds both target
// production code and workload entries into a closed CoreGo.Program term, and
// returns concrete hypothesis-free SpecObligations bound to their entryFuncIds.
func ElaborateProgram(prog *coreir.Program, depVSums map[string]*tcb.VSum) (*EmbeddedProgram, []SpecObligation, error) {
	if prog == nil {
		return nil, nil, fmt.Errorf("elab: nil coreir program")
	}

	contracts := make(map[string]tcb.ContractSummary)
	depKeys := make([]string, 0, len(depVSums))
	for k := range depVSums {
		depKeys = append(depKeys, k)
	}
	slices.Sort(depKeys)
	for _, k := range depKeys {
		dv := depVSums[k]
		if dv == nil {
			continue
		}
		for sym, cs := range dv.Contracts {
			contracts[sym] = cs
		}
	}

	funcKeys := make([]string, 0, len(prog.Funcs))
	for k := range prog.Funcs {
		funcKeys = append(funcKeys, k)
	}
	slices.Sort(funcKeys)

	type pendingObligation struct {
		sc            *specCollector
		kTraces       int
		implEntrySym  string
		modelEntrySym string
	}

	entryFuncs := make(map[string]*coreir.Func)
	keepClosures := make(map[string]bool)
	var pending []pendingObligation

	specClosureSet := collectSpecClosureSet(prog)
	prefix := prog.PkgPath
	if prefix != "" {
		prefix += "."
	}

	for _, k := range funcKeys {
		fn := prog.Funcs[k]
		if !isVerifySpecFunc(fn) {
			continue
		}

		// Collect top-level verification property calls (unfolding local helpers).
		topCalls := collectTopLevelPropCalls(prog, fn, nil, make(map[string]bool))
		if len(topCalls) == 0 {
			// Still elaborate package-level statements (e.g. Assume/RefModel/Declassify).
			sc := newSpecCollector(prog, depVSums, contracts, fn.Name)
			sc.walkFunc(fn, nil)
			if sc.class == "" {
				sc.class = Rung123Safety
			}
			entrySym := prefix + "__verify_entry_" + sanitizeEntryName(fn.Name)
			entryFn, err := synthesizeWorkloadFunc(prog, entrySym, "", specClosureSet, keepClosures, false)
			if err != nil {
				return nil, nil, fmt.Errorf("elab: obligation %q: %w", fn.Name, err)
			}
			entryFuncs[entrySym] = entryFn
			pending = append(pending, pendingObligation{
				sc:           sc,
				kTraces:      sc.kTraces,
				implEntrySym: entrySym,
			})
			continue
		}

		for i, tc := range topCalls {
			name := fn.Name
			if len(topCalls) > 1 {
				name = fmt.Sprintf("%s/%s[%d]", fn.Name, tc.method, i)
			}
			sc := newSpecCollector(prog, depVSums, contracts, name)
			sc.applyPropCall(tc.method, tc.call, tc.bindings)
			// Capture sibling spec-level statements (e.g., Assume, AssumeContract,
			// AssumeRelContract, Declassify, RefModel, proof.* anchors) for every
			// emitted obligation so Trap #8 and TCB tracking apply to all of them.
			sc.walkNonPropStmts(fn.Body, nil)
			if sc.class == "" {
				sc.class = Rung123Safety
			}

			implSym, modelSym := extractWorkloadSyms(prog, tc.method, tc.call, tc.bindings)
			entrySym := prefix + "__verify_entry_" + sanitizeEntryName(name)
			entryFn, err := synthesizeWorkloadFunc(prog, entrySym, implSym, specClosureSet, keepClosures, true)
			if err != nil {
				return nil, nil, fmt.Errorf("elab: obligation %q: %w", name, err)
			}
			entryFuncs[entrySym] = entryFn

			var modelEntrySym string
			if sc.class == Rung3HyperRefines || tc.method == "Refines" {
				modelEntrySym = prefix + "__verify_model_" + sanitizeEntryName(name)
				modelFn, err := synthesizeWorkloadFunc(prog, modelEntrySym, modelSym, specClosureSet, keepClosures, true)
				if err != nil {
					return nil, nil, fmt.Errorf("elab: obligation %q model: %w", name, err)
				}
				entryFuncs[modelEntrySym] = modelFn
			}

			pending = append(pending, pendingObligation{
				sc:            sc,
				kTraces:       sc.kTraces,
				implEntrySym:  entrySym,
				modelEntrySym: modelEntrySym,
			})
		}
	}

	pTerm, funcIDs, err := embedWithWorkloads(prog, entryFuncs, specClosureSet, keepClosures)
	if err != nil {
		return nil, nil, fmt.Errorf("elab: embed target program %s: %w", prog.PkgPath, err)
	}

	emb := &EmbeddedProgram{
		Term:          pTerm,
		EntryFuncIDs:  make(map[string]int, len(pending)),
		ModelEntryIDs: make(map[string]int, len(pending)),
		FuncIDs:       funcIDs,
	}
	obligations := make([]SpecObligation, 0, len(pending))
	for _, p := range pending {
		entryID := funcIDs[p.implEntrySym]
		modelID := 0
		if p.modelEntrySym != "" {
			modelID = funcIDs[p.modelEntrySym]
			emb.ModelEntryIDs[p.sc.obName] = modelID
		}
		emb.EntryFuncIDs[p.sc.obName] = entryID
		obligations = append(obligations, p.sc.finalize(pTerm, entryID, modelID))
	}

	return emb, obligations, nil
}

type propCall struct {
	method   string
	call     *coreir.Expr
	bindings map[string]coreir.Expr
}

func isPropMethod(m string) bool {
	switch m {
	case "Safety", "NonInterference", "Eventually", "Refines",
		"Idempotent", "ZeroAlloc", "ConstantTime",
		"ForAll", "ForAll2", "ForAllK", "Exists":
		return true
	default:
		return false
	}
}

func collectTopLevelPropCalls(prog *coreir.Program, fn *coreir.Func, bindings map[string]coreir.Expr, visited map[string]bool) []propCall {
	if fn == nil || visited[fn.Sym] {
		return nil
	}
	visited[fn.Sym] = true
	defer delete(visited, fn.Sym)

	localBinds := make(map[string]coreir.Expr, len(bindings))
	for k, v := range bindings {
		localBinds[k] = v
	}

	var out []propCall
	var walkStmt func(st coreir.Stmt)
	var walkExpr func(ex *coreir.Expr)

	walkExpr = func(ex *coreir.Expr) {
		if ex == nil {
			return
		}
		if ex.Kind == coreir.ExprCall {
			if m, ok := verifyVMethod(ex); ok && isPropMethod(m) {
				out = append(out, propCall{
					method:   m,
					call:     ex,
					bindings: cloneExprMap(localBinds),
				})
				return
			}
			// Statically unfold local Go helper functions wrapping v.<Helper> / v.ForAll2.
			if callee := lookupLocalFunc(prog, ex.CalleeSym); callee != nil && !callee.IsClosure {
				nextBinds := bindCallParams(callee, ex.Args, localBinds)
				out = append(out, collectTopLevelPropCalls(prog, callee, nextBinds, visited)...)
				return
			}
		}
		walkExpr(ex.X)
		walkExpr(ex.Y)
		walkExpr(ex.Fun)
		for i := range ex.Args {
			walkExpr(&ex.Args[i])
		}
	}

	walkStmt = func(st coreir.Stmt) {
		// Track simple local variable bindings such as `env := verify.Concurrent(...)`.
		if st.Kind == coreir.StmtAssign && len(st.Lhs) == 1 && len(st.Rhs) == 1 && st.Lhs[0].Kind == coreir.ExprIdent {
			localBinds[st.Lhs[0].Name] = resolveExprBinding(st.Rhs[0], localBinds)
		} else if st.Kind == coreir.StmtDecl && st.Var != nil && st.Value != nil {
			localBinds[st.Var.Name] = resolveExprBinding(*st.Value, localBinds)
		}
		walkExpr(st.Expr)
		walkExpr(st.Value)
		walkExpr(st.Cond)
		walkExpr(st.Call)
		for _, sub := range st.Init {
			walkStmt(sub)
		}
		for _, sub := range st.Body {
			walkStmt(sub)
		}
		for _, sub := range st.Else {
			walkStmt(sub)
		}
		for _, cc := range st.Cases {
			for _, sub := range cc.Body {
				walkStmt(sub)
			}
		}
		for _, cc := range st.CommCases {
			if cc.Comm != nil {
				walkStmt(*cc.Comm)
			}
			for _, sub := range cc.Body {
				walkStmt(sub)
			}
		}
	}

	for _, st := range fn.Body {
		walkStmt(st)
	}
	return out
}

func (c *specCollector) applyPropCall(method string, call *coreir.Expr, bindings map[string]coreir.Expr) {
	args := call.Args
	if len(args) > 0 && ((call.Fun != nil && call.Fun.Op == "METHEXPR") || isVerifyVReceiver(&args[0])) {
		args = args[1:]
	}
	switch method {
	case "Safety", "ForAll", "ZeroAlloc":
		c.class = promoteClass(c.class, Rung123Safety)
		if len(args) >= 1 {
			c.recordEnv(args[0], bindings)
		}
		for i := 1; i < len(args); i++ {
			c.walkExpr(&args[i], bindings)
		}
	case "NonInterference", "Idempotent", "ConstantTime", "ForAll2":
		c.class = promoteClass(c.class, Rung123KSafety)
		if c.kTraces < 2 {
			c.kTraces = 2
		}
		if len(args) >= 1 {
			c.recordEnv(args[0], bindings)
		}
		for i := 1; i < len(args); i++ {
			c.walkExpr(&args[i], bindings)
		}
	case "ForAllK":
		c.class = promoteClass(c.class, Rung123KSafety)
		if len(args) >= 2 {
			if k, ok := extractIntLit(args[0]); ok && k > c.kTraces {
				c.kTraces = k
			}
			c.recordEnv(args[1], bindings)
			for i := 2; i < len(args); i++ {
				c.walkExpr(&args[i], bindings)
			}
		}
	case "Eventually", "Exists":
		c.class = promoteClass(c.class, Rung3Liveness)
		if len(args) >= 1 {
			c.recordEnv(args[0], bindings)
		}
		for i := 1; i < len(args); i++ {
			c.walkExpr(&args[i], bindings)
		}
	case "Refines":
		c.class = promoteClass(c.class, Rung3HyperRefines)
		if len(args) >= 1 {
			c.recordEnv(args[0], bindings)
		}
		for i := 1; i < len(args); i++ {
			c.walkExpr(&args[i], bindings)
		}
	}
}

func (c *specCollector) recordEnv(ex coreir.Expr, bindings map[string]coreir.Expr) {
	c.hasEnv = true
	es := evalEnvExpr(ex, bindings)
	c.env = c.env.merge(es)
}

func evalEnvExpr(ex coreir.Expr, bindings map[string]coreir.Expr) envSummary {
	ex = resolveExprBinding(ex, bindings)
	switch ex.Kind {
	case coreir.ExprCall:
		// Handle env.With(other...)
		if ex.Fun != nil && ex.Fun.Kind == coreir.ExprSelector && ex.Fun.Sel == "With" && ex.Fun.X != nil {
			out := evalEnvExpr(*ex.Fun.X, bindings)
			for _, arg := range ex.Args {
				out = out.merge(evalEnvExpr(arg, bindings))
			}
			return out
		}
		if name, ok := verifyPkgFunc(ex.CalleeSym); ok {
			switch name {
			case "Sequential":
				return envSummary{sequential: true}
			case "Atomic", "AdversarialNet", "CostTracked":
				return envSummary{}
			case "Crashable":
				return envSummary{crashable: true}
			case "Concurrent":
				f := "NoFairness"
				if len(ex.Args) >= 1 {
					if pf := extractFairness(ex.Args[0], bindings); pf != "" {
						f = pf
					}
				}
				return envSummary{concurrent: true, fairness: f}
			}
		}
	}
	return envSummary{}
}

func extractFairness(ex coreir.Expr, bindings map[string]coreir.Expr) string {
	ex = resolveExprBinding(ex, bindings)
	if n, ok := extractIntLit(ex); ok {
		switch n {
		case 0:
			return "NoFairness"
		case 1:
			return "WeakFair"
		case 2:
			return "StrongFair"
		}
	}
	name := ex.Name
	if ex.Sym != "" {
		if idx := strings.LastIndexByte(ex.Sym, '.'); idx >= 0 {
			name = ex.Sym[idx+1:]
		} else {
			name = ex.Sym
		}
	}
	switch name {
	case "StrongFair":
		return "StrongFair"
	case "WeakFair":
		return "WeakFair"
	case "NoFairness":
		return "NoFairness"
	}
	return ""
}

func (c *specCollector) walkNonPropStmts(stmts []coreir.Stmt, bindings map[string]coreir.Expr) {
	localBinds := cloneExprMap(bindings)
	for _, st := range stmts {
		if st.Kind == coreir.StmtAssign && len(st.Lhs) == 1 && len(st.Rhs) == 1 && st.Lhs[0].Kind == coreir.ExprIdent {
			localBinds[st.Lhs[0].Name] = resolveExprBinding(st.Rhs[0], localBinds)
		} else if st.Kind == coreir.StmtDecl && st.Var != nil && st.Value != nil {
			localBinds[st.Var.Name] = resolveExprBinding(*st.Value, localBinds)
		}
		if st.Kind == coreir.StmtExpr && st.Expr != nil {
			if m, ok := verifyVMethod(st.Expr); ok && isPropMethod(m) {
				continue
			}
			if callee := lookupLocalFunc(c.prog, st.Expr.CalleeSym); callee != nil && !callee.IsClosure {
				// Avoid re-entering helpers that host top-level prop calls.
				if len(collectTopLevelPropCalls(c.prog, callee, nil, make(map[string]bool))) > 0 {
					continue
				}
			}
		}
		c.walkStmt(st, localBinds)
	}
}

func (c *specCollector) walkFunc(fn *coreir.Func, bindings map[string]coreir.Expr) {
	if fn == nil || c.visited[fn.Sym] {
		return
	}
	c.visited[fn.Sym] = true
	defer delete(c.visited, fn.Sym)

	localBinds := cloneExprMap(bindings)
	for _, st := range fn.Body {
		if st.Kind == coreir.StmtAssign && len(st.Lhs) == 1 && len(st.Rhs) == 1 && st.Lhs[0].Kind == coreir.ExprIdent {
			localBinds[st.Lhs[0].Name] = resolveExprBinding(st.Rhs[0], localBinds)
		} else if st.Kind == coreir.StmtDecl && st.Var != nil && st.Value != nil {
			localBinds[st.Var.Name] = resolveExprBinding(*st.Value, localBinds)
		}
		c.walkStmt(st, localBinds)
	}
}

func (c *specCollector) walkStmt(st coreir.Stmt, bindings map[string]coreir.Expr) {
	c.walkExpr(st.Expr, bindings)
	c.walkExpr(st.Value, bindings)
	c.walkExpr(st.Cond, bindings)
	c.walkExpr(st.Call, bindings)
	c.walkExpr(st.Target, bindings)
	c.walkExpr(st.X, bindings)
	c.walkExpr(st.Chan, bindings)
	for i := range st.Rhs {
		c.walkExpr(&st.Rhs[i], bindings)
	}
	for i := range st.Results {
		c.walkExpr(&st.Results[i], bindings)
	}
	for _, sub := range st.Init {
		c.walkStmt(sub, bindings)
	}
	for _, sub := range st.Body {
		c.walkStmt(sub, bindings)
	}
	for _, sub := range st.Else {
		c.walkStmt(sub, bindings)
	}
	for _, cc := range st.Cases {
		for _, sub := range cc.Body {
			c.walkStmt(sub, bindings)
		}
	}
	for _, cc := range st.CommCases {
		if cc.Comm != nil {
			c.walkStmt(*cc.Comm, bindings)
		}
		for _, sub := range cc.Body {
			c.walkStmt(sub, bindings)
		}
	}
}

func (c *specCollector) walkExpr(ex *coreir.Expr, bindings map[string]coreir.Expr) {
	if ex == nil {
		return
	}
	if ex.Kind == coreir.ExprIdent {
		if bound, ok := bindings[ex.Name]; ok && bound.Kind != coreir.ExprIdent {
			b := bound
			c.walkExpr(&b, bindings)
			return
		}
	}
	if ex.Kind == coreir.ExprClosure && ex.FuncSym != "" {
		if fn := c.prog.Funcs[ex.FuncSym]; fn != nil {
			c.walkFunc(fn, bindings)
		}
		return
	}
	if ex.Kind == coreir.ExprCall {
		// Check opaque dependency contracts imported via depVSums.
		if cs, ok := c.contracts[ex.CalleeSym]; ok {
			switch cs.Kind {
			case tcb.KindAssumeContract, tcb.KindAssumeRelContract:
				c.addAssume(tcb.Entry{
					Kind:   cs.Kind,
					Symbol: ex.CalleeSym,
					Detail: cs.Detail,
				})
			case tcb.KindRefModel:
				c.addRefModel(tcb.Entry{
					Kind:   tcb.KindRefModel,
					Symbol: ex.CalleeSym,
					Detail: cs.Detail,
				})
			}
		}

		if m, ok := verifyVMethod(ex); ok && isPropMethod(m) {
			c.applyPropCall(m, ex, bindings)
			return
		}

		if name, ok := verifyPkgFunc(ex.CalleeSym); ok {
			switch name {
			case "Assume":
				detail := "assumed"
				if len(ex.Args) >= 1 {
					detail = formatExpr(ex.Args[0])
				}
				c.addAssume(tcb.Entry{Kind: tcb.KindAssume, Symbol: c.obName, Detail: detail})
			case "AssumeContract":
				sym := c.obName
				detail := "contract"
				if len(ex.Args) >= 1 {
					sym = formatExpr(ex.Args[0])
				}
				if len(ex.Args) >= 2 {
					detail = formatExpr(ex.Args[1])
				}
				c.addAssume(tcb.Entry{Kind: tcb.KindAssumeContract, Symbol: sym, Detail: detail})
			case "AssumeRelContract":
				sym := c.obName
				detail := "rel_contract"
				if len(ex.Args) >= 1 {
					sym = formatExpr(ex.Args[0])
				}
				if len(ex.Args) >= 2 {
					detail = formatExpr(ex.Args[1])
				}
				c.addAssume(tcb.Entry{Kind: tcb.KindAssumeRelContract, Symbol: sym, Detail: detail})
			case "Declassify":
				if len(ex.Args) >= 1 {
					arg := ex.Args[len(ex.Args)-1]
					c.addDeclass(formatExpr(arg))
				} else {
					c.addDeclass("declassified")
				}
			case "RefModel":
				realSym := c.obName
				modelSym := ""
				if len(ex.Args) >= 1 {
					realSym = formatExpr(ex.Args[0])
				}
				if len(ex.Args) >= 2 {
					modelSym = formatExpr(ex.Args[1])
				}
				c.addRefModel(tcb.Entry{Kind: tcb.KindRefModel, Symbol: realSym, Detail: modelSym})
			case "Eventually", "LeadsTo":
				c.class = promoteClass(c.class, Rung3Liveness)
			}
		}

		if kind, ok := proofAnchorFunc(ex.CalleeSym); ok {
			var ak coreir.AnchorKey
			ak.PkgPath = c.prog.PkgPath
			ak.Kind = kind
			if len(ex.Args) >= 1 {
				ak.FuncSym = formatExpr(ex.Args[0])
			}
			if kind == "loop" && len(ex.Args) >= 2 {
				if idx, ok := extractIntLit(ex.Args[1]); ok {
					ak.Index = idx
				}
			} else if kind == "label" && len(ex.Args) >= 2 {
				ak.Name = formatExpr(ex.Args[1])
			} else if kind == "call" && len(ex.Args) >= 3 {
				ak.Name = formatExpr(ex.Args[1])
				if idx, ok := extractIntLit(ex.Args[2]); ok {
					ak.Index = idx
				}
			}
			c.addAnchor(ak)
		}

		// Recursively unfold local Go functions (including custom helpers).
		if callee := lookupLocalFunc(c.prog, ex.CalleeSym); callee != nil {
			nextBinds := bindCallParams(callee, ex.Args, bindings)
			c.walkFunc(callee, nextBinds)
		}
	}

	c.walkExpr(ex.X, bindings)
	c.walkExpr(ex.Y, bindings)
	c.walkExpr(ex.Fun, bindings)
	c.walkExpr(ex.Index, bindings)
	c.walkExpr(ex.Low, bindings)
	c.walkExpr(ex.High, bindings)
	c.walkExpr(ex.Max, bindings)
	c.walkExpr(ex.Key, bindings)
	c.walkExpr(ex.Value, bindings)
	c.walkExpr(ex.Len, bindings)
	c.walkExpr(ex.Cap, bindings)
	for i := range ex.Args {
		c.walkExpr(&ex.Args[i], bindings)
	}
}

var (
	embedEnvOnce sync.Once
	embedEnvVal  *kernel.Env
	embedEnvErr  error
)

func opsemEmbedEnv() (*kernel.Env, error) {
	embedEnvOnce.Do(func() {
		env := kernel.NewEnv()
		if err := opsem.Register(env); err != nil {
			embedEnvErr = err
			return
		}
		embedEnvVal = env
	})
	return embedEnvVal, embedEnvErr
}

// EmbedTargetProgram strips VerifyXxx specification wrappers, their closures,
// and go-verify shim globals from prog, then embeds the resulting target
// program as a closed kernel.Term of type CoreGo.Program.
func EmbedTargetProgram(prog *coreir.Program) (kernel.Term, error) {
	if prog == nil {
		return nil, fmt.Errorf("elab: nil coreir program")
	}
	env, err := opsemEmbedEnv()
	if err != nil {
		return nil, fmt.Errorf("elab: register opsem for embedding: %w", err)
	}

	var verifyPrefixes []string
	for _, fn := range prog.Funcs {
		if isVerifySpecFunc(fn) {
			if fn.Sym != "" {
				verifyPrefixes = append(verifyPrefixes, fn.Sym+".")
			}
		}
	}
	isSpecClosure := func(fn *coreir.Func) bool {
		if !fn.IsClosure {
			return false
		}
		for _, pref := range verifyPrefixes {
			if strings.HasPrefix(fn.Sym, pref) {
				return true
			}
		}
		return false
	}

	filteredFuncs := make(map[string]*coreir.Func, len(prog.Funcs))
	for k, fn := range prog.Funcs {
		if fn == nil {
			continue
		}
		if isVerifySpecFunc(fn) {
			continue
		}
		if isSpecClosure(fn) {
			continue
		}
		filteredFuncs[k] = fn
	}

	filteredGlobals := make(map[string]coreir.Global, len(prog.Globals))
	for k, g := range prog.Globals {
		if isVerifyPkgPath(g.Sym) || isVerifyPkgPath(k) {
			continue
		}
		filteredGlobals[k] = g
	}

	target := &coreir.Program{
		PkgPath: prog.PkgPath,
		PtrSize: prog.PtrSize,
		Types:   prog.Types,
		Funcs:   filteredFuncs,
		Globals: filteredGlobals,
	}
	return opsem.EmbedProgram(env, target)
}

const (
	synthAssertSym  = "__elab_marker_assert__"
	synthObserveSym = "__elab_marker_observe__"
)

func sanitizeEntryName(name string) string {
	r := strings.NewReplacer("/", "_", "[", "_", "]", "_", ".", "_")
	return r.Replace(name)
}

func collectSpecClosureSet(prog *coreir.Program) map[string]bool {
	var verifyPrefixes []string
	for _, fn := range prog.Funcs {
		if isVerifySpecFunc(fn) && fn.Sym != "" {
			verifyPrefixes = append(verifyPrefixes, fn.Sym+".")
		}
	}
	out := make(map[string]bool)
	for k, fn := range prog.Funcs {
		if fn == nil || !fn.IsClosure {
			continue
		}
		for _, pref := range verifyPrefixes {
			if strings.HasPrefix(fn.Sym, pref) {
				out[k] = true
				out[fn.Sym] = true
				break
			}
		}
	}
	return out
}

func extractWorkloadExprSym(ex coreir.Expr, bindings map[string]coreir.Expr) string {
	ex = resolveExprBinding(ex, bindings)
	switch ex.Kind {
	case coreir.ExprClosure:
		return ex.FuncSym
	case coreir.ExprIdent:
		if ex.Sym != "" {
			return ex.Sym
		}
		return ex.Name
	default:
		return ""
	}
}

func extractWorkloadSyms(prog *coreir.Program, method string, call *coreir.Expr, bindings map[string]coreir.Expr) (implSym, modelSym string) {
	if call == nil {
		return "", ""
	}
	args := call.Args
	if len(args) > 0 && ((call.Fun != nil && call.Fun.Op == "METHEXPR") || isVerifyVReceiver(&args[0])) {
		args = args[1:]
	}
	switch method {
	case "ForAllK":
		if len(args) >= 3 {
			implSym = extractWorkloadExprSym(args[2], bindings)
		}
	case "Refines":
		if len(args) >= 2 {
			implSym = extractWorkloadExprSym(args[1], bindings)
		}
		if len(args) >= 3 {
			modelSym = extractWorkloadExprSym(args[2], bindings)
		}
	default:
		if len(args) >= 2 {
			implSym = extractWorkloadExprSym(args[1], bindings)
		}
	}
	if implSym != "" && lookupLocalFunc(prog, implSym) != nil {
		implSym = lookupLocalFunc(prog, implSym).Sym
	}
	if modelSym != "" && lookupLocalFunc(prog, modelSym) != nil {
		modelSym = lookupLocalFunc(prog, modelSym).Sym
	}
	return implSym, modelSym
}

func isVerifyRunNamedType(t coreir.Type) bool {
	return t.Kind == coreir.TypeNamed && (strings.HasSuffix(t.Sym, "go-verify.Run") || t.Sym == "verify.Run")
}

func isVerifyRunType(t coreir.Type) bool {
	if t.Kind == coreir.TypePtr && t.Elem != nil {
		t = *t.Elem
	}
	return isVerifyRunNamedType(t)
}

func isVerifyRunReceiver(rx *coreir.Expr) bool {
	if rx == nil {
		return false
	}
	return isVerifyRunType(rx.Type)
}

func verifyRunMethod(ex *coreir.Expr) (string, bool) {
	if ex == nil || ex.Kind != coreir.ExprCall {
		return "", false
	}
	if isVerifyPkgPath(ex.CalleeSym) && (strings.Contains(ex.CalleeSym, "(*Run).") || strings.Contains(ex.CalleeSym, ".Run.")) {
		if idx := strings.LastIndexByte(ex.CalleeSym, '.'); idx >= 0 {
			return ex.CalleeSym[idx+1:], true
		}
	}
	if ex.Fun != nil && ex.Fun.Kind == coreir.ExprSelector && isVerifyRunReceiver(ex.Fun.X) {
		switch ex.Fun.Sel {
		case "Assert", "Observe", "Requires":
			return ex.Fun.Sel, true
		}
	}
	return "", false
}

func stripRunReceiverArgs(call *coreir.Expr) []coreir.Expr {
	args := call.Args
	if len(args) > 0 && ((call.Fun != nil && call.Fun.Op == "METHEXPR") || isVerifyRunReceiver(&args[0])) {
		args = args[1:]
	}
	return args
}

func isSpecAnnotationCall(ex *coreir.Expr) bool {
	if ex == nil || ex.Kind != coreir.ExprCall {
		return false
	}
	if _, ok := verifyVMethod(ex); ok {
		return true
	}
	if _, ok := proofAnchorFunc(ex.CalleeSym); ok {
		return true
	}
	if name, ok := verifyPkgFunc(ex.CalleeSym); ok {
		switch name {
		case "Assume", "AssumeContract", "AssumeRelContract", "RefModel",
			"Sequential", "Concurrent", "Crashable", "Atomic", "AdversarialNet", "CostTracked",
			"Always", "Eventually", "LeadsTo", "RaceFree", "NeverPanics":
			return true
		}
	}
	return false
}

func synthesizeWorkloadFunc(prog *coreir.Program, entrySym, srcSym string, specClosureSet, keepClosures map[string]bool, required bool) (*coreir.Func, error) {
	out := &coreir.Func{
		Sym:  entrySym,
		Name: entrySym,
	}
	if srcSym == "" {
		if required {
			return nil, fmt.Errorf("missing workload closure")
		}
		return out, nil
	}
	src := lookupLocalFunc(prog, srcSym)
	if src == nil {
		if required {
			return nil, fmt.Errorf("unresolved workload function %q", srcSym)
		}
		return out, nil
	}
	for _, p := range src.Params {
		if isVerifyRunType(p.Type) {
			continue
		}
		out.Params = append(out.Params, p)
	}
	out.Locals = slices.Clone(src.Locals)
	out.ClosureVars = slices.Clone(src.ClosureVars)
	out.HasDefer = src.HasDefer
	out.Body = rewriteWorkloadStmts(prog, src.Body, specClosureSet, keepClosures)
	return out, nil
}

func markReferencedClosure(prog *coreir.Program, sym string, specClosureSet, keepClosures map[string]bool) {
	if sym == "" || keepClosures[sym] {
		return
	}
	if specClosureSet[sym] {
		keepClosures[sym] = true
		if fn := lookupLocalFunc(prog, sym); fn != nil {
			_ = rewriteWorkloadStmts(prog, fn.Body, specClosureSet, keepClosures)
		}
	}
}

func rewriteWorkloadStmts(prog *coreir.Program, stmts []coreir.Stmt, specClosureSet, keepClosures map[string]bool) []coreir.Stmt {
	if len(stmts) == 0 {
		return nil
	}
	out := make([]coreir.Stmt, 0, len(stmts))
	for _, st := range stmts {
		if rw, keep := rewriteWorkloadStmt(prog, st, specClosureSet, keepClosures); keep {
			out = append(out, rw)
		}
	}
	return out
}

func rewriteWorkloadStmt(prog *coreir.Program, st coreir.Stmt, specClosureSet, keepClosures map[string]bool) (coreir.Stmt, bool) {
	if st.Kind == coreir.StmtExpr && st.Expr != nil {
		if m, ok := verifyRunMethod(st.Expr); ok {
			args := stripRunReceiverArgs(st.Expr)
			switch m {
			case "Requires":
				return coreir.Stmt{}, false
			case "Assert":
				if len(args) == 0 {
					return coreir.Stmt{}, false
				}
				cond := rewriteWorkloadExpr(prog, args[0], specClosureSet, keepClosures)
				return coreir.Stmt{
					Kind: coreir.StmtExpr,
					Expr: &coreir.Expr{
						Kind:      coreir.ExprCall,
						CallKind:  coreir.CallDirect,
						CalleeSym: synthAssertSym,
						Args:      []coreir.Expr{cond},
					},
				}, true
			case "Observe":
				if len(args) == 1 && args[0].Kind == coreir.ExprCompLit && args[0].Op == "SLICELIT" {
					args = args[0].Args
				}
				rwArgs := make([]coreir.Expr, len(args))
				for i := range args {
					rwArgs[i] = rewriteWorkloadExpr(prog, args[i], specClosureSet, keepClosures)
				}
				return coreir.Stmt{
					Kind: coreir.StmtExpr,
					Expr: &coreir.Expr{
						Kind:      coreir.ExprCall,
						CallKind:  coreir.CallDirect,
						CalleeSym: synthObserveSym,
						Args:      rwArgs,
					},
				}, true
			}
		}
		if isSpecAnnotationCall(st.Expr) {
			return coreir.Stmt{}, false
		}
	}

	out := st
	out.Expr = rewriteWorkloadExprPtr(prog, st.Expr, specClosureSet, keepClosures)
	out.Value = rewriteWorkloadExprPtr(prog, st.Value, specClosureSet, keepClosures)
	out.Cond = rewriteWorkloadExprPtr(prog, st.Cond, specClosureSet, keepClosures)
	out.Call = rewriteWorkloadExprPtr(prog, st.Call, specClosureSet, keepClosures)
	out.Target = rewriteWorkloadExprPtr(prog, st.Target, specClosureSet, keepClosures)
	out.Key = rewriteWorkloadExprPtr(prog, st.Key, specClosureSet, keepClosures)
	out.X = rewriteWorkloadExprPtr(prog, st.X, specClosureSet, keepClosures)
	out.Chan = rewriteWorkloadExprPtr(prog, st.Chan, specClosureSet, keepClosures)
	if len(st.Lhs) > 0 {
		out.Lhs = make([]coreir.Expr, len(st.Lhs))
		for i := range st.Lhs {
			out.Lhs[i] = rewriteWorkloadExpr(prog, st.Lhs[i], specClosureSet, keepClosures)
		}
	}
	if len(st.Rhs) > 0 {
		out.Rhs = make([]coreir.Expr, len(st.Rhs))
		for i := range st.Rhs {
			out.Rhs[i] = rewriteWorkloadExpr(prog, st.Rhs[i], specClosureSet, keepClosures)
		}
	}
	if len(st.Results) > 0 {
		out.Results = make([]coreir.Expr, len(st.Results))
		for i := range st.Results {
			out.Results[i] = rewriteWorkloadExpr(prog, st.Results[i], specClosureSet, keepClosures)
		}
	}
	out.Init = rewriteWorkloadStmts(prog, st.Init, specClosureSet, keepClosures)
	out.Body = rewriteWorkloadStmts(prog, st.Body, specClosureSet, keepClosures)
	out.Else = rewriteWorkloadStmts(prog, st.Else, specClosureSet, keepClosures)
	if st.Post != nil {
		if post, keep := rewriteWorkloadStmt(prog, *st.Post, specClosureSet, keepClosures); keep {
			out.Post = &post
		} else {
			out.Post = nil
		}
	}
	if len(st.Cases) > 0 {
		out.Cases = make([]coreir.CaseClause, len(st.Cases))
		for i, cc := range st.Cases {
			rwList := make([]coreir.Expr, len(cc.List))
			for j := range cc.List {
				rwList[j] = rewriteWorkloadExpr(prog, cc.List[j], specClosureSet, keepClosures)
			}
			out.Cases[i] = coreir.CaseClause{
				List: rwList,
				Var:  cc.Var,
				Body: rewriteWorkloadStmts(prog, cc.Body, specClosureSet, keepClosures),
			}
		}
	}
	if len(st.CommCases) > 0 {
		out.CommCases = make([]coreir.CommClause, len(st.CommCases))
		for i, cc := range st.CommCases {
			var rwComm *coreir.Stmt
			if cc.Comm != nil {
				if rc, keep := rewriteWorkloadStmt(prog, *cc.Comm, specClosureSet, keepClosures); keep {
					rwComm = &rc
				}
			}
			out.CommCases[i] = coreir.CommClause{
				Comm: rwComm,
				Body: rewriteWorkloadStmts(prog, cc.Body, specClosureSet, keepClosures),
			}
		}
	}
	return out, true
}

func rewriteWorkloadExprPtr(prog *coreir.Program, ex *coreir.Expr, specClosureSet, keepClosures map[string]bool) *coreir.Expr {
	if ex == nil {
		return nil
	}
	rw := rewriteWorkloadExpr(prog, *ex, specClosureSet, keepClosures)
	return &rw
}

func rewriteWorkloadExpr(prog *coreir.Program, ex coreir.Expr, specClosureSet, keepClosures map[string]bool) coreir.Expr {
	if ex.Kind == coreir.ExprCall {
		if name, ok := verifyPkgFunc(ex.CalleeSym); ok && name == "Declassify" && len(ex.Args) >= 1 {
			return rewriteWorkloadExpr(prog, ex.Args[len(ex.Args)-1], specClosureSet, keepClosures)
		}
		markReferencedClosure(prog, ex.CalleeSym, specClosureSet, keepClosures)
	}
	if ex.Kind == coreir.ExprClosure && ex.FuncSym != "" {
		markReferencedClosure(prog, ex.FuncSym, specClosureSet, keepClosures)
	}

	out := ex
	out.Init = rewriteWorkloadStmts(prog, ex.Init, specClosureSet, keepClosures)
	out.X = rewriteWorkloadExprPtr(prog, ex.X, specClosureSet, keepClosures)
	out.Y = rewriteWorkloadExprPtr(prog, ex.Y, specClosureSet, keepClosures)
	out.Fun = rewriteWorkloadExprPtr(prog, ex.Fun, specClosureSet, keepClosures)
	out.Index = rewriteWorkloadExprPtr(prog, ex.Index, specClosureSet, keepClosures)
	out.Low = rewriteWorkloadExprPtr(prog, ex.Low, specClosureSet, keepClosures)
	out.High = rewriteWorkloadExprPtr(prog, ex.High, specClosureSet, keepClosures)
	out.Max = rewriteWorkloadExprPtr(prog, ex.Max, specClosureSet, keepClosures)
	out.Key = rewriteWorkloadExprPtr(prog, ex.Key, specClosureSet, keepClosures)
	out.Value = rewriteWorkloadExprPtr(prog, ex.Value, specClosureSet, keepClosures)
	out.Len = rewriteWorkloadExprPtr(prog, ex.Len, specClosureSet, keepClosures)
	out.Cap = rewriteWorkloadExprPtr(prog, ex.Cap, specClosureSet, keepClosures)
	if len(ex.Args) > 0 {
		out.Args = make([]coreir.Expr, len(ex.Args))
		for i := range ex.Args {
			out.Args[i] = rewriteWorkloadExpr(prog, ex.Args[i], specClosureSet, keepClosures)
		}
	}
	return out
}

func funcHasRunOrDeclass(fn *coreir.Func) bool {
	if fn == nil {
		return false
	}
	found := false
	var walkStmt func(st coreir.Stmt)
	var walkExpr func(ex *coreir.Expr)
	walkExpr = func(ex *coreir.Expr) {
		if ex == nil || found {
			return
		}
		if ex.Kind == coreir.ExprCall {
			if _, ok := verifyRunMethod(ex); ok {
				found = true
				return
			}
			if name, ok := verifyPkgFunc(ex.CalleeSym); ok && name == "Declassify" {
				found = true
				return
			}
		}
		for _, s := range ex.Init {
			walkStmt(s)
		}
		walkExpr(ex.X)
		walkExpr(ex.Y)
		walkExpr(ex.Fun)
		walkExpr(ex.Index)
		walkExpr(ex.Low)
		walkExpr(ex.High)
		walkExpr(ex.Max)
		walkExpr(ex.Key)
		walkExpr(ex.Value)
		walkExpr(ex.Len)
		walkExpr(ex.Cap)
		for i := range ex.Args {
			walkExpr(&ex.Args[i])
		}
	}
	walkStmt = func(st coreir.Stmt) {
		if found {
			return
		}
		walkExpr(st.Expr)
		walkExpr(st.Value)
		walkExpr(st.Cond)
		walkExpr(st.Call)
		walkExpr(st.Target)
		walkExpr(st.Key)
		walkExpr(st.X)
		walkExpr(st.Chan)
		for i := range st.Lhs {
			walkExpr(&st.Lhs[i])
		}
		for i := range st.Rhs {
			walkExpr(&st.Rhs[i])
		}
		for i := range st.Results {
			walkExpr(&st.Results[i])
		}
		for _, s := range st.Init {
			walkStmt(s)
		}
		for _, s := range st.Body {
			walkStmt(s)
		}
		for _, s := range st.Else {
			walkStmt(s)
		}
		if st.Post != nil {
			walkStmt(*st.Post)
		}
		for _, cc := range st.Cases {
			for i := range cc.List {
				walkExpr(&cc.List[i])
			}
			for _, s := range cc.Body {
				walkStmt(s)
			}
		}
		for _, cc := range st.CommCases {
			if cc.Comm != nil {
				walkStmt(*cc.Comm)
			}
			for _, s := range cc.Body {
				walkStmt(s)
			}
		}
	}
	for _, s := range fn.Body {
		walkStmt(s)
	}
	return found
}

func hasDanglingMarker(t kernel.Term, assertID, observeID int) (int, bool) {
	head, args := unpackApps(t)
	if hc, ok := head.(kernel.ConstTerm); ok && (hc.Name == opsem.StmtCall || hc.Name == opsem.ExprCall) {
		for _, idx := range []int{1} {
			if idx < len(args) {
				if fid, ok := decodeNatTerm(args[idx]); ok && (fid == assertID || fid == observeID) {
					return fid, true
				}
			}
		}
	}
	switch t := t.(type) {
	case kernel.AppTerm:
		if id, ok := hasDanglingMarker(t.Fn, assertID, observeID); ok {
			return id, true
		}
		return hasDanglingMarker(t.Arg, assertID, observeID)
	case kernel.LamTerm:
		if id, ok := hasDanglingMarker(t.Type, assertID, observeID); ok {
			return id, true
		}
		return hasDanglingMarker(t.Body, assertID, observeID)
	case kernel.PiTerm:
		if id, ok := hasDanglingMarker(t.Type, assertID, observeID); ok {
			return id, true
		}
		return hasDanglingMarker(t.Body, assertID, observeID)
	case kernel.LetTerm:
		if id, ok := hasDanglingMarker(t.Type, assertID, observeID); ok {
			return id, true
		}
		if id, ok := hasDanglingMarker(t.Val, assertID, observeID); ok {
			return id, true
		}
		return hasDanglingMarker(t.Body, assertID, observeID)
	}
	return 0, false
}

func embedWithWorkloads(prog *coreir.Program, entryFuncs map[string]*coreir.Func, specClosureSet, keepClosures map[string]bool) (kernel.Term, map[string]int, error) {
	env, err := opsemEmbedEnv()
	if err != nil {
		return nil, nil, fmt.Errorf("elab: register opsem for embedding: %w", err)
	}

	targetFuncs := make(map[string]*coreir.Func, len(prog.Funcs)+len(entryFuncs)+2)
	for k, fn := range prog.Funcs {
		if fn == nil {
			continue
		}
		if isVerifySpecFunc(fn) {
			continue
		}
		if specClosureSet[k] || specClosureSet[fn.Sym] {
			if !keepClosures[k] && !keepClosures[fn.Sym] {
				continue
			}
			// Clone and rewrite retained spec closures (e.g. go func() inside a workload).
			cloned := *fn
			cloned.Body = rewriteWorkloadStmts(prog, fn.Body, specClosureSet, keepClosures)
			targetFuncs[k] = &cloned
			continue
		}
		if funcHasRunOrDeclass(fn) {
			cloned := *fn
			cloned.Body = rewriteWorkloadStmts(prog, fn.Body, specClosureSet, keepClosures)
			targetFuncs[k] = &cloned
			continue
		}
		targetFuncs[k] = fn
	}
	for sym, fn := range entryFuncs {
		targetFuncs[sym] = fn
	}
	targetFuncs[synthAssertSym] = &coreir.Func{Sym: synthAssertSym, Name: synthAssertSym}
	targetFuncs[synthObserveSym] = &coreir.Func{Sym: synthObserveSym, Name: synthObserveSym}

	filteredGlobals := make(map[string]coreir.Global, len(prog.Globals))
	for k, g := range prog.Globals {
		if isVerifyPkgPath(g.Sym) || isVerifyPkgPath(k) {
			continue
		}
		filteredGlobals[k] = g
	}

	target := &coreir.Program{
		PkgPath: prog.PkgPath,
		PtrSize: prog.PtrSize,
		Types:   prog.Types,
		Funcs:   targetFuncs,
		Globals: filteredGlobals,
	}
	rawTerm, err := opsem.EmbedProgram(env, target)
	if err != nil {
		return nil, nil, err
	}

	// opsem.EmbedProgram emits funcs in sorted key order, each headed by Func.mk symId ...
	funcKeys := make([]string, 0, len(targetFuncs))
	for k, fn := range targetFuncs {
		if fn != nil {
			funcKeys = append(funcKeys, k)
		}
	}
	slices.Sort(funcKeys)

	ptrSize, globalsTerm, funcsList, ok := unpackProgramTerm(rawTerm)
	if !ok {
		return nil, nil, fmt.Errorf("elab: unexpected embedded program term shape")
	}
	if len(funcsList) != len(funcKeys) {
		return nil, nil, fmt.Errorf("elab: embedded func count mismatch: got %d, want %d", len(funcsList), len(funcKeys))
	}

	funcIDs := make(map[string]int, len(funcKeys))
	for i, k := range funcKeys {
		symID, ok := extractFuncSymID(funcsList[i])
		if !ok {
			return nil, nil, fmt.Errorf("elab: failed to extract symId for embedded func %q", k)
		}
		funcIDs[k] = symID
	}

	assertID := funcIDs[synthAssertSym]
	observeID := funcIDs[synthObserveSym]

	keptFuncs := make([]kernel.Term, 0, len(funcsList)-2)
	for i, k := range funcKeys {
		if k == synthAssertSym || k == synthObserveSym {
			continue
		}
		rewritten := rewriteStmtMarkers(funcsList[i], assertID, observeID)
		if id, bad := hasDanglingMarker(rewritten, assertID, observeID); bad {
			return nil, nil, fmt.Errorf("elab: dangling assert/observe marker (id=%d) in embedded func %q", id, k)
		}
		keptFuncs = append(keptFuncs, rewritten)
	}

	newProg := kApps(kernel.Const(opsem.ProgramMk),
		ptrSize,
		globalsTerm,
		packList(kernel.Const(opsem.FuncType), keptFuncs),
	)
	return newProg, funcIDs, nil
}

func unpackApps(t kernel.Term) (head kernel.Term, args []kernel.Term) {
	for {
		app, ok := t.(kernel.AppTerm)
		if !ok {
			break
		}
		args = append(args, app.Arg)
		t = app.Fn
	}
	slices.Reverse(args)
	return t, args
}

func unpackProgramTerm(t kernel.Term) (ptrSize, globals kernel.Term, funcs []kernel.Term, ok bool) {
	head, args := unpackApps(t)
	hc, isConst := head.(kernel.ConstTerm)
	if !isConst || hc.Name != opsem.ProgramMk || len(args) != 3 {
		return nil, nil, nil, false
	}
	fs, ok := unpackList(args[2])
	if !ok {
		return nil, nil, nil, false
	}
	return args[0], args[1], fs, true
}

func unpackList(t kernel.Term) ([]kernel.Term, bool) {
	var out []kernel.Term
	cur := t
	for {
		head, args := unpackApps(cur)
		hc, isConst := head.(kernel.ConstTerm)
		if !isConst {
			return nil, false
		}
		if hc.Name == opsem.ListNil && len(args) == 1 {
			return out, true
		}
		if hc.Name == opsem.ListCons && len(args) == 3 {
			out = append(out, args[1])
			cur = args[2]
			continue
		}
		return nil, false
	}
}

func packList(elemTy kernel.Term, items []kernel.Term) kernel.Term {
	cur := kernel.App(kernel.Const(opsem.ListNil), elemTy)
	for i := len(items) - 1; i >= 0; i-- {
		cur = kApps(kernel.Const(opsem.ListCons), elemTy, items[i], cur)
	}
	return cur
}

func decodeNatTerm(t kernel.Term) (int, bool) {
	n := 0
	cur := t
	for {
		if c, ok := cur.(kernel.ConstTerm); ok && c.Name == opsem.NatZero {
			return n, true
		}
		if app, ok := cur.(kernel.AppTerm); ok {
			if c, ok := app.Fn.(kernel.ConstTerm); ok && c.Name == opsem.NatSucc {
				n++
				cur = app.Arg
				continue
			}
		}
		return 0, false
	}
}

func extractFuncSymID(fnTerm kernel.Term) (int, bool) {
	head, args := unpackApps(fnTerm)
	hc, ok := head.(kernel.ConstTerm)
	if !ok || hc.Name != opsem.FuncMk || len(args) != 5 {
		return 0, false
	}
	return decodeNatTerm(args[0])
}

func isListNilTerm(t kernel.Term) bool {
	head, args := unpackApps(t)
	hc, ok := head.(kernel.ConstTerm)
	return ok && hc.Name == opsem.ListNil && len(args) == 1
}

func rewriteStmtMarkers(t kernel.Term, assertID, observeID int) kernel.Term {
	head, args := unpackApps(t)
	if hc, ok := head.(kernel.ConstTerm); ok && hc.Name == opsem.StmtCall && len(args) == 3 {
		if isListNilTerm(args[0]) {
			if fid, ok := decodeNatTerm(args[1]); ok {
				if fid == assertID {
					if es, ok := unpackList(args[2]); ok && len(es) >= 1 {
						return kernel.App(kernel.Const(opsem.StmtAssert), rewriteStmtMarkers(es[0], assertID, observeID))
					}
				}
				if fid == observeID {
					return kernel.App(kernel.Const(opsem.StmtObserve), rewriteStmtMarkers(args[2], assertID, observeID))
				}
			}
		}
	}
	switch t := t.(type) {
	case kernel.AppTerm:
		return kernel.App(rewriteStmtMarkers(t.Fn, assertID, observeID), rewriteStmtMarkers(t.Arg, assertID, observeID))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, rewriteStmtMarkers(t.Type, assertID, observeID), rewriteStmtMarkers(t.Body, assertID, observeID))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, rewriteStmtMarkers(t.Type, assertID, observeID), rewriteStmtMarkers(t.Body, assertID, observeID))
	case kernel.LetTerm:
		return kernel.Let(t.Name, rewriteStmtMarkers(t.Type, assertID, observeID), rewriteStmtMarkers(t.Val, assertID, observeID), rewriteStmtMarkers(t.Body, assertID, observeID))
	default:
		return t
	}
}

func (c *specCollector) finalize(pTerm kernel.Term, entryFuncID, modelEntryFuncID int) SpecObligation {
	// Non-crashable environments explicitly record the NoOOM assumption so
	// nothing is silently trusted in the TCB manifest.
	if c.hasEnv && !c.env.crashable {
		c.addAssume(tcb.Entry{
			Kind:   tcb.KindNoOOM,
			Symbol: c.obName,
			Detail: "non-crashable environment assumes no OOM",
		})
	}
	fairness := c.env.fairness
	if fairness == "" {
		if c.class == Rung3Liveness && c.env.sequential && !c.env.concurrent {
			fairness = "WeakFair"
		} else {
			fairness = "NoFairness"
		}
	}
	ob := SpecObligation{
		Name:              c.obName,
		Class:             c.class,
		Fairness:          fairness,
		EntryFuncID:       entryFuncID,
		ModelEntryFuncID:  modelEntryFuncID,
		Declassifications: c.declassifications,
		Assumptions:       c.assumptions,
		RefModels:         c.refModels,
		Anchors:           c.anchors,
	}
	ob.Prop = buildObligationProp(ob, c.kTraces, pTerm)
	return ob
}

func kApps(fn kernel.Term, args ...kernel.Term) kernel.Term {
	t := fn
	for _, a := range args {
		t = kernel.App(t, a)
	}
	return t
}

func kArrows(terms ...kernel.Term) kernel.Term {
	if len(terms) == 0 {
		return nil
	}
	out := terms[len(terms)-1]
	for i := len(terms) - 2; i >= 0; i-- {
		out = kernel.Arrow(terms[i], out)
	}
	return out
}

func kShift(t kernel.Term, by int) kernel.Term {
	return kShiftAux(t, by, 0)
}

func kShiftAux(t kernel.Term, by, cutoff int) kernel.Term {
	switch t := t.(type) {
	case kernel.VarTerm:
		if t.Index >= cutoff {
			return kernel.Var(t.Index + by)
		}
		return t
	case kernel.AppTerm:
		return kernel.App(kShiftAux(t.Fn, by, cutoff), kShiftAux(t.Arg, by, cutoff))
	case kernel.LamTerm:
		return kernel.Lam(t.Name, kShiftAux(t.Type, by, cutoff), kShiftAux(t.Body, by, cutoff+1))
	case kernel.PiTerm:
		return kernel.Pi(t.Name, kShiftAux(t.Type, by, cutoff), kShiftAux(t.Body, by, cutoff+1))
	case kernel.LetTerm:
		return kernel.Let(t.Name, kShiftAux(t.Type, by, cutoff), kShiftAux(t.Val, by, cutoff), kShiftAux(t.Body, by, cutoff+1))
	default:
		return t
	}
}

func kNatLit(n int) kernel.Term {
	t := kernel.Const(opsem.NatZero)
	for i := 0; i < n; i++ {
		t = kernel.App(kernel.Const(opsem.NatSucc), t)
	}
	return t
}

func kEq(ty, a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const("Eq", kernel.Succ(kernel.Zero())), ty, a, b)
}

func kNot(a kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.Not), a)
}

func kAnd(a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.And), a, b)
}

func kExists(ty, pred kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.Exists, kernel.Succ(kernel.Zero())), ty, pred)
}

func kSysConfigObs(c kernel.Term) kernel.Term {
	lOne := kernel.Succ(kernel.Zero())
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	sysStTy := kernel.Const(opsem.SysStateType)
	gTy := kernel.Const(opsem.GlobalStateType)
	valTy := kernel.Const(opsem.ValType)
	valListTy := kernel.App(kernel.Const(opsem.ListType), valTy)
	thListTy := kernel.App(kernel.Const(opsem.ListType), kernel.Const(opsem.ThreadStateType))
	nilVal := kernel.App(kernel.Const(opsem.ListNil), valTy)
	sysStateGlobal := func(s kernel.Term) kernel.Term {
		return kApps(
			kernel.Const(opsem.SysStateRec, lOne),
			kernel.Lam("_", sysStTy, gTy),
			kernel.Lam("_", thListTy, kernel.Lam("g", gTy, kernel.Var(0))),
			s,
		)
	}
	return kApps(
		kernel.Const(opsem.SysConfigRec, lOne),
		kernel.Lam("_", sysCfgTy, valListTy),
		kernel.Lam("s", sysStTy, kernel.App(kernel.Const(opsem.GlobalObs), sysStateGlobal(kernel.Var(0)))),
		nilVal,
		kernel.Lam("g", gTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
		kernel.Lam("_", valTy, kernel.Lam("g", gTy, kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0)))),
		c,
	)
}

func kOneSideAgree(trA, trB kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	gTy := kernel.Const(opsem.GlobalStateType)
	valTy := kernel.Const(opsem.ValType)
	valListTy := kernel.App(kernel.Const(opsem.ListType), valTy)

	trA1 := kShift(trA, 1)
	trB1 := kShift(trB, 1)
	cA := kernel.App(trA1, kernel.Var(0))

	noUB := kNot(kEq(sysCfgTy, cA, kernel.Const(opsem.SysConfigUB)))
	noPanic := kernel.Pi("pv", valTy, kernel.Pi("g", gTy,
		kNot(kEq(sysCfgTy, kShift(cA, 2), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))),
	))
	obsMatch := kExists(natTy, kernel.Lam("m", natTy,
		kEq(valListTy,
			kSysConfigObs(kShift(cA, 1)),
			kSysConfigObs(kernel.App(kShift(trB1, 1), kernel.Var(0))),
		),
	))
	termMatch := kernel.Pi("gA", gTy, kernel.Arrow(
		kEq(sysCfgTy, kShift(cA, 1), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
		kExists(natTy, kernel.Lam("m", natTy,
			kExists(gTy, kernel.Lam("gB", gTy,
				kAnd(
					kEq(sysCfgTy, kernel.App(kShift(trB1, 3), kernel.Var(1)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
					kEq(valListTy,
						kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(2)),
						kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0))),
				),
			)),
		)),
	))
	return kernel.Pi("n", natTy, kAnd(noUB, kAnd(noPanic, kAnd(obsMatch, termMatch))))
}

func kOr(a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.Or), a, b)
}

func kListPrefix(l1, l2 kernel.Term) kernel.Term {
	valTy := kernel.Const(opsem.ValType)
	valListTy := kernel.App(kernel.Const(opsem.ListType), valTy)
	return kExists(valListTy, kernel.Lam("suf", valListTy,
		kEq(valListTy,
			kApps(kernel.Const(opsem.ListAppend), valTy, kShift(l1, 1), kernel.Var(0)),
			kShift(l2, 1),
		),
	))
}

func kSafetyPrefixAgree(tr1, tr2 kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	gTy := kernel.Const(opsem.GlobalStateType)
	valTy := kernel.Const(opsem.ValType)
	valListTy := kernel.App(kernel.Const(opsem.ListType), valTy)

	safeTrace := func(tr kernel.Term) kernel.Term {
		c := kernel.App(kShift(tr, 1), kernel.Var(0))
		noUB := kNot(kEq(sysCfgTy, c, kernel.Const(opsem.SysConfigUB)))
		noPanic := kernel.Pi("pv", valTy, kernel.Pi("g", gTy,
			kNot(kEq(sysCfgTy, kShift(c, 2), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))),
		))
		return kernel.Pi("n", natTy, kAnd(noUB, noPanic))
	}

	prefixCompat := kernel.Pi("n", natTy, kernel.Pi("m", natTy,
		kOr(
			kListPrefix(
				kSysConfigObs(kernel.App(kShift(tr1, 2), kernel.Var(1))),
				kSysConfigObs(kernel.App(kShift(tr2, 2), kernel.Var(0))),
			),
			kListPrefix(
				kSysConfigObs(kernel.App(kShift(tr2, 2), kernel.Var(0))),
				kSysConfigObs(kernel.App(kShift(tr1, 2), kernel.Var(1))),
			),
		),
	))

	termAgree := kernel.Pi("n", natTy, kernel.Pi("m", natTy,
		kernel.Pi("g1", gTy, kernel.Pi("g2", gTy, kArrows(
			kEq(sysCfgTy, kernel.App(kShift(tr1, 4), kernel.Var(3)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(1))),
			kEq(sysCfgTy, kernel.App(kShift(tr2, 4), kernel.Var(2)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
			kEq(valListTy,
				kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(1)),
				kernel.App(kernel.Const(opsem.GlobalObs), kernel.Var(0)),
			),
		))),
	))

	return kAnd(safeTrace(tr1), kAnd(safeTrace(tr2), kAnd(prefixCompat, termAgree)))
}

// buildObligationProp constructs a concrete, hypothesis-free, closed
// kernel.Term proposition of exact type Prop over (pTerm, entryFuncId).
//
// Zero outer unproved hypotheses (no ∀ I Inv, no AssumeRelContract, no ∀ rank,
// no ∀ R Simulates) are emitted:
//   - Rung123Safety:
//       ∀ tr, ValidInfTrace pTerm tr -> tr 0 = InitSysConfig pTerm entryId ->
//         ∀ n, tr n ≠ UB ∧ ∀ pv g, tr n ≠ Panicked pv g
//   - Rung123KSafety (k=2):
//       ∀ tr1 tr2, ValidInfTrace pTerm tr1 -> ValidInfTrace pTerm tr2 ->
//         tr1 0 = InitSysConfig pTerm entryId -> tr2 0 = InitSysConfig pTerm entryId ->
//         kSafetyPrefixAgree tr1 tr2
//   - Rung123KSafety (k>2):
//       ∀ trs : Nat -> InfTrace,
//         (∀ i, i < k -> ValidInfTrace pTerm (trs i) ∧ trs i 0 = InitSysConfig pTerm entryId) ->
//         ∀ i j, i < k -> j < k -> kSafetyPrefixAgree (trs i) (trs j)
//   - Rung3Liveness:
//       ∀ tr, FairInfTrace pTerm fairness (ProgAction pTerm (λ _ _, True)) tr ->
//         tr 0 = InitSysConfig pTerm entryId ->
//         ∃ n g, tr n = SysConfig.terminated g
//   - Rung3HyperRefines:
//       ∀ tri, ValidInfTrace pTerm tri -> tri 0 = InitSysConfig pTerm implEntryId ->
//         ∃ trs, ValidInfTrace pTerm trs ∧ trs 0 = InitSysConfig pTerm modelEntryId ∧
//           kOneSideAgree tri trs
func buildObligationProp(ob SpecObligation, kTraces int, pTerm kernel.Term) kernel.Term {
	natTy := kernel.Const(opsem.NatType)
	infTrTy := kernel.Const(opsem.InfTraceType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)
	gTy := kernel.Const(opsem.GlobalStateType)
	valTy := kernel.Const(opsem.ValType)
	progTy := kernel.Const(opsem.ProgramType)

	entryIDTerm := kNatLit(ob.EntryFuncID)
	modelIDTerm := kNatLit(ob.ModelEntryFuncID)
	initWith := func(p, id kernel.Term) kernel.Term {
		return kApps(kernel.Const(opsem.InitSysConfig), p, id)
	}

	// Bind pTerm once via LetTerm so kernel IsSort(prop) type-checks the embedded
	// CoreGo.Program AST a single time instead of once per reference, and .vcert
	// certificates avoid 2x-4x duplication of Program.mk inside theorem props.
	var body kernel.Term
	switch ob.Class {
	case Rung123Safety:
		// Under [p, tr]: p=1, tr=0 (kernel.Arrow auto-shifts subsequent args).
		p1 := kernel.Var(1)
		body = kernel.Pi("tr", infTrTy, kArrows(
			kApps(kernel.Const(opsem.ValidInfTrace), p1, kernel.Var(0)),
			kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initWith(p1, entryIDTerm)),
			kernel.Pi("n", natTy, kAnd(
				kNot(kEq(sysCfgTy, kernel.App(kernel.Var(1), kernel.Var(0)), kernel.Const(opsem.SysConfigUB))),
				kernel.Pi("pv", valTy, kernel.Pi("g", gTy,
					kNot(kEq(sysCfgTy, kernel.App(kernel.Var(3), kernel.Var(2)), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))),
				)),
			)),
		))
	case Rung123KSafety:
		if kTraces > 2 {
			kTerm := kNatLit(kTraces)
			trsTy := kernel.Arrow(natTy, infTrTy)
			// Under [p, trs, i]: p=2, trs=1, i=0.
			p2 := kernel.Var(2)
			hyp := kernel.Pi("i", natTy, kernel.Arrow(
				kApps(kernel.Const(opsem.NatLt), kernel.Var(0), kTerm),
				kAnd(
					kApps(kernel.Const(opsem.ValidInfTrace), p2, kernel.App(kernel.Var(1), kernel.Var(0))),
					kEq(sysCfgTy, kernel.App(kernel.App(kernel.Var(1), kernel.Var(0)), kernel.Const(opsem.NatZero)), initWith(p2, entryIDTerm)),
				),
			))
			// Under [p, trs, i, j]: trs=2, i=1, j=0.
			concl := kernel.Pi("i", natTy, kernel.Pi("j", natTy, kArrows(
				kApps(kernel.Const(opsem.NatLt), kernel.Var(1), kTerm),
				kApps(kernel.Const(opsem.NatLt), kernel.Var(0), kTerm),
				kSafetyPrefixAgree(
					kernel.App(kernel.Var(2), kernel.Var(1)),
					kernel.App(kernel.Var(2), kernel.Var(0)),
				),
			)))
			body = kernel.Pi("trs", trsTy, kernel.Arrow(hyp, concl))
		} else {
			// Under [p, tr1, tr2]: p=2, tr1=1, tr2=0.
			p2 := kernel.Var(2)
			initEntry := initWith(p2, entryIDTerm)
			body = kernel.Pi("tr1", infTrTy, kernel.Pi("tr2", infTrTy, kArrows(
				kApps(kernel.Const(opsem.ValidInfTrace), p2, kernel.Var(1)),
				kApps(kernel.Const(opsem.ValidInfTrace), p2, kernel.Var(0)),
				kEq(sysCfgTy, kernel.App(kernel.Var(1), kernel.Const(opsem.NatZero)), initEntry),
				kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initEntry),
				kSafetyPrefixAgree(kernel.Var(1), kernel.Var(0)),
			)))
		}
	case Rung3Liveness:
		fairCtor := opsem.FairnessNo
		switch ob.Fairness {
		case "WeakFair":
			fairCtor = opsem.FairnessWeak
		case "StrongFair":
			fairCtor = opsem.FairnessStrong
		}
		anyAction := kernel.Lam("_", sysCfgTy, kernel.Lam("_", sysCfgTy, kernel.Const(opsem.TrueType)))
		// Under [p, tr]: p=1, tr=0.
		p1 := kernel.Var(1)
		progStepAct := kApps(kernel.Const(live.ProgAction), p1, anyAction)
		body = kernel.Pi("tr", infTrTy, kArrows(
			kApps(kernel.Const(opsem.FairInfTrace), p1, kernel.Const(fairCtor), progStepAct, kernel.Var(0)),
			kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initWith(p1, entryIDTerm)),
			kExists(natTy, kernel.Lam("n", natTy,
				kExists(gTy, kernel.Lam("g", gTy,
					kEq(sysCfgTy, kernel.App(kernel.Var(2), kernel.Var(1)), kernel.App(kernel.Const(opsem.SysConfigTerminated), kernel.Var(0))),
				)),
			)),
		))
	case Rung3HyperRefines:
		// Under [p, tri]: p=1, tri=0; under [p, tri, trs]: p=2, tri=1, trs=0.
		p1 := kernel.Var(1)
		p2 := kernel.Var(2)
		body = kernel.Pi("tri", infTrTy, kArrows(
			kApps(kernel.Const(opsem.ValidInfTrace), p1, kernel.Var(0)),
			kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initWith(p1, entryIDTerm)),
			kExists(infTrTy, kernel.Lam("trs", infTrTy, kAnd(
				kApps(kernel.Const(opsem.ValidInfTrace), p2, kernel.Var(0)),
				kAnd(
					kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initWith(p2, modelIDTerm)),
					kOneSideAgree(kernel.Var(1), kernel.Var(0)),
				),
			))),
		))
	default:
		// Under [p, tr]: p=1, tr=0.
		p1 := kernel.Var(1)
		body = kernel.Pi("tr", infTrTy, kArrows(
			kApps(kernel.Const(opsem.ValidInfTrace), p1, kernel.Var(0)),
			kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), initWith(p1, entryIDTerm)),
			kernel.Pi("n", natTy, kAnd(
				kNot(kEq(sysCfgTy, kernel.App(kernel.Var(1), kernel.Var(0)), kernel.Const(opsem.SysConfigUB))),
				kernel.Pi("pv", valTy, kernel.Pi("g", gTy,
					kNot(kEq(sysCfgTy, kernel.App(kernel.Var(3), kernel.Var(2)), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))),
				)),
			)),
		))
	}
	return kernel.Let("p", progTy, pTerm, body)
}

func isVerifyPkgPath(sym string) bool {
	return strings.Contains(sym, "go-verify.") || strings.HasPrefix(sym, "verify.")
}

func verifyVMethod(ex *coreir.Expr) (string, bool) {
	if ex == nil || ex.Kind != coreir.ExprCall {
		return "", false
	}
	if isVerifyPkgPath(ex.CalleeSym) && (strings.Contains(ex.CalleeSym, "(*V).") || strings.Contains(ex.CalleeSym, ".V.")) {
		if idx := strings.LastIndexByte(ex.CalleeSym, '.'); idx >= 0 {
			return ex.CalleeSym[idx+1:], true
		}
	}
	if ex.Fun != nil && ex.Fun.Kind == coreir.ExprSelector && isPropMethod(ex.Fun.Sel) && isVerifyVReceiver(ex.Fun.X) {
		return ex.Fun.Sel, true
	}
	return "", false
}

func isVerifyVNamedType(t coreir.Type) bool {
	return t.Kind == coreir.TypeNamed && (strings.HasSuffix(t.Sym, "go-verify.V") || t.Sym == "verify.V")
}

func isVerifyVType(t coreir.Type) bool {
	if t.Kind == coreir.TypePtr && t.Elem != nil {
		t = *t.Elem
	}
	return isVerifyVNamedType(t)
}

func isVerifyVReceiver(rx *coreir.Expr) bool {
	if rx == nil {
		return false
	}
	return isVerifyVType(rx.Type)
}

func isVerifySpecFunc(fn *coreir.Func) bool {
	if fn == nil || fn.IsClosure || fn.IsMethod || !strings.HasPrefix(fn.Name, "Verify") {
		return false
	}
	if len(fn.Params) != 1 {
		return false
	}
	pt := fn.Params[0].Type
	return pt.Kind == coreir.TypePtr && pt.Elem != nil && isVerifyVNamedType(*pt.Elem)
}

func verifyPkgFunc(sym string) (string, bool) {
	if !isVerifyPkgPath(sym) {
		return "", false
	}
	if strings.Contains(sym, "(*V).") || strings.Contains(sym, ".V.") || strings.Contains(sym, "(*Run).") {
		return "", false
	}
	base := sym
	if br := strings.IndexByte(base, '['); br >= 0 {
		base = base[:br]
	}
	if idx := strings.LastIndexByte(base, '.'); idx >= 0 {
		return base[idx+1:], true
	}
	return base, true
}

func proofAnchorFunc(sym string) (string, bool) {
	if !strings.Contains(sym, "go-verify/proof.") && !strings.HasPrefix(sym, "proof.") {
		return "", false
	}
	idx := strings.LastIndexByte(sym, '.')
	if idx < 0 {
		return "", false
	}
	switch sym[idx+1:] {
	case "Loop":
		return "loop", true
	case "Label":
		return "label", true
	case "Call":
		return "call", true
	default:
		return "", false
	}
}

func lookupLocalFunc(prog *coreir.Program, sym string) *coreir.Func {
	if sym == "" || prog == nil {
		return nil
	}
	if fn := prog.Funcs[sym]; fn != nil {
		return fn
	}
	if prog.PkgPath != "" {
		if fn := prog.Funcs[prog.PkgPath+"."+sym]; fn != nil {
			return fn
		}
	}
	return nil
}

func bindCallParams(callee *coreir.Func, args []coreir.Expr, callerBinds map[string]coreir.Expr) map[string]coreir.Expr {
	out := make(map[string]coreir.Expr, len(callee.Params))
	for i, p := range callee.Params {
		if i < len(args) {
			out[p.Name] = resolveExprBinding(args[i], callerBinds)
		}
	}
	return out
}

func resolveExprBinding(ex coreir.Expr, bindings map[string]coreir.Expr) coreir.Expr {
	seen := make(map[string]bool)
	cur := ex
	for {
		if cur.Kind == coreir.ExprConv && cur.X != nil {
			cur = *cur.X
			continue
		}
		if cur.Kind != coreir.ExprIdent || seen[cur.Name] {
			break
		}
		seen[cur.Name] = true
		next, ok := bindings[cur.Name]
		if !ok {
			break
		}
		cur = next
	}
	return cur
}

func cloneExprMap(m map[string]coreir.Expr) map[string]coreir.Expr {
	if len(m) == 0 {
		return make(map[string]coreir.Expr)
	}
	out := make(map[string]coreir.Expr, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func extractIntLit(ex coreir.Expr) (int, bool) {
	if ex.Kind != coreir.ExprLit || ex.Lit == nil || ex.Lit.Kind != coreir.LitInt {
		return 0, false
	}
	var n int
	if _, err := fmt.Sscanf(ex.Lit.Exact, "%d", &n); err == nil {
		return n, true
	}
	if _, err := fmt.Sscanf(ex.Lit.Text, "%d", &n); err == nil {
		return n, true
	}
	return 0, false
}

func formatExpr(ex coreir.Expr) string {
	switch ex.Kind {
	case coreir.ExprConv:
		if ex.X != nil {
			return formatExpr(*ex.X)
		}
		return "<conv>"
	case coreir.ExprIdent:
		if ex.Sym != "" {
			return ex.Sym
		}
		return ex.Name
	case coreir.ExprLit:
		if ex.Lit == nil {
			return "<lit>"
		}
		switch ex.Lit.Kind {
		case coreir.LitBool:
			if ex.Lit.Bool {
				return "true"
			}
			return "false"
		case coreir.LitInt:
			if ex.Lit.Exact != "" {
				return ex.Lit.Exact
			}
			return ex.Lit.Text
		case coreir.LitString:
			return ex.Lit.Text
		default:
			return "<lit>"
		}
	case coreir.ExprClosure:
		return ex.FuncSym
	case coreir.ExprSelector:
		if ex.X != nil {
			return formatExpr(*ex.X) + "." + ex.Sel
		}
		return ex.Sel
	case coreir.ExprCall:
		if ex.CalleeSym != "" {
			return ex.CalleeSym
		}
		if ex.Fun != nil {
			return formatExpr(*ex.Fun)
		}
		return "<call>"
	default:
		if ex.Sym != "" {
			return ex.Sym
		}
		if ex.Name != "" {
			return ex.Name
		}
		return "<expr>"
	}
}
