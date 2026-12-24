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
	"cmd/verify/internal/logic/csl"
	"cmd/verify/internal/logic/live"
	"cmd/verify/internal/logic/opsem"
	"cmd/verify/internal/logic/rel"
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
	Declassifications []string
	Assumptions       []tcb.Entry
	RefModels         []tcb.Entry
	Anchors           []coreir.AnchorKey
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
	fairness   string
	crashable  bool
}

func (e envSummary) merge(other envSummary) envSummary {
	out := e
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
	if prog == nil {
		return nil, fmt.Errorf("elab: nil coreir program")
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

	pTerm, err := EmbedTargetProgram(prog)
	if err != nil {
		return nil, fmt.Errorf("elab: embed target program %s: %w", prog.PkgPath, err)
	}

	var obligations []SpecObligation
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
			obligations = append(obligations, sc.finalize(pTerm))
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
			obligations = append(obligations, sc.finalize(pTerm))
		}
	}

	return obligations, nil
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
			case "Sequential", "Atomic", "AdversarialNet", "CostTracked":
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

func (c *specCollector) finalize(pTerm kernel.Term) SpecObligation {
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
		fairness = "NoFairness"
	}
	ob := SpecObligation{
		Name:              c.obName,
		Class:             c.class,
		Fairness:          fairness,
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

func kEq(ty, a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const("Eq", kernel.Succ(kernel.Zero())), ty, a, b)
}

func kNot(a kernel.Term) kernel.Term {
	return kernel.App(kernel.Const(opsem.Not), a)
}

func kAnd(a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.And), a, b)
}

func kOr(a, b kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.Or), a, b)
}

func kExists(ty, pred kernel.Term) kernel.Term {
	return kApps(kernel.Const(opsem.Exists, kernel.Succ(kernel.Zero())), ty, pred)
}

// buildObligationProp constructs a genuine, non-tautological, closed
// kernel.Term proposition of exact type Prop specialized directly to the
// embedded target program pTerm (never universally quantified over arbitrary p
// and never dischargeable by a bare library constant reference).
//
// Exact specialized shapes emitted:
//   - Rung123Safety:      (CSL.AdequacyInfTrace pTerm)
//   - Rung123KSafety k=2: (Rel.ApplyRelContract pTerm)
//   - Rung123KSafety k>2: (∀ k, Rel.AssumeRelKContract k pTerm P Q → Rel.RelHoareK k pTerm P Q)
//   - Rung3Liveness (WeakFair):   (Live.LeadsToWFWeak pTerm)
//   - Rung3Liveness (StrongFair): (Live.LeadsToWFStrong pTerm)
//   - Rung3Liveness (NoFairness): Live.LeadsToWFWeak shape at pTerm with Fairness.noFairness
//     (intentionally lacks IsWeakOrStrong so it cannot be discharged without fairness)
//   - Rung3HyperRefines:  (Rel.RefinesSim pTerm)
func buildObligationProp(ob SpecObligation, kTraces int, pTerm kernel.Term) kernel.Term {
	progTy := kernel.Const(opsem.ProgramType)
	natTy := kernel.Const(opsem.NatType)
	infTrTy := kernel.Const(opsem.InfTraceType)
	sysCfgTy := kernel.Const(opsem.SysConfigType)

	// Note: pTerm is always closed (produced by opsem.EmbedProgram), so no
	// de Bruijn shifting of pTerm is required under binders.
	switch ob.Class {
	case Rung123Safety:
		gTy := kernel.Const(opsem.GlobalStateType)
		gPredTy := kernel.Arrow(gTy, kernel.Prop())
		valTy := kernel.Const(opsem.ValType)
		sysPredTy := kernel.Arrow(sysCfgTy, kernel.Prop())
		// Outer binders: 2=I, 1=Inv, 0=tr
		return kernel.Pi("I", gPredTy, kernel.Pi("Inv", sysPredTy, kernel.Pi("tr", infTrTy,
			kArrows(
				kApps(kernel.Const(opsem.ValidInfTrace), pTerm, kernel.Var(0)),
				kernel.App(kernel.Var(1), kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero))),
				kernel.Pi("c", sysCfgTy, kernel.Arrow(kernel.App(kernel.Var(2), kernel.Var(0)), kApps(kernel.Const(csl.InvHolds), kernel.Var(3), kernel.Var(0)))),
				kernel.Pi("c", sysCfgTy, kernel.Pi("c'", sysCfgTy, kArrows(
					kernel.App(kernel.Var(3), kernel.Var(1)),
					kApps(kernel.Const(opsem.SysStep), pTerm, kernel.Var(1), kernel.Var(0)),
					kernel.App(kernel.Var(3), kernel.Var(0)),
				))),
				kernel.Pi("n", natTy,
					kAnd(
						kNot(kEq(sysCfgTy, kernel.App(kernel.Var(1), kernel.Var(0)), kernel.Const(opsem.SysConfigUB))),
						kAnd(
							kernel.Pi("pv", valTy, kernel.Pi("g", gTy, kNot(kEq(sysCfgTy, kernel.App(kernel.Var(3), kernel.Var(2)), kApps(kernel.Const(opsem.SysConfigPanicked), kernel.Var(1), kernel.Var(0)))))),
							kApps(kernel.Const(csl.InvHolds), kernel.Var(3), kernel.App(kernel.Var(1), kernel.Var(0))),
						),
					),
				),
			),
		)))
	case Rung123KSafety:
		if kTraces > 2 {
			// ∀ k : Nat, ∀ P Q : KRelPred, AssumeRelKContract k pTerm P Q -> RelHoareK k pTerm P Q
			kRelTy := kernel.Const(rel.KRelPredType)
			return kernel.Pi("k", natTy, kernel.Pi("P", kRelTy, kernel.Pi("Q", kRelTy,
				kernel.Arrow(
					kApps(kernel.Const(rel.AssumeRelKContract), kernel.Var(2), pTerm, kernel.Var(1), kernel.Var(0)),
					kApps(kernel.Const(rel.RelHoareK), kernel.Var(2), pTerm, kernel.Var(1), kernel.Var(0)),
				),
			)))
		}
		// ∀ P Q : RelPred, AssumeRelContract pTerm P Q -> RelHoare pTerm P Q
		relTy := kernel.Const(rel.RelPredType)
		return kernel.Pi("P", relTy, kernel.Pi("Q", relTy,
			kernel.Arrow(
				kApps(kernel.Const(rel.AssumeRelContract), pTerm, kernel.Var(1), kernel.Var(0)),
				kApps(kernel.Const(rel.RelHoare), pTerm, kernel.Var(1), kernel.Var(0)),
			),
		))
	case Rung3Liveness:
		fairCtor := opsem.FairnessNo
		switch ob.Fairness {
		case "WeakFair":
			fairCtor = opsem.FairnessWeak
		case "StrongFair":
			fairCtor = opsem.FairnessStrong
		}
		actTy := kernel.Const(opsem.ActionType)
		statePredTy := kernel.Arrow(sysCfgTy, kernel.Prop())
		succN := kernel.App(kernel.Const(opsem.NatSucc), kernel.Var(0))
		// Outer binders: 4=A, 3=tr, 2=P, 1=Q, 0=rank
		enabledPrem := func(A, tr, P, Q kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kApps(kernel.Const(opsem.Enabled), kApps(kernel.Const(live.ProgAction), pTerm, kShift(A, 1)), kernel.App(kShift(tr, 1), kernel.Var(0))),
			))
		}
		nonIncPrem := func(tr, P, Q, rank kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kOr(
					kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
					kAnd(
						kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
						kApps(kernel.Const(opsem.NatLe),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
					),
				),
			))
		}
		decPrem := func(A, tr, P, Q, rank kernel.Term) kernel.Term {
			return kernel.Pi("n", natTy, kArrows(
				kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), kernel.Var(0))),
				kNot(kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
				kApps(kernel.Const(opsem.Taken), kApps(kernel.Const(live.ProgAction), pTerm, kShift(A, 1)), kShift(tr, 1), kernel.Var(0)),
				kOr(
					kernel.App(kShift(Q, 1), kernel.App(kShift(tr, 1), succN)),
					kAnd(
						kernel.App(kShift(P, 1), kernel.App(kShift(tr, 1), succN)),
						kApps(kernel.Const(opsem.NatLt),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), succN)),
							kernel.App(kShift(rank, 1), kernel.App(kShift(tr, 1), kernel.Var(0)))),
					),
				),
			))
		}
		return kernel.Pi("A", actTy, kernel.Pi("tr", infTrTy,
			kernel.Pi("P", statePredTy, kernel.Pi("Q", statePredTy, kernel.Pi("rank", kernel.Arrow(sysCfgTy, natTy),
				kArrows(
					kApps(kernel.Const(opsem.FairInfTrace), pTerm, kernel.Const(fairCtor), kApps(kernel.Const(live.ProgAction), pTerm, kernel.Var(4)), kernel.Var(3)),
					enabledPrem(kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(1)),
					nonIncPrem(kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					decPrem(kernel.Var(4), kernel.Var(3), kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					kApps(kernel.Const(live.LeadsTo), kernel.Var(3), kernel.Var(2), kernel.Var(1)),
				),
			))),
		))
	case Rung3HyperRefines:
		simRelTy := kArrows(sysCfgTy, sysCfgTy, kernel.Prop())
		// Outer binders: 3=pS, 2=R, 1=c0i, 0=c0s
		return kernel.Pi("pS", progTy, kernel.Pi("R", simRelTy,
			kernel.Pi("c0i", sysCfgTy, kernel.Pi("c0s", sysCfgTy,
				kArrows(
					kApps(kernel.Const(rel.Simulates), pTerm, kernel.Var(3), kernel.Var(2)),
					kApps(kernel.Var(2), kernel.Var(1), kernel.Var(0)),
					kernel.Pi("tri", infTrTy,
						kArrows(
							kApps(kernel.Const(opsem.ValidInfTrace), pTerm, kernel.Var(0)),
							kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), kernel.Var(2)),
							kExists(infTrTy, kernel.Lam("trs", infTrTy,
								kAnd(
									kApps(kernel.Const(opsem.ValidInfTrace), kernel.Var(5), kernel.Var(0)),
									kAnd(
										kEq(sysCfgTy, kernel.App(kernel.Var(0), kernel.Const(opsem.NatZero)), kernel.Var(2)),
										kernel.Pi("n", natTy, kApps(kernel.Var(5), kernel.App(kernel.Var(2), kernel.Var(0)), kernel.App(kernel.Var(1), kernel.Var(0)))),
									),
								),
							)),
						),
					),
				),
			)),
		))
	default:
		return kernel.Pi("tr", infTrTy,
			kernel.Arrow(
				kApps(kernel.Const(opsem.ValidInfTrace), pTerm, kernel.Var(0)),
				kernel.Pi("n", natTy, kernel.App(kernel.Const(csl.IsSafe), kernel.App(kernel.Var(1), kernel.Var(0)))),
			),
		)
	}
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
