// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"cmd/verify/internal/coreir"
	"cmd/verify/internal/elab"
	"cmd/verify/internal/tcb"
)

// VC represents a single extracted verification condition for a Core Go IR
// program and specification obligation.
type VC struct {
	Name       string
	Kind       string // "bounds", "div_zero", "nil_deref", "assert", "panic_free", "race_free", "csl_frame", "noninterference", "refinement", "liveness"
	FuncSym    string
	Message    string
	Discharged bool
	Engine     string // "lia", "bv", "csl", "cc", "opsem", "interp"
}

// checkTrap8 enforces Trap #8: a 1-trace AssumeContract is forbidden in
// k-safety or hyper-refinement obligations.
func checkTrap8(spec elab.SpecObligation) error {
	if spec.Class != elab.Rung123KSafety && spec.Class != elab.Rung3HyperRefines {
		return nil
	}
	for _, a := range spec.Assumptions {
		if a.Kind == tcb.KindAssumeContract {
			return &elab.RefinementParadoxError{
				Obligation: spec.Name,
				Class:      spec.Class,
				Symbol:     a.Symbol,
				Reason:     "1-trace AssumeContract is forbidden in k-safety/refinement proofs; use AssumeRelContract, verified code, or RefModel",
			}
		}
	}
	return nil
}

// ExtractVCs analyzes the entry workload and reachable Core Go IR functions in
// prog for spec, extracting modular safety, concurrency/CSL, relational, and
// liveness verification conditions and discharging local linear/BV guards
// where possible.
func ExtractVCs(prog *coreir.Program, spec elab.SpecObligation) ([]VC, error) {
	if prog == nil {
		return nil, fmt.Errorf("auto/vcgen: nil coreir program")
	}
	if err := checkTrap8(spec); err != nil {
		return nil, err
	}

	// Locate the VerifyXxx function for this obligation (strip "/Method[i]" suffix if any).
	baseName := spec.Name
	if idx := strings.IndexByte(baseName, '/'); idx >= 0 {
		baseName = baseName[:idx]
	}

	var roots []*coreir.Func
	funcKeys := make([]string, 0, len(prog.Funcs))
	for k := range prog.Funcs {
		funcKeys = append(funcKeys, k)
	}
	slices.Sort(funcKeys)
	for _, k := range funcKeys {
		fn := prog.Funcs[k]
		if fn != nil && (fn.Name == baseName || fn.Sym == baseName) {
			roots = append(roots, fn)
		}
	}
	// If no matching VerifyXxx function was found, scan all non-nil functions deterministically.
	if len(roots) == 0 {
		for _, k := range funcKeys {
			if fn := prog.Funcs[k]; fn != nil {
				roots = append(roots, fn)
			}
		}
	}

	// Collect reachable functions via deterministic DFS.
	visited := make(map[string]bool)
	var reachable []*coreir.Func
	var collectReach func(fn *coreir.Func)
	var walkExprReach func(ex *coreir.Expr)
	var walkStmtReach func(st coreir.Stmt)

	walkExprReach = func(ex *coreir.Expr) {
		if ex == nil {
			return
		}
		if ex.Kind == coreir.ExprClosure && ex.FuncSym != "" {
			if sub := prog.Funcs[ex.FuncSym]; sub != nil {
				collectReach(sub)
			}
		}
		if ex.Kind == coreir.ExprCall && ex.CalleeSym != "" {
			if sub := lookupCoreIRFunc(prog, ex.CalleeSym); sub != nil {
				collectReach(sub)
			}
		}
		for _, s := range ex.Init {
			walkStmtReach(s)
		}
		walkExprReach(ex.X)
		walkExprReach(ex.Y)
		walkExprReach(ex.Fun)
		walkExprReach(ex.Index)
		walkExprReach(ex.Low)
		walkExprReach(ex.High)
		walkExprReach(ex.Max)
		walkExprReach(ex.Key)
		walkExprReach(ex.Value)
		walkExprReach(ex.Len)
		walkExprReach(ex.Cap)
		for i := range ex.Args {
			walkExprReach(&ex.Args[i])
		}
	}

	walkStmtReach = func(st coreir.Stmt) {
		walkExprReach(st.Target)
		walkExprReach(st.Value)
		walkExprReach(st.Expr)
		walkExprReach(st.Cond)
		walkExprReach(st.Key)
		walkExprReach(st.X)
		walkExprReach(st.Chan)
		walkExprReach(st.Call)
		for i := range st.Lhs {
			walkExprReach(&st.Lhs[i])
		}
		for i := range st.Rhs {
			walkExprReach(&st.Rhs[i])
		}
		for i := range st.Results {
			walkExprReach(&st.Results[i])
		}
		for _, s := range st.Init {
			walkStmtReach(s)
		}
		if st.Post != nil {
			walkStmtReach(*st.Post)
		}
		for _, s := range st.Body {
			walkStmtReach(s)
		}
		for _, s := range st.Else {
			walkStmtReach(s)
		}
		for _, cc := range st.Cases {
			for i := range cc.List {
				walkExprReach(&cc.List[i])
			}
			for _, s := range cc.Body {
				walkStmtReach(s)
			}
		}
		for _, cc := range st.CommCases {
			if cc.Comm != nil {
				walkStmtReach(*cc.Comm)
			}
			for _, s := range cc.Body {
				walkStmtReach(s)
			}
		}
	}

	collectReach = func(fn *coreir.Func) {
		if fn == nil || visited[fn.Sym] {
			return
		}
		visited[fn.Sym] = true
		reachable = append(reachable, fn)
		for _, st := range fn.Body {
			walkStmtReach(st)
		}
	}

	for _, r := range roots {
		collectReach(r)
	}

	ctx := &vcExtractor{
		prog: prog,
		spec: spec,
	}
	for _, fn := range reachable {
		ctx.extractFunc(fn)
	}

	// Add top-level property-class VCs.
	switch spec.Class {
	case elab.Rung123KSafety:
		ctx.addVC(VC{
			Name:    spec.Name + "/noninterference",
			Kind:    "noninterference",
			FuncSym: baseName,
			Message: "2-safety observation prefix and termination agreement across executions",
			Engine:  "opsem",
		})
	case elab.Rung3HyperRefines:
		ctx.addVC(VC{
			Name:    spec.Name + "/refinement",
			Kind:    "refinement",
			FuncSym: baseName,
			Message: "implementation traces refine sequential model observations",
			Engine:  "opsem",
		})
	case elab.Rung3Liveness:
		msg := fmt.Sprintf("termination / progress under %s fairness", spec.Fairness)
		discharged := false
		if spec.Fairness == "" || spec.Fairness == "NoFairness" {
			msg = "liveness under NoFairness cannot prevent infinite stuttering"
		}
		ctx.addVC(VC{
			Name:       spec.Name + "/liveness",
			Kind:       "liveness",
			FuncSym:    baseName,
			Message:    msg,
			Discharged: discharged,
			Engine:     "opsem",
		})
	}

	return ctx.vcs, nil
}

type pathFacts struct {
	nonNil  map[string]bool
	nonZero map[string]bool
	ineqs   []NatIneq
	vars    map[string]bool
}

func newPathFacts() *pathFacts {
	return &pathFacts{
		nonNil:  make(map[string]bool),
		nonZero: make(map[string]bool),
		vars:    make(map[string]bool),
	}
}

func (f *pathFacts) clone() *pathFacts {
	out := newPathFacts()
	for k, v := range f.nonNil {
		out.nonNil[k] = v
	}
	for k, v := range f.nonZero {
		out.nonZero[k] = v
	}
	for k, v := range f.vars {
		out.vars[k] = v
	}
	out.ineqs = append(out.ineqs, f.ineqs...)
	return out
}

func (f *pathFacts) addCond(cond *coreir.Expr, negated bool) {
	if cond == nil {
		return
	}
	switch cond.Kind {
	case coreir.ExprUnary:
		if cond.Op == "!" || cond.Op == "NOT" {
			f.addCond(cond.X, !negated)
		}
	case coreir.ExprBinary:
		op := cond.Op
		if !negated && (op == "&&" || op == "ANDAND") {
			f.addCond(cond.X, false)
			f.addCond(cond.Y, false)
			return
		}
		if negated && (op == "||" || op == "OROR") {
			f.addCond(cond.X, true)
			f.addCond(cond.Y, true)
			return
		}
		// Track p != nil / p == nil
		if (op == "!=" || op == "NE") && !negated || (op == "==" || op == "EQ") && negated {
			if cond.X != nil && cond.X.Kind == coreir.ExprIdent && cond.Y != nil && cond.Y.Kind == coreir.ExprNil {
				f.nonNil[cond.X.Name] = true
			} else if cond.Y != nil && cond.Y.Kind == coreir.ExprIdent && cond.X != nil && cond.X.Kind == coreir.ExprNil {
				f.nonNil[cond.Y.Name] = true
			}
			if cond.X != nil && cond.X.Kind == coreir.ExprIdent {
				if v, ok := extractCoreIRInt(cond.Y); ok && v == 0 {
					f.nonZero[cond.X.Name] = true
				}
			}
		}
		// Track linear inequalities for LIA bounds discharge.
		if ineq, vs, ok := extractLinearCond(cond, negated); ok {
			f.ineqs = append(f.ineqs, ineq)
			for _, v := range vs {
				f.vars[v] = true
			}
		}
	}
}

func extractLinearExpr(ex *coreir.Expr) (LinearExpr, []string, bool) {
	if ex == nil {
		return LinearExpr{}, nil, false
	}
	switch ex.Kind {
	case coreir.ExprLit:
		if v, ok := extractCoreIRInt(ex); ok && v >= 0 {
			return ConstExpr(v), nil, true
		}
	case coreir.ExprIdent:
		return VarExpr(ex.Name), []string{ex.Name}, true
	case coreir.ExprCall:
		if ex.CallKind == coreir.CallBuiltin && (ex.CalleeSym == "len" || strings.HasSuffix(ex.CalleeSym, ".len")) && len(ex.Args) == 1 {
			if ex.Args[0].Kind == coreir.ExprIdent {
				nm := "len_" + ex.Args[0].Name
				return VarExpr(nm), []string{nm}, true
			}
		}
	case coreir.ExprBinary:
		if ex.Op == "+" || ex.Op == "ADD" {
			lx, vx, ok1 := extractLinearExpr(ex.X)
			ly, vy, ok2 := extractLinearExpr(ex.Y)
			if ok1 && ok2 {
				return AddExpr(lx, ly), append(vx, vy...), true
			}
		}
	}
	return LinearExpr{}, nil, false
}

func extractLinearCond(ex *coreir.Expr, negated bool) (NatIneq, []string, bool) {
	if ex == nil || ex.Kind != coreir.ExprBinary {
		return NatIneq{}, nil, false
	}
	lhs, vl, ok1 := extractLinearExpr(ex.X)
	rhs, vr, ok2 := extractLinearExpr(ex.Y)
	if !ok1 || !ok2 {
		return NatIneq{}, nil, false
	}
	vs := append(vl, vr...)
	op := ex.Op
	if negated {
		switch op {
		case "<", "LT":
			op = ">="
		case "<=", "LE":
			op = ">"
		case ">", "GT":
			op = "<="
		case ">=", "GE":
			op = "<"
		default:
			return NatIneq{}, nil, false
		}
	}
	switch op {
	case "<", "LT":
		return NatIneq{LHS: lhs, RHS: rhs, Strict: true}, vs, true
	case "<=", "LE":
		return NatIneq{LHS: lhs, RHS: rhs, Strict: false}, vs, true
	case ">", "GT":
		return NatIneq{LHS: rhs, RHS: lhs, Strict: true}, vs, true
	case ">=", "GE":
		return NatIneq{LHS: rhs, RHS: lhs, Strict: false}, vs, true
	default:
		return NatIneq{}, nil, false
	}
}

func (f *pathFacts) proveIneq(goal NatIneq, extraVars []string) bool {
	if len(f.ineqs) == 0 {
		return false
	}
	varSet := make(map[string]bool, len(f.vars)+len(extraVars))
	for v := range f.vars {
		varSet[v] = true
	}
	for _, v := range extraVars {
		varSet[v] = true
	}
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	slices.Sort(vars)

	// Negate goal: !(lhs <= rhs) is rhs < lhs; !(lhs < rhs) is rhs <= lhs.
	negGoal := NatIneq{LHS: goal.RHS, RHS: goal.LHS, Strict: !goal.Strict}
	all := make([]NatIneq, 0, len(f.ineqs)+1)
	all = append(all, f.ineqs...)
	all = append(all, negGoal)

	res, err := FindFarkasRefutation(vars, all)
	return err == nil && res != nil && res.Refuted
}

type vcExtractor struct {
	prog    *coreir.Program
	spec    elab.SpecObligation
	vcs     []VC
	counter int
}

func (x *vcExtractor) addVC(vc VC) {
	x.vcs = append(x.vcs, vc)
}

func (x *vcExtractor) nextName(fnSym, kind string) string {
	x.counter++
	return fmt.Sprintf("%s/%s#%d", fnSym, kind, x.counter)
}

func (x *vcExtractor) extractFunc(fn *coreir.Func) {
	facts := newPathFacts()
	for _, st := range fn.Body {
		x.walkStmt(fn.Sym, st, facts)
	}
}

func (x *vcExtractor) walkStmt(fnSym string, st coreir.Stmt, facts *pathFacts) {
	for _, s := range st.Init {
		x.walkStmt(fnSym, s, facts)
	}
	switch st.Kind {
	case coreir.StmtPanic:
		x.walkExpr(fnSym, st.Expr, facts)
		x.addVC(VC{
			Name:       x.nextName(fnSym, "panic_free"),
			Kind:       "panic_free",
			FuncSym:    fnSym,
			Message:    "reachable panic statement",
			Discharged: false,
			Engine:     "opsem",
		})
	case coreir.StmtIf:
		x.walkExpr(fnSym, st.Cond, facts)
		thenFacts := facts.clone()
		thenFacts.addCond(st.Cond, false)
		for _, s := range st.Body {
			x.walkStmt(fnSym, s, thenFacts)
		}
		elseFacts := facts.clone()
		elseFacts.addCond(st.Cond, true)
		for _, s := range st.Else {
			x.walkStmt(fnSym, s, elseFacts)
		}
		// If the then-branch always returns, the negated condition holds after the if!
		if stmtsAlwaysReturn(st.Body) {
			facts.addCond(st.Cond, true)
		}
		return
	case coreir.StmtFor:
		x.walkExpr(fnSym, st.Cond, facts)
		bodyFacts := facts.clone()
		bodyFacts.addCond(st.Cond, false)
		for _, s := range st.Body {
			x.walkStmt(fnSym, s, bodyFacts)
		}
		if st.Post != nil {
			x.walkStmt(fnSym, *st.Post, bodyFacts)
		}
		return
	case coreir.StmtGo:
		x.walkExpr(fnSym, st.Call, facts)
		x.addVC(VC{
			Name:    x.nextName(fnSym, "race_free"),
			Kind:    "race_free",
			FuncSym: fnSym,
			Message: "spawned goroutine must be data-race free",
			Engine:  "csl",
		})
	case coreir.StmtSend:
		x.walkExpr(fnSym, st.Chan, facts)
		x.walkExpr(fnSym, st.Value, facts)
		x.addVC(VC{
			Name:    x.nextName(fnSym, "csl_frame"),
			Kind:    "csl_frame",
			FuncSym: fnSym,
			Message: "channel send must not target nil or closed channel",
			Engine:  "csl",
		})
	case coreir.StmtClose:
		x.walkExpr(fnSym, st.Chan, facts)
		x.addVC(VC{
			Name:    x.nextName(fnSym, "csl_frame"),
			Kind:    "csl_frame",
			FuncSym: fnSym,
			Message: "channel close must not target nil or already-closed channel",
			Engine:  "csl",
		})
	default:
		x.walkExpr(fnSym, st.Target, facts)
		x.walkExpr(fnSym, st.Value, facts)
		x.walkExpr(fnSym, st.Expr, facts)
		x.walkExpr(fnSym, st.Cond, facts)
		x.walkExpr(fnSym, st.Key, facts)
		x.walkExpr(fnSym, st.X, facts)
		x.walkExpr(fnSym, st.Chan, facts)
		x.walkExpr(fnSym, st.Call, facts)
		for i := range st.Lhs {
			x.walkExpr(fnSym, &st.Lhs[i], facts)
		}
		for i := range st.Rhs {
			x.walkExpr(fnSym, &st.Rhs[i], facts)
		}
		for i := range st.Results {
			x.walkExpr(fnSym, &st.Results[i], facts)
		}
		for _, s := range st.Body {
			x.walkStmt(fnSym, s, facts)
		}
		for _, s := range st.Else {
			x.walkStmt(fnSym, s, facts)
		}
		for _, cc := range st.Cases {
			for i := range cc.List {
				x.walkExpr(fnSym, &cc.List[i], facts)
			}
			for _, s := range cc.Body {
				x.walkStmt(fnSym, s, facts)
			}
		}
		for _, cc := range st.CommCases {
			if cc.Comm != nil {
				x.walkStmt(fnSym, *cc.Comm, facts)
			}
			for _, s := range cc.Body {
				x.walkStmt(fnSym, s, facts)
			}
		}
	}
}

func (x *vcExtractor) walkExpr(fnSym string, ex *coreir.Expr, facts *pathFacts) {
	if ex == nil {
		return
	}
	for _, s := range ex.Init {
		x.walkStmt(fnSym, s, facts)
	}
	switch ex.Kind {
	case coreir.ExprBinary:
		x.walkExpr(fnSym, ex.X, facts)
		x.walkExpr(fnSym, ex.Y, facts)
		if ex.Op == "/" || ex.Op == "%" || ex.Op == "DIV" || ex.Op == "MOD" {
			vc := VC{
				Name:    x.nextName(fnSym, "div_zero"),
				Kind:    "div_zero",
				FuncSym: fnSym,
				Message: fmt.Sprintf("divisor of %s must be non-zero", ex.Op),
				Engine:  "bv",
			}
			if v, ok := extractCoreIRInt(ex.Y); ok {
				if v != 0 {
					vc.Discharged = true
				} else {
					vc.Message = fmt.Sprintf("division by zero (%s 0)", ex.Op)
				}
			} else if ex.Y != nil && ex.Y.Kind == coreir.ExprIdent && facts.nonZero[ex.Y.Name] {
				vc.Discharged = true
			}
			x.addVC(vc)
		}
	case coreir.ExprIndex:
		x.walkExpr(fnSym, ex.X, facts)
		x.walkExpr(fnSym, ex.Index, facts)
		vc := VC{
			Name:    x.nextName(fnSym, "bounds"),
			Kind:    "bounds",
			FuncSym: fnSym,
			Message: "index expression must be within slice/array bounds",
			Engine:  "lia",
		}
		if ex.X != nil && ex.X.Type.Kind == coreir.TypeArray && ex.X.Type.Len > 0 {
			if idxVal, ok := extractCoreIRInt(ex.Index); ok {
				if idxVal >= 0 && int64(idxVal) < ex.X.Type.Len {
					vc.Discharged = true
				} else {
					vc.Message = fmt.Sprintf("array index %d out of bounds [0, %d)", idxVal, ex.X.Type.Len)
				}
			}
		}
		if !vc.Discharged && ex.X != nil && ex.X.Kind == coreir.ExprIdent {
			if idxExpr, vs, ok := extractLinearExpr(ex.Index); ok {
				lenName := "len_" + ex.X.Name
				goal := NatIneq{LHS: idxExpr, RHS: VarExpr(lenName), Strict: true}
				if facts.proveIneq(goal, append(vs, lenName)) {
					vc.Discharged = true
				}
			}
		}
		x.addVC(vc)
	case coreir.ExprUnary:
		x.walkExpr(fnSym, ex.X, facts)
		if ex.Op == "*" || ex.Op == "DEREF" {
			vc := VC{
				Name:    x.nextName(fnSym, "nil_deref"),
				Kind:    "nil_deref",
				FuncSym: fnSym,
				Message: "pointer dereference must be non-nil",
				Engine:  "opsem",
			}
			if ex.X != nil && ex.X.Kind == coreir.ExprIdent && facts.nonNil[ex.X.Name] {
				vc.Discharged = true
			}
			x.addVC(vc)
		}
	case coreir.ExprSelector:
		x.walkExpr(fnSym, ex.X, facts)
		if ex.X != nil && ex.X.Type.Kind == coreir.TypePtr && !ex.IsMethod {
			vc := VC{
				Name:    x.nextName(fnSym, "nil_deref"),
				Kind:    "nil_deref",
				FuncSym: fnSym,
				Message: fmt.Sprintf("pointer selector .%s must have non-nil receiver", ex.Sel),
				Engine:  "opsem",
			}
			if ex.X.Kind == coreir.ExprIdent && facts.nonNil[ex.X.Name] {
				vc.Discharged = true
			}
			x.addVC(vc)
		}
	case coreir.ExprPanic:
		x.walkExpr(fnSym, ex.X, facts)
		x.addVC(VC{
			Name:    x.nextName(fnSym, "panic_free"),
			Kind:    "panic_free",
			FuncSym: fnSym,
			Message: "panic expression must be unreachable",
			Engine:  "opsem",
		})
	case coreir.ExprCall:
		x.walkExpr(fnSym, ex.Fun, facts)
		for i := range ex.Args {
			x.walkExpr(fnSym, &ex.Args[i], facts)
		}
		if strings.HasSuffix(ex.CalleeSym, ".Assert") && strings.Contains(ex.CalleeSym, "Run") {
			x.addVC(VC{
				Name:    x.nextName(fnSym, "assert"),
				Kind:    "assert",
				FuncSym: fnSym,
				Message: "verify.Run.Assert condition must hold",
				Engine:  "opsem",
			})
		} else if ex.CallKind == coreir.CallMutexLock || ex.CallKind == coreir.CallMutexUnlock {
			x.addVC(VC{
				Name:    x.nextName(fnSym, "csl_frame"),
				Kind:    "csl_frame",
				FuncSym: fnSym,
				Message: fmt.Sprintf("mutex ownership/lock invariant for %s", ex.CalleeSym),
				Engine:  "csl",
			})
		} else if ex.CallKind == coreir.CallAtomic {
			x.addVC(VC{
				Name:    x.nextName(fnSym, "race_free"),
				Kind:    "race_free",
				FuncSym: fnSym,
				Message: fmt.Sprintf("atomic operation %s race freedom", ex.AtomicOp),
				Engine:  "csl",
			})
		}
	default:
		x.walkExpr(fnSym, ex.X, facts)
		x.walkExpr(fnSym, ex.Y, facts)
		x.walkExpr(fnSym, ex.Fun, facts)
		x.walkExpr(fnSym, ex.Index, facts)
		x.walkExpr(fnSym, ex.Low, facts)
		x.walkExpr(fnSym, ex.High, facts)
		x.walkExpr(fnSym, ex.Max, facts)
		x.walkExpr(fnSym, ex.Key, facts)
		x.walkExpr(fnSym, ex.Value, facts)
		x.walkExpr(fnSym, ex.Len, facts)
		x.walkExpr(fnSym, ex.Cap, facts)
		for i := range ex.Args {
			x.walkExpr(fnSym, &ex.Args[i], facts)
		}
	}
}

func stmtsAlwaysReturn(stmts []coreir.Stmt) bool {
	for _, s := range stmts {
		if s.Kind == coreir.StmtReturn || s.Kind == coreir.StmtPanic {
			return true
		}
	}
	return false
}

func lookupCoreIRFunc(prog *coreir.Program, sym string) *coreir.Func {
	if prog == nil || sym == "" {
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

func extractCoreIRInt(ex *coreir.Expr) (int, bool) {
	if ex == nil || ex.Kind != coreir.ExprLit || ex.Lit == nil || ex.Lit.Kind != coreir.LitInt {
		return 0, false
	}
	s := ex.Lit.Exact
	if s == "" {
		s = ex.Lit.Text
	}
	v, err := strconv.Atoi(s)
	if err != nil {
		return 0, false
	}
	return v, true
}
