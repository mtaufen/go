// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package verifycheck implements the opt-in -verifycheck IR instrumentation pass
// for Rung 1 controlled-concurrency verification.
package verifycheck

import (
	"cmd/compile/internal/base"
	"cmd/compile/internal/ir"
	"cmd/compile/internal/typecheck"
	"cmd/compile/internal/types"
	"cmd/internal/src"
	"go/constant"
	"hash/fnv"
	"strconv"
	"strings"
)

// Instrument inserts deterministic preemption points and concurrency/map/atomic
// instrumentation hooks into all eligible functions in target.
// It must only be called when base.Flag.VerifyCheck is true.
func Instrument(target *ir.Package) {
	if !base.Flag.VerifyCheck {
		return
	}
	for _, fn := range target.Funcs {
		if shouldSkipFunc(fn) {
			continue
		}
		inst := &fnInstrumenter{
			fn:      fn,
			pkgPath: base.Ctxt.Pkgpath,
		}
		inst.instrumentFunc()
	}
}

func shouldSkipFunc(fn *ir.Func) bool {
	if fn == nil || fn.Sym() == nil || len(fn.Body) == 0 {
		return true
	}
	if fn.Pragma&ir.Norace != 0 || fn.ABIWrapper() || fn.Wrapper() {
		return true
	}
	return false
}

type fnInstrumenter struct {
	fn      *ir.Func
	pkgPath string
	siteIdx int
}

func (in *fnInstrumenter) nextSiteID() uint32 {
	h := fnv.New32a()
	h.Write([]byte(in.pkgPath))
	h.Write([]byte(":"))
	h.Write([]byte(in.fn.Sym().Name))
	h.Write([]byte(":"))
	h.Write([]byte(strconv.Itoa(in.siteIdx)))
	in.siteIdx++
	return h.Sum32()
}

func (in *fnInstrumenter) mkPointCall(pos src.XPos) ir.Node {
	siteID := in.nextSiteID()
	fn := typecheck.LookupRuntime("verifycheckPoint")
	arg := ir.NewBasicLit(pos, types.Types[types.TUINT32], constant.MakeUint64(uint64(siteID)))
	call := ir.NewCallExpr(pos, ir.OCALL, fn, []ir.Node{arg})
	return typecheck.Stmt(in.fn, call)
}

func (in *fnInstrumenter) mkRuntimeCall(pos src.XPos, name string, args ...ir.Node) ir.Node {
	fn := typecheck.LookupRuntime(name)
	call := ir.NewCallExpr(pos, ir.OCALL, fn, args)
	return typecheck.Stmt(in.fn, call)
}

func (in *fnInstrumenter) toUnsafePtr(pos src.XPos, x ir.Node) ir.Node {
	if x.Type().IsUnsafePtr() {
		return x
	}
	return typecheck.ConvNop(in.fn, x, types.Types[types.TUNSAFEPTR])
}

func (in *fnInstrumenter) toUintptr(pos src.XPos, x ir.Node) ir.Node {
	u := in.toUnsafePtr(pos, x)
	return typecheck.ConvNop(in.fn, u, types.Types[types.TUINTPTR])
}

func (in *fnInstrumenter) tempAssign(pos src.XPos, expr ir.Node) (*ir.Name, ir.Node) {
	tmp := typecheck.TempAt(pos, in.fn, expr.Type())
	as := typecheck.Stmt(in.fn, ir.NewAssignStmt(pos, tmp, expr))
	return tmp, as
}

func (in *fnInstrumenter) instrumentFunc() {
	body := in.instrumentStmts(in.fn.Body)
	entry := in.mkPointCall(in.fn.Pos())
	in.fn.Body = append([]ir.Node{entry}, body...)
}

func (in *fnInstrumenter) instrumentStmts(stmts ir.Nodes) ir.Nodes {
	if len(stmts) == 0 {
		return stmts
	}
	out := make(ir.Nodes, 0, len(stmts))
	for _, s := range stmts {
		out = append(out, in.instrumentStmt(s)...)
	}
	return out
}

func (in *fnInstrumenter) instrumentStmt(n ir.Node) []ir.Node {
	if n == nil {
		return nil
	}
	pos := n.Pos()
	if initNode, ok := n.(ir.InitNode); ok && len(initNode.Init()) > 0 {
		initNode.SetInit(in.instrumentStmts(initNode.Init()))
	}

	switch n := n.(type) {
	case *ir.BlockStmt:
		n.List = in.instrumentStmts(n.List)
		return []ir.Node{n}

	case *ir.IfStmt:
		n.Cond = in.instrumentExpr(n.Cond)
		n.Body = in.instrumentStmts(n.Body)
		n.Else = in.instrumentStmts(n.Else)
		return []ir.Node{n}

	case *ir.ForStmt:
		n.Cond = in.instrumentExpr(n.Cond)
		if n.Post != nil {
			post := in.instrumentStmt(n.Post)
			if len(post) == 1 {
				n.Post = post[0]
			} else {
				n.Post = ir.NewBlockStmt(n.Post.Pos(), post)
			}
		}
		body := in.instrumentStmts(n.Body)
		n.Body = append([]ir.Node{in.mkPointCall(pos)}, body...)
		return []ir.Node{n}

	case *ir.RangeStmt:
		n.X = in.instrumentExpr(n.X)
		body := in.instrumentStmts(n.Body)
		n.Body = append([]ir.Node{in.mkPointCall(pos)}, body...)
		return []ir.Node{n}

	case *ir.SwitchStmt:
		if n.Tag != nil {
			if guard, ok := n.Tag.(*ir.TypeSwitchGuard); ok {
				guard.X = in.instrumentExpr(guard.X)
			} else {
				n.Tag = in.instrumentExpr(n.Tag)
			}
		}
		for _, cas := range n.Cases {
			for i, e := range cas.List {
				cas.List[i] = in.instrumentExpr(e)
			}
			cas.Body = in.instrumentStmts(cas.Body)
		}
		return []ir.Node{n}

	case *ir.SelectStmt:
		for _, cas := range n.Cases {
			if len(cas.Init()) > 0 {
				cas.SetInit(in.instrumentStmts(cas.Init()))
			}
			if cas.Comm != nil {
				switch comm := cas.Comm.(type) {
				case *ir.SendStmt:
					comm.Chan = in.instrumentExpr(comm.Chan)
					comm.Value = in.instrumentExpr(comm.Value)
				case *ir.AssignListStmt:
					if len(comm.Rhs) == 1 && comm.Rhs[0].Op() == ir.ORECV {
						recv := comm.Rhs[0].(*ir.UnaryExpr)
						recv.X = in.instrumentExpr(recv.X)
					}
					for i, lhs := range comm.Lhs {
						if lhs != nil && lhs.Op() == ir.OINDEXMAP {
							idx := lhs.(*ir.IndexExpr)
							idxPos := idx.Pos()
							idx.X = in.instrumentExpr(idx.X)
							idx.Index = in.instrumentExpr(idx.Index)
							mTmp, mAs := in.tempAssign(idxPos, idx.X)
							hook := in.mkRuntimeCall(idxPos, "verifycheckMapWrite", in.toUnsafePtr(idxPos, mTmp))
							idx.X = ir.InitExpr([]ir.Node{mAs, hook}, mTmp)
						} else {
							comm.Lhs[i], _ = in.instrumentLHS(lhs)
						}
					}
				}
			}
			cas.Body = in.instrumentStmts(cas.Body)
		}
		return []ir.Node{n}

	case *ir.GoDeferStmt:
		if call, ok := n.Call.(*ir.CallExpr); ok && call.Op() == ir.OCALLFUNC {
			call.Fun = in.instrumentExpr(call.Fun)
			if n.Op() == ir.OGO {
				goFn := typecheck.LookupRuntime("verifycheckGo")
				arg := call.Fun
				funcSig := types.NewSignature(nil, nil, nil)
				if !types.Identical(arg.Type(), funcSig) {
					arg = typecheck.ConvNop(in.fn, arg, funcSig)
				}
				wrapped := ir.NewCallExpr(pos, ir.OCALL, goFn, []ir.Node{arg})
				call.Fun = typecheck.Expr(in.fn, wrapped)
			}
		}
		return []ir.Node{n}

	case *ir.SendStmt:
		n.Chan = in.instrumentExpr(n.Chan)
		n.Value = in.instrumentExpr(n.Value)
		chTmp, chAs := in.tempAssign(pos, n.Chan)
		vTmp, vAs := in.tempAssign(pos, n.Value)
		n.Chan = chTmp
		n.Value = vTmp
		pre := in.mkRuntimeCall(pos, "verifycheckChanSendPre", in.toUnsafePtr(pos, chTmp))
		post := in.mkRuntimeCall(pos, "verifycheckChanSendPost", in.toUnsafePtr(pos, chTmp))
		return []ir.Node{chAs, vAs, pre, n, post}

	case *ir.UnaryExpr:
		switch n.Op() {
		case ir.OCLOSE:
			n.X = in.instrumentExpr(n.X)
			chTmp, chAs := in.tempAssign(pos, n.X)
			n.X = chTmp
			pre := in.mkRuntimeCall(pos, "verifycheckChanClosePre", in.toUnsafePtr(pos, chTmp))
			post := in.mkRuntimeCall(pos, "verifycheckChanClosePost", in.toUnsafePtr(pos, chTmp))
			return []ir.Node{chAs, pre, n, post}

		case ir.ORECV:
			n.X = in.instrumentExpr(n.X)
			chTmp, chAs := in.tempAssign(pos, n.X)
			n.X = chTmp
			pre := in.mkRuntimeCall(pos, "verifycheckChanRecvPre", in.toUnsafePtr(pos, chTmp))
			post := in.mkRuntimeCall(pos, "verifycheckChanRecvPost", in.toUnsafePtr(pos, chTmp))
			return []ir.Node{chAs, pre, n, post}

		case ir.OCLEAR:
			n.X = in.instrumentExpr(n.X)
			if n.X.Type().IsMap() {
				mTmp, mAs := in.tempAssign(pos, n.X)
				n.X = mTmp
				hook := in.mkRuntimeCall(pos, "verifycheckMapWrite", in.toUnsafePtr(pos, mTmp))
				return []ir.Node{mAs, hook, n}
			}
			return []ir.Node{n}
		}

	case *ir.CallExpr:
		if n.Op() == ir.ODELETE && len(n.Args) == 2 {
			n.Args[0] = in.instrumentExpr(n.Args[0])
			n.Args[1] = in.instrumentExpr(n.Args[1])
			mTmp, mAs := in.tempAssign(pos, n.Args[0])
			kTmp, kAs := in.tempAssign(pos, n.Args[1])
			n.Args[0] = mTmp
			n.Args[1] = kTmp
			hook := in.mkRuntimeCall(pos, "verifycheckMapWrite", in.toUnsafePtr(pos, mTmp))
			return []ir.Node{mAs, kAs, hook, n}
		}
		n.Fun = in.instrumentExpr(n.Fun)
		for i, a := range n.Args {
			n.Args[i] = in.instrumentExpr(a)
		}
		if op, ok := syncAtomicOp(n); ok {
			out := make([]ir.Node, 0, len(n.Args)+3)
			for i, a := range n.Args {
				tmp, as := in.tempAssign(pos, a)
				n.Args[i] = tmp
				out = append(out, as)
			}
			arg0Tmp := n.Args[0]
			opLit := ir.NewBasicLit(pos, types.Types[types.TUINT32], constant.MakeUint64(uint64(op)))
			pre := in.mkRuntimeCall(pos, "verifycheckAtomicPre", in.toUnsafePtr(pos, arg0Tmp), opLit)
			post := in.mkRuntimeCall(pos, "verifycheckAtomicPost", in.toUnsafePtr(pos, arg0Tmp), opLit)
			return append(out, pre, n, post)
		}
		return []ir.Node{n}

	case *ir.AssignStmt:
		if n.Y != nil {
			n.Y = in.instrumentExpr(n.Y)
		}
		var pre []ir.Node
		n.X, pre = in.instrumentLHS(n.X)
		return append(pre, n)

	case *ir.AssignOpStmt:
		if n.Y != nil {
			n.Y = in.instrumentExpr(n.Y)
		}
		var pre []ir.Node
		n.X, pre = in.instrumentLHS(n.X)
		return append(pre, n)

	case *ir.AssignListStmt:
		var pre []ir.Node
		for i, lhs := range n.Lhs {
			var lp []ir.Node
			n.Lhs[i], lp = in.instrumentLHS(lhs)
			pre = append(pre, lp...)
		}
		switch n.Op() {
		case ir.OAS2RECV:
			recv := n.Rhs[0].(*ir.UnaryExpr)
			recv.X = in.instrumentExpr(recv.X)
			chTmp, chAs := in.tempAssign(pos, recv.X)
			recv.X = chTmp
			preRecv := in.mkRuntimeCall(pos, "verifycheckChanRecvPre", in.toUnsafePtr(pos, chTmp))
			postRecv := in.mkRuntimeCall(pos, "verifycheckChanRecvPost", in.toUnsafePtr(pos, chTmp))
			res := append(pre, chAs, preRecv, n, postRecv)
			return res

		case ir.OAS2MAPR:
			idx := n.Rhs[0].(*ir.IndexExpr)
			idx.X = in.instrumentExpr(idx.X)
			idx.Index = in.instrumentExpr(idx.Index)
			mTmp, mAs := in.tempAssign(pos, idx.X)
			idx.X = mTmp
			readHook := in.mkRuntimeCall(pos, "verifycheckMapRead", in.toUnsafePtr(pos, mTmp))
			return append(pre, mAs, readHook, n)

		default:
			for i, rhs := range n.Rhs {
				n.Rhs[i] = in.instrumentExpr(rhs)
			}
			return append(pre, n)
		}

	case *ir.ReturnStmt:
		for i, r := range n.Results {
			n.Results[i] = in.instrumentExpr(r)
		}
		return []ir.Node{n}
	}

	if initNode, ok := n.(ir.InitNode); ok && len(initNode.Init()) > 0 {
		saved := ir.TakeInit(n)
		ir.EditChildren(n, in.instrumentExpr)
		initNode.SetInit(saved)
	} else {
		ir.EditChildren(n, in.instrumentExpr)
	}
	return []ir.Node{n}
}

func (in *fnInstrumenter) instrumentLHS(lhs ir.Node) (ir.Node, []ir.Node) {
	if lhs == nil || ir.IsBlank(lhs) {
		return lhs, nil
	}
	if lhs.Op() == ir.OINDEXMAP {
		idx := lhs.(*ir.IndexExpr)
		pos := idx.Pos()
		idx.X = in.instrumentExpr(idx.X)
		idx.Index = in.instrumentExpr(idx.Index)
		mTmp, mAs := in.tempAssign(pos, idx.X)
		idx.X = mTmp
		hook := in.mkRuntimeCall(pos, "verifycheckMapWrite", in.toUnsafePtr(pos, mTmp))
		return idx, []ir.Node{mAs, hook}
	}
	if initNode, ok := lhs.(ir.InitNode); ok && len(initNode.Init()) > 0 {
		saved := in.instrumentStmts(ir.TakeInit(lhs))
		ir.EditChildren(lhs, in.instrumentExpr)
		initNode.SetInit(saved)
	} else {
		ir.EditChildren(lhs, in.instrumentExpr)
	}
	return lhs, nil
}

func (in *fnInstrumenter) instrumentExpr(n ir.Node) ir.Node {
	if n == nil {
		return nil
	}
	pos := n.Pos()

	if n.Op() == ir.OCLOSURE {
		// Closures are top-level entries in target.Funcs and instrumented separately.
		return n
	}

	var init ir.Nodes
	if initNode, ok := n.(ir.InitNode); ok && len(initNode.Init()) > 0 {
		init = in.instrumentStmts(ir.TakeInit(n))
	}

	var res ir.Node
	switch n := n.(type) {
	case *ir.UnaryExpr:
		switch n.Op() {
		case ir.ORECV:
			n.X = in.instrumentExpr(n.X)
			chTmp, chAs := in.tempAssign(pos, n.X)
			n.X = chTmp
			pre := in.mkRuntimeCall(pos, "verifycheckChanRecvPre", in.toUnsafePtr(pos, chTmp))
			resTmp, resAs := in.tempAssign(pos, n)
			post := in.mkRuntimeCall(pos, "verifycheckChanRecvPost", in.toUnsafePtr(pos, chTmp))
			res = ir.InitExpr([]ir.Node{chAs, pre, resAs, post}, resTmp)

		case ir.OLEN:
			n.X = in.instrumentExpr(n.X)
			if n.X.Type().IsChan() {
				chTmp, chAs := in.tempAssign(pos, n.X)
				n.X = chTmp
				sz := ir.NewBasicLit(pos, types.Types[types.TUINTPTR], constant.MakeInt64(int64(types.PtrSize)))
				hook := in.mkRuntimeCall(pos, "verifycheckRead", in.toUintptr(pos, chTmp), sz)
				res = ir.InitExpr([]ir.Node{chAs, hook}, n)
			} else if n.X.Type().IsMap() {
				mTmp, mAs := in.tempAssign(pos, n.X)
				n.X = mTmp
				hook := in.mkRuntimeCall(pos, "verifycheckMapRead", in.toUnsafePtr(pos, mTmp))
				res = ir.InitExpr([]ir.Node{mAs, hook}, n)
			} else {
				res = n
			}
		}

	case *ir.IndexExpr:
		if n.Op() == ir.OINDEXMAP {
			n.X = in.instrumentExpr(n.X)
			n.Index = in.instrumentExpr(n.Index)
			mTmp, mAs := in.tempAssign(pos, n.X)
			n.X = mTmp
			hook := in.mkRuntimeCall(pos, "verifycheckMapRead", in.toUnsafePtr(pos, mTmp))
			res = ir.InitExpr([]ir.Node{mAs, hook}, n)
		}

	case *ir.CallExpr:
		n.Fun = in.instrumentExpr(n.Fun)
		for i, a := range n.Args {
			n.Args[i] = in.instrumentExpr(a)
		}
		if op, ok := syncAtomicOp(n); ok && n.Type() != nil && !n.Type().IsTuple() {
			stmts := make([]ir.Node, 0, len(n.Args)+3)
			for i, a := range n.Args {
				tmp, as := in.tempAssign(pos, a)
				n.Args[i] = tmp
				stmts = append(stmts, as)
			}
			arg0Tmp := n.Args[0]
			opLit := ir.NewBasicLit(pos, types.Types[types.TUINT32], constant.MakeUint64(uint64(op)))
			pre := in.mkRuntimeCall(pos, "verifycheckAtomicPre", in.toUnsafePtr(pos, arg0Tmp), opLit)
			resTmp, resAs := in.tempAssign(pos, n)
			post := in.mkRuntimeCall(pos, "verifycheckAtomicPost", in.toUnsafePtr(pos, arg0Tmp), opLit)
			stmts = append(stmts, pre, resAs, post)
			res = ir.InitExpr(stmts, resTmp)
		} else {
			res = n
		}
	}

	if res == nil {
		ir.EditChildren(n, in.instrumentExpr)
		res = n
	}
	if len(init) > 0 {
		res = ir.InitExpr(init, res)
	}
	return res
}

// syncAtomicOp reports whether call invokes a sync/atomic function or method
// whose first argument is a pointer to the target memory location, and returns
// a stable operation code.
func syncAtomicOp(call *ir.CallExpr) (uint32, bool) {
	if call.Op() != ir.OCALLFUNC || len(call.Args) == 0 {
		return 0, false
	}
	arg0Type := call.Args[0].Type()
	if arg0Type == nil || (!arg0Type.IsPtr() && !arg0Type.IsUnsafePtr()) {
		return 0, false
	}
	var sym *types.Sym
	if name, ok := call.Fun.(*ir.Name); ok {
		sym = name.Sym()
	} else if call.Fun.Op() == ir.OMETHEXPR {
		if m := ir.MethodExprName(call.Fun); m != nil {
			sym = m.Sym()
		}
	}
	if sym == nil || sym.Pkg == nil || sym.Pkg.Path != "sync/atomic" {
		return 0, false
	}
	fnName := sym.Name
	if idx := strings.LastIndex(fnName, "."); idx >= 0 {
		fnName = fnName[idx+1:]
	}
	switch {
	case strings.HasPrefix(fnName, "Load"):
		return 1, true
	case strings.HasPrefix(fnName, "Store"):
		return 2, true
	case strings.HasPrefix(fnName, "Add"):
		return 3, true
	case strings.HasPrefix(fnName, "Swap"):
		return 4, true
	case strings.HasPrefix(fnName, "CompareAndSwap"):
		return 5, true
	case strings.HasPrefix(fnName, "And"):
		return 6, true
	case strings.HasPrefix(fnName, "Or"):
		return 7, true
	default:
		return 0, true
	}
}
