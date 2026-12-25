//go:build verify

package pipeline

import (
	"sort"

	"github.com/mtaufen/go-verify/proof"
)

func tTermDepth(t proof.Term) int {
	switch t.Kind {
	case "app":
		if t.Fn == nil || t.Arg == nil {
			return 1
		}
		a, b := tTermDepth(*t.Fn), tTermDepth(*t.Arg)
		if b > a {
			a = b
		}
		return a + 1
	case "lam", "pi":
		var a, b int
		if t.Type != nil {
			a = tTermDepth(*t.Type)
		}
		if t.Body != nil {
			b = tTermDepth(*t.Body)
		}
		if b > a {
			a = b
		}
		return a + 1
	case "let":
		var a, b, c int
		if t.Type != nil {
			a = tTermDepth(*t.Type)
		}
		if t.Val != nil {
			b = tTermDepth(*t.Val)
		}
		if t.Body != nil {
			c = tTermDepth(*t.Body)
		}
		if b > a {
			a = b
		}
		if c > a {
			a = c
		}
		return a + 1
	default:
		return 1
	}
}

func tShiftIdx(t proof.Term, by, cutoff int) proof.Term {
	if by == 0 {
		return t
	}
	switch t.Kind {
	case "var":
		if t.Index != nil && *t.Index >= cutoff {
			return proof.Var(*t.Index + by)
		}
		return t
	case "app":
		return proof.App(tShiftIdx(*t.Fn, by, cutoff), tShiftIdx(*t.Arg, by, cutoff))
	case "lam":
		return proof.Lam(t.Name, tShiftIdx(*t.Type, by, cutoff), tShiftIdx(*t.Body, by, cutoff+1))
	case "pi":
		return proof.Pi(t.Name, tShiftIdx(*t.Type, by, cutoff), tShiftIdx(*t.Body, by, cutoff+1))
	case "let":
		return proof.Let(t.Name, tShiftIdx(*t.Type, by, cutoff), tShiftIdx(*t.Val, by, cutoff), tShiftIdx(*t.Body, by, cutoff+1))
	default:
		return t
	}
}

func tMinFree(t proof.Term, cutoff int) int {
	switch t.Kind {
	case "var":
		if t.Index == nil {
			return 1 << 30
		}
		if *t.Index >= cutoff {
			return *t.Index - cutoff
		}
		return 1 << 30
	case "app":
		a := tMinFree(*t.Fn, cutoff)
		b := tMinFree(*t.Arg, cutoff)
		if b < a {
			return b
		}
		return a
	case "lam", "pi":
		a := tMinFree(*t.Type, cutoff)
		b := tMinFree(*t.Body, cutoff+1)
		if b < a {
			return b
		}
		return a
	case "let":
		a := tMinFree(*t.Type, cutoff)
		b := tMinFree(*t.Val, cutoff)
		c := tMinFree(*t.Body, cutoff+1)
		if b < a {
			a = b
		}
		if c < a {
			a = c
		}
		return a
	default:
		return 1 << 30
	}
}

type tKnownSpec struct {
	arity int
	ty    string
}

var tKnownTypes = map[string]tKnownSpec{
	"P.l1":                     {3, "CoreGo.LocalState"},
	"P.g1":                     {3, "CoreGo.GlobalState"},
	"P.gch":                    {2, "CoreGo.GlobalState"},
	"P.cs1":                    {3, "CHANMAP"},
	"P.c1":                     {7, "CoreGo.Config"},
	"P.th0":                    {4, "CoreGo.ThreadState"},
	"P.sr1":                    {5, "CoreGo.SysConfig"},
	"CoreGo.heapWrite":         {3, "CoreGo.Heap"},
	"CoreGo.vcTick":            {2, "CoreGo.VClock"},
	"CoreGo.vcJoin":            {2, "CoreGo.VClock"},
	"CoreGo.chanWrite":         {3, "CHANMAP"},
	"CoreGo.Config.running":    {3, "CoreGo.Config"},
	"CoreGo.SysConfig.running": {2, "CoreGo.SysConfig"},
	"CoreGo.ThreadState.mk":    {3, "CoreGo.ThreadState"},
	"CoreGo.LocalState.mk":     {5, "CoreGo.LocalState"},
	"CoreGo.GlobalState.mk":    {7, "CoreGo.GlobalState"},
	"CoreGo.ChanState.mk":      {4, "CoreGo.ChanState"},
	"CoreGo.Stmt.seq":          {2, "CoreGo.Stmt"},
	"CoreGo.Stmt.callRun":      {2, "CoreGo.Stmt"},
	"CoreGo.Stmt.forRun":       {3, "CoreGo.Stmt"},
	"CoreGo.Stmt.for":          {2, "CoreGo.Stmt"},
	"CoreGo.Stmt.if":           {3, "CoreGo.Stmt"},
	"And":                      {2, "PROP"},
	"Or":                       {2, "PROP"},
	"Eq":                       {3, "PROP"},
	"Not":                      {1, "PROP"},
	"Exists":                   {2, "PROP"},
	"CoreGo.Step":              {4, "PROP"},
	"CoreGo.SysStep":           {3, "PROP"},
	"CoreGo.GoMatch":           {4, "PROP"},
	"P.st0":                    {8, "PROP"},
	"P.ChanOK":                 {4, "PROP"},
	"P.ChanBuf":                {3, "PROP"},
	"P.MainAt":                 {4, "PROP"},
	"P.ProdAt":                 {4, "PROP"},
	"P.PreAt":                  {2, "PROP"},
	"P.InvAt":                  {2, "PROP"},
	"P.MainNextGoal":           {8, "PROP"},
	"P.ProdNextGoal":           {8, "PROP"},
	"P.StepGoal":               {2, "PROP"},
	"T.eq_1":                   {2, "PROP"},
	"T.eq_13":                  {2, "PROP"},
	"T.eq_27":                  {2, "PROP"},
}

func tSimpleTypeOf(t proof.Term) (proof.Term, bool) {
	if t.Kind != "app" {
		return proof.Term{}, false
	}
	hd, as := tUnfold(t)
	nm, ok := tConstName(hd)
	if !ok {
		return proof.Term{}, false
	}
	sp, ok := tKnownTypes[nm]
	if !ok || len(as) != sp.arity {
		return proof.Term{}, false
	}
	if sp.ty == "PROP" {
		return proof.Prop(), true
	}
	if sp.ty == "CHANMAP" {
		return chMapTy(), true
	}
	return proof.Const(sp.ty), true
}

func tEstSize(t proof.Term) int {
	switch t.Kind {
	case "const":
		return 28 + len(t.Name)
	case "var":
		return 26
	case "app":
		return 25 + tEstSize(*t.Fn) + tEstSize(*t.Arg)
	case "lam", "pi":
		return 46 + tEstSize(*t.Type) + tEstSize(*t.Body)
	case "let":
		return 64 + tEstSize(*t.Type) + tEstSize(*t.Val) + tEstSize(*t.Body)
	default:
		return 30
	}
}

// tShareScope inserts pure CIC let-bindings for repeated, known-type subterms
// valid right at the top of `cur` (not referencing any inner binders).
func tShareScope(cur proof.Term, maxDepthRemain int) proof.Term {
	if maxDepthRemain <= 2 {
		return cur
	}
	curSize := tEstSize(cur)
	if curSize < 1200 {
		return cur
	}
	budget := maxDepthRemain
	if budget > 20 {
		budget = 20
	}
	type entry struct {
		key  string
		term proof.Term
		ty   proof.Term
		sz   int
		cnt  int
	}
	entries := map[string]*entry{}
	var scan func(t proof.Term, d int) int
	scan = func(t proof.Term, d int) int {
		switch t.Kind {
		case "const":
			return 28 + len(t.Name)
		case "var":
			return 26
		case "app":
			sz := 25 + scan(*t.Fn, d) + scan(*t.Arg, d)
			if sz >= 110 {
				if ty, ok := tSimpleTypeOf(t); ok && (d == 0 || tMinFree(t, 0) >= d) {
					var kb []byte
					t0 := tShiftIdx(t, -d, d)
					tStructKey(t0, &kb)
					k := string(kb)
					if e, ok := entries[k]; ok {
						e.cnt++
					} else {
						entries[k] = &entry{key: k, term: t0, ty: ty, sz: sz, cnt: 1}
					}
				}
			}
			return sz
		case "lam", "pi":
			return 46 + scan(*t.Type, d) + scan(*t.Body, d+1)
		case "let":
			return 64 + scan(*t.Type, d) + scan(*t.Val, d) + scan(*t.Body, d+1)
		default:
			return 30
		}
	}
	scan(cur, 0)
	var cands []*entry
	for _, e := range entries {
		if e.cnt >= 2 && (e.cnt-1)*(e.sz-26) >= 220 {
			cands = append(cands, e)
		}
	}
	if len(cands) == 0 {
		return cur
	}
	sort.Slice(cands, func(i, j int) bool {
		return (cands[i].cnt-1)*(cands[i].sz-26) > (cands[j].cnt-1)*(cands[j].sz-26)
	})
	if len(cands) > budget {
		cands = cands[:budget]
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].sz != cands[j].sz {
			return cands[i].sz < cands[j].sz
		}
		return cands[i].key < cands[j].key
	})
	slotOf := make(map[string]int, len(cands))
	for i, c := range cands {
		slotOf[c.key] = i
	}
	var rewrite func(t proof.Term, d int, maxSlot int, numLets int) proof.Term
	rewrite = func(t proof.Term, d int, maxSlot int, numLets int) proof.Term {
		switch t.Kind {
		case "var":
			if t.Index != nil && *t.Index >= d {
				return proof.Var(*t.Index + numLets)
			}
			return t
		case "app":
			if maxSlot > 0 && (d == 0 || tMinFree(t, 0) >= d) {
				if _, ok := tSimpleTypeOf(t); ok {
					var kb []byte
					t0 := tShiftIdx(t, -d, d)
					tStructKey(t0, &kb)
					if idx, found := slotOf[string(kb)]; found && idx < maxSlot {
						return proof.Var(d + (numLets - 1 - idx))
					}
				}
			}
			return proof.App(rewrite(*t.Fn, d, maxSlot, numLets), rewrite(*t.Arg, d, maxSlot, numLets))
		case "lam":
			return proof.Lam(t.Name, rewrite(*t.Type, d, maxSlot, numLets), rewrite(*t.Body, d+1, maxSlot, numLets))
		case "pi":
			return proof.Pi(t.Name, rewrite(*t.Type, d, maxSlot, numLets), rewrite(*t.Body, d+1, maxSlot, numLets))
		case "let":
			return proof.Let(t.Name, rewrite(*t.Type, d, maxSlot, numLets), rewrite(*t.Val, d, maxSlot, numLets), rewrite(*t.Body, d+1, maxSlot, numLets))
		default:
			return t
		}
	}
	n := len(cands)
	out := rewrite(cur, 0, n, n)
	for i := n - 1; i >= 0; i-- {
		c := cands[i]
		val := rewrite(c.term, 0, i, i)
		out = proof.Let("_sh", c.ty, val, out)
	}
	if tEstSize(out) >= curSize {
		return cur
	}
	return out
}

func tShareRec(t proof.Term, depthSoFar int) proof.Term {
	if depthSoFar > 170 {
		return t
	}
	switch t.Kind {
	case "lam":
		b := tShareRec(*t.Body, depthSoFar+1)
		// Share right inside this Lam body!
		rem := 195 - (depthSoFar + 1 + tTermDepth(b))
		if rem > 2 {
			b = tShareScope(b, rem)
		}
		return proof.Lam(t.Name, *t.Type, b)
	case "app":
		// Recurse into app spines when large (e.g. tOrRec / tExRec / tApps)!
		if tEstSize(t) < 2000 {
			return t
		}
		return proof.App(tShareRec(*t.Fn, depthSoFar+1), tShareRec(*t.Arg, depthSoFar+1))
	default:
		return t
	}
}

// tShareLets recursively inserts pure CIC let-bindings at every large Lam body,
// keeping term nesting depth strictly below maxCertDepth=256.
func tShareLets(root proof.Term) proof.Term {
	if tEstSize(root) < 4000 {
		return root
	}
	out := tShareRec(root, 0)
	if tTermDepth(out) > 220 {
		return root
	}
	return out
}
