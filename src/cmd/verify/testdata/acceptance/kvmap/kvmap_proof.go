//go:build verify

package kvmap

import (
	"encoding/json"
	"fmt"
	"slices"

	"github.com/mtaufen/go-verify/proof"
)

// ProofVerifyTenantIsolation constructs a genuine, zero-DeclAxiom,
// kernel-checked DTT proof term for VerifyTenantIsolation.
//
// Proof structure (zero DeclAxiom, only Lean's 3 standard foundations):
//  1. Concrete target program alias T.P := <__target_program>, entryId = 5.
//  2. Elementary equality/constructor discrimination lemmas + pure functional
//     soundness of CoreGo's EvalEq/EvalListEq/EvalBinOpEq/EvalUnOpEq/Heap*/VC*
//     witnesses.
//  3. AllTid 0 pending invariant (tenant has zero globals and only thread 0,
//     so every NoExprGlobalRace preserves ps unchanged and every HasRaceEq is
//     provably false without unfolding ps).
//  4. Modular CoreGo.Step.rec inversion lemmas for every Stmt constructor
//     executed by tenant, plus single-threaded SysStep.rec inversion.
//  5. Symbolic-concrete execution of Func 5 from InitSysConfig T.P 5 through
//     every intermediate state T.S_0 .. T.S_K = SysConfig.terminated (T.gF ps),
//     producing O(1)-size per-step determinism lemmas T.det_i, tail invariants
//     T.Tail_i, closure lemmas T.closed_i, and property lemmas T.good_i.
//  6. Trace induction yielding ∀ n, T.Tail_0 (tr n), from which all 4
//     conjuncts of kSafetyPrefixAgree tr1 tr2 (safe1, safe2, prefixCompat,
//     termAgree) follow directly.
func ProofVerifyKVRefinesModel(b *proof.Builder) error {
	pTerm, err := b.TargetProgram()
	if err != nil {
		return err
	}
	entryID, err := b.EntryFuncID("VerifyKVRefinesModel")
	if err != nil {
		return err
	}
	modelEntryID, err := b.ModelEntryFuncID("VerifyKVRefinesModel")
	if err != nil {
		return err
	}
	prop, err := b.ObligationProp("VerifyKVRefinesModel")
	if err != nil {
		return err
	}
	e := &tEnv{b: b}
	return e.runKVMap(pTerm, entryID, modelEntryID, prop)
}

// =========================================================================
// DTT Term & Certificate Helpers
// =========================================================================

type tEnv struct {
	b    *proof.Builder
	defs map[string]proof.Term
}

func (e *tEnv) def(name string, ty, val proof.Term) proof.Term {
	if e.defs == nil {
		e.defs = make(map[string]proof.Term)
	}
	t, v := ty, val
	e.b.AddDecl(proof.Decl{Kind: proof.DeclDef, Name: name, Type: &t, Val: &v})
	c := proof.Const(name)
	e.defs[name] = c
	return c
}

var (
	tL0   = proof.LevelZero()
	tL1   = proof.LevelSucc(tL0)
	tProp = proof.Prop()
	tType = proof.Type0()
)

func tC(name string, lvls ...proof.Level) proof.Term { return proof.Const(name, lvls...) }
func tApp(f, a proof.Term) proof.Term                 { return proof.App(f, a) }
func tApps(f proof.Term, as ...proof.Term) proof.Term { return proof.Apps(f, as...) }
func tLam(n string, ty proof.Term, f func(proof.Term) proof.Term) proof.Term {
	return proof.Fun(n, ty, f)
}
func tPi(n string, ty proof.Term, f func(proof.Term) proof.Term) proof.Term {
	return proof.ForAll(n, ty, f)
}
func tArr(a, b proof.Term) proof.Term   { return proof.Arrow(a, b) }
func tArrs(ts ...proof.Term) proof.Term { return proof.Arrows(ts...) }

func tTrue() proof.Term                { return tC("True") }
func tTrueIntro() proof.Term           { return tC("True.intro") }
func tFalse() proof.Term               { return tC("False") }
func tNot(p proof.Term) proof.Term     { return tApp(tC("Not"), p) }
func tAnd(a, b proof.Term) proof.Term  { return tApps(tC("And"), a, b) }
func tAndI(a, b, ha, hb proof.Term) proof.Term {
	return tApps(tC("And.intro"), a, b, ha, hb)
}
func tAndL(a, b, h proof.Term) proof.Term {
	return tApps(tC("And.rec", tL0), a, b,
		tLam("_", tAnd(a, b), func(proof.Term) proof.Term { return a }),
		tLam("x", a, func(x proof.Term) proof.Term {
			return tLam("_", b, func(proof.Term) proof.Term { return x })
		}), h)
}
func tAndR(a, b, h proof.Term) proof.Term {
	return tApps(tC("And.rec", tL0), a, b,
		tLam("_", tAnd(a, b), func(proof.Term) proof.Term { return b }),
		tLam("_", a, func(proof.Term) proof.Term {
			return tLam("y", b, func(y proof.Term) proof.Term { return y })
		}), h)
}
func tOr(a, b proof.Term) proof.Term        { return tApps(tC("Or"), a, b) }
func tOrInl(a, b, ha proof.Term) proof.Term { return tApps(tC("Or.inl"), a, b, ha) }
func tOrInr(a, b, hb proof.Term) proof.Term { return tApps(tC("Or.inr"), a, b, hb) }
func tOrRec(a, b, c, fl, fr, h proof.Term) proof.Term {
	return tApps(tC("Or.rec"), a, b, tLam("_", tOr(a, b), func(proof.Term) proof.Term { return c }), fl, fr, h)
}
func tFalseRec(c, h proof.Term) proof.Term {
	return tApps(tC("False.rec", tL0), tLam("_", tFalse(), func(proof.Term) proof.Term { return c }), h)
}
func tEx(ty, pred proof.Term) proof.Term { return tApps(tC("Exists", tL1), ty, pred) }
func tExI(ty, pred, w, hw proof.Term) proof.Term {
	return tApps(tC("Exists.intro", tL1), ty, pred, w, hw)
}
func tExRec(ty, pred, c, fn, h proof.Term) proof.Term {
	return tApps(tC("Exists.rec", tL1), ty, pred,
		tLam("_", tEx(ty, pred), func(proof.Term) proof.Term { return c }), fn, h)
}
var (
	tAliasEnv  *tEnv
	tEqCache   = map[string]proof.Term{}
	tTyCache   = map[string]proof.Term{}
	tTyAliasCnt int
	tEqAliasCnt int
	tSMCache   = map[string]proof.Term{}
	tSMCnt     int
	tEMCache   = map[string]proof.Term{}
	tEMCnt     int
)

func tIsClosed(t proof.Term) bool {
	var check func(x proof.Term, d int) bool
	check = func(x proof.Term, d int) bool {
		switch x.Kind {
		case "var":
			return x.Index != nil && *x.Index >= 0 && *x.Index < d
		case "const", "sort":
			return true
		case "app":
			return x.Fn != nil && x.Arg != nil && check(*x.Fn, d) && check(*x.Arg, d)
		case "lam", "pi":
			return x.Type != nil && x.Body != nil && check(*x.Type, d) && check(*x.Body, d+1)
		case "let":
			return x.Type != nil && x.Val != nil && x.Body != nil && check(*x.Type, d) && check(*x.Val, d) && check(*x.Body, d+1)
		}
		return false
	}
	return check(t, 0)
}

func tAliasTy(raw proof.Term) proof.Term {
	if tAliasEnv == nil || !tIsClosed(raw) {
		return raw
	}
	b, _ := json.Marshal(raw)
	k := string(b)
	if len(k) < 70 {
		return raw
	}
	if c, ok := tTyCache[k]; ok {
		return c
	}
	prev := tAliasEnv
	tAliasEnv = nil
	tTyAliasCnt++
	c := prev.def(fmt.Sprintf("T.y_%d", tTyAliasCnt), tType, raw)
	tAliasEnv = prev
	tTyCache[k] = c
	return c
}

func tEq(ty, a, b proof.Term) proof.Term {
	if tAliasEnv != nil && tIsClosed(ty) {
		bk, _ := json.Marshal(ty)
		k := string(bk)
		c, ok := tEqCache[k]
		if !ok {
			prev := tAliasEnv
			tAliasEnv = nil
			tEqAliasCnt++
			eqHead := tApp(tC("Eq", tL1), ty)
			c = prev.def(fmt.Sprintf("T.eq_%d", tEqAliasCnt), tArr(ty, tArr(ty, tProp)), eqHead)
			tAliasEnv = prev
			tEqCache[k] = c
		}
		return tApps(c, a, b)
	}
	return tApps(tC("Eq", tL1), ty, a, b)
}
func tRefl(ty, a proof.Term) proof.Term  { return tApps(tC("Eq.refl", tL1), ty, a) }
func tEqRec(ty, a, mot, base, b, h proof.Term) proof.Term {
	return tApps(tC("Eq.rec", tL1, tL0), ty, a, mot, base, b, h)
}
func tEqSymm(ty, a, b, h proof.Term) proof.Term {
	return tEqRec(ty, a, tLam("x", ty, func(x proof.Term) proof.Term {
		return tLam("_", tEq(ty, a, x), func(proof.Term) proof.Term { return tEq(ty, x, a) })
	}), tRefl(ty, a), b, h)
}
func tEqTrans(ty, a, b, c, hab, hbc proof.Term) proof.Term {
	return tEqRec(ty, b, tLam("x", ty, func(x proof.Term) proof.Term {
		return tLam("_", tEq(ty, b, x), func(proof.Term) proof.Term { return tEq(ty, a, x) })
	}), hab, c, hbc)
}
func tCong(tyA, tyB, f, a, b, h proof.Term) proof.Term {
	return tEqRec(tyA, a, tLam("x", tyA, func(x proof.Term) proof.Term {
		return tLam("_", tEq(tyA, a, x), func(proof.Term) proof.Term {
			return tEq(tyB, tApp(f, a), tApp(f, x))
		})
	}), tRefl(tyB, tApp(f, a)), b, h)
}

// =========================================================================
// CoreGo types & constructors
// =========================================================================

func natTy() proof.Term    { return tC("Nat") }
func boolTy() proof.Term   { return tC("Bool") }
func tyTy() proof.Term     { return tC("CoreGo.Type") }
func bvTy() proof.Term     { return tC("CoreGo.BitVec") }
func litTy() proof.Term    { return tC("CoreGo.Lit") }
func valTy() proof.Term    { return tC("CoreGo.Val") }
func exprTy() proof.Term   { return tC("CoreGo.Expr") }
func stmtTy() proof.Term   { return tC("CoreGo.Stmt") }
func progTy() proof.Term   { return tC("CoreGo.Program") }
func funcTy() proof.Term   { return tC("CoreGo.Func") }
func locTy() proof.Term    { return tC("CoreGo.LocalState") }
func gTy() proof.Term      { return tC("CoreGo.GlobalState") }
func cfgTy() proof.Term    { return tC("CoreGo.Config") }
func thTy() proof.Term     { return tC("CoreGo.ThreadState") }
func sysStTy() proof.Term  { return tC("CoreGo.SysState") }
func sysCfgTy() proof.Term { return tC("CoreGo.SysConfig") }
func trTy() proof.Term     { return tC("CoreGo.InfTrace") }
func defTy() proof.Term    { return tC("CoreGo.DeferFrame") }
func frTy() proof.Term     { return tC("CoreGo.CallFrame") }
func panTy() proof.Term    { return tC("CoreGo.PanicState") }
func muTy() proof.Term     { return tC("CoreGo.MutexState") }
func chTy() proof.Term     { return tC("CoreGo.ChanState") }
func accTy() proof.Term    { return tC("CoreGo.Access") }
func akTy() proof.Term     { return tC("CoreGo.AccessKind") }
func bopTy() proof.Term    { return tC("CoreGo.BinOp") }
func uopTy() proof.Term    { return tC("CoreGo.UnOp") }
func ckTy() proof.Term     { return tC("CoreGo.CallKind") }
func aoTy() proof.Term     { return tC("CoreGo.AtomicOp") }
func commTy() proof.Term   { return tC("CoreGo.CommOp") }
func vcTy() proof.Term     { return tC("CoreGo.VClock") }
func vcMapTy() proof.Term  { return tC("CoreGo.VCMap") }

func listTy(a proof.Term) proof.Term   { return tAliasTy(tApp(tC("List"), a)) }
func optTy(a proof.Term) proof.Term    { return tAliasTy(tApp(tC("Option"), a)) }
func prodTy(a, b proof.Term) proof.Term { return tAliasTy(tApps(tC("Prod"), a, b)) }
func heapTy() proof.Term               { return tAliasTy(listTy(prodTy(natTy(), valTy()))) }
func chEntryTy() proof.Term            { return tAliasTy(prodTy(valTy(), vcTy())) }
func muMapTy() proof.Term              { return tAliasTy(listTy(prodTy(natTy(), muTy()))) }
func chMapTy() proof.Term              { return tAliasTy(listTy(prodTy(natTy(), chTy()))) }
func armTy() proof.Term                { return tAliasTy(prodTy(commTy(), stmtTy())) }

var tNatHook func(int) proof.Term

func mkNat(n int) proof.Term {
	cur := tC("Nat.zero")
	for i := 0; i < n; i++ {
		cur = tApp(tC("Nat.succ"), cur)
	}
	return cur
}
func mkBool(b bool) proof.Term {
	if b {
		return tC("Bool.true")
	}
	return tC("Bool.false")
}
var tNilCache = map[string]proof.Term{}
var tNilCnt int
var tSBrCache = map[string]proof.Term{}
var tSBrCnt int
var tEBrCache = map[string]proof.Term{}
var tEBrCnt int

func mkNil(ty proof.Term) proof.Term {
	if tAliasEnv != nil && tIsClosed(ty) && !(ty.Kind == "const" && ty.Name == "Bool") {
		b, _ := json.Marshal(ty)
		k := string(b)
		if c, ok := tNilCache[k]; ok {
			return c
		}
		prev := tAliasEnv
		tAliasEnv = nil
		tNilCnt++
		c := prev.def(fmt.Sprintf("T.em_%d", tNilCnt), listTy(ty), tApp(tC("List.nil"), ty))
		tAliasEnv = prev
		tNilCache[k] = c
		return c
	}
	return tApp(tC("List.nil"), ty)
}
func mkCons(ty, h, t proof.Term) proof.Term    { return tApps(tC("List.cons"), ty, h, t) }
func mkList(ty proof.Term, es ...proof.Term) proof.Term {
	cur := mkNil(ty)
	for i := len(es) - 1; i >= 0; i-- {
		cur = mkCons(ty, es[i], cur)
	}
	return cur
}
func mkNone(ty proof.Term) proof.Term          { return tApp(tC("Option.none"), ty) }
func mkSome(ty, v proof.Term) proof.Term       { return tApps(tC("Option.some"), ty, v) }
func mkPair(a, b, x, y proof.Term) proof.Term  { return tApps(tC("Prod.mk"), a, b, x, y) }
var tBVHook func(uint64) proof.Term

func mkBV64(v uint64) proof.Term {
	bits := make([]proof.Term, 64)
	for i := 0; i < 64; i++ {
		bits[i] = mkBool(((v >> uint(i)) & 1) != 0)
	}
	return tApps(tC("CoreGo.BitVec.mk"), tC("CoreGo.BitWidth.w64"), mkList(boolTy(), bits...))
}
func mkVC(pairs ...[2]int) proof.Term {
	pt := prodTy(natTy(), natTy())
	items := make([]proof.Term, len(pairs))
	for i, kv := range pairs {
		items[i] = mkPair(natTy(), natTy(), mkNat(kv[0]), mkNat(kv[1]))
	}
	return mkList(pt, items...)
}
func mkLoc(lh, ds, pan, vc, fs proof.Term) proof.Term {
	return tApps(tC("CoreGo.LocalState.mk"), lh, ds, pan, vc, fs)
}
func mkG(gh, ms, cs, av, ps, na, obs proof.Term) proof.Term {
	return tApps(tC("CoreGo.GlobalState.mk"), gh, ms, cs, av, ps, na, obs)
}
func mkRunCfg(s, l, g proof.Term) proof.Term {
	return tApps(tC("CoreGo.Config.running"), s, l, g)
}
func mkTh(tid, s, l proof.Term) proof.Term {
	return tApps(tC("CoreGo.ThreadState.mk"), tid, s, l)
}
func mkSysRun(ts, g proof.Term) proof.Term {
	return tApp(tC("CoreGo.SysConfig.running"), tApps(tC("CoreGo.SysState.mk"), ts, g))
}
func mkSysTerm(g proof.Term) proof.Term {
	return tApp(tC("CoreGo.SysConfig.terminated"), g)
}
func mkStep(p, tid, c1, c2 proof.Term) proof.Term {
	return tApps(tC("CoreGo.Step"), p, tid, c1, c2)
}
func mkSysStep(p, c1, c2 proof.Term) proof.Term {
	return tApps(tC("CoreGo.SysStep"), p, c1, c2)
}
func mkEvalW(lh, gh, e, r proof.Term) proof.Term {
	return tApps(tC("CoreGo.EvalEq"), lh, gh, e, r)
}
func mkEvalLW(lh, gh, es, r proof.Term) proof.Term {
	return tApps(tC("CoreGo.EvalListEq"), lh, gh, es, r)
}
func mkRaceW(ps, vc, acc, r proof.Term) proof.Term {
	return tApps(tC("CoreGo.HasRaceEq"), ps, vc, acc, r)
}
func mkRaceW7(ps, vc, tid, a, k, tm, r proof.Term) proof.Term {
	return tApps(tC("CoreGo.HasRaceEq"), ps, vc, mkAcc(tid, a, k, tm), r)
}
func mkAcc(tid, a, k, tm proof.Term) proof.Term {
	return tApps(tC("CoreGo.Access.mk"), tid, a, k, tm)
}
func mkSysObs(c proof.Term) proof.Term {
	return tApps(tC("CoreGo.SysConfig.rec", tL1),
		tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return listTy(valTy()) }),
		tLam("s", sysStTy(), func(s proof.Term) proof.Term {
			return tApp(tC("CoreGo.GlobalState.obs"),
				tApps(tC("CoreGo.SysState.rec", tL1),
					tLam("_", sysStTy(), func(proof.Term) proof.Term { return gTy() }),
					tLam("_", listTy(thTy()), func(proof.Term) proof.Term {
						return tLam("g", gTy(), func(g proof.Term) proof.Term { return g })
					}), s))
		}),
		mkNil(valTy()),
		tLam("g", gTy(), func(g proof.Term) proof.Term { return tApp(tC("CoreGo.GlobalState.obs"), g) }),
		tLam("_", valTy(), func(proof.Term) proof.Term {
			return tLam("g", gTy(), func(g proof.Term) proof.Term { return tApp(tC("CoreGo.GlobalState.obs"), g) })
		}), c)
}

// =========================================================================
// Term decoding helpers
// =========================================================================

func tUnfold(t proof.Term) (proof.Term, []proof.Term) {
	var args []proof.Term
	cur := t
	for cur.Kind == "app" && cur.Fn != nil && cur.Arg != nil {
		args = append(args, *cur.Arg)
		cur = *cur.Fn
	}
	slices.Reverse(args)
	return cur, args
}
func tConstName(t proof.Term) (string, bool) {
	if t.Kind == "const" {
		return t.Name, true
	}
	return "", false
}
func tDecodeNat(t proof.Term) (int, bool) {
	n := 0
	cur := t
	for {
		if c, ok := tConstName(cur); ok && c == "Nat.zero" {
			return n, true
		}
		if cur.Kind == "app" && cur.Fn != nil && cur.Arg != nil {
			if c, ok := tConstName(*cur.Fn); ok && c == "Nat.succ" {
				n++
				cur = *cur.Arg
				continue
			}
		}
		return 0, false
	}
}
func tDecodeBool(t proof.Term) (bool, bool) {
	if c, ok := tConstName(t); ok {
		if c == "Bool.true" {
			return true, true
		}
		if c == "Bool.false" {
			return false, true
		}
	}
	return false, false
}
func tDecodeList(t proof.Term) ([]proof.Term, bool) {
	var out []proof.Term
	cur := t
	for {
		h, a := tUnfold(cur)
		if c, ok := tConstName(h); ok && c == "List.nil" {
			return out, true
		}
		if c, ok := tConstName(h); ok && c == "List.cons" && len(a) == 3 {
			out = append(out, a[1])
			cur = a[2]
			continue
		}
		return nil, false
	}
}
func tDecodeBV64(t proof.Term) (uint64, bool) {
	h, a := tUnfold(t)
	if c, ok := tConstName(h); !ok || c != "CoreGo.BitVec.mk" || len(a) != 2 {
		return 0, false
	}
	bits, ok := tDecodeList(a[1])
	if !ok || len(bits) != 64 {
		return 0, false
	}
	var v uint64
	for i, bt := range bits {
		b, ok := tDecodeBool(bt)
		if !ok {
			return 0, false
		}
		if b {
			v |= 1 << uint(i)
		}
	}
	return v, true
}

// =========================================================================
// CoreGo.Step.rec builder (all 121 constructors, exact types from opsem.go)
// =========================================================================

type tBnd struct {
	n  string
	ty proof.Term
}

type tStepMinorHandler func(v func(string) proof.Term, prems []proof.Term, ihs []proof.Term) proof.Term

func tStepRec(motive proof.Term, handlers map[int]tStepMinorHandler, p, tid, c1, c2, hStep proof.Term) proof.Term {
	if tUseStepInv {
		return tStepInvDispatch(motive, handlers, p, tid, c1, c2, hStep)
	}
	return tStepRecRaw(motive, handlers, p, tid, c1, c2, hStep)
}

func tStepRecRaw(motive proof.Term, handlers map[int]tStepMinorHandler, p, tid, c1, c2, hStep proof.Term) proof.Term {
	specs := tStepSpecs()
	minors := make([]proof.Term, len(specs))
	for si, sp := range specs {
		idx := sp.idx
		binders := sp.binders
		build := sp.build
		recPrems := sp.recPrems
		env := make(map[string]proof.Term, len(binders))
		lookup := func(n string) proof.Term { return env[n] }
		var wrapBinders func(i int) proof.Term
		wrapBinders = func(i int) proof.Term {
			if i == len(binders) {
				prems, _ := build(lookup)
				pVars := make([]proof.Term, len(prems))
				ihVars := make([]proof.Term, len(recPrems))
				var wrapIHs func(j int) proof.Term
				wrapIHs = func(j int) proof.Term {
					if j == len(recPrems) {
						if h, ok := handlers[idx]; ok {
							return h(lookup, pVars, ihVars)
						}
						return tTrueIntro()
					}
					pr := prems[recPrems[j]]
					_, pa := tUnfold(pr)
					ihTy := tApps(motive, pa[0], pa[1], pa[2], pa[3], pVars[recPrems[j]])
					return tLam("_ih", ihTy, func(ih proof.Term) proof.Term {
						ihVars[j] = ih
						return wrapIHs(j + 1)
					})
				}
				var wrapPrems func(j int) proof.Term
				wrapPrems = func(j int) proof.Term {
					if j == len(prems) {
						return wrapIHs(0)
					}
					return tLam("_h", prems[j], func(pv proof.Term) proof.Term {
						pVars[j] = pv
						return wrapPrems(j + 1)
					})
				}
				return wrapPrems(0)
			}
			b := binders[i]
			return tLam(b.n, b.ty, func(x proof.Term) proof.Term {
				env[b.n] = x
				return wrapBinders(i + 1)
			})
		}
		minors[si] = wrapBinders(0)
	}
	args := make([]proof.Term, 0, len(minors)+6)
	args = append(args, motive)
	args = append(args, minors...)
	args = append(args, p, tid, c1, c2, hStep)
	return tApps(tC("CoreGo.Step.rec"), args...)
}

func tStepSpecs() []tStepCtorSpec {
	mkMinor := func(idx int, binders []tBnd, build func(v func(string) proof.Term) ([]proof.Term, proof.Term), recPrems []int) tStepCtorSpec {
		return tStepCtorSpec{idx: idx, binders: binders, build: build, recPrems: recPrems}
	}
	return []tStepCtorSpec{
	//   0 StepSeqLeft
	mkMinor(0, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s1'", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"l'", locTy()}, {"g", gTy()}, {"g'", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.CanSeqLeftEq"), v("s1"), tC("Bool.true")), mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), mkRunCfg(v("s1'"), v("l'"), v("g'")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1'"), v("s2")), v("l'"), v("g'")))
	}, []int{1}),
	//   1 StepSeqUB
	mkMinor(1, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("s1"), v("l"), v("g")), tC("CoreGo.Config.ub"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{0}),
	//   2 StepSeqSkip
	mkMinor(2, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")),
				mkRunCfg(v("s2"), v("l"), v("g")))
	}, []int{}),
	//   3 StepSeqAbortPanic
	mkMinor(3, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ve", exprTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), v("s2")), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), v("l"), v("g")))
	}, []int{}),
	//   4 StepSeqAbortReturn
	mkMinor(4, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")))
	}, []int{}),
	//   5 StepAssignLocal
	mkMinor(5, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"v", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("rhs"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("rhs"), mkSome(valTy(), v("v"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("v"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//   6 StepAssignLocalRace
	mkMinor(6, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//   7 StepAssignGlobalRace
	mkMinor(7, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"addr", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//   8 StepAssignGlobalERace
	mkMinor(8, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"addr", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//   9 StepAssignGlobalOK
	mkMinor(9, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"addr", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psR", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("rhs"), v("psR")), mkRaceW(v("psR"), v("vc'"), acc, tC("Bool.false")), mkEvalW(v("lh"), v("gh"), v("rhs"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.global"), v("addr"), v("ty")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  10 StepReadGlobalRace
	mkMinor(10, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"addr", natTy()}, {"srcTy", tyTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.global"), v("addr"), v("srcTy"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  11 StepReadGlobalOK
	mkMinor(11, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"addr", natTy()}, {"srcTy", tyTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.global"), v("addr"), v("srcTy"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  12 StepIfTrue
	mkMinor(12, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.true"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(v("s1"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  13 StepIfFalse
	mkMinor(13, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.false"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(v("s2"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")), mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  14 StepIfExprRace
	mkMinor(14, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("c"))}, mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), v("l"), v("g")), tC("CoreGo.Config.ub"))
	}, []int{}),
	//  15 StepForTrue
	mkMinor(15, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.true"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("b")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), v("c")), v("b"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  16 StepForFalse
	mkMinor(16, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.false"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("b")), v("l"), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")))
	}, []int{}),
	//  17 StepForUncond
	mkMinor(17, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkNone(exprTy()), v("b")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), mkNone(exprTy()), v("b"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  18 StepAtomicLoad
	mkMinor(18, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"avc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("avc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("avc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicLoad"), v("dst"), v("addr")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  19 StepAtomicLoadRace
	mkMinor(19, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"avc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("avc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("avc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicLoad"), v("dst"), v("addr")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  20 StepAtomicStore
	mkMinor(20, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"addr", natTy()}, {"ve", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"oldAvc", vcTy()}, {"newAvc", vcTy()}, {"av'", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{mkEvalW(v("lh"), v("gh"), v("ve"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), v("oldAvc"), v("vc'"), v("newAvc")), tApps(tC("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("newAvc"), v("av'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicStore"), v("addr"), v("ve")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  21 StepAtomicStoreRace
	mkMinor(21, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"addr", natTy()}, {"ve", exprTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicStore"), v("addr"), v("ve")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  22 StepAtomicAdd
	mkMinor(22, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"de", exprTy()}, {"oldV", valTy()}, {"dV", valTy()}, {"newV", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"av'", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("oldV"))), mkEvalW(v("lh"), v("gh"), v("de"), mkSome(valTy(), v("dV"))), tApps(tC("CoreGo.EvalBinOpEq"), tC("CoreGo.BinOp.add"), v("oldV"), v("dV"), mkSome(valTy(), v("newV"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("newV"), v("lh'")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAdd"), v("dst"), v("addr"), v("de")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  23 StepAtomicAddRace
	mkMinor(23, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"de", exprTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAdd"), v("dst"), v("addr"), v("de")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  24 StepAtomicCASOk
	mkMinor(24, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"oe", exprTy()}, {"ne", exprTy()}, {"curV", valTy()}, {"oldV", valTy()}, {"newV", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"av'", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("curV"))), mkEvalW(v("lh"), v("gh"), v("oe"), mkSome(valTy(), v("oldV"))), mkEvalW(v("lh"), v("gh"), v("ne"), mkSome(valTy(), v("newV"))), tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), v("curV"), v("oldV")), tC("Bool.true")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.bool"), tC("Bool.true")), v("lh'")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  25 StepAtomicCASOkRace
	mkMinor(25, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"oe", exprTy()}, {"ne", exprTy()}, {"curV", valTy()}, {"oldV", valTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("addr"), mkSome(valTy(), v("curV"))), mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("oe"), mkSome(valTy(), v("oldV"))), tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), v("curV"), v("oldV")), tC("Bool.true")), tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  26 StepAtomicCASFail
	mkMinor(26, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"oe", exprTy()}, {"ne", exprTy()}, {"curV", valTy()}, {"oldV", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("curV"))), mkEvalW(v("lh"), v("gh"), v("oe"), mkSome(valTy(), v("oldV"))), tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), v("curV"), v("oldV")), tC("Bool.false")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.bool"), tC("Bool.false")), v("lh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("ps"), v("vc'"), acc, tC("Bool.false"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("ps")), v("na"), v("obs"))))
	}, []int{}),
	//  27 StepAtomicCASFailRace
	mkMinor(27, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"addr", natTy()}, {"oe", exprTy()}, {"ne", exprTy()}, {"curV", valTy()}, {"oldV", valTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{tApps(tC("CoreGo.HeapLookupEq"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("addr"), mkSome(valTy(), v("curV"))), mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("oe"), mkSome(valTy(), v("oldV"))), tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), v("curV"), v("oldV")), tC("Bool.false")), tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicCAS"), v("dst"), v("addr"), v("oe"), v("ne")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  28 StepMutexLock
	mkMinor(28, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"muE", exprTy()}, {"addr", natTy()}, {"relVC", vcTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"ms'", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))), tApps(tC("CoreGo.MutexLookupEq"), v("ms"), v("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("relVC"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.MutexWriteEq"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.locked"), v("tid")), v("ms'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.lock"), v("muE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  29 StepMutexUnlock
	mkMinor(29, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"muE", exprTy()}, {"addr", natTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"ms'", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))), tApps(tC("CoreGo.MutexLookupEq"), v("ms"), v("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("tid")))), tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.MutexWriteEq"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.unlocked"), v("vc'")), v("ms'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.unlock"), v("muE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms'"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  30 StepMutexUnlockUB
	mkMinor(30, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"muE", exprTy()}, {"addr", natTy()}, {"relVC", vcTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))), tApps(tC("CoreGo.MutexLookupEq"), tApp(tC("CoreGo.GlobalState.mutexes"), v("g")), v("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC"))))}, mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.unlock"), v("muE")), v("l"), v("g")), tC("CoreGo.Config.ub"))
	}, []int{}),
	//  31 StepMutexUnlockOtherUB
	mkMinor(31, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"other", natTy()}, {"muE", exprTy()}, {"addr", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("muE"), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))), tApps(tC("CoreGo.MutexLookupEq"), tApp(tC("CoreGo.GlobalState.mutexes"), v("g")), v("addr"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), v("other")))), tApps(tC("CoreGo.NotTidEq"), v("tid"), v("other"), tC("Bool.true"))}, mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.unlock"), v("muE")), v("l"), v("g")), tC("CoreGo.Config.ub"))
	}, []int{}),
	//  32 StepChanSend
	mkMinor(32, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"vE", exprTy()}, {"addr", natTy()}, {"val", valTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"closeVC", vcTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		newBuf := tApps(tC("List.append"), chEntryTy(), v("buf"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), v("val"), v("vc'")), mkNil(chEntryTy()))); return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), mkEvalW(v("lh"), v("gh"), v("vE"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.false"), v("buf"), v("closeVC")))), tApps(tC("CoreGo.LenLtbEq"), v("buf"), v("cap"), tC("Bool.true")), tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.ChanWriteEq"), v("cs"), v("addr"), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.false"), newBuf, v("closeVC")), v("cs'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  33 StepChanSendClosedUB
	mkMinor(33, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"vE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"closeVC", vcTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), v("g")), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.true"), v("buf"), v("closeVC"))))}, mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.send"), v("chE"), v("vE")), v("l"), v("g")), tC("CoreGo.Config.ub"))
	}, []int{}),
	//  34 StepChanRecv
	mkMinor(34, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"closed", boolTy()}, {"val", valTy()}, {"msgVC", vcTy()}, {"rest", listTy(chEntryTy())}, {"closeVC", vcTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), v("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), v("val"), v("msgVC")), v("rest")), v("closeVC")))), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("msgVC"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), tApps(tC("CoreGo.ChanWriteEq"), v("cs"), v("addr"), tApps(tC("CoreGo.ChanState.mk"), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApp(tC("CoreGo.Expr.recv"), v("chE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  35 StepChanRecvClosed
	mkMinor(35, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"closeVC", vcTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.true"), mkNil(chEntryTy()), v("closeVC")))), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("closeVC"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tC("CoreGo.Val.nil"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApp(tC("CoreGo.Expr.recv"), v("chE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  36 StepChanClose
	mkMinor(36, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"oldCloseVC", vcTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.false"), v("buf"), v("oldCloseVC")))), tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.ChanWriteEq"), v("cs"), v("addr"), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.true"), v("buf"), v("vc'")), v("cs'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.close"), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  37 StepChanCloseClosedUB
	mkMinor(37, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"buf", listTy(chEntryTy())}, {"closeVC", vcTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), v("g")), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.true"), v("buf"), v("closeVC"))))}, mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.close"), v("chE")), v("l"), v("g")), tC("CoreGo.Config.ub"))
	}, []int{}),
	//  38 StepSelectDefault
	mkMinor(38, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"body", stmtTy()}, {"arms", listTy(armTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("List.In"), armTy(), mkPair(commTy(), stmtTy(), tC("CoreGo.CommOp.default"), v("body")), v("arms")), tApps(tC("CoreGo.NoCommReadyEq"), v("l"), v("g"), v("arms"), tC("Bool.true"))}, mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")), mkRunCfg(v("body"), v("l"), v("g")))
	}, []int{}),
	//  39 StepSelectSend
	mkMinor(39, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ch", exprTy()}, {"valE", exprTy()}, {"body", stmtTy()}, {"arms", listTy(armTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		op := tApps(tC("CoreGo.CommOp.send"), v("ch"), v("valE")); return []proof.Term{tApps(tC("List.In"), armTy(), mkPair(commTy(), stmtTy(), op, v("body")), v("arms")), tApps(tC("CoreGo.CommReadyEq"), v("l"), v("g"), op, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApps(tC("CoreGo.Stmt.send"), v("ch"), v("valE")), v("body")), v("l"), v("g")))
	}, []int{}),
	//  40 StepSelectRecv
	mkMinor(40, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ch", exprTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"body", stmtTy()}, {"arms", listTy(armTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		op := tApps(tC("CoreGo.CommOp.recv"), v("ch"), v("dst")); return []proof.Term{tApps(tC("List.In"), armTy(), mkPair(commTy(), stmtTy(), op, v("body")), v("arms")), tApps(tC("CoreGo.CommReadyEq"), v("l"), v("g"), op, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.select"), v("arms")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApp(tC("CoreGo.Expr.recv"), v("ch"))), v("body")), v("l"), v("g")))
	}, []int{}),
	//  41 StepDeferPush
	mkMinor(41, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalLW(v("lh"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("argEs"), mkSome(listTy(valTy()), v("argVs")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.defer"), v("funcId"), v("argEs")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(v("lh"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("ds")), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  42 StepReturnStart
	mkMinor(42, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"re", exprTy()}, {"rest", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		res := mkCons(exprTy(), v("re"), v("rest")); return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.return"), res), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), res), v("l"), v("g")))
	}, []int{}),
	//  43 StepReturnVoidStart
	mkMinor(43, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.return"), mkNil(exprTy())), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), v("l"), v("g")))
	}, []int{}),
	//  44 StepReturnRunDefer
	mkMinor(44, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"funcId", natTy()}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"rest", listTy(defTy())}, {"lh", heapTy()}, {"lh'", heapTy()}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.FuncLookupEq"), v("p"), v("funcId"), mkSome(funcTy(), v("fn"))), tApps(tC("CoreGo.BindParamsEq"), v("lh"), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")),
					mkLoc(v("lh"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), v("pan"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Func.body"), v("fn")), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
					mkLoc(v("lh'"), v("rest"), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  45 StepReturnDone
	mkMinor(45, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"re", exprTy()}, {"rest", listTy(exprTy())}, {"val", valTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		res := mkCons(exprTy(), v("re"), v("rest")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), res, v("ps'")), mkEvalW(v("lh"), v("gh"), v("re"), mkSome(valTy(), v("val")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), res),
					mkLoc(v("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkNil(frTy())),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				tApps(tC("CoreGo.Config.returned"), v("val"),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  46 StepReturnDoneRace
	mkMinor(46, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"re", exprTy()}, {"rest", listTy(exprTy())}, {"lh", heapTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		res := mkCons(exprTy(), v("re"), v("rest")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), v("tid"), res)}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), res),
					mkLoc(v("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkNil(frTy())), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  47 StepReturnVoidDone
	mkMinor(47, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), mkLoc(v("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkNil(frTy())), v("g")),
				tApps(tC("CoreGo.Config.returned"), tC("CoreGo.Val.nil"), v("g")))
	}, []int{}),
	//  48 StepPanic
	mkMinor(48, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ve", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("ve"), mkSome(valTy(), v("val")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), v("ve")), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), mkLoc(v("lh"), v("ds"), tApp(tC("CoreGo.PanicState.panicking"), v("val")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  49 StepPanicRunDefer
	mkMinor(49, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ve", exprTy()}, {"pv", valTy()}, {"funcId", natTy()}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"rest", listTy(defTy())}, {"lh", heapTy()}, {"lh'", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.FuncLookupEq"), v("p"), v("funcId"), mkSome(funcTy(), v("fn"))), tApps(tC("CoreGo.BindParamsEq"), v("lh"), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")),
					mkLoc(v("lh"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Func.body"), v("fn")), tApp(tC("CoreGo.Stmt.panicRun"), v("ve"))),
					mkLoc(v("lh'"), v("rest"), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  50 StepPanicRecovered
	mkMinor(50, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ve", exprTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), mkLoc(v("lh"), v("ds"), tC("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(v("lh"), v("ds"), tC("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  51 StepPanicUncaught
	mkMinor(51, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"ve", exprTy()}, {"pv", valTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), mkLoc(v("lh"), mkNil(defTy()), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), mkNil(frTy())), v("g")),
				tApps(tC("CoreGo.Config.panicked"), v("pv"), v("g")))
	}, []int{}),
	//  52 StepRecover
	mkMinor(52, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"pv", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("pv"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tC("CoreGo.Expr.recover")),
					mkLoc(v("lh"), v("ds"), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), tC("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  53 StepDeclInit
	mkMinor(53, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"init", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("init"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("init"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("val"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkSome(exprTy(), v("init"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  54 StepDeclInitRace
	mkMinor(54, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"init", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("init"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkSome(exprTy(), v("init"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  55 StepDeclZero
	mkMinor(55, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"zv", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.ZeroValEq"), v("ty"), v("zv")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("id"), v("zv"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy())),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  56 StepExprSkip
	mkMinor(56, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"e", exprTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("e"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("e"), mkSome(valTy(), v("val")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.expr"), v("e")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  57 StepExprRace
	mkMinor(57, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"e", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("e"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.expr"), v("e")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  58 StepAssertTrue
	mkMinor(58, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.true"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  59 StepAssertFalsePanic
	mkMinor(59, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("c"), v("ps'")), mkEvalW(v("lh"), v("gh"), v("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tC("Bool.false"))))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tC("CoreGo.assertFailedExpr")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  60 StepAssertRace
	mkMinor(60, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("c"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  61 StepObserve
	mkMinor(61, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"es", listTy(exprTy())}, {"vs", listTy(valTy())}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("es"), v("ps'")), mkEvalLW(v("lh"), v("gh"), v("es"), mkSome(listTy(valTy()), v("vs")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.observe"), v("es")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), tApps(tC("List.append"), valTy(), v("obs"), v("vs")))))
	}, []int{}),
	//  62 StepObserveRace
	mkMinor(62, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"es", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("es"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.observe"), v("es")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  63 StepCall
	mkMinor(63, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"lh", heapTy()}, {"calleeH", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("lh"), v("ds"), v("pan")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("argEs"), v("ps'")), tApps(tC("CoreGo.FuncLookupEq"), v("p"), v("funcId"), mkSome(funcTy(), v("fn"))), mkEvalLW(v("lh"), v("gh"), v("argEs"), mkSome(listTy(valTy()), v("argVs"))), tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("calleeH"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("funcId"), v("argEs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Func.body"), v("fn"))),
					mkLoc(v("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc'"), mkCons(frTy(), frame, v("fs"))),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  64 StepCallRace
	mkMinor(64, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("argEs"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("funcId"), v("argEs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  65 StepCallRunStep
	mkMinor(65, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"b'", stmtTy()}, {"l", locTy()}, {"l'", locTy()}, {"g", gTy()}, {"g'", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), mkRunCfg(v("b'"), v("l'"), v("g'")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b'")), v("l'"), v("g'")))
	}, []int{0}),
	//  66 StepCallRunUB
	mkMinor(66, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("b"), v("l"), v("g")), tC("CoreGo.Config.ub"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{0}),
	//  67 StepCallRunReturn
	mkMinor(67, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"vals", listTy(valTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedLh'", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vc'"), v("tid"), v("res"), v("ps'")), mkEvalLW(v("calleeH"), v("gh"), v("res"), mkSome(listTy(valTy()), v("vals"))), tApps(tC("CoreGo.BindParamsEq"), v("savedLh"), v("dsts"), v("vals"), v("savedLh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
					mkLoc(v("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), frame, v("fs"))),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("savedLh'"), v("savedDs"), v("savedPan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	//  68 StepCallRunReturnRace
	mkMinor(68, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []proof.Term{tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc"), v("tid"), v("res"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
					mkLoc(v("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), frame, v("fs"))), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  69 StepCallRunReturnVoid
	mkMinor(69, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"fs", listTy(frTy())}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy()))),
					mkLoc(v("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), frame, v("fs"))), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  70 StepCallRunSkip
	mkMinor(70, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"fs", listTy(frTy())}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tC("CoreGo.Stmt.skip")),
					mkLoc(v("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), frame, v("fs"))), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("savedLh"), v("savedDs"), v("savedPan"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  71 StepCallRunSkipDefer
	mkMinor(71, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"funcId", natTy()}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"rest", listTy(defTy())}, {"calleeH", heapTy()}, {"calleeH'", heapTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.FuncLookupEq"), v("p"), v("funcId"), mkSome(funcTy(), v("fn"))), tApps(tC("CoreGo.BindParamsEq"), v("calleeH"), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("calleeH'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tC("CoreGo.Stmt.skip")),
					mkLoc(v("calleeH"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), v("funcId"), v("argVs")), v("rest")), tC("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Func.body"), v("fn"))),
					mkLoc(v("calleeH'"), v("rest"), tC("CoreGo.PanicState.none"), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  72 StepCallRunPanic
	mkMinor(72, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"ve", exprTy()}, {"pv", valTy()}, {"calleeH", heapTy()}, {"savedLh", heapTy()}, {"savedDs", listTy(defTy())}, {"savedPan", panTy()}, {"fs", listTy(frTy())}, {"vc", vcTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		frame := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("savedLh"), v("savedDs"), v("savedPan")); return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.panicRun"), v("ve"))),
					mkLoc(v("calleeH"), mkNil(defTy()), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), mkCons(frTy(), frame, v("fs"))), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")),
					mkLoc(v("savedLh"), v("savedDs"), tApp(tC("CoreGo.PanicState.panicking"), v("pv")), v("vc"), v("fs")), v("g")))
	}, []int{}),
	//  73 StepReadFieldOK
	mkMinor(73, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), mkRaceW(v("psB"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psB")), v("na"), v("obs"))))
	}, []int{}),
	//  74 StepReadFieldRace
	mkMinor(74, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  75 StepReadFieldBaseRace
	mkMinor(75, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"field", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  76 StepWriteFieldOK
	mkMinor(76, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psR", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("rhs"), v("psR")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), mkRaceW(v("psR"), v("vc'"), acc, tC("Bool.false")), mkEvalW(v("lh"), v("gh"), v("rhs"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  77 StepWriteFieldRace
	mkMinor(77, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  78 StepWriteFieldBaseRace
	mkMinor(78, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  79 StepWriteFieldERace
	mkMinor(79, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  80 StepReadIndexOK
	mkMinor(80, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"bAddr", natTy()}, {"bv", tC("CoreGo.BitVec")}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psI", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), mkEvalW(v("lh"), v("gh"), v("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))), tApps(tC("CoreGo.BVToNatEq"), v("bv"), v("idx")), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), mkRaceW(v("psI"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psI")), v("na"), v("obs"))))
	}, []int{}),
	//  81 StepReadIndexRace
	mkMinor(81, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"bAddr", natTy()}, {"bv", tC("CoreGo.BitVec")}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))), tApps(tC("CoreGo.BVToNatEq"), v("bv"), v("idx")), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.read"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  82 StepReadIndexBaseRace
	mkMinor(82, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  83 StepReadIndexIdxRace
	mkMinor(83, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("idxE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE"))), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  84 StepWriteIndexOK
	mkMinor(84, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"bv", tC("CoreGo.BitVec")}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psI", listTy(accTy())}, {"psR", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psB"), v("vc'"), v("tid"), v("idxE"), v("psI")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psI"), v("vc'"), v("tid"), v("rhs"), v("psR")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), mkEvalW(v("lh"), v("gh"), v("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))), tApps(tC("CoreGo.BVToNatEq"), v("bv"), v("idx")), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), mkRaceW(v("psR"), v("vc'"), acc, tC("Bool.false")), mkEvalW(v("lh"), v("gh"), v("rhs"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("val"), v("gh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psR")), v("na"), v("obs"))))
	}, []int{}),
	//  85 StepWriteIndexRace
	mkMinor(85, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"bAddr", natTy()}, {"bv", tC("CoreGo.BitVec")}, {"s", boolTy()}, {"idx", natTy()}, {"addr", natTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		vc := tApp(tC("CoreGo.LocalState.vc"), v("l")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("idxE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))), tApps(tC("CoreGo.BVToNatEq"), v("bv"), v("idx")), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("idx"), v("addr")), tApps(tC("CoreGo.VCGetEq"), vc, v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), vc, mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.write"), v("tm")), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  86 StepWriteIndexBaseRace
	mkMinor(86, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  87 StepWriteIndexIdxRace
	mkMinor(87, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("idxE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  88 StepWriteIndexERace
	mkMinor(88, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("rhs"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	//  89 StepSeqBranch
	mkMinor(89, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"lbl", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("s2")), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), v("lbl")), v("l"), v("g")))
	}, []int{}),
	//  90 StepForRunStep
	mkMinor(90, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"cur'", stmtTy()}, {"l", locTy()}, {"l'", locTy()}, {"g", gTy()}, {"g'", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.CanSeqLeftEq"), v("cur"), tC("Bool.true")), mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), mkRunCfg(v("cur'"), v("l'"), v("g'")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur'")), v("l'"), v("g'")))
	}, []int{1}),
	//  91 StepForRunUB
	mkMinor(91, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("cur"), v("l"), v("g")), tC("CoreGo.Config.ub"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), v("cur")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{0}),
	//  92 StepForRunSkip
	mkMinor(92, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tC("CoreGo.Stmt.skip")), v("l"), v("g")),
				mkRunCfg(tApps(tC("CoreGo.Stmt.for"), v("c"), v("b")), v("l"), v("g")))
	}, []int{}),
	//  93 StepForRunBreak
	mkMinor(93, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tApp(tC("CoreGo.Stmt.branch"), tC("Nat.zero"))), v("l"), v("g")),
				mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")))
	}, []int{}),
	//  94 StepForRunReturn
	mkMinor(94, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"res", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")))
	}, []int{}),
	//  95 StepForRunPanic
	mkMinor(95, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"b", stmtTy()}, {"ve", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("b"), tApp(tC("CoreGo.Stmt.panicRun"), v("ve"))), v("l"), v("g")),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), v("ve")), v("l"), v("g")))
	}, []int{}),
	//  96 StepMakeChan
	mkMinor(96, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"elemTy", tyTy()}, {"cap", natTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		emptyVC := mkNil(prodTy(natTy(), natTy())); newCh := tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.false"), mkNil(chEntryTy()), emptyVC); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.ChanWriteEq"), v("cs"), v("na"), newCh, v("cs'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.chan"), v("na")), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.makeChan"), v("elemTy"), v("cap"))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), tApp(tC("Nat.succ"), v("na")), v("obs"))))
	}, []int{}),
	//  97 StepChanRecvOk
	mkMinor(97, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"valDst", natTy()}, {"okDst", natTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"closed", boolTy()}, {"val", valTy()}, {"msgVC", vcTy()}, {"rest", listTy(chEntryTy())}, {"closeVC", vcTy()}, {"lh", heapTy()}, {"lh1", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"cs'", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), v("closed"), mkCons(chEntryTy(), mkPair(valTy(), vcTy(), v("val"), v("msgVC")), v("rest")), v("closeVC")))), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("msgVC"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("valDst"), v("val"), v("lh1")), tApps(tC("CoreGo.HeapWriteEq"), v("lh1"), v("okDst"), tApp(tC("CoreGo.Val.bool"), tC("Bool.true")), v("lh'")), tApps(tC("CoreGo.ChanWriteEq"), v("cs"), v("addr"), tApps(tC("CoreGo.ChanState.mk"), v("cap"), v("closed"), v("rest"), v("closeVC")), v("cs'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.recvOk"), v("valDst"), v("okDst"), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs'"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  98 StepChanRecvOkClosed
	mkMinor(98, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"valDst", natTy()}, {"okDst", natTy()}, {"chE", exprTy()}, {"addr", natTy()}, {"cap", natTy()}, {"closeVC", vcTy()}, {"lh", heapTy()}, {"lh1", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{mkEvalW(v("lh"), v("gh"), v("chE"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))), tApps(tC("CoreGo.ChanLookupEq"), v("cs"), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), v("cap"), tC("Bool.true"), mkNil(chEntryTy()), v("closeVC")))), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("closeVC"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("valDst"), tC("CoreGo.Val.nil"), v("lh1")), tApps(tC("CoreGo.HeapWriteEq"), v("lh1"), v("okDst"), tApp(tC("CoreGo.Val.bool"), tC("Bool.false")), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.recvOk"), v("valDst"), v("okDst"), v("chE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))))
	}, []int{}),
	//  99 StepAllocStruct
	mkMinor(99, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"stride", natTy()}, {"na'", natTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NatAddEq"), v("na"), v("stride"), v("na'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.ptr"), v("na")), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.allocStruct"), v("dst"), v("stride")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na'"), v("obs"))))
	}, []int{}),
	// 100 StepInitMutex
	mkMinor(100, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"ms'", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		emptyVC := mkNil(prodTy(natTy(), natTy())); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("base"), v("psB")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), tApp(tC("CoreGo.Val.mutex"), v("addr")), v("gh'")), tApps(tC("CoreGo.MutexWriteEq"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.unlocked"), emptyVC), v("ms'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms'"), v("cs"), v("av"), v("psB"), v("na"), v("obs"))))
	}, []int{}),
	// 101 StepMakeSlice
	mkMinor(101, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"lenE", exprTy()}, {"elemTy", tyTy()}, {"bv", tC("CoreGo.BitVec")}, {"s", boolTy()}, {"len", natTy()}, {"lenBV", tC("CoreGo.BitVec")}, {"zv", valTy()}, {"na'", natTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"gh1", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psL", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		base := tApp(tC("Nat.succ"), v("na")); nonNeg := tApps(tC("Bool.or"), tApp(tC("Bool.not"), v("s")), tApp(tC("Bool.not"), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), v("bv"))))); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")), mkEvalW(v("lh"), v("gh"), v("lenE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))), tEq(boolTy(), nonNeg, tC("Bool.true")), tApps(tC("CoreGo.BVToNatEq"), v("bv"), v("len")), tApps(tC("CoreGo.NatToBVEq"), tC("CoreGo.BitWidth.w64"), v("len"), v("lenBV")), tApps(tC("CoreGo.ZeroValEq"), v("elemTy"), v("zv")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("na"), tApps(tC("CoreGo.Val.int"), v("lenBV"), tC("Bool.true")), v("gh1")), tApps(tC("CoreGo.InitSliceHeapEq"), v("gh1"), base, v("len"), v("zv"), v("gh'")), tApps(tC("CoreGo.NatAddEq"), base, v("len"), v("na'")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApp(tC("CoreGo.Val.ptr"), base), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), v("psL"), v("na'"), v("obs"))))
	}, []int{}),
	// 102 StepLen
	mkMinor(102, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"sliceE", exprTy()}, {"basePrev", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psS", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("sliceE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("basePrev"))))), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("basePrev"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 103 StepLenNil
	mkMinor(103, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"sliceE", exprTy()}, {"zeroBV", tC("CoreGo.BitVec")}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psS", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("sliceE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("sliceE"), mkSome(valTy(), tC("CoreGo.Val.nil"))), tApps(tC("CoreGo.NatToBVEq"), tC("CoreGo.BitWidth.w64"), tC("Nat.zero"), v("zeroBV")), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), tApps(tC("CoreGo.Val.int"), v("zeroBV"), tC("Bool.true")), v("lh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 104 StepCopy
	mkMinor(104, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"dstPrev", natTy()}, {"srcPrev", natTy()}, {"dbv", tC("CoreGo.BitVec")}, {"dsgn", boolTy()}, {"sbv", tC("CoreGo.BitVec")}, {"ssgn", boolTy()}, {"dlen", natTy()}, {"slen", natTy()}, {"n", natTy()}, {"tm", natTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psD", listTy(accTy())}, {"psS", listTy(accTy())}, {"ps'", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		dstBase := tApp(tC("Nat.succ"), v("dstPrev")); srcBase := tApp(tC("Nat.succ"), v("srcPrev")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("dstE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), dstBase))), mkEvalW(v("lh"), v("gh"), v("srcE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), srcBase))), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("dstPrev"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("dbv"), v("dsgn")))), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("srcPrev"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("sbv"), v("ssgn")))), tApps(tC("CoreGo.BVToNatEq"), v("dbv"), v("dlen")), tApps(tC("CoreGo.BVToNatEq"), v("sbv"), v("slen")), tApps(tC("CoreGo.NatMinEq"), v("dlen"), v("slen"), v("n")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.NoCopySliceRace"), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, tC("Nat.zero"), v("n"), v("ps'")), tApps(tC("CoreGo.CopySliceHeapEq"), v("gh"), dstBase, srcBase, v("n"), v("gh'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av"), v("ps'"), v("na"), v("obs"))))
	}, []int{}),
	// 105 StepAtomicLoadPtr
	mkMinor(105, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"val", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"avc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("base"), v("psB")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("val"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("val"), v("lh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("avc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("avc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("psB"), v("vc'"), acc, tC("Bool.false"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), mkCons(accTy(), acc, v("psB")), v("na"), v("obs"))))
	}, []int{}),
	// 106 StepAtomicLoadPtrRace
	mkMinor(106, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"avc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicRead"), v("tm")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("avc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("avc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 107 StepAtomicLoadPtrBRace
	mkMinor(107, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 108 StepAtomicAddPtr
	mkMinor(108, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"de", exprTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"oldV", valTy()}, {"dV", valTy()}, {"newV", valTy()}, {"lh", heapTy()}, {"lh'", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"tm", natTy()}, {"gh", heapTy()}, {"gh'", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"av'", vcMapTy()}, {"ps", listTy(accTy())}, {"psB", listTy(accTy())}, {"psD", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc"), v("tid"), v("base"), v("psB")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psB"), v("vc"), v("tid"), v("de"), v("psD")), mkEvalW(v("lh"), v("gh"), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("addr"), mkSome(valTy(), v("oldV"))), mkEvalW(v("lh"), v("gh"), v("de"), mkSome(valTy(), v("dV"))), tApps(tC("CoreGo.EvalBinOpEq"), tC("CoreGo.BinOp.add"), v("oldV"), v("dV"), mkSome(valTy(), v("newV"))), tApps(tC("CoreGo.HeapWriteEq"), v("lh"), v("dst"), v("newV"), v("lh'")), tApps(tC("CoreGo.HeapWriteEq"), v("gh"), v("addr"), v("newV"), v("gh'")), tApps(tC("CoreGo.VCMapGetEq"), v("av"), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), v("vc"), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(v("psD"), v("vc'"), acc, tC("Bool.false")), tApps(tC("CoreGo.VCMapSetEq"), v("av"), v("addr"), v("vc'"), v("av'"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh'"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh'"), v("ms"), v("cs"), v("av'"), mkCons(accTy(), acc, v("psD")), v("na"), v("obs"))))
	}, []int{}),
	// 109 StepAtomicAddPtrRace
	mkMinor(109, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"de", exprTy()}, {"bAddr", natTy()}, {"addr", natTy()}, {"oldAvc", vcTy()}, {"vcJ", vcTy()}, {"vc'", vcTy()}, {"tm", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		acc := mkAcc(v("tid"), v("addr"), tC("CoreGo.AccessKind.atomicWrite"), v("tm")); return []proof.Term{mkEvalW(tApp(tC("CoreGo.LocalState.locals"), v("l")), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("base"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))), tApps(tC("CoreGo.NatAddEq"), v("bAddr"), v("field"), v("addr")), tApps(tC("CoreGo.VCMapGetEq"), tApp(tC("CoreGo.GlobalState.atomicVC"), v("g")), v("addr"), v("oldAvc")), tApps(tC("CoreGo.VCJoinEq"), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("oldAvc"), v("vcJ")), tApps(tC("CoreGo.VCTickEq"), v("vcJ"), v("tid"), v("vc'")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), mkRaceW(tApp(tC("CoreGo.GlobalState.pending"), v("g")), v("vc'"), acc, tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 110 StepAtomicAddPtrBRace
	mkMinor(110, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"de", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 111 StepAtomicAddPtrDRace
	mkMinor(111, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"de", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("de"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 112 StepInitMutexBRace
	mkMinor(112, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("base"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 113 StepMakeSliceNegPanic
	mkMinor(113, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"lenE", exprTy()}, {"elemTy", tyTy()}, {"bv", tC("CoreGo.BitVec")}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psL", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("lenE"), v("psL")), mkEvalW(v("lh"), v("gh"), v("lenE"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), tC("Bool.true")))), tEq(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), v("bv"))), tC("Bool.true"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tApp(tC("CoreGo.Expr.lit"), tApp(tC("CoreGo.Lit.string"), tC("Nat.zero")))),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psL"), v("na"), v("obs"))))
	}, []int{}),
	// 114 StepMakeSliceLRace
	mkMinor(114, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"lenE", exprTy()}, {"elemTy", tyTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("lenE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 115 StepLenRace
	mkMinor(115, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"sliceE", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("sliceE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 116 StepCopyNilDst
	mkMinor(116, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psD", listTy(accTy())}, {"psS", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("dstE"), mkSome(valTy(), tC("CoreGo.Val.nil")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 117 StepCopyNilSrc
	mkMinor(117, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psD", listTy(accTy())}, {"psS", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("srcE"), mkSome(valTy(), tC("CoreGo.Val.nil")))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc'"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("psS"), v("na"), v("obs"))))
	}, []int{}),
	// 118 StepCopyDRace
	mkMinor(118, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("dstE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 119 StepCopySRace
	mkMinor(119, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"l", locTy()}, {"g", gTy()}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		return []proof.Term{tApps(tC("CoreGo.HasExprGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("srcE"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")), v("l"), v("g")),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	// 120 StepCopyElemRace
	mkMinor(120, []tBnd{{"p", progTy()}, {"tid", natTy()}, {"dstE", exprTy()}, {"srcE", exprTy()}, {"dstPrev", natTy()}, {"srcPrev", natTy()}, {"dbv", tC("CoreGo.BitVec")}, {"dsgn", boolTy()}, {"sbv", tC("CoreGo.BitVec")}, {"ssgn", boolTy()}, {"dlen", natTy()}, {"slen", natTy()}, {"n", natTy()}, {"tm", natTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vc'", vcTy()}, {"fs", listTy(frTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psD", listTy(accTy())}, {"psS", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(v func(string) proof.Term) ([]proof.Term, proof.Term) {
		dstBase := tApp(tC("Nat.succ"), v("dstPrev")); srcBase := tApp(tC("Nat.succ"), v("srcPrev")); return []proof.Term{tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vc'")), tApps(tC("CoreGo.NoExprGlobalRace"), v("ps"), v("vc'"), v("tid"), v("dstE"), v("psD")), tApps(tC("CoreGo.NoExprGlobalRace"), v("psD"), v("vc'"), v("tid"), v("srcE"), v("psS")), mkEvalW(v("lh"), v("gh"), v("dstE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), dstBase))), mkEvalW(v("lh"), v("gh"), v("srcE"), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), srcBase))), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("dstPrev"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("dbv"), v("dsgn")))), tApps(tC("CoreGo.HeapLookupEq"), v("gh"), v("srcPrev"), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("sbv"), v("ssgn")))), tApps(tC("CoreGo.BVToNatEq"), v("dbv"), v("dlen")), tApps(tC("CoreGo.BVToNatEq"), v("sbv"), v("slen")), tApps(tC("CoreGo.NatMinEq"), v("dlen"), v("slen"), v("n")), tApps(tC("CoreGo.VCGetEq"), v("vc'"), v("tid"), v("tm")), tApps(tC("CoreGo.HasCopySliceRace"), v("psS"), v("vc'"), v("tid"), v("tm"), dstBase, srcBase, tC("Nat.zero"), v("n"))}, mkStep(v("p"), v("tid"),
				mkRunCfg(tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE")),
					mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")),
					mkG(v("gh"), v("ms"), v("cs"), v("av"), v("ps"), v("na"), v("obs"))),
				tC("CoreGo.Config.ub"))
	}, []int{}),
	}
}

// =========================================================================
// Stmt.rec & Expr.rec discriminators
// =========================================================================

var tStmtCtorTys = []string{
	"",     // 0 StmtSkip
	"nTo",  // 1 StmtDecl
	"ee",   // 2 StmtAssign
	"e",    // 3 StmtExpr
	"ss",   // 4 StmtSeq
	"ess",  // 5 StmtIf
	"os",   // 6 StmtFor
	"R",    // 7 StmtSelect
	"E",    // 8 StmtReturn
	"E",    // 9 StmtReturnRun
	"ee",   // 10 StmtSend
	"e",    // 11 StmtClose
	"nE",   // 12 StmtGo
	"nE",   // 13 StmtDefer
	"e",    // 14 StmtPanic
	"e",    // 15 StmtPanicRun
	"e",    // 16 StmtLock
	"e",    // 17 StmtUnlock
	"ne",   // 18 StmtAtomicStore
	"nn",   // 19 StmtAtomicLoad
	"nne",  // 20 StmtAtomicAdd
	"nnee", // 21 StmtAtomicCAS
	"ns",   // 22 StmtLabel
	"n",    // 23 StmtBranch
	"e",    // 24 StmtAssert
	"E",    // 25 StmtObserve
	"NnE",  // 26 StmtCall
	"Ns",   // 27 StmtCallRun
	"oss",  // 28 StmtForRun
	"nne",  // 29 StmtRecvOk
	"nn",   // 30 StmtAllocStruct
	"en",   // 31 StmtInitMutex
	"neT",  // 32 StmtMakeSlice
	"ne",   // 33 StmtLen
	"ee",   // 34 StmtCopy
	"nen",  // 35 StmtAtomicLoadPtr
	"nene", // 36 StmtAtomicAddPtr
}

var tCodeTy = map[byte]func() proof.Term{
	'n': natTy, 'T': tyTy, 'e': exprTy, 's': stmtTy,
	'o': func() proof.Term { return optTy(exprTy()) },
	'R': func() proof.Term { return listTy(armTy()) },
	'E': func() proof.Term { return listTy(exprTy()) },
	'N': func() proof.Term { return listTy(natTy()) },
}

func tStmtIHCount(idx int) int {
	switch idx {
	case 4, 5, 28:
		return 2
	case 6, 22, 27:
		return 1
	}
	return 0
}

func tStmtBranchTy(idx int, resTy proof.Term) proof.Term {
	codes := tStmtCtorTys[idx]
	ihs := tStmtIHCount(idx)
	ty := resTy
	for j := 0; j < ihs; j++ {
		ty = tArr(resTy, ty)
	}
	for i := len(codes) - 1; i >= 0; i-- {
		ty = tArr(tCodeTy[codes[i]](), ty)
	}
	return ty
}

func tStmtBranch(idx int, resTy proof.Term, body func(args []proof.Term) proof.Term) proof.Term {
	codes := tStmtCtorTys[idx]
	ihs := tStmtIHCount(idx)
	var goFn func(i int, args []proof.Term) proof.Term
	goFn = func(i int, args []proof.Term) proof.Term {
		if i == len(codes) {
			var ihWrap func(j int) proof.Term
			ihWrap = func(j int) proof.Term {
				if j == ihs {
					return body(args)
				}
				return tLam("_ih", resTy, func(proof.Term) proof.Term { return ihWrap(j + 1) })
			}
			return ihWrap(0)
		}
		return tLam("_", tCodeTy[codes[i]](), func(x proof.Term) proof.Term {
			return goFn(i+1, append(args, x))
		})
	}
	br := goFn(0, nil)
	if tAliasEnv != nil && resTy.Kind == "sort" && resTy.Level != nil && resTy.Level.Kind == "zero" && tIsClosed(br) {
		inner := br
		for inner.Kind == "lam" && inner.Body != nil {
			inner = *inner.Body
		}
		if inner.Kind == "const" && (inner.Name == "True" || inner.Name == "False") {
			k := fmt.Sprintf("%d:%s", idx, inner.Name)
			if c, ok := tSBrCache[k]; ok {
				return c
			}
			prev := tAliasEnv
			tAliasEnv = nil
			tSBrCnt++
			c := prev.def(fmt.Sprintf("T.sb_%d", tSBrCnt), tStmtBranchTy(idx, resTy), br)
			tAliasEnv = prev
			tSBrCache[k] = c
			return c
		}
	}
	return br
}

func tStmtMatch(resTy proof.Term, dflt proof.Term, branches map[int]func(args []proof.Term) proof.Term, s proof.Term) proof.Term {
	if tAliasEnv != nil && resTy.Kind == "sort" && resTy.Level != nil && resTy.Level.Kind == "zero" {
		fn := tLam("s", stmtTy(), func(sv proof.Term) proof.Term {
			args := []proof.Term{tLam("_", stmtTy(), func(proof.Term) proof.Term { return resTy })}
			for i := 0; i < 37; i++ {
				if f, ok := branches[i]; ok {
					args = append(args, tStmtBranch(i, resTy, f))
				} else {
					args = append(args, tStmtBranch(i, resTy, func([]proof.Term) proof.Term { return dflt }))
				}
			}
			args = append(args, sv)
			return tApps(tC("CoreGo.Stmt.rec", tL1), args...)
		})
		if tIsClosed(fn) {
			b, _ := json.Marshal(fn)
			k := string(b)
			c, ok := tSMCache[k]
			if !ok {
				prev := tAliasEnv
				tAliasEnv = nil
				tSMCnt++
				c = prev.def(fmt.Sprintf("T.sp_%d", tSMCnt), tArr(stmtTy(), tProp), fn)
				tAliasEnv = prev
				tSMCache[k] = c
			}
			return tApp(c, s)
		}
	}
	args := []proof.Term{tLam("_", stmtTy(), func(proof.Term) proof.Term { return resTy })}
	for i := 0; i < 37; i++ {
		if fn, ok := branches[i]; ok {
			args = append(args, tStmtBranch(i, resTy, fn))
		} else {
			args = append(args, tStmtBranch(i, resTy, func([]proof.Term) proof.Term { return dflt }))
		}
	}
	args = append(args, s)
	return tApps(tC("CoreGo.Stmt.rec", tL1), args...)
}

func tCfgMatchRun(resTy, dflt proof.Term, fn func(s, l, g proof.Term) proof.Term, c proof.Term) proof.Term {
	return tApps(tC("CoreGo.Config.rec", tL1),
		tLam("_", cfgTy(), func(proof.Term) proof.Term { return resTy }),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			return tLam("l", locTy(), func(l proof.Term) proof.Term {
				return tLam("g", gTy(), func(g proof.Term) proof.Term { return fn(s, l, g) })
			})
		}),
		dflt,
		tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return dflt }) }),
		tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return dflt }) }),
		c)
}

func tStmtMatchProp(dflt proof.Term, branches map[int]func(args []proof.Term) proof.Term, s proof.Term) proof.Term {
	return tStmtMatch(tProp, dflt, branches, s)
}

func tCfgMatchRunProp(dflt proof.Term, fn func(s, l, g proof.Term) proof.Term, c proof.Term) proof.Term {
	return tCfgMatchRun(tProp, dflt, fn, c)
}

// =========================================================================
// CoreGo.Expr.rec helper (18 constructors)
// =========================================================================

var tExprCtorTys = []string{
	"",    // 0 invalid
	"nT",  // 1 ident
	"nT",  // 2 global
	"L",   // 3 lit
	"T",   // 4 nil
	"Bee", // 5 binary
	"Ue",  // 6 unary
	"knaE", // 7 call
	"en",  // 8 selector
	"ee",  // 9 index
	"Te",  // 10 conv
	"Tn",  // 11 makeChan
	"n",   // 12 closure
	"e",   // 13 recv
	"",    // 14 recover
	"e",   // 15 panic
	"e",   // 16 close
	"n",   // 17 other
}

var tExprCodeTy = map[byte]func() proof.Term{
	'n': natTy, 'T': tyTy, 'e': exprTy, 'L': litTy, 'B': bopTy, 'U': uopTy,
	'k': ckTy, 'a': aoTy, 'E': func() proof.Term { return listTy(exprTy()) },
}

func tExprIHCount(idx int) int {
	switch idx {
	case 5, 9:
		return 2
	case 6, 8, 10, 13, 15, 16:
		return 1
	}
	return 0
}

func tExprBranchTy(idx int, resTy proof.Term) proof.Term {
	codes := tExprCtorTys[idx]
	ihc := tExprIHCount(idx)
	ty := resTy
	for j := 0; j < ihc; j++ {
		ty = tArr(resTy, ty)
	}
	for i := len(codes) - 1; i >= 0; i-- {
		ty = tArr(tExprCodeTy[codes[i]](), ty)
	}
	return ty
}

func tExprBranch(idx int, resTy proof.Term, body func(args []proof.Term, ihs []proof.Term) proof.Term) proof.Term {
	codes := tExprCtorTys[idx]
	ihc := tExprIHCount(idx)
	var goFn func(i int, args []proof.Term) proof.Term
	goFn = func(i int, args []proof.Term) proof.Term {
		if i == len(codes) {
			var ihWrap func(j int, ihs []proof.Term) proof.Term
			ihWrap = func(j int, ihs []proof.Term) proof.Term {
				if j == ihc {
					return body(args, ihs)
				}
				return tLam("_ih", resTy, func(ih proof.Term) proof.Term {
					return ihWrap(j+1, append(ihs, ih))
				})
			}
			return ihWrap(0, nil)
		}
		return tLam("_", tExprCodeTy[codes[i]](), func(x proof.Term) proof.Term {
			return goFn(i+1, append(args, x))
		})
	}
	br := goFn(0, nil)
	if tAliasEnv != nil && resTy.Kind == "sort" && resTy.Level != nil && resTy.Level.Kind == "zero" && tIsClosed(br) {
		inner := br
		for inner.Kind == "lam" && inner.Body != nil {
			inner = *inner.Body
		}
		if inner.Kind == "const" && (inner.Name == "True" || inner.Name == "False") {
			k := fmt.Sprintf("%d:%s", idx, inner.Name)
			if c, ok := tEBrCache[k]; ok {
				return c
			}
			prev := tAliasEnv
			tAliasEnv = nil
			tEBrCnt++
			c := prev.def(fmt.Sprintf("T.eb_%d", tEBrCnt), tExprBranchTy(idx, resTy), br)
			tAliasEnv = prev
			tEBrCache[k] = c
			return c
		}
	}
	return br
}

func tExprRec0(mot proof.Term, dflt proof.Term, branches map[int]func(args, ihs []proof.Term) proof.Term, e proof.Term) proof.Term {
	args := []proof.Term{mot}
	for i := 0; i < 18; i++ {
		if fn, ok := branches[i]; ok {
			args = append(args, tExprBranch(i, tProp, fn))
		} else {
			args = append(args, tExprBranch(i, tProp, func(_, _ []proof.Term) proof.Term { return dflt }))
		}
	}
	args = append(args, e)
	return tApps(tC("CoreGo.Expr.rec", tL1), args...)
}

func tExprMatchProp(dflt proof.Term, branches map[int]func(args, ihs []proof.Term) proof.Term, e proof.Term) proof.Term {
	if tAliasEnv != nil {
		fn := tLam("e", exprTy(), func(ev proof.Term) proof.Term {
			args := []proof.Term{tLam("_", exprTy(), func(proof.Term) proof.Term { return tProp })}
			for i := 0; i < 18; i++ {
				if f, ok := branches[i]; ok {
					args = append(args, tExprBranch(i, tProp, f))
				} else {
					args = append(args, tExprBranch(i, tProp, func(_, _ []proof.Term) proof.Term { return dflt }))
				}
			}
			args = append(args, ev)
			return tApps(tC("CoreGo.Expr.rec", tL1), args...)
		})
		if tIsClosed(fn) {
			b, _ := json.Marshal(fn)
			k := string(b)
			c, ok := tEMCache[k]
			if !ok {
				prev := tAliasEnv
				tAliasEnv = nil
				tEMCnt++
				c = prev.def(fmt.Sprintf("T.ep_%d", tEMCnt), tArr(exprTy(), tProp), fn)
				tAliasEnv = prev
				tEMCache[k] = c
			}
			return tApp(c, e)
		}
	}
	args := []proof.Term{tLam("_", exprTy(), func(proof.Term) proof.Term { return tProp })}
	for i := 0; i < 18; i++ {
		if fn, ok := branches[i]; ok {
			args = append(args, tExprBranch(i, tProp, fn))
		} else {
			args = append(args, tExprBranch(i, tProp, func(_, _ []proof.Term) proof.Term { return dflt }))
		}
	}
	args = append(args, e)
	return tApps(tC("CoreGo.Expr.rec", tL1), args...)
}

// =========================================================================
// Base Tenant Proof Library (zero axioms, all DeclDef)
// =========================================================================

func (e *tEnv) buildBaseLib() {
	// Boolean discrimination
	e.def("T.true_ne_false",
		tNot(tEq(boolTy(), mkBool(true), mkBool(false))),
		tLam("h", tEq(boolTy(), mkBool(true), mkBool(false)), func(h proof.Term) proof.Term {
			return tEqRec(boolTy(), mkBool(true),
				tLam("b", boolTy(), func(b proof.Term) proof.Term {
					return tLam("_", tEq(boolTy(), mkBool(true), b), func(proof.Term) proof.Term {
						return tApps(tC("Bool.rec", tL1),
							tLam("_", boolTy(), func(proof.Term) proof.Term { return tProp }),
							tFalse(), tTrue(), b)
					})
				}), tTrueIntro(), mkBool(false), h)
		}))
	e.def("T.false_ne_true",
		tNot(tEq(boolTy(), mkBool(false), mkBool(true))),
		tLam("h", tEq(boolTy(), mkBool(false), mkBool(true)), func(h proof.Term) proof.Term {
			return tApp(tC("T.true_ne_false"), tEqSymm(boolTy(), mkBool(false), mkBool(true), h))
		}))

	// List discrimination for ThreadState
	e.def("T.th_nil_ne_cons",
		tPi("x", thTy(), func(x proof.Term) proof.Term {
			return tPi("xs", listTy(thTy()), func(xs proof.Term) proof.Term {
				return tNot(tEq(listTy(thTy()), mkNil(thTy()), mkCons(thTy(), x, xs)))
			})
		}),
		tLam("x", thTy(), func(x proof.Term) proof.Term {
			return tLam("xs", listTy(thTy()), func(xs proof.Term) proof.Term {
				return tLam("h", tEq(listTy(thTy()), mkNil(thTy()), mkCons(thTy(), x, xs)), func(h proof.Term) proof.Term {
					return tEqRec(listTy(thTy()), mkNil(thTy()),
						tLam("l", listTy(thTy()), func(l proof.Term) proof.Term {
							return tLam("_", tEq(listTy(thTy()), mkNil(thTy()), l), func(proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), thTy(),
									tLam("_", listTy(thTy()), func(proof.Term) proof.Term { return tProp }),
									tTrue(),
									tLam("_", thTy(), func(proof.Term) proof.Term {
										return tLam("_", listTy(thTy()), func(proof.Term) proof.Term {
											return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() })
										})
									}), l)
							})
						}), tTrueIntro(), mkCons(thTy(), x, xs), h)
				})
			})
		}))

	// head/tail helpers for List ThreadState
	thHead := func(dflt, l proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(),
			tLam("_", listTy(thTy()), func(proof.Term) proof.Term { return thTy() }),
			dflt,
			tLam("x", thTy(), func(x proof.Term) proof.Term {
				return tLam("_", listTy(thTy()), func(proof.Term) proof.Term {
					return tLam("_", thTy(), func(proof.Term) proof.Term { return x })
				})
			}), l)
	}
	thTail := func(l proof.Term) proof.Term {
		return tApps(tC("List.rec", tL1), thTy(),
			tLam("_", listTy(thTy()), func(proof.Term) proof.Term { return listTy(thTy()) }),
			mkNil(thTy()),
			tLam("_", thTy(), func(proof.Term) proof.Term {
				return tLam("xs", listTy(thTy()), func(xs proof.Term) proof.Term {
					return tLam("_", listTy(thTy()), func(proof.Term) proof.Term { return xs })
				})
			}), l)
	}
	e.def("T.th_cons_inj",
		tPi("x1", thTy(), func(x1 proof.Term) proof.Term {
			return tPi("xs1", listTy(thTy()), func(xs1 proof.Term) proof.Term {
				return tPi("x2", thTy(), func(x2 proof.Term) proof.Term {
					return tPi("xs2", listTy(thTy()), func(xs2 proof.Term) proof.Term {
						return tArr(
							tEq(listTy(thTy()), mkCons(thTy(), x1, xs1), mkCons(thTy(), x2, xs2)),
							tAnd(tEq(thTy(), x1, x2), tEq(listTy(thTy()), xs1, xs2)))
					})
				})
			})
		}),
		tLam("x1", thTy(), func(x1 proof.Term) proof.Term {
			return tLam("xs1", listTy(thTy()), func(xs1 proof.Term) proof.Term {
				return tLam("x2", thTy(), func(x2 proof.Term) proof.Term {
					return tLam("xs2", listTy(thTy()), func(xs2 proof.Term) proof.Term {
						return tLam("h", tEq(listTy(thTy()), mkCons(thTy(), x1, xs1), mkCons(thTy(), x2, xs2)), func(h proof.Term) proof.Term {
							return tAndI(
								tEq(thTy(), x1, x2),
								tEq(listTy(thTy()), xs1, xs2),
								tCong(listTy(thTy()), thTy(), tLam("l", listTy(thTy()), func(l proof.Term) proof.Term { return thHead(x1, l) }), mkCons(thTy(), x1, xs1), mkCons(thTy(), x2, xs2), h),
								tCong(listTy(thTy()), listTy(thTy()), tLam("l", listTy(thTy()), func(l proof.Term) proof.Term { return thTail(l) }), mkCons(thTy(), x1, xs1), mkCons(thTy(), x2, xs2), h))
						})
					})
				})
			})
		}))

	// split_singleton: before ++ (th :: after) = [th0] -> before = [] ∧ th = th0 ∧ after = []
	e.def("T.split_singleton",
		tPi("before", listTy(thTy()), func(before proof.Term) proof.Term {
			return tPi("th", thTy(), func(th proof.Term) proof.Term {
				return tPi("after", listTy(thTy()), func(after proof.Term) proof.Term {
					return tPi("th0", thTy(), func(th0 proof.Term) proof.Term {
						return tArr(
							tEq(listTy(thTy()), tApps(tC("List.append"), thTy(), before, mkCons(thTy(), th, after)), mkCons(thTy(), th0, mkNil(thTy()))),
							tAnd(tEq(listTy(thTy()), before, mkNil(thTy())),
								tAnd(tEq(thTy(), th, th0), tEq(listTy(thTy()), after, mkNil(thTy())))))
					})
				})
			})
		}),
		tLam("before", listTy(thTy()), func(before proof.Term) proof.Term {
			return tApps(tC("List.rec", tL0), thTy(),
				tLam("b", listTy(thTy()), func(b proof.Term) proof.Term {
					return tPi("th", thTy(), func(th proof.Term) proof.Term {
						return tPi("after", listTy(thTy()), func(after proof.Term) proof.Term {
							return tPi("th0", thTy(), func(th0 proof.Term) proof.Term {
								return tArr(
									tEq(listTy(thTy()), tApps(tC("List.append"), thTy(), b, mkCons(thTy(), th, after)), mkCons(thTy(), th0, mkNil(thTy()))),
									tAnd(tEq(listTy(thTy()), b, mkNil(thTy())),
										tAnd(tEq(thTy(), th, th0), tEq(listTy(thTy()), after, mkNil(thTy())))))
							})
						})
					})
				}),
				// before = nil
				tLam("th", thTy(), func(th proof.Term) proof.Term {
					return tLam("after", listTy(thTy()), func(after proof.Term) proof.Term {
						return tLam("th0", thTy(), func(th0 proof.Term) proof.Term {
							return tLam("h", tEq(listTy(thTy()), mkCons(thTy(), th, after), mkCons(thTy(), th0, mkNil(thTy()))), func(h proof.Term) proof.Term {
								hp := tApps(tC("T.th_cons_inj"), th, after, th0, mkNil(thTy()), h)
								return tAndI(
									tEq(listTy(thTy()), mkNil(thTy()), mkNil(thTy())),
									tAnd(tEq(thTy(), th, th0), tEq(listTy(thTy()), after, mkNil(thTy()))),
									tRefl(listTy(thTy()), mkNil(thTy())),
									hp)
							})
						})
					})
				}),
				// before = cons b0 bs
				tLam("b0", thTy(), func(b0 proof.Term) proof.Term {
					return tLam("bs", listTy(thTy()), func(bs proof.Term) proof.Term {
						ihTy := tPi("th", thTy(), func(th proof.Term) proof.Term {
							return tPi("after", listTy(thTy()), func(after proof.Term) proof.Term {
								return tPi("th0", thTy(), func(th0 proof.Term) proof.Term {
									return tArr(
										tEq(listTy(thTy()), tApps(tC("List.append"), thTy(), bs, mkCons(thTy(), th, after)), mkCons(thTy(), th0, mkNil(thTy()))),
										tAnd(tEq(listTy(thTy()), bs, mkNil(thTy())),
											tAnd(tEq(thTy(), th, th0), tEq(listTy(thTy()), after, mkNil(thTy())))))
								})
							})
						})
						return tLam("_ih", ihTy, func(proof.Term) proof.Term {
							return tLam("th", thTy(), func(th proof.Term) proof.Term {
								return tLam("after", listTy(thTy()), func(after proof.Term) proof.Term {
									return tLam("th0", thTy(), func(th0 proof.Term) proof.Term {
										app := tApps(tC("List.append"), thTy(), bs, mkCons(thTy(), th, after))
										return tLam("h", tEq(listTy(thTy()), mkCons(thTy(), b0, app), mkCons(thTy(), th0, mkNil(thTy()))), func(h proof.Term) proof.Term {
											ht := tAndR(tEq(thTy(), b0, th0), tEq(listTy(thTy()), app, mkNil(thTy())),
												tApps(tC("T.th_cons_inj"), b0, app, th0, mkNil(thTy()), h))
											// app = bs ++ (th :: after) = nil -> impossible by List.rec on bs!
											bad := tApps(tC("List.rec", tL0), thTy(),
												tLam("x", listTy(thTy()), func(x proof.Term) proof.Term {
													return tArr(tEq(listTy(thTy()), tApps(tC("List.append"), thTy(), x, mkCons(thTy(), th, after)), mkNil(thTy())), tFalse())
												}),
												tLam("he", tEq(listTy(thTy()), mkCons(thTy(), th, after), mkNil(thTy())), func(he proof.Term) proof.Term {
													return tApps(tC("T.th_nil_ne_cons"), th, after, tEqSymm(listTy(thTy()), mkCons(thTy(), th, after), mkNil(thTy()), he))
												}),
												tLam("y", thTy(), func(y proof.Term) proof.Term {
													return tLam("ys", listTy(thTy()), func(ys proof.Term) proof.Term {
														return tLam("_", tArr(tEq(listTy(thTy()), tApps(tC("List.append"), thTy(), ys, mkCons(thTy(), th, after)), mkNil(thTy())), tFalse()), func(proof.Term) proof.Term {
															return tLam("he", tEq(listTy(thTy()), mkCons(thTy(), y, tApps(tC("List.append"), thTy(), ys, mkCons(thTy(), th, after))), mkNil(thTy())), func(he proof.Term) proof.Term {
																return tApps(tC("T.th_nil_ne_cons"), y, tApps(tC("List.append"), thTy(), ys, mkCons(thTy(), th, after)),
																	tEqSymm(listTy(thTy()), mkCons(thTy(), y, tApps(tC("List.append"), thTy(), ys, mkCons(thTy(), th, after))), mkNil(thTy()), he))
															})
														})
													})
												}), bs, ht)
											return tFalseRec(
												tAnd(tEq(listTy(thTy()), mkCons(thTy(), b0, bs), mkNil(thTy())),
													tAnd(tEq(thTy(), th, th0), tEq(listTy(thTy()), after, mkNil(thTy())))),
												bad)
										})
									})
								})
							})
						})
					})
				}), before)
		}))

	// SysConfig discrimination helpers
	e.def("T.sysrun_not_ub",
		tPi("s", sysStTy(), func(s proof.Term) proof.Term {
			return tNot(tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), tC("CoreGo.SysConfig.ub")))
		}),
		tLam("s", sysStTy(), func(s proof.Term) proof.Term {
			return tLam("h", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), tC("CoreGo.SysConfig.ub")), func(h proof.Term) proof.Term {
				return tEqRec(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s),
					tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
						return tLam("_", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), c), func(proof.Term) proof.Term {
							return tApps(tC("CoreGo.SysConfig.rec", tL1),
								tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
								tLam("_", sysStTy(), func(proof.Term) proof.Term { return tTrue() }),
								tFalse(),
								tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
						})
					}), tTrueIntro(), tC("CoreGo.SysConfig.ub"), h)
			})
		}))
	e.def("T.sysrun_not_pan",
		tPi("s", sysStTy(), func(s proof.Term) proof.Term {
			return tPi("pv", valTy(), func(pv proof.Term) proof.Term {
				return tPi("g", gTy(), func(g proof.Term) proof.Term {
					return tNot(tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), tApps(tC("CoreGo.SysConfig.panicked"), pv, g)))
				})
			})
		}),
		tLam("s", sysStTy(), func(s proof.Term) proof.Term {
			return tLam("pv", valTy(), func(pv proof.Term) proof.Term {
				return tLam("g", gTy(), func(g proof.Term) proof.Term {
					pan := tApps(tC("CoreGo.SysConfig.panicked"), pv, g)
					return tLam("h", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), pan), func(h proof.Term) proof.Term {
						return tEqRec(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s),
							tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
								return tLam("_", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), c), func(proof.Term) proof.Term {
									return tApps(tC("CoreGo.SysConfig.rec", tL1),
										tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
										tLam("_", sysStTy(), func(proof.Term) proof.Term { return tTrue() }),
										tFalse(),
										tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
										tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
								})
							}), tTrueIntro(), pan, h)
					})
				})
			})
		}))
	e.def("T.sysrun_not_term",
		tPi("s", sysStTy(), func(s proof.Term) proof.Term {
			return tPi("g", gTy(), func(g proof.Term) proof.Term {
				return tNot(tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), mkSysTerm(g)))
			})
		}),
		tLam("s", sysStTy(), func(s proof.Term) proof.Term {
			return tLam("g", gTy(), func(g proof.Term) proof.Term {
				return tLam("h", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), mkSysTerm(g)), func(h proof.Term) proof.Term {
					return tEqRec(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s),
						tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
							return tLam("_", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s), c), func(proof.Term) proof.Term {
								return tApps(tC("CoreGo.SysConfig.rec", tL1),
									tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
									tLam("_", sysStTy(), func(proof.Term) proof.Term { return tTrue() }),
									tFalse(),
									tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
									tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
							})
						}), tTrueIntro(), mkSysTerm(g), h)
				})
			})
		}))
	e.def("T.systerm_not_ub",
		tPi("g", gTy(), func(g proof.Term) proof.Term {
			return tNot(tEq(sysCfgTy(), mkSysTerm(g), tC("CoreGo.SysConfig.ub")))
		}),
		tLam("g", gTy(), func(g proof.Term) proof.Term {
			return tLam("h", tEq(sysCfgTy(), mkSysTerm(g), tC("CoreGo.SysConfig.ub")), func(h proof.Term) proof.Term {
				return tEqRec(sysCfgTy(), mkSysTerm(g),
					tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
						return tLam("_", tEq(sysCfgTy(), mkSysTerm(g), c), func(proof.Term) proof.Term {
							return tApps(tC("CoreGo.SysConfig.rec", tL1),
								tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
								tLam("_", sysStTy(), func(proof.Term) proof.Term { return tFalse() }),
								tFalse(),
								tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }),
								tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
						})
					}), tTrueIntro(), tC("CoreGo.SysConfig.ub"), h)
			})
		}))
	e.def("T.systerm_not_pan",
		tPi("g", gTy(), func(g proof.Term) proof.Term {
			return tPi("pv", valTy(), func(pv proof.Term) proof.Term {
				return tPi("g2", gTy(), func(g2 proof.Term) proof.Term {
					return tNot(tEq(sysCfgTy(), mkSysTerm(g), tApps(tC("CoreGo.SysConfig.panicked"), pv, g2)))
				})
			})
		}),
		tLam("g", gTy(), func(g proof.Term) proof.Term {
			return tLam("pv", valTy(), func(pv proof.Term) proof.Term {
				return tLam("g2", gTy(), func(g2 proof.Term) proof.Term {
					pan := tApps(tC("CoreGo.SysConfig.panicked"), pv, g2)
					return tLam("h", tEq(sysCfgTy(), mkSysTerm(g), pan), func(h proof.Term) proof.Term {
						return tEqRec(sysCfgTy(), mkSysTerm(g),
							tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
								return tLam("_", tEq(sysCfgTy(), mkSysTerm(g), c), func(proof.Term) proof.Term {
									return tApps(tC("CoreGo.SysConfig.rec", tL1),
										tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
										tLam("_", sysStTy(), func(proof.Term) proof.Term { return tFalse() }),
										tFalse(),
										tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }),
										tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
								})
							}), tTrueIntro(), pan, h)
					})
				})
			})
		}))
	e.def("T.systerm_inj",
		tPi("g1", gTy(), func(g1 proof.Term) proof.Term {
			return tPi("g2", gTy(), func(g2 proof.Term) proof.Term {
				return tArr(tEq(sysCfgTy(), mkSysTerm(g1), mkSysTerm(g2)), tEq(gTy(), g1, g2))
			})
		}),
		tLam("g1", gTy(), func(g1 proof.Term) proof.Term {
			return tLam("g2", gTy(), func(g2 proof.Term) proof.Term {
				proj := tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.SysConfig.rec", tL1),
						tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return gTy() }),
						tLam("_", sysStTy(), func(proof.Term) proof.Term { return g1 }),
						g1,
						tLam("g", gTy(), func(g proof.Term) proof.Term { return g }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return g1 }) }), c)
				})
				return tLam("h", tEq(sysCfgTy(), mkSysTerm(g1), mkSysTerm(g2)), func(h proof.Term) proof.Term {
					return tCong(sysCfgTy(), gTy(), proj, mkSysTerm(g1), mkSysTerm(g2), h)
				})
			})
		}))
	e.def("T.sysrun_inj",
		tPi("s1", sysStTy(), func(s1 proof.Term) proof.Term {
			return tPi("s2", sysStTy(), func(s2 proof.Term) proof.Term {
				return tArr(tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s1), tApp(tC("CoreGo.SysConfig.running"), s2)), tEq(sysStTy(), s1, s2))
			})
		}),
		tLam("s1", sysStTy(), func(s1 proof.Term) proof.Term {
			return tLam("s2", sysStTy(), func(s2 proof.Term) proof.Term {
				proj := tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.SysConfig.rec", tL1),
						tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return sysStTy() }),
						tLam("s", sysStTy(), func(s proof.Term) proof.Term { return s }),
						s1,
						tLam("_", gTy(), func(proof.Term) proof.Term { return s1 }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return s1 }) }), c)
				})
				return tLam("h", tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.running"), s1), tApp(tC("CoreGo.SysConfig.running"), s2)), func(h proof.Term) proof.Term {
					return tCong(sysCfgTy(), sysStTy(), proj, tApp(tC("CoreGo.SysConfig.running"), s1), tApp(tC("CoreGo.SysConfig.running"), s2), h)
				})
			})
		}))

	// Option.some injectivity & none discrimination for Val
	e.def("T.opt_val_some_inj",
		tPi("a", valTy(), func(a proof.Term) proof.Term {
			return tPi("b", valTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(optTy(valTy()), mkSome(valTy(), a), mkSome(valTy(), b)), tEq(valTy(), a, b))
			})
		}),
		tLam("a", valTy(), func(a proof.Term) proof.Term {
			return tLam("b", valTy(), func(b proof.Term) proof.Term {
				proj := tLam("o", optTy(valTy()), func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), valTy(),
						tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return valTy() }),
						a, tLam("x", valTy(), func(x proof.Term) proof.Term { return x }), o)
				})
				return tLam("h", tEq(optTy(valTy()), mkSome(valTy(), a), mkSome(valTy(), b)), func(h proof.Term) proof.Term {
					return tCong(optTy(valTy()), valTy(), proj, mkSome(valTy(), a), mkSome(valTy(), b), h)
				})
			})
		}))
	e.def("T.opt_val_some_ne_none",
		tPi("a", valTy(), func(a proof.Term) proof.Term {
			return tNot(tEq(optTy(valTy()), mkSome(valTy(), a), mkNone(valTy())))
		}),
		tLam("a", valTy(), func(a proof.Term) proof.Term {
			return tLam("h", tEq(optTy(valTy()), mkSome(valTy(), a), mkNone(valTy())), func(h proof.Term) proof.Term {
				return tEqRec(optTy(valTy()), mkSome(valTy(), a),
					tLam("o", optTy(valTy()), func(o proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), mkSome(valTy(), a), o), func(proof.Term) proof.Term {
							return tApps(tC("Option.rec", tL1), valTy(),
								tLam("_", optTy(valTy()), func(proof.Term) proof.Term { return tProp }),
								tFalse(), tLam("_", valTy(), func(proof.Term) proof.Term { return tTrue() }), o)
						})
					}), tTrueIntro(), mkNone(valTy()), h)
			})
		}))
	e.def("T.opt_vals_some_inj",
		tPi("a", listTy(valTy()), func(a proof.Term) proof.Term {
			return tPi("b", listTy(valTy()), func(b proof.Term) proof.Term {
				return tArr(tEq(optTy(listTy(valTy())), mkSome(listTy(valTy()), a), mkSome(listTy(valTy()), b)), tEq(listTy(valTy()), a, b))
			})
		}),
		tLam("a", listTy(valTy()), func(a proof.Term) proof.Term {
			return tLam("b", listTy(valTy()), func(b proof.Term) proof.Term {
				proj := tLam("o", optTy(listTy(valTy())), func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), listTy(valTy()),
						tLam("_", optTy(listTy(valTy())), func(proof.Term) proof.Term { return listTy(valTy()) }),
						a, tLam("x", listTy(valTy()), func(x proof.Term) proof.Term { return x }), o)
				})
				return tLam("h", tEq(optTy(listTy(valTy())), mkSome(listTy(valTy()), a), mkSome(listTy(valTy()), b)), func(h proof.Term) proof.Term {
					return tCong(optTy(listTy(valTy())), listTy(valTy()), proj, mkSome(listTy(valTy()), a), mkSome(listTy(valTy()), b), h)
				})
			})
		}))
	e.def("T.opt_fn_some_inj",
		tPi("a", funcTy(), func(a proof.Term) proof.Term {
			return tPi("b", funcTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(optTy(funcTy()), mkSome(funcTy(), a), mkSome(funcTy(), b)), tEq(funcTy(), a, b))
			})
		}),
		tLam("a", funcTy(), func(a proof.Term) proof.Term {
			return tLam("b", funcTy(), func(b proof.Term) proof.Term {
				proj := tLam("o", optTy(funcTy()), func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), funcTy(),
						tLam("_", optTy(funcTy()), func(proof.Term) proof.Term { return funcTy() }),
						a, tLam("x", funcTy(), func(x proof.Term) proof.Term { return x }), o)
				})
				return tLam("h", tEq(optTy(funcTy()), mkSome(funcTy(), a), mkSome(funcTy(), b)), func(h proof.Term) proof.Term {
					return tCong(optTy(funcTy()), funcTy(), proj, mkSome(funcTy(), a), mkSome(funcTy(), b), h)
				})
			})
		}))

	// Val constructor discrimination & injectivity
	e.def("T.val_bool_inj",
		tPi("a", boolTy(), func(a proof.Term) proof.Term {
			return tPi("b", boolTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(valTy(), tApp(tC("CoreGo.Val.bool"), a), tApp(tC("CoreGo.Val.bool"), b)), tEq(boolTy(), a, b))
			})
		}),
		tLam("a", boolTy(), func(a proof.Term) proof.Term {
			return tLam("b", boolTy(), func(b proof.Term) proof.Term {
				proj := tLam("v", valTy(), func(v proof.Term) proof.Term {
					return tApps(tC("CoreGo.Val.rec", tL1),
						tLam("_", valTy(), func(proof.Term) proof.Term { return boolTy() }),
						a,
						tLam("x", boolTy(), func(x proof.Term) proof.Term { return x }),
						tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return a }) }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						a,
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						v)
				})
				return tLam("h", tEq(valTy(), tApp(tC("CoreGo.Val.bool"), a), tApp(tC("CoreGo.Val.bool"), b)), func(h proof.Term) proof.Term {
					return tCong(valTy(), boolTy(), proj, tApp(tC("CoreGo.Val.bool"), a), tApp(tC("CoreGo.Val.bool"), b), h)
				})
			})
		}))
	e.def("T.val_ptr_inj",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tPi("b", natTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), tApp(tC("CoreGo.Val.ptr"), b)), tEq(natTy(), a, b))
			})
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return tLam("b", natTy(), func(b proof.Term) proof.Term {
				proj := tLam("v", valTy(), func(v proof.Term) proof.Term {
					return tApps(tC("CoreGo.Val.rec", tL1),
						tLam("_", valTy(), func(proof.Term) proof.Term { return natTy() }),
						a,
						tLam("_", boolTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return a }) }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("x", natTy(), func(x proof.Term) proof.Term { return x }),
						a,
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }),
						v)
				})
				return tLam("h", tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), tApp(tC("CoreGo.Val.ptr"), b)), func(h proof.Term) proof.Term {
					return tCong(valTy(), natTy(), proj, tApp(tC("CoreGo.Val.ptr"), a), tApp(tC("CoreGo.Val.ptr"), b), h)
				})
			})
		}))
	e.def("T.val_ptr_ne_nil",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tNot(tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), tC("CoreGo.Val.nil")))
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return tLam("h", tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), tC("CoreGo.Val.nil")), func(h proof.Term) proof.Term {
				return tEqRec(valTy(), tApp(tC("CoreGo.Val.ptr"), a),
					tLam("v", valTy(), func(v proof.Term) proof.Term {
						return tLam("_", tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), v), func(proof.Term) proof.Term {
							return tApps(tC("CoreGo.Val.rec", tL1),
								tLam("_", valTy(), func(proof.Term) proof.Term { return tProp }),
								tFalse(),
								tLam("_", boolTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return tFalse() }) }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tTrue() }),
								tFalse(),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
								v)
						})
					}), tTrueIntro(), tC("CoreGo.Val.nil"), h)
			})
		}))
	e.def("T.val_int_inj_bv",
		tPi("bv1", bvTy(), func(bv1 proof.Term) proof.Term {
			return tPi("s1", boolTy(), func(s1 proof.Term) proof.Term {
				return tPi("bv2", bvTy(), func(bv2 proof.Term) proof.Term {
					return tPi("s2", boolTy(), func(s2 proof.Term) proof.Term {
						return tArr(tEq(valTy(), tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2)), tEq(bvTy(), bv1, bv2))
					})
				})
			})
		}),
		tLam("bv1", bvTy(), func(bv1 proof.Term) proof.Term {
			return tLam("s1", boolTy(), func(s1 proof.Term) proof.Term {
				return tLam("bv2", bvTy(), func(bv2 proof.Term) proof.Term {
					return tLam("s2", boolTy(), func(s2 proof.Term) proof.Term {
						proj := tLam("v", valTy(), func(v proof.Term) proof.Term {
							return tApps(tC("CoreGo.Val.rec", tL1),
								tLam("_", valTy(), func(proof.Term) proof.Term { return bvTy() }),
								bv1,
								tLam("_", boolTy(), func(proof.Term) proof.Term { return bv1 }),
								tLam("x", bvTy(), func(x proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return x }) }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return bv1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return bv1 }),
								bv1,
								tLam("_", natTy(), func(proof.Term) proof.Term { return bv1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return bv1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return bv1 }),
								v)
						})
						return tLam("h", tEq(valTy(), tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2)), func(h proof.Term) proof.Term {
							return tCong(valTy(), bvTy(), proj, tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2), h)
						})
					})
				})
			})
		}))
	e.def("T.val_int_inj_s",
		tPi("bv1", bvTy(), func(bv1 proof.Term) proof.Term {
			return tPi("s1", boolTy(), func(s1 proof.Term) proof.Term {
				return tPi("bv2", bvTy(), func(bv2 proof.Term) proof.Term {
					return tPi("s2", boolTy(), func(s2 proof.Term) proof.Term {
						return tArr(tEq(valTy(), tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2)), tEq(boolTy(), s1, s2))
					})
				})
			})
		}),
		tLam("bv1", bvTy(), func(bv1 proof.Term) proof.Term {
			return tLam("s1", boolTy(), func(s1 proof.Term) proof.Term {
				return tLam("bv2", bvTy(), func(bv2 proof.Term) proof.Term {
					return tLam("s2", boolTy(), func(s2 proof.Term) proof.Term {
						proj := tLam("v", valTy(), func(v proof.Term) proof.Term {
							return tApps(tC("CoreGo.Val.rec", tL1),
								tLam("_", valTy(), func(proof.Term) proof.Term { return boolTy() }),
								s1,
								tLam("_", boolTy(), func(proof.Term) proof.Term { return s1 }),
								tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("x", boolTy(), func(x proof.Term) proof.Term { return x }) }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return s1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return s1 }),
								s1,
								tLam("_", natTy(), func(proof.Term) proof.Term { return s1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return s1 }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return s1 }),
								v)
						})
						return tLam("h", tEq(valTy(), tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2)), func(h proof.Term) proof.Term {
							return tCong(valTy(), boolTy(), proj, tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2), h)
						})
					})
				})
			})
		}))
	e.def("T.val_ptr_ne_int",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tPi("bv", bvTy(), func(bv proof.Term) proof.Term {
				return tPi("s", boolTy(), func(s proof.Term) proof.Term {
					return tNot(tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), tApps(tC("CoreGo.Val.int"), bv, s)))
				})
			})
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return tLam("bv", bvTy(), func(bv proof.Term) proof.Term {
				return tLam("s", boolTy(), func(s proof.Term) proof.Term {
					iv := tApps(tC("CoreGo.Val.int"), bv, s)
					return tLam("h", tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), iv), func(h proof.Term) proof.Term {
						return tEqRec(valTy(), tApp(tC("CoreGo.Val.ptr"), a),
							tLam("v", valTy(), func(v proof.Term) proof.Term {
								return tLam("_", tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), a), v), func(proof.Term) proof.Term {
									return tApps(tC("CoreGo.Val.rec", tL1),
										tLam("_", valTy(), func(proof.Term) proof.Term { return tProp }),
										tFalse(),
										tLam("_", boolTy(), func(proof.Term) proof.Term { return tFalse() }),
										tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return tFalse() }) }),
										tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
										tLam("_", natTy(), func(proof.Term) proof.Term { return tTrue() }),
										tFalse(),
										tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
										tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
										tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
										v)
								})
							}), tTrueIntro(), iv, h)
					})
				})
			})
		}))

	// Nat.succ injectivity and 0 != succ
	e.def("T.nat_succ_inj",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tPi("b", natTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(natTy(), tApp(tC("Nat.succ"), a), tApp(tC("Nat.succ"), b)), tEq(natTy(), a, b))
			})
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return tLam("b", natTy(), func(b proof.Term) proof.Term {
				return tLam("h", tEq(natTy(), tApp(tC("Nat.succ"), a), tApp(tC("Nat.succ"), b)), func(h proof.Term) proof.Term {
					return tCong(natTy(), natTy(), tC("Nat.pred"), tApp(tC("Nat.succ"), a), tApp(tC("Nat.succ"), b), h)
				})
			})
		}))
	e.def("T.nat_zero_ne_succ",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tNot(tEq(natTy(), tC("Nat.zero"), tApp(tC("Nat.succ"), n)))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tLam("h", tEq(natTy(), tC("Nat.zero"), tApp(tC("Nat.succ"), n)), func(h proof.Term) proof.Term {
				return tEqRec(natTy(), tC("Nat.zero"),
					tLam("x", natTy(), func(x proof.Term) proof.Term {
						return tLam("_", tEq(natTy(), tC("Nat.zero"), x), func(proof.Term) proof.Term {
							return tApps(tC("Nat.rec", tL1),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tProp }),
								tTrue(),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }), x)
						})
					}), tTrueIntro(), tApp(tC("Nat.succ"), n), h)
			})
		}))

	// fullSum/fullCarry == bitSum/bitCarry (2x2x2 Bool.rec)
	bitSumFn := func(x, y, c proof.Term) proof.Term {
		notC := tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }), mkBool(true), mkBool(false), c)
		return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }),
			tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }), c, notC, y),
			tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }), notC, c, y), x)
	}
	bitCarryFn := func(x, y, c proof.Term) proof.Term {
		return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }),
			tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }), mkBool(false), c, y),
			tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return boolTy() }), c, mkBool(true), y), x)
	}
	fullSumFn := func(x, y, c proof.Term) proof.Term {
		return tApps(tC("Bool.xor"), tApps(tC("Bool.xor"), x, y), c)
	}
	fullCarryFn := func(x, y, c proof.Term) proof.Term {
		return tApps(tC("Bool.or"), tApps(tC("Bool.and"), x, y), tApps(tC("Bool.and"), c, tApps(tC("Bool.xor"), x, y)))
	}
	boolCase3 := func(fn func(x, y, c proof.Term) proof.Term) proof.Term {
		return tLam("x", boolTy(), func(x proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0),
				tLam("bx", boolTy(), func(bx proof.Term) proof.Term {
					return tPi("y", boolTy(), func(y proof.Term) proof.Term {
						return tPi("c", boolTy(), func(c proof.Term) proof.Term { return fn(bx, y, c) })
					})
				}),
				tLam("y", boolTy(), func(y proof.Term) proof.Term {
					return tApps(tC("Bool.rec", tL0),
						tLam("by", boolTy(), func(by proof.Term) proof.Term {
							return tPi("c", boolTy(), func(c proof.Term) proof.Term { return fn(mkBool(false), by, c) })
						}),
						tLam("c", boolTy(), func(c proof.Term) proof.Term {
							return tApps(tC("Bool.rec", tL0), tLam("bc", boolTy(), func(bc proof.Term) proof.Term { return fn(mkBool(false), mkBool(false), bc) }),
								tRefl(boolTy(), mkBool(false)), tRefl(boolTy(), mkBool(false)), c)
						}),
						tLam("c", boolTy(), func(c proof.Term) proof.Term {
							return tApps(tC("Bool.rec", tL0), tLam("bc", boolTy(), func(bc proof.Term) proof.Term { return fn(mkBool(false), mkBool(true), bc) }),
								tRefl(boolTy(), mkBool(false)), tRefl(boolTy(), mkBool(false)), c)
						}), y)
				}),
				tLam("y", boolTy(), func(y proof.Term) proof.Term {
					return tApps(tC("Bool.rec", tL0),
						tLam("by", boolTy(), func(by proof.Term) proof.Term {
							return tPi("c", boolTy(), func(c proof.Term) proof.Term { return fn(mkBool(true), by, c) })
						}),
						tLam("c", boolTy(), func(c proof.Term) proof.Term {
							return tApps(tC("Bool.rec", tL0), tLam("bc", boolTy(), func(bc proof.Term) proof.Term { return fn(mkBool(true), mkBool(false), bc) }),
								tRefl(boolTy(), mkBool(false)), tRefl(boolTy(), mkBool(false)), c)
						}),
						tLam("c", boolTy(), func(c proof.Term) proof.Term {
							return tApps(tC("Bool.rec", tL0), tLam("bc", boolTy(), func(bc proof.Term) proof.Term { return fn(mkBool(true), mkBool(true), bc) }),
								tRefl(boolTy(), mkBool(false)), tRefl(boolTy(), mkBool(false)), c)
						}), y)
				}), x)
		})
	}
	boolRefl3 := func(lhsFn, rhsFn func(x, y, c proof.Term) proof.Term, eval func(x, y, c bool) bool) proof.Term {
		mkCase := func(bx, by, bc bool) proof.Term { return tRefl(boolTy(), mkBool(eval(bx, by, bc))) }
		_ = lhsFn; _ = rhsFn
		mkBC := func(bx, by bool) proof.Term {
			return tLam("c", boolTy(), func(c proof.Term) proof.Term {
				return tApps(tC("Bool.rec", tL0),
					tLam("bc", boolTy(), func(bc proof.Term) proof.Term { return tEq(boolTy(), lhsFn(mkBool(bx), mkBool(by), bc), rhsFn(mkBool(bx), mkBool(by), bc)) }),
					mkCase(bx, by, false), mkCase(bx, by, true), c)
			})
		}
		mkBY := func(bx bool) proof.Term {
			return tLam("y", boolTy(), func(y proof.Term) proof.Term {
				return tApps(tC("Bool.rec", tL0),
					tLam("by", boolTy(), func(by proof.Term) proof.Term { return tPi("c", boolTy(), func(c proof.Term) proof.Term { return tEq(boolTy(), lhsFn(mkBool(bx), by, c), rhsFn(mkBool(bx), by, c)) }) }),
					mkBC(bx, false), mkBC(bx, true), y)
			})
		}
		return tLam("x", boolTy(), func(x proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0),
				tLam("bx", boolTy(), func(bx proof.Term) proof.Term {
					return tPi("y", boolTy(), func(y proof.Term) proof.Term {
						return tPi("c", boolTy(), func(c proof.Term) proof.Term { return tEq(boolTy(), lhsFn(bx, y, c), rhsFn(bx, y, c)) })
					})
				}),
				mkBY(false), mkBY(true), x)
		})
	}
	_ = boolCase3
	e.def("T.fullSum_eq",
		tPi("x", boolTy(), func(x proof.Term) proof.Term { return tPi("y", boolTy(), func(y proof.Term) proof.Term { return tPi("c", boolTy(), func(c proof.Term) proof.Term { return tEq(boolTy(), fullSumFn(x, y, c), bitSumFn(x, y, c)) }) }) }),
		boolRefl3(fullSumFn, bitSumFn, func(x, y, c bool) bool { return (x != y) != c }))
	e.def("T.fullCarry_eq",
		tPi("x", boolTy(), func(x proof.Term) proof.Term { return tPi("y", boolTy(), func(y proof.Term) proof.Term { return tPi("c", boolTy(), func(c proof.Term) proof.Term { return tEq(boolTy(), fullCarryFn(x, y, c), bitCarryFn(x, y, c)) }) }) }),
		boolRefl3(fullCarryFn, bitCarryFn, func(x, y, c bool) bool { return (x && y) || (c && (x != y)) }))

	// BitsAddRel soundness -> CoreGo.bitsAddCarry
	bitListTy := listTy(boolTy())
	e.def("T.bitsAddRel_sound",
		tPi("c", boolTy(), func(c proof.Term) proof.Term {
			return tPi("xs", bitListTy, func(xs proof.Term) proof.Term {
				return tPi("ys", bitListTy, func(ys proof.Term) proof.Term {
					return tPi("rs", bitListTy, func(rs proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.BitsAddRel"), c, xs, ys, rs),
							tEq(bitListTy, tApps(tC("CoreGo.bitsAddCarry"), xs, c, ys), rs))
					})
				})
			})
		}),
		tLam("c", boolTy(), func(c proof.Term) proof.Term {
			return tLam("xs", bitListTy, func(xs proof.Term) proof.Term {
				return tLam("ys", bitListTy, func(ys proof.Term) proof.Term {
					return tLam("rs", bitListTy, func(rs proof.Term) proof.Term {
						return tLam("h", tApps(tC("CoreGo.BitsAddRel"), c, xs, ys, rs), func(h proof.Term) proof.Term {
							mot := tLam("c", boolTy(), func(c proof.Term) proof.Term {
								return tLam("xs", bitListTy, func(xs proof.Term) proof.Term {
									return tLam("ys", bitListTy, func(ys proof.Term) proof.Term {
										return tLam("rs", bitListTy, func(rs proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.BitsAddRel"), c, xs, ys, rs), func(proof.Term) proof.Term {
												return tEq(bitListTy, tApps(tC("CoreGo.bitsAddCarry"), xs, c, ys), rs)
											})
										})
									})
								})
							})
							mNil := tLam("c", boolTy(), func(proof.Term) proof.Term {
								return tLam("b", bitListTy, func(proof.Term) proof.Term { return tRefl(bitListTy, mkNil(boolTy())) })
							})
							mkConsStep := func(x, y, c, xs, ys, rs, ih proof.Term) proof.Term {
								fs := fullSumFn(x, y, c); bs := bitSumFn(x, y, c)
								fc := fullCarryFn(x, y, c); bc := bitCarryFn(x, y, c)
								eS := tApps(tC("T.fullSum_eq"), x, y, c)
								eC := tApps(tC("T.fullCarry_eq"), x, y, c)
								s1 := tCong(boolTy(), bitListTy, tLam("b", boolTy(), func(b proof.Term) proof.Term { return mkCons(boolTy(), b, tApps(tC("CoreGo.bitsAddCarry"), xs, fc, ys)) }), fs, bs, eS)
								s2 := tCong(boolTy(), bitListTy, tLam("b", boolTy(), func(b proof.Term) proof.Term { return mkCons(boolTy(), bs, tApps(tC("CoreGo.bitsAddCarry"), xs, b, ys)) }), fc, bc, eC)
								s3 := tCong(bitListTy, bitListTy, tLam("t", bitListTy, func(t proof.Term) proof.Term { return mkCons(boolTy(), bs, t) }), tApps(tC("CoreGo.bitsAddCarry"), xs, bc, ys), rs, ih)
								return tEqTrans(bitListTy, mkCons(boolTy(), fs, tApps(tC("CoreGo.bitsAddCarry"), xs, fc, ys)), mkCons(boolTy(), bs, tApps(tC("CoreGo.bitsAddCarry"), xs, bc, ys)), mkCons(boolTy(), bs, rs),
									tEqTrans(bitListTy, mkCons(boolTy(), fs, tApps(tC("CoreGo.bitsAddCarry"), xs, fc, ys)), mkCons(boolTy(), bs, tApps(tC("CoreGo.bitsAddCarry"), xs, fc, ys)), mkCons(boolTy(), bs, tApps(tC("CoreGo.bitsAddCarry"), xs, bc, ys)), s1, s2), s3)
							}
							mCons0 := tLam("c", boolTy(), func(c proof.Term) proof.Term {
								return tLam("x", boolTy(), func(x proof.Term) proof.Term {
									return tLam("xs", bitListTy, func(xs proof.Term) proof.Term {
										return tLam("rs", bitListTy, func(rs proof.Term) proof.Term {
											bc := bitCarryFn(x, mkBool(false), c)
											return tLam("_", tApps(tC("CoreGo.BitsAddRel"), bc, xs, mkNil(boolTy()), rs), func(proof.Term) proof.Term {
												return tLam("ih", tEq(bitListTy, tApps(tC("CoreGo.bitsAddCarry"), xs, bc, mkNil(boolTy())), rs), func(ih proof.Term) proof.Term {
													return mkConsStep(x, mkBool(false), c, xs, mkNil(boolTy()), rs, ih)
												})
											})
										})
									})
								})
							})
							mCons1 := tLam("c", boolTy(), func(c proof.Term) proof.Term {
								return tLam("x", boolTy(), func(x proof.Term) proof.Term {
									return tLam("y", boolTy(), func(y proof.Term) proof.Term {
										return tLam("xs", bitListTy, func(xs proof.Term) proof.Term {
											return tLam("ys", bitListTy, func(ys proof.Term) proof.Term {
												return tLam("rs", bitListTy, func(rs proof.Term) proof.Term {
													bc := bitCarryFn(x, y, c)
													return tLam("_", tApps(tC("CoreGo.BitsAddRel"), bc, xs, ys, rs), func(proof.Term) proof.Term {
														return tLam("ih", tEq(bitListTy, tApps(tC("CoreGo.bitsAddCarry"), xs, bc, ys), rs), func(ih proof.Term) proof.Term {
															return mkConsStep(x, y, c, xs, ys, rs, ih)
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.BitsAddRel.rec"), mot, mNil, mCons0, mCons1, c, xs, ys, rs, h)
						})
					})
				})
			})
		}))

	// EvalBinOpEq soundness -> CoreGo.evalBinOp
	optValTy := optTy(valTy())
	e.def("T.evalBinOpEq_sound",
		tPi("op", bopTy(), func(op proof.Term) proof.Term {
			return tPi("v1", valTy(), func(v1 proof.Term) proof.Term {
				return tPi("v2", valTy(), func(v2 proof.Term) proof.Term {
					return tPi("r", optValTy, func(r proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.EvalBinOpEq"), op, v1, v2, r),
							tEq(optValTy, tApps(tC("CoreGo.evalBinOp"), op, v1, v2), r))
					})
				})
			})
		}),
		tLam("op", bopTy(), func(op proof.Term) proof.Term {
			return tLam("v1", valTy(), func(v1 proof.Term) proof.Term {
				return tLam("v2", valTy(), func(v2 proof.Term) proof.Term {
					return tLam("r", optValTy, func(r proof.Term) proof.Term {
						return tLam("h", tApps(tC("CoreGo.EvalBinOpEq"), op, v1, v2, r), func(h proof.Term) proof.Term {
							mot := tLam("op", bopTy(), func(op proof.Term) proof.Term {
								return tLam("v1", valTy(), func(v1 proof.Term) proof.Term {
									return tLam("v2", valTy(), func(v2 proof.Term) proof.Term {
										return tLam("r", optValTy, func(r proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.EvalBinOpEq"), op, v1, v2, r), func(proof.Term) proof.Term {
												return tEq(optValTy, tApps(tC("CoreGo.evalBinOp"), op, v1, v2), r)
											})
										})
									})
								})
							})
							bwTy := tC("CoreGo.BitWidth")
							mAdd := tLam("w", bwTy, func(w proof.Term) proof.Term {
								return tLam("s1", boolTy(), func(s1 proof.Term) proof.Term {
									return tLam("s2", boolTy(), func(s2 proof.Term) proof.Term {
										return tLam("bs1", bitListTy, func(bs1 proof.Term) proof.Term {
											return tLam("bs2", bitListTy, func(bs2 proof.Term) proof.Term {
												return tLam("bs3", bitListTy, func(bs3 proof.Term) proof.Term {
													return tLam("hb", tApps(tC("CoreGo.BitsAddRel"), mkBool(false), bs1, bs2, bs3), func(hb proof.Term) proof.Term {
														eqBs := tApps(tC("T.bitsAddRel_sound"), mkBool(false), bs1, bs2, bs3, hb)
														// Wait: bitWidthEqb w w = true holds by Bool/BitWidth.rec!
														wEq := tApps(tC("CoreGo.BitWidth.rec", tL0),
															tLam("x", bwTy, func(x proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("CoreGo.BitWidth.eqb"), x, x), mkBool(true)) }),
															tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), w)
														fRes := tLam("t", bitListTy, func(t proof.Term) proof.Term {
															return mkSome(valTy(), tApps(tC("CoreGo.Val.int"), tApps(tC("CoreGo.BitVec.mk"), w, t), s1))
														})
														lhs := tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"),
															tApps(tC("CoreGo.Val.int"), tApps(tC("CoreGo.BitVec.mk"), w, bs1), s1),
															tApps(tC("CoreGo.Val.int"), tApps(tC("CoreGo.BitVec.mk"), w, bs2), s2))
														mid := tApp(fRes, tApps(tC("CoreGo.bitsAddCarry"), bs1, mkBool(false), bs2))
														// lhs = mid via wEq (Bool.rec true mid none (eqb w w) = mid)
														fIf := tLam("b", boolTy(), func(b proof.Term) proof.Term {
															return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optValTy }),
																mkNone(valTy()), mid, b)
														})
														step1 := tCong(boolTy(), optValTy, fIf, tApps(tC("CoreGo.BitWidth.eqb"), w, w), mkBool(true), wEq)
														_ = lhs
														step2 := tCong(bitListTy, optValTy, fRes, tApps(tC("CoreGo.bitsAddCarry"), bs1, mkBool(false), bs2), bs3, eqBs)
														return tEqTrans(optValTy, lhs, mid, tApp(fRes, bs3), step1, step2)
													})
												})
											})
										})
									})
								})
							})
							mEq := tLam("a", valTy(), func(a proof.Term) proof.Term {
								return tLam("b", valTy(), func(b proof.Term) proof.Term {
									return tLam("res", boolTy(), func(res proof.Term) proof.Term {
										return tLam("he", tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), a, b), res), func(he proof.Term) proof.Term {
											return tCong(boolTy(), optValTy,
												tLam("x", boolTy(), func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), x)) }),
												tApps(tC("CoreGo.Val.eqb"), a, b), res, he)
										})
									})
								})
							})
							mNe := tLam("a", valTy(), func(a proof.Term) proof.Term {
								return tLam("b", valTy(), func(b proof.Term) proof.Term {
									return tLam("res", boolTy(), func(res proof.Term) proof.Term {
										return tLam("he", tEq(boolTy(), tApps(tC("CoreGo.Val.eqb"), a, b), res), func(he proof.Term) proof.Term {
											return tCong(boolTy(), optValTy,
												tLam("x", boolTy(), func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApp(tC("Bool.not"), x))) }),
												tApps(tC("CoreGo.Val.eqb"), a, b), res, he)
										})
									})
								})
							})
							mkCmp := func(opName, cmpName string) proof.Term {
								return tLam("w", bwTy, func(w proof.Term) proof.Term {
									return tLam("s1", boolTy(), func(s1 proof.Term) proof.Term {
										return tLam("s2", boolTy(), func(s2 proof.Term) proof.Term {
											return tLam("bs1", bitListTy, func(bs1 proof.Term) proof.Term {
												return tLam("bs2", bitListTy, func(bs2 proof.Term) proof.Term {
													return tLam("res", boolTy(), func(res proof.Term) proof.Term {
														bv1 := tApps(tC("CoreGo.BitVec.mk"), w, bs1)
														bv2 := tApps(tC("CoreGo.BitVec.mk"), w, bs2)
														cmp := tApps(tC(cmpName), s1, bv1, bv2)
														return tLam("he", tEq(boolTy(), cmp, res), func(he proof.Term) proof.Term {
															wEq := tApps(tC("CoreGo.BitWidth.rec", tL0),
																tLam("x", bwTy, func(x proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("CoreGo.BitWidth.eqb"), x, x), mkBool(true)) }),
																tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), tRefl(boolTy(), mkBool(true)), w)
															mid := mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), cmp))
															fIf := tLam("b", boolTy(), func(b proof.Term) proof.Term {
																return tApps(tC("Bool.rec", tL1), tLam("_", boolTy(), func(proof.Term) proof.Term { return optValTy }),
																	mkNone(valTy()), mid, b)
															})
															lhs := tApps(tC("CoreGo.evalBinOp"), tC(opName), tApps(tC("CoreGo.Val.int"), bv1, s1), tApps(tC("CoreGo.Val.int"), bv2, s2))
															s1e := tCong(boolTy(), optValTy, fIf, tApps(tC("CoreGo.BitWidth.eqb"), w, w), mkBool(true), wEq)
															s2e := tCong(boolTy(), optValTy,
																tLam("x", boolTy(), func(x proof.Term) proof.Term { return mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), x)) }),
																cmp, res, he)
															return tEqTrans(optValTy, lhs, mid, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), res)), s1e, s2e)
														})
													})
												})
											})
										})
									})
								})
							}
							mLt := mkCmp("CoreGo.BinOp.lt", "CoreGo.bvLt")
							mLe := mkCmp("CoreGo.BinOp.le", "CoreGo.bvLe")
							mLogAnd := tLam("b1", boolTy(), func(b1 proof.Term) proof.Term {
								return tLam("b2", boolTy(), func(b2 proof.Term) proof.Term {
									return tRefl(optValTy, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("Bool.and"), b1, b2))))
								})
							})
							mSub := tLam("a", valTy(), func(a proof.Term) proof.Term {
								return tLam("b", valTy(), func(b proof.Term) proof.Term {
									return tLam("res", optValTy, func(res proof.Term) proof.Term {
										return tLam("he", tEq(optValTy, tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.sub"), a, b), res), func(he proof.Term) proof.Term { return he })
									})
								})
							})
							mMod := tLam("a", valTy(), func(a proof.Term) proof.Term {
								return tLam("b", valTy(), func(b proof.Term) proof.Term {
									return tLam("res", optValTy, func(res proof.Term) proof.Term {
										return tLam("he", tEq(optValTy, tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.mod"), a, b), res), func(he proof.Term) proof.Term { return he })
									})
								})
							})
							mLogOr := tLam("b1", boolTy(), func(b1 proof.Term) proof.Term {
								return tLam("b2", boolTy(), func(b2 proof.Term) proof.Term {
									return tRefl(optValTy, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), tApps(tC("Bool.or"), b1, b2))))
								})
							})
							return tApps(tC("CoreGo.EvalBinOpEq.rec"), mot, mAdd, mEq, mNe, mLt, mLe, mLogAnd, mSub, mMod, mLogOr, op, v1, v2, r, h)
						})
					})
				})
			})
		}))

	// EvalUnOpEq soundness -> CoreGo.evalUnOp
	e.def("T.evalUnOpEq_sound",
		tPi("op", uopTy(), func(op proof.Term) proof.Term {
			return tPi("v", valTy(), func(v proof.Term) proof.Term {
				return tPi("r", optValTy, func(r proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.EvalUnOpEq"), op, v, r),
						tEq(optValTy, tApps(tC("CoreGo.evalUnOp"), op, v), r))
				})
			})
		}),
		tLam("op", uopTy(), func(op proof.Term) proof.Term {
			return tLam("v", valTy(), func(v proof.Term) proof.Term {
				return tLam("r", optValTy, func(r proof.Term) proof.Term {
					return tLam("h", tApps(tC("CoreGo.EvalUnOpEq"), op, v, r), func(h proof.Term) proof.Term {
						mot := tLam("op", uopTy(), func(op proof.Term) proof.Term {
							return tLam("v", valTy(), func(v proof.Term) proof.Term {
								return tLam("r", optValTy, func(r proof.Term) proof.Term {
									return tLam("_", tApps(tC("CoreGo.EvalUnOpEq"), op, v, r), func(proof.Term) proof.Term {
										return tEq(optValTy, tApps(tC("CoreGo.evalUnOp"), op, v), r)
									})
								})
							})
						})
						mk := tLam("op", uopTy(), func(proof.Term) proof.Term {
							return tLam("v", valTy(), func(proof.Term) proof.Term {
								return tLam("r", optValTy, func(proof.Term) proof.Term {
									return tLam("he", tEq(optValTy, tApps(tC("CoreGo.evalUnOp"), op, v), r), func(he proof.Term) proof.Term { return he })
								})
							})
						})
						_ = mk
						mk2 := tLam("op2", uopTy(), func(op2 proof.Term) proof.Term {
							return tLam("v2", valTy(), func(v2 proof.Term) proof.Term {
								return tLam("r2", optValTy, func(r2 proof.Term) proof.Term {
									return tLam("he", tEq(optValTy, tApps(tC("CoreGo.evalUnOp"), op2, v2), r2), func(he proof.Term) proof.Term { return he })
								})
							})
						})
						return tApps(tC("CoreGo.EvalUnOpEq.rec", tL0), mot, mk2, op, v, r, h)
					})
				})
			})
		}))

	// EvalEq soundness -> CoreGo.evalExpr
	e.def("T.evalEq_sound",
		tPi("lh", heapTy(), func(lh proof.Term) proof.Term {
			return tPi("gh", heapTy(), func(gh proof.Term) proof.Term {
				return tPi("ex", exprTy(), func(ex proof.Term) proof.Term {
					return tPi("r", optValTy, func(r proof.Term) proof.Term {
						return tArr(mkEvalW(lh, gh, ex, r), tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, ex), r))
					})
				})
			})
		}),
		tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
			return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
				return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
					return tLam("r", optValTy, func(r proof.Term) proof.Term {
						return tLam("h", mkEvalW(lh, gh, ex, r), func(h proof.Term) proof.Term {
							mot := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
										return tLam("r", optValTy, func(r proof.Term) proof.Term {
											return tLam("_", mkEvalW(lh, gh, ex, r), func(proof.Term) proof.Term {
												return tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, ex), r)
											})
										})
									})
								})
							})
							mIdent := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("id", natTy(), func(id proof.Term) proof.Term {
										return tLam("_", tyTy(), func(proof.Term) proof.Term {
											return tRefl(optValTy, tApps(tC("CoreGo.heapLookup"), lh, id))
										})
									})
								})
							})
							mGlob := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("id", natTy(), func(id proof.Term) proof.Term {
										return tLam("_", tyTy(), func(proof.Term) proof.Term {
											return tRefl(optValTy, tApps(tC("CoreGo.heapLookup"), gh, id))
										})
									})
								})
							})
							mBool := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("b", boolTy(), func(b proof.Term) proof.Term {
										return tRefl(optValTy, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), b)))
									})
								})
							})
							mInt := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("bv", bvTy(), func(bv proof.Term) proof.Term {
										return tLam("s", boolTy(), func(s proof.Term) proof.Term {
											return tRefl(optValTy, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), bv, s)))
										})
									})
								})
							})
							mStr := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("id", natTy(), func(id proof.Term) proof.Term {
										return tRefl(optValTy, mkSome(valTy(), tApp(tC("CoreGo.Val.string"), id)))
									})
								})
							})
							mNil := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("_", tyTy(), func(proof.Term) proof.Term {
										return tRefl(optValTy, mkSome(valTy(), tC("CoreGo.Val.nil")))
									})
								})
							})
							mClos := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
										return tRefl(optValTy, mkSome(valTy(), tApp(tC("CoreGo.Val.closure"), fid)))
									})
								})
							})
							mConv := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("_", tyTy(), func(proof.Term) proof.Term {
										return tLam("x", exprTy(), func(x proof.Term) proof.Term {
											return tLam("r", optValTy, func(r proof.Term) proof.Term {
												return tLam("_", mkEvalW(lh, gh, x, r), func(proof.Term) proof.Term {
													return tLam("ih", tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, x), r), func(ih proof.Term) proof.Term {
														return ih
													})
												})
											})
										})
									})
								})
							})
							mBin := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("op", bopTy(), func(op proof.Term) proof.Term {
										return tLam("l", exprTy(), func(l proof.Term) proof.Term {
											return tLam("rr", exprTy(), func(rr proof.Term) proof.Term {
												return tLam("v1", valTy(), func(v1 proof.Term) proof.Term {
													return tLam("v2", valTy(), func(v2 proof.Term) proof.Term {
														return tLam("res", optValTy, func(res proof.Term) proof.Term {
															return tLam("_", mkEvalW(lh, gh, l, mkSome(valTy(), v1)), func(proof.Term) proof.Term {
																return tLam("_", mkEvalW(lh, gh, rr, mkSome(valTy(), v2)), func(proof.Term) proof.Term {
																	return tLam("hb", tApps(tC("CoreGo.EvalBinOpEq"), op, v1, v2, res), func(hb proof.Term) proof.Term {
																		return tLam("ihl", tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, l), mkSome(valTy(), v1)), func(ihl proof.Term) proof.Term {
																			return tLam("ihr", tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, rr), mkSome(valTy(), v2)), func(ihr proof.Term) proof.Term {
																				el := tApps(tC("CoreGo.evalExpr"), lh, gh, l)
																				er := tApps(tC("CoreGo.evalExpr"), lh, gh, rr)
																				comb := func(o1, o2 proof.Term) proof.Term {
																					return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optValTy, func(proof.Term) proof.Term { return optValTy }),
																						mkNone(valTy()),
																						tLam("a", valTy(), func(a proof.Term) proof.Term {
																							return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optValTy, func(proof.Term) proof.Term { return optValTy }),
																								mkNone(valTy()),
																								tLam("b", valTy(), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.evalBinOp"), op, a, b) }), o2)
																						}), o1)
																				}
																				s1 := tCong(optValTy, optValTy, tLam("o", optValTy, func(o proof.Term) proof.Term { return comb(o, er) }), el, mkSome(valTy(), v1), ihl)
																				s2 := tCong(optValTy, optValTy, tLam("o", optValTy, func(o proof.Term) proof.Term { return comb(mkSome(valTy(), v1), o) }), er, mkSome(valTy(), v2), ihr)
																				s3 := tApps(tC("T.evalBinOpEq_sound"), op, v1, v2, res, hb)
																				return tEqTrans(optValTy, comb(el, er), comb(mkSome(valTy(), v1), mkSome(valTy(), v2)), res,
																					tEqTrans(optValTy, comb(el, er), comb(mkSome(valTy(), v1), er), comb(mkSome(valTy(), v1), mkSome(valTy(), v2)), s1, s2), s3)
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
									})
								})
							})
							mUn := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("op", uopTy(), func(op proof.Term) proof.Term {
										return tLam("x", exprTy(), func(x proof.Term) proof.Term {
											return tLam("v", valTy(), func(v proof.Term) proof.Term {
												return tLam("res", optValTy, func(res proof.Term) proof.Term {
													return tLam("_", mkEvalW(lh, gh, x, mkSome(valTy(), v)), func(proof.Term) proof.Term {
														return tLam("hu", tApps(tC("CoreGo.EvalUnOpEq"), op, v, res), func(hu proof.Term) proof.Term {
															return tLam("ih", tEq(optValTy, tApps(tC("CoreGo.evalExpr"), lh, gh, x), mkSome(valTy(), v)), func(ih proof.Term) proof.Term {
																ex := tApps(tC("CoreGo.evalExpr"), lh, gh, x)
																comb := func(o proof.Term) proof.Term {
																	return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optValTy, func(proof.Term) proof.Term { return optValTy }),
																		mkNone(valTy()),
																		tLam("a", valTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.evalUnOp"), op, a) }), o)
																}
																s1 := tCong(optValTy, optValTy, tLam("o", optValTy, func(o proof.Term) proof.Term { return comb(o) }), ex, mkSome(valTy(), v), ih)
																s2 := tApps(tC("T.evalUnOpEq_sound"), op, v, res, hu)
																return tEqTrans(optValTy, comb(ex), comb(mkSome(valTy(), v)), res, s1, s2)
															})
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.EvalEq.rec"), mot, mIdent, mGlob, mBool, mInt, mStr, mNil, mClos, mConv, mBin, mUn, lh, gh, ex, r, h)
						})
					})
				})
			})
		}))

	// EvalListEq soundness -> CoreGo.evalExprList
	optListValTy := optTy(listTy(valTy()))
	e.def("T.evalListEq_sound",
		tPi("lh", heapTy(), func(lh proof.Term) proof.Term {
			return tPi("gh", heapTy(), func(gh proof.Term) proof.Term {
				return tPi("es", listTy(exprTy()), func(es proof.Term) proof.Term {
					return tPi("r", optListValTy, func(r proof.Term) proof.Term {
						return tArr(mkEvalLW(lh, gh, es, r), tEq(optListValTy, tApps(tC("CoreGo.evalExprList"), lh, gh, es), r))
					})
				})
			})
		}),
		tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
			return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
				return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
					return tLam("r", optListValTy, func(r proof.Term) proof.Term {
						return tLam("h", mkEvalLW(lh, gh, es, r), func(h proof.Term) proof.Term {
							mot := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
										return tLam("r", optListValTy, func(r proof.Term) proof.Term {
											return tLam("_", mkEvalLW(lh, gh, es, r), func(proof.Term) proof.Term {
												return tEq(optListValTy, tApps(tC("CoreGo.evalExprList"), lh, gh, es), r)
											})
										})
									})
								})
							})
							mNil := tLam("lh", heapTy(), func(proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(proof.Term) proof.Term {
									return tRefl(optListValTy, mkSome(listTy(valTy()), mkNil(valTy())))
								})
							})
							mCons := tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
								return tLam("gh", heapTy(), func(gh proof.Term) proof.Term {
									return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
										return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
											return tLam("v", valTy(), func(v proof.Term) proof.Term {
												return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
													return tLam("he", mkEvalW(lh, gh, ex, mkSome(valTy(), v)), func(he proof.Term) proof.Term {
														return tLam("_", mkEvalLW(lh, gh, es, mkSome(listTy(valTy()), vs)), func(proof.Term) proof.Term {
															return tLam("ih", tEq(optListValTy, tApps(tC("CoreGo.evalExprList"), lh, gh, es), mkSome(listTy(valTy()), vs)), func(ih proof.Term) proof.Term {
																ev := tApps(tC("CoreGo.evalExpr"), lh, gh, ex)
																el := tApps(tC("CoreGo.evalExprList"), lh, gh, es)
																eEq := tApps(tC("T.evalEq_sound"), lh, gh, ex, mkSome(valTy(), v), he)
																comb := func(o1, o2 proof.Term) proof.Term {
																	return tApps(tC("Option.rec", tL1), valTy(), tLam("_", optValTy, func(proof.Term) proof.Term { return optListValTy }),
																		mkNone(listTy(valTy())),
																		tLam("a", valTy(), func(a proof.Term) proof.Term {
																			return tApps(tC("Option.rec", tL1), listTy(valTy()), tLam("_", optListValTy, func(proof.Term) proof.Term { return optListValTy }),
																				mkNone(listTy(valTy())),
																				tLam("as", listTy(valTy()), func(as proof.Term) proof.Term { return mkSome(listTy(valTy()), mkCons(valTy(), a, as)) }), o2)
																		}), o1)
																}
																s1 := tCong(optValTy, optListValTy, tLam("o", optValTy, func(o proof.Term) proof.Term { return comb(o, el) }), ev, mkSome(valTy(), v), eEq)
																s2 := tCong(optListValTy, optListValTy, tLam("o", optListValTy, func(o proof.Term) proof.Term { return comb(mkSome(valTy(), v), o) }), el, mkSome(listTy(valTy()), vs), ih)
																return tEqTrans(optListValTy, comb(ev, el), comb(mkSome(valTy(), v), el), mkSome(listTy(valTy()), mkCons(valTy(), v, vs)), s1, s2)
															})
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.EvalListEq.rec"), mot, mNil, mCons, lh, gh, es, r, h)
						})
					})
				})
			})
		}))

	// 1-constructor Eq witness extractors
	addEqExt := func(defName, witName, resTy string, argTys []proof.Term, rhs func(args []proof.Term) proof.Term) {
		var buildTy func(i int, args []proof.Term) proof.Term
		buildTy = func(i int, args []proof.Term) proof.Term {
			if i == len(argTys) {
				return tPi("r", tC(resTy), func(r proof.Term) proof.Term {
					return tArr(tApps(tC(witName), append(args, r)...), tEq(tC(resTy), rhs(args), r))
				})
			}
			return tPi("a", argTys[i], func(a proof.Term) proof.Term { return buildTy(i+1, append(args, a)) })
		}
		_ = buildTy
		_ = defName
	}
	_ = addEqExt

	mkExt := func(defName, witName string, argTys []proof.Term, resTy proof.Term, rhs func(args []proof.Term) proof.Term) {
		var buildTy func(i int, args []proof.Term) proof.Term
		buildTy = func(i int, args []proof.Term) proof.Term {
			if i == len(argTys) {
				return tPi("r", resTy, func(r proof.Term) proof.Term {
					return tArr(tApps(tC(witName), append(args, r)...), tEq(resTy, rhs(args), r))
				})
			}
			return tPi("a", argTys[i], func(a proof.Term) proof.Term { return buildTy(i+1, append(args, a)) })
		}
		var buildVal func(i int, args []proof.Term) proof.Term
		buildVal = func(i int, args []proof.Term) proof.Term {
			if i == len(argTys) {
				return tLam("r", resTy, func(r proof.Term) proof.Term {
					return tLam("h", tApps(tC(witName), append(args, r)...), func(h proof.Term) proof.Term {
						var buildMot func(j int, margs []proof.Term) proof.Term
						buildMot = func(j int, margs []proof.Term) proof.Term {
							if j == len(argTys) {
								return tLam("mr", resTy, func(mr proof.Term) proof.Term {
									return tLam("_", tApps(tC(witName), append(margs, mr)...), func(proof.Term) proof.Term {
										return tEq(resTy, rhs(margs), mr)
									})
								})
							}
							return tLam("ma", argTys[j], func(ma proof.Term) proof.Term { return buildMot(j+1, append(margs, ma)) })
						}
						var buildMk func(j int, margs []proof.Term) proof.Term
						buildMk = func(j int, margs []proof.Term) proof.Term {
							if j == len(argTys) {
								return tRefl(resTy, rhs(margs))
							}
							return tLam("ma", argTys[j], func(ma proof.Term) proof.Term { return buildMk(j+1, append(margs, ma)) })
						}
						recArgs := []proof.Term{buildMot(0, nil), buildMk(0, nil)}
						recArgs = append(recArgs, args...)
						recArgs = append(recArgs, r, h)
						return tApps(tC(witName+".rec", tL0), recArgs...)
					})
				})
			}
			return tLam("a", argTys[i], func(a proof.Term) proof.Term { return buildVal(i+1, append(args, a)) })
		}
		e.def(defName, buildTy(0, nil), buildVal(0, nil))
	}
	mkExt("T.heapLookupEq_sound", "CoreGo.HeapLookupEq", []proof.Term{heapTy(), natTy()}, optValTy,
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.heapLookup"), a[0], a[1]) })
	mkExt("T.heapWriteEq_sound", "CoreGo.HeapWriteEq", []proof.Term{heapTy(), natTy(), valTy()}, heapTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), a[0], a[1], a[2]) })
	mkExt("T.vcTickEq_sound", "CoreGo.VCTickEq", []proof.Term{vcTy(), natTy()}, vcTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), a[0], a[1]) })
	mkExt("T.vcGetEq_sound", "CoreGo.VCGetEq", []proof.Term{vcTy(), natTy()}, natTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.vcGet"), a[0], a[1]) })
	mkExt("T.funcLookupEq_sound", "CoreGo.FuncLookupEq", []proof.Term{progTy(), natTy()}, optTy(funcTy()),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.lookupFunc"), a[0], a[1]) })
	mkExt("T.natAddEq_sound", "CoreGo.NatAddEq", []proof.Term{natTy(), natTy()}, natTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("Nat.add"), a[0], a[1]) })
	mkExt("T.natMinEq_sound", "CoreGo.NatMinEq", []proof.Term{natTy(), natTy()}, natTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("Nat.min"), a[0], a[1]) })
	mkExt("T.bvToNatEq_sound", "CoreGo.BVToNatEq", []proof.Term{bvTy()}, natTy(),
		func(a []proof.Term) proof.Term { return tApp(tC("CoreGo.bvToNat"), a[0]) })
	mkExt("T.natBeqEq_sound", "CoreGo.NatBeqEq", []proof.Term{natTy(), natTy()}, boolTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("Nat.beq"), a[0], a[1]) })
	mkExt("T.natLtbEq_sound", "CoreGo.NatLtbEq", []proof.Term{natTy(), natTy()}, boolTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("Nat.ltb"), a[0], a[1]) })
	mkExt("T.initSliceHeapEq_sound", "CoreGo.InitSliceHeapEq", []proof.Term{heapTy(), natTy(), natTy(), valTy()}, heapTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), a[0], a[1], a[2], a[3]) })
	mkExt("T.copySliceHeapEq_sound", "CoreGo.CopySliceHeapEq", []proof.Term{heapTy(), natTy(), natTy(), natTy()}, heapTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.copySliceHeap"), a[0], a[1], a[2], a[3]) })
	mkExt("T.mutexLookupEq_sound", "CoreGo.MutexLookupEq", []proof.Term{muMapTy(), natTy()}, optTy(muTy()),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.mutexLookup"), a[0], a[1]) })
	mkExt("T.mutexWriteEq_sound", "CoreGo.MutexWriteEq", []proof.Term{muMapTy(), natTy(), muTy()}, muMapTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), a[0], a[1], a[2]) })
	mkExt("T.vcJoinEq_sound", "CoreGo.VCJoinEq", []proof.Term{vcTy(), vcTy()}, vcTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), a[0], a[1]) })
	mkExt("T.vcMapGetEq_sound", "CoreGo.VCMapGetEq", []proof.Term{vcMapTy(), natTy()}, vcTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapGet"), a[0], a[1]) })
	mkExt("T.vcMapSetEq_sound", "CoreGo.VCMapSetEq", []proof.Term{vcMapTy(), natTy(), vcTy()}, vcMapTy(),
		func(a []proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapSet"), a[0], a[1], a[2]) })
	// MutexState / Option MutexState discriminators
	e.def("T.opt_mu_some_inj",
		tPi("a", muTy(), func(a proof.Term) proof.Term {
			return tPi("b", muTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(optTy(muTy()), mkSome(muTy(), a), mkSome(muTy(), b)), tEq(muTy(), a, b))
			})
		}),
		tLam("a", muTy(), func(a proof.Term) proof.Term {
			return tLam("b", muTy(), func(b proof.Term) proof.Term {
				proj := tLam("o", optTy(muTy()), func(o proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), muTy(), tLam("_", optTy(muTy()), func(proof.Term) proof.Term { return muTy() }), a, tLam("x", muTy(), func(x proof.Term) proof.Term { return x }), o)
				})
				return tLam("h", tEq(optTy(muTy()), mkSome(muTy(), a), mkSome(muTy(), b)), func(h proof.Term) proof.Term {
					return tCong(optTy(muTy()), muTy(), proj, mkSome(muTy(), a), mkSome(muTy(), b), h)
				})
			})
		}))
	e.def("T.mu_unlocked_ne_locked",
		tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
			return tPi("t", natTy(), func(t proof.Term) proof.Term {
				return tNot(tEq(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vc), tApp(tC("CoreGo.MutexState.locked"), t)))
			})
		}),
		tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
			return tLam("t", natTy(), func(t proof.Term) proof.Term {
				return tLam("h", tEq(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vc), tApp(tC("CoreGo.MutexState.locked"), t)), func(h proof.Term) proof.Term {
					return tEqSubst(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vc), tApp(tC("CoreGo.MutexState.locked"), t),
						func(c proof.Term) proof.Term {
							return tApps(tC("CoreGo.MutexState.rec", tL1), tLam("_", muTy(), func(proof.Term) proof.Term { return tProp }),
								tLam("_", vcTy(), func(proof.Term) proof.Term { return tTrue() }),
								tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }), c)
						}, tTrueIntro(), h)
				})
			})
		}))
	e.def("T.mu_unlocked_inj",
		tPi("a", vcTy(), func(a proof.Term) proof.Term {
			return tPi("b", vcTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), a), tApp(tC("CoreGo.MutexState.unlocked"), b)), tEq(vcTy(), a, b))
			})
		}),
		tLam("a", vcTy(), func(a proof.Term) proof.Term {
			return tLam("b", vcTy(), func(b proof.Term) proof.Term {
				proj := tLam("m", muTy(), func(m proof.Term) proof.Term {
					return tApps(tC("CoreGo.MutexState.rec", tL1), tLam("_", muTy(), func(proof.Term) proof.Term { return vcTy() }),
						tLam("v", vcTy(), func(v proof.Term) proof.Term { return v }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return a }), m)
				})
				return tLam("h", tEq(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), a), tApp(tC("CoreGo.MutexState.unlocked"), b)), func(h proof.Term) proof.Term {
					return tCong(muTy(), vcTy(), proj, tApp(tC("CoreGo.MutexState.unlocked"), a), tApp(tC("CoreGo.MutexState.unlocked"), b), h)
				})
			})
		}))
	e.def("T.mu_locked_inj",
		tPi("a", natTy(), func(a proof.Term) proof.Term {
			return tPi("b", natTy(), func(b proof.Term) proof.Term {
				return tArr(tEq(muTy(), tApp(tC("CoreGo.MutexState.locked"), a), tApp(tC("CoreGo.MutexState.locked"), b)), tEq(natTy(), a, b))
			})
		}),
		tLam("a", natTy(), func(a proof.Term) proof.Term {
			return tLam("b", natTy(), func(b proof.Term) proof.Term {
				proj := tLam("m", muTy(), func(m proof.Term) proof.Term {
					return tApps(tC("CoreGo.MutexState.rec", tL1), tLam("_", muTy(), func(proof.Term) proof.Term { return natTy() }),
						tLam("_", vcTy(), func(proof.Term) proof.Term { return a }),
						tLam("t", natTy(), func(t proof.Term) proof.Term { return t }), m)
				})
				return tLam("h", tEq(muTy(), tApp(tC("CoreGo.MutexState.locked"), a), tApp(tC("CoreGo.MutexState.locked"), b)), func(h proof.Term) proof.Term {
					return tCong(muTy(), natTy(), proj, tApp(tC("CoreGo.MutexState.locked"), a), tApp(tC("CoreGo.MutexState.locked"), b), h)
				})
			})
		}))
	mkExt("T.notTidEq_sound", "CoreGo.NotTidEq", []proof.Term{natTy(), natTy()}, boolTy(),
		func(a []proof.Term) proof.Term { return tApp(tC("Bool.not"), tApps(tC("Nat.beq"), a[0], a[1])) })
	e.def("T.nat_beq_self",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(boolTy(), tApps(tC("Nat.beq"), n, n), mkBool(true))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("k", natTy(), func(k proof.Term) proof.Term {
					return tEq(boolTy(), tApps(tC("Nat.beq"), k, k), mkBool(true))
				}),
				tRefl(boolTy(), mkBool(true)),
				tLam("k", natTy(), func(k proof.Term) proof.Term {
					return tLam("ih", tEq(boolTy(), tApps(tC("Nat.beq"), k, k), mkBool(true)), func(ih proof.Term) proof.Term { return ih })
				}),
				n)
		}))
	e.def("T.opt_val_some_inj_check", tTrue(), tTrueIntro())


	// ZeroValEq soundness (uses Eq argument inside mk)
	e.def("T.zeroValEq_sound",
		tPi("ty", tyTy(), func(ty proof.Term) proof.Term {
			return tPi("v", valTy(), func(v proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.ZeroValEq"), ty, v), tEq(valTy(), tApp(tC("CoreGo.zeroVal"), ty), v))
			})
		}),
		tLam("ty", tyTy(), func(ty proof.Term) proof.Term {
			return tLam("v", valTy(), func(v proof.Term) proof.Term {
				return tLam("h", tApps(tC("CoreGo.ZeroValEq"), ty, v), func(h proof.Term) proof.Term {
					return tApps(tC("CoreGo.ZeroValEq.rec", tL0),
						tLam("t", tyTy(), func(t proof.Term) proof.Term {
							return tLam("vv", valTy(), func(vv proof.Term) proof.Term {
								return tLam("_", tApps(tC("CoreGo.ZeroValEq"), t, vv), func(proof.Term) proof.Term {
									return tEq(valTy(), tApp(tC("CoreGo.zeroVal"), t), vv)
								})
							})
						}),
						tLam("t", tyTy(), func(t proof.Term) proof.Term {
							return tLam("vv", valTy(), func(vv proof.Term) proof.Term {
								return tLam("he", tEq(valTy(), tApp(tC("CoreGo.zeroVal"), t), vv), func(he proof.Term) proof.Term { return he })
							})
						}), ty, v, h)
				})
			})
		}))

	// BindParamsEq functional soundness
	bindFn := tLam("base", heapTy(), func(base proof.Term) proof.Term {
		return tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), natTy(),
				tLam("_", listTy(natTy()), func(proof.Term) proof.Term { return tArr(listTy(valTy()), tArr(heapTy(), heapTy())) }),
				tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return tLam("h", heapTy(), func(h proof.Term) proof.Term { return h }) }),
				tLam("p", natTy(), func(p proof.Term) proof.Term {
					return tLam("_", listTy(natTy()), func(proof.Term) proof.Term {
						return tLam("ih", tArr(listTy(valTy()), tArr(heapTy(), heapTy())), func(ih proof.Term) proof.Term {
							return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), valTy(),
									tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return tArr(heapTy(), heapTy()) }),
									tLam("h", heapTy(), func(h proof.Term) proof.Term { return h }),
									tLam("v", valTy(), func(v proof.Term) proof.Term {
										return tLam("vrest", listTy(valTy()), func(vrest proof.Term) proof.Term {
											return tLam("_", tArr(heapTy(), heapTy()), func(proof.Term) proof.Term {
												return tLam("h", heapTy(), func(h proof.Term) proof.Term {
													return tApps(ih, vrest, tApps(tC("CoreGo.heapWrite"), h, p, v))
												})
											})
										})
									}), vs)
							})
						})
					})
				}), ps)
		})
	})
	_ = bindFn
	// Simple direct def for bindParamsFn:
	bpFn := e.def("T.bindParamsFn",
		tArrs(heapTy(), listTy(natTy()), listTy(valTy()), heapTy()),
		tLam("base", heapTy(), func(base proof.Term) proof.Term {
			return tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
				return tApps(tC("List.rec", tL1), natTy(),
					tLam("_", listTy(natTy()), func(proof.Term) proof.Term { return tArr(listTy(valTy()), heapTy()) }),
					tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return base }),
					tLam("p", natTy(), func(p proof.Term) proof.Term {
						return tLam("_", listTy(natTy()), func(proof.Term) proof.Term {
							return tLam("ih", tArr(listTy(valTy()), heapTy()), func(ih proof.Term) proof.Term {
								return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
									return tApps(tC("List.rec", tL1), valTy(),
										tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return heapTy() }),
										base,
										tLam("v", valTy(), func(v proof.Term) proof.Term {
											return tLam("vrest", listTy(valTy()), func(vrest proof.Term) proof.Term {
												return tLam("_", heapTy(), func(proof.Term) proof.Term {
													return tApp(ih, vrest)
												})
											})
										}), vs)
								})
							})
						})
					}), ps)
			})
		}))
	_ = bpFn
	// Wait: BindParamsEq writes `base` THEN recurses on tail — so we need the accumulator in `ih`!
	e.def("T.bpAux",
		tArrs(listTy(natTy()), listTy(valTy()), heapTy(), heapTy()),
		tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), natTy(),
				tLam("_", listTy(natTy()), func(proof.Term) proof.Term { return tArrs(listTy(valTy()), heapTy(), heapTy()) }),
				tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return tLam("h", heapTy(), func(h proof.Term) proof.Term { return h }) }),
				tLam("p", natTy(), func(p proof.Term) proof.Term {
					return tLam("_", listTy(natTy()), func(proof.Term) proof.Term {
						return tLam("ih", tArrs(listTy(valTy()), heapTy(), heapTy()), func(ih proof.Term) proof.Term {
							return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
								return tApps(tC("List.rec", tL1), valTy(),
									tLam("_", listTy(valTy()), func(proof.Term) proof.Term { return tArr(heapTy(), heapTy()) }),
									tLam("h", heapTy(), func(h proof.Term) proof.Term { return h }),
									tLam("v", valTy(), func(v proof.Term) proof.Term {
										return tLam("vr", listTy(valTy()), func(vr proof.Term) proof.Term {
											return tLam("_", tArr(heapTy(), heapTy()), func(proof.Term) proof.Term {
												return tLam("h", heapTy(), func(h proof.Term) proof.Term {
													return tApps(tC("CoreGo.heapWrite"), tApps(ih, vr, h), p, v)
												})
											})
										})
									}), vs)
							})
						})
					})
				}), ps)
		}))
	e.def("T.bindParamsEq_sound",
		tPi("base", heapTy(), func(base proof.Term) proof.Term {
			return tPi("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
				return tPi("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
					return tPi("out", heapTy(), func(out proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.BindParamsEq"), base, ps, vs, out),
							tEq(heapTy(), tApps(tC("T.bpAux"), ps, vs, base), out))
					})
				})
			})
		}),
		tLam("base", heapTy(), func(base proof.Term) proof.Term {
			return tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
				return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
					return tLam("out", heapTy(), func(out proof.Term) proof.Term {
						return tLam("h", tApps(tC("CoreGo.BindParamsEq"), base, ps, vs, out), func(h proof.Term) proof.Term {
							mot := tLam("b", heapTy(), func(b proof.Term) proof.Term {
								return tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
									return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
										return tLam("o", heapTy(), func(o proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.BindParamsEq"), b, ps, vs, o), func(proof.Term) proof.Term {
												return tEq(heapTy(), tApps(tC("T.bpAux"), ps, vs, b), o)
											})
										})
									})
								})
							})
							mNilL := tLam("b", heapTy(), func(b proof.Term) proof.Term {
								return tLam("vs", listTy(valTy()), func(proof.Term) proof.Term { return tRefl(heapTy(), b) })
							})
							mNilR := tLam("b", heapTy(), func(b proof.Term) proof.Term {
								return tLam("p", natTy(), func(proof.Term) proof.Term {
									return tLam("ps", listTy(natTy()), func(proof.Term) proof.Term { return tRefl(heapTy(), b) })
								})
							})
							mCons := tLam("b", heapTy(), func(b proof.Term) proof.Term {
								return tLam("hh", heapTy(), func(hh proof.Term) proof.Term {
									return tLam("hp", heapTy(), func(hp proof.Term) proof.Term {
										return tLam("p", natTy(), func(p proof.Term) proof.Term {
											return tLam("ps", listTy(natTy()), func(ps proof.Term) proof.Term {
												return tLam("v", valTy(), func(v proof.Term) proof.Term {
													return tLam("vs", listTy(valTy()), func(vs proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.BindParamsEq"), b, ps, vs, hh), func(proof.Term) proof.Term {
															return tLam("hw", tApps(tC("CoreGo.HeapWriteEq"), hh, p, v, hp), func(hw proof.Term) proof.Term {
																return tLam("ih", tEq(heapTy(), tApps(tC("T.bpAux"), ps, vs, b), hh), func(ih proof.Term) proof.Term {
																	eqHp := tApps(tC("T.heapWriteEq_sound"), hh, p, v, hp, hw)
																	return tEqTrans(heapTy(),
																		tApps(tC("CoreGo.heapWrite"), tApps(tC("T.bpAux"), ps, vs, b), p, v),
																		tApps(tC("CoreGo.heapWrite"), hh, p, v),
																		hp,
																		tCong(heapTy(), heapTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), x, p, v) }), tApps(tC("T.bpAux"), ps, vs, b), hh, ih),
																		eqHp)
																})
															})
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.BindParamsEq.rec"), mot, mNilL, mNilR, mCons, base, ps, vs, out, h)
						})
					})
				})
			})
		}))

	// AllTid 0 pending access list + race-freedom lemmas
	e.def("T.AllTid0",
		tArr(listTy(accTy()), tProp),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), accTy(),
				tLam("_", listTy(accTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("a", accTy(), func(a proof.Term) proof.Term {
					return tLam("_", listTy(accTy()), func(proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term {
							return tAnd(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), a), mkNat(0)), ih)
						})
					})
				}), ps)
		}))

	e.def("T.natBeq_refl",
		tPi("n", natTy(), func(n proof.Term) proof.Term {
			return tEq(boolTy(), tApps(tC("Nat.beq"), n, n), mkBool(true))
		}),
		tLam("n", natTy(), func(n proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("x", natTy(), func(x proof.Term) proof.Term {
					return tEq(boolTy(), tApps(tC("Nat.beq"), x, x), mkBool(true))
				}),
				tRefl(boolTy(), mkBool(true)),
				tLam("k", natTy(), func(k proof.Term) proof.Term {
					return tLam("ih", tEq(boolTy(), tApps(tC("Nat.beq"), k, k), mkBool(true)), func(ih proof.Term) proof.Term { return ih })
				}), n)
		}))

	e.def("T.bool_and_false_r",
		tPi("b", boolTy(), func(b proof.Term) proof.Term {
			return tEq(boolTy(), tApps(tC("Bool.and"), b, mkBool(false)), mkBool(false))
		}),
		tLam("b", boolTy(), func(b proof.Term) proof.Term {
			return tApps(tC("Bool.rec", tL0),
				tLam("x", boolTy(), func(x proof.Term) proof.Term { return tEq(boolTy(), tApps(tC("Bool.and"), x, mkBool(false)), mkBool(false)) }),
				tRefl(boolTy(), mkBool(false)), tRefl(boolTy(), mkBool(false)), b)
		}))
	e.def("T.bool_and_false_l",
		tPi("b", boolTy(), func(b proof.Term) proof.Term {
			return tEq(boolTy(), tApps(tC("Bool.and"), mkBool(false), b), mkBool(false))
		}),
		tLam("b", boolTy(), func(b proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) }))

	// ConflictEq vc (mk 0 a1 k1 tm1) (mk 0 a2 k2 tm2) r -> r = false
	e.def("T.conflict_same0_false",
		tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
			return tPi("p", accTy(), func(p proof.Term) proof.Term {
				return tPi("a2", natTy(), func(a2 proof.Term) proof.Term {
					return tPi("k2", akTy(), func(k2 proof.Term) proof.Term {
						return tPi("tm2", natTy(), func(tm2 proof.Term) proof.Term {
							return tPi("r", boolTy(), func(r proof.Term) proof.Term {
								return tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)),
									tArr(tApps(tC("CoreGo.ConflictEq"), vc, p, mkAcc(mkNat(0), a2, k2, tm2), r),
										tEq(boolTy(), r, mkBool(false))))
							})
						})
					})
				})
			})
		}),
		tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
			return tLam("p", accTy(), func(p proof.Term) proof.Term {
				return tLam("a2", natTy(), func(a2 proof.Term) proof.Term {
					return tLam("k2", akTy(), func(k2 proof.Term) proof.Term {
						return tLam("tm2", natTy(), func(tm2 proof.Term) proof.Term {
							return tLam("r", boolTy(), func(r proof.Term) proof.Term {
								return tLam("ht", tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), func(ht proof.Term) proof.Term {
									return tLam("hc", tApps(tC("CoreGo.ConflictEq"), vc, p, mkAcc(mkNat(0), a2, k2, tm2), r), func(hc proof.Term) proof.Term {
										mot := tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
											return tLam("x1", accTy(), func(x1 proof.Term) proof.Term {
												return tLam("x2", accTy(), func(x2 proof.Term) proof.Term {
													return tLam("r", boolTy(), func(r proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.ConflictEq"), vc, x1, x2, r), func(proof.Term) proof.Term {
															return tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), x1), tApp(tC("CoreGo.Access.tid"), x2)),
																tEq(boolTy(), r, mkBool(false)))
														})
													})
												})
											})
										})
										mMk := tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
											return tLam("t1", natTy(), func(t1 proof.Term) proof.Term {
												return tLam("a1", natTy(), func(a1 proof.Term) proof.Term {
													return tLam("k1", akTy(), func(k1 proof.Term) proof.Term {
														return tLam("tm1", natTy(), func(tm1 proof.Term) proof.Term {
															return tLam("t2", natTy(), func(t2 proof.Term) proof.Term {
																return tLam("a2", natTy(), func(a2 proof.Term) proof.Term {
																	return tLam("k2", akTy(), func(k2 proof.Term) proof.Term {
																		return tLam("tm2", natTy(), func(tm2 proof.Term) proof.Term {
																			return tLam("sameA", boolTy(), func(sameA proof.Term) proof.Term {
																				return tLam("sameT", boolTy(), func(sameT proof.Term) proof.Term {
																					return tLam("seen", natTy(), func(seen proof.Term) proof.Term {
																						return tLam("lt", boolTy(), func(lt proof.Term) proof.Term {
																							return tLam("_", tApps(tC("CoreGo.NatBeqEq"), a1, a2, sameA), func(proof.Term) proof.Term {
																								return tLam("hST", tApps(tC("CoreGo.NatBeqEq"), t1, t2, sameT), func(hST proof.Term) proof.Term {
																									return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc, t1, seen), func(proof.Term) proof.Term {
																										return tLam("_", tApps(tC("CoreGo.NatLtbEq"), seen, tm1, lt), func(proof.Term) proof.Term {
																											return tLam("heqT", tEq(natTy(), t1, t2), func(heqT proof.Term) proof.Term {
																												tail := tApps(tC("Bool.and"),
																													tApp(tC("Bool.not"), tApps(tC("Bool.and"), tApp(tC("CoreGo.AccessKind.isAtomic"), k1), tApp(tC("CoreGo.AccessKind.isAtomic"), k2))),
																													tApps(tC("Bool.and"), tApps(tC("Bool.or"), tApp(tC("CoreGo.AccessKind.isWrite"), k1), tApp(tC("CoreGo.AccessKind.isWrite"), k2)), lt))
																												// beq t1 t2 = sameT and beq t1 t2 = beq t1 t1 = true -> sameT = true
																												beqEq := tApps(tC("T.natBeqEq_sound"), t1, t2, sameT, hST)
																												beqSelf := tEqTrans(boolTy(),
																													tApps(tC("CoreGo.Nat.beq"), t1, t2),
																													tApps(tC("CoreGo.Nat.beq"), t1, t1),
																													mkBool(true),
																													tCong(natTy(), boolTy(), tLam("y", natTy(), func(y proof.Term) proof.Term { return tApps(tC("Nat.beq"), t1, y) }), t2, t1, tEqSymm(natTy(), t1, t2, heqT)),
																													tApp(tC("T.natBeq_refl"), t1))
																												stTrue := tEqTrans(boolTy(), sameT, tApps(tC("Nat.beq"), t1, t2), mkBool(true), tEqSymm(boolTy(), tApps(tC("Nat.beq"), t1, t2), sameT, beqEq), beqSelf)
																												notSt := tCong(boolTy(), boolTy(), tC("Bool.not"), sameT, mkBool(true), stTrue)
																												midFalse := tEqTrans(boolTy(),
																													tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail),
																													tApps(tC("Bool.and"), mkBool(false), tail),
																													mkBool(false),
																													tCong(boolTy(), boolTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("Bool.and"), b, tail) }), tApp(tC("Bool.not"), sameT), mkBool(false), notSt),
																													tApp(tC("T.bool_and_false_l"), tail))
																												return tEqTrans(boolTy(),
																													tApps(tC("Bool.and"), sameA, tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail)),
																													tApps(tC("Bool.and"), sameA, mkBool(false)),
																													mkBool(false),
																													tCong(boolTy(), boolTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("Bool.and"), sameA, b) }), tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail), mkBool(false), midFalse),
																													tApp(tC("T.bool_and_false_r"), sameA))
																											})
																										})
																									})
																								})
																							})
																						})
																					})
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
										// Fix typo "CoreGo.Nat.beq" -> "Nat.beq" below via direct use!
										_ = mMk
										mMk2 := tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
											return tLam("t1", natTy(), func(t1 proof.Term) proof.Term {
												return tLam("a1", natTy(), func(a1 proof.Term) proof.Term {
													return tLam("k1", akTy(), func(k1 proof.Term) proof.Term {
														return tLam("tm1", natTy(), func(tm1 proof.Term) proof.Term {
															return tLam("t2", natTy(), func(t2 proof.Term) proof.Term {
																return tLam("a2", natTy(), func(a2 proof.Term) proof.Term {
																	return tLam("k2", akTy(), func(k2 proof.Term) proof.Term {
																		return tLam("tm2", natTy(), func(tm2 proof.Term) proof.Term {
																			return tLam("sameA", boolTy(), func(sameA proof.Term) proof.Term {
																				return tLam("sameT", boolTy(), func(sameT proof.Term) proof.Term {
																					return tLam("seen", natTy(), func(seen proof.Term) proof.Term {
																						return tLam("lt", boolTy(), func(lt proof.Term) proof.Term {
																							return tLam("_", tApps(tC("CoreGo.NatBeqEq"), a1, a2, sameA), func(proof.Term) proof.Term {
																								return tLam("hST", tApps(tC("CoreGo.NatBeqEq"), t1, t2, sameT), func(hST proof.Term) proof.Term {
																									return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc, t1, seen), func(proof.Term) proof.Term {
																										return tLam("_", tApps(tC("CoreGo.NatLtbEq"), seen, tm1, lt), func(proof.Term) proof.Term {
																											return tLam("heqT", tEq(natTy(), t1, t2), func(heqT proof.Term) proof.Term {
																												tail := tApps(tC("Bool.and"),
																													tApp(tC("Bool.not"), tApps(tC("Bool.and"), tApp(tC("CoreGo.AccessKind.isAtomic"), k1), tApp(tC("CoreGo.AccessKind.isAtomic"), k2))),
																													tApps(tC("Bool.and"), tApps(tC("Bool.or"), tApp(tC("CoreGo.AccessKind.isWrite"), k1), tApp(tC("CoreGo.AccessKind.isWrite"), k2)), lt))
																												beqEq := tApps(tC("T.natBeqEq_sound"), t1, t2, sameT, hST)
																												beqSelf := tEqTrans(boolTy(),
																													tApps(tC("Nat.beq"), t1, t2),
																													tApps(tC("Nat.beq"), t1, t1),
																													mkBool(true),
																													tCong(natTy(), boolTy(), tLam("y", natTy(), func(y proof.Term) proof.Term { return tApps(tC("Nat.beq"), t1, y) }), t2, t1, tEqSymm(natTy(), t1, t2, heqT)),
																													tApp(tC("T.natBeq_refl"), t1))
																												stTrue := tEqTrans(boolTy(), sameT, tApps(tC("Nat.beq"), t1, t2), mkBool(true), tEqSymm(boolTy(), tApps(tC("Nat.beq"), t1, t2), sameT, beqEq), beqSelf)
																												notSt := tCong(boolTy(), boolTy(), tC("Bool.not"), sameT, mkBool(true), stTrue)
																												midFalse := tEqTrans(boolTy(),
																													tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail),
																													tApps(tC("Bool.and"), mkBool(false), tail),
																													mkBool(false),
																													tCong(boolTy(), boolTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("Bool.and"), b, tail) }), tApp(tC("Bool.not"), sameT), mkBool(false), notSt),
																													tApp(tC("T.bool_and_false_l"), tail))
																												return tEqTrans(boolTy(),
																													tApps(tC("Bool.and"), sameA, tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail)),
																													tApps(tC("Bool.and"), sameA, mkBool(false)),
																													mkBool(false),
																													tCong(boolTy(), boolTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("Bool.and"), sameA, b) }), tApps(tC("Bool.and"), tApp(tC("Bool.not"), sameT), tail), mkBool(false), midFalse),
																													tApp(tC("T.bool_and_false_r"), sameA))
																											})
																										})
																									})
																								})
																							})
																						})
																					})
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
										return tApps(tC("CoreGo.ConflictEq.rec"), mot, mMk2, vc, p, mkAcc(mkNat(0), a2, k2, tm2), r, hc, ht)
									})
								})
							})
						})
					})
				})
			})
		}))

	// HasRaceEq ps vc (mk 0 a k tm) b -> AllTid0 ps -> b = false
	e.def("T.hasRace_allTid0_false",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tPi("k", akTy(), func(k proof.Term) proof.Term {
						return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
							return tPi("b", boolTy(), func(b proof.Term) proof.Term {
								return tArr(tApp(tC("T.AllTid0"), ps),
									tArr(mkRaceW7(ps, vc, mkNat(0), a, k, tm, b), tEq(boolTy(), b, mkBool(false))))
							})
						})
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("a", natTy(), func(a proof.Term) proof.Term {
					return tLam("k", akTy(), func(k proof.Term) proof.Term {
						return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
							return tLam("b", boolTy(), func(b proof.Term) proof.Term {
								acc := mkAcc(mkNat(0), a, k, tm)
								return tLam("hA", tApp(tC("T.AllTid0"), ps), func(hA proof.Term) proof.Term {
									return tLam("hR", mkRaceW7(ps, vc, mkNat(0), a, k, tm, b), func(hR proof.Term) proof.Term {
										mot := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
											return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
												return tLam("ac", accTy(), func(ac proof.Term) proof.Term {
													return tLam("b", boolTy(), func(b proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.HasRaceEq"), ps, vc, ac, b), func(proof.Term) proof.Term {
															return tArr(tApp(tC("T.AllTid0"), ps),
																tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ac), mkNat(0)),
																	tEq(boolTy(), b, mkBool(false))))
														})
													})
												})
											})
										})
										mNil := tLam("vc", vcTy(), func(proof.Term) proof.Term {
											return tLam("ac", accTy(), func(ac proof.Term) proof.Term {
												return tLam("_", tApp(tC("T.AllTid0"), mkNil(accTy())), func(proof.Term) proof.Term {
													return tLam("_", tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ac), mkNat(0)), func(proof.Term) proof.Term {
														return tRefl(boolTy(), mkBool(false))
													})
												})
											})
										})
										_ = mNil
										mNil2 := tLam("vc", vcTy(), func(proof.Term) proof.Term {
											return tLam("ac", accTy(), func(ac proof.Term) proof.Term {
												return tLam("_", tApp(tC("T.AllTid0"), mkNil(accTy())), func(proof.Term) proof.Term {
													return tLam("_", tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ac), mkNat(0)), func(proof.Term) proof.Term {
														return tRefl(boolTy(), mkBool(false))
													})
												})
											})
										})
										mCons := tLam("p", accTy(), func(p proof.Term) proof.Term {
											return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
												return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
													return tLam("ac", accTy(), func(ac proof.Term) proof.Term {
														return tLam("c1", boolTy(), func(c1 proof.Term) proof.Term {
															return tLam("c2", boolTy(), func(c2 proof.Term) proof.Term {
																return tLam("hc", tApps(tC("CoreGo.ConflictEq"), vc, p, ac, c1), func(hc proof.Term) proof.Term {
																	return tLam("_", tApps(tC("CoreGo.HasRaceEq"), rest, vc, ac, c2), func(proof.Term) proof.Term {
																		ihTy := tArr(tApp(tC("T.AllTid0"), rest),
																			tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ac), mkNat(0)),
																				tEq(boolTy(), c2, mkBool(false))))
																		return tLam("ih", ihTy, func(ih proof.Term) proof.Term {
																			return tLam("ha", tAnd(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest)), func(ha proof.Term) proof.Term {
																				return tLam("htac", tEq(natTy(), tApp(tC("CoreGo.Access.tid"), ac), mkNat(0)), func(htac proof.Term) proof.Term {
																					hp0 := tAndL(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest), ha)
																					hrest := tAndR(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest), ha)
																					c2f := tApps(ih, hrest, htac)
																					// rewrite ac into mkAcc(0, ...) using Access.rec
																					acEq := tApps(tC("CoreGo.Access.rec", tL0),
																						tLam("x", accTy(), func(x proof.Term) proof.Term {
																							return tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), x), mkNat(0)),
																								tArr(tApps(tC("CoreGo.ConflictEq"), vc, p, x, c1), tEq(boolTy(), c1, mkBool(false))))
																						}),
																						tLam("at", natTy(), func(at proof.Term) proof.Term {
																							return tLam("aa", natTy(), func(aa proof.Term) proof.Term {
																								return tLam("ak", akTy(), func(ak proof.Term) proof.Term {
																									return tLam("atm", natTy(), func(atm proof.Term) proof.Term {
																										return tLam("hat", tEq(natTy(), at, mkNat(0)), func(hat proof.Term) proof.Term {
																											return tEqRec(natTy(), mkNat(0),
																												tLam("y", natTy(), func(y proof.Term) proof.Term {
																													return tLam("_", tEq(natTy(), mkNat(0), y), func(proof.Term) proof.Term {
																														return tArr(tApps(tC("CoreGo.ConflictEq"), vc, p, mkAcc(y, aa, ak, atm), c1), tEq(boolTy(), c1, mkBool(false)))
																													})
																												}),
																												tLam("hc0", tApps(tC("CoreGo.ConflictEq"), vc, p, mkAcc(mkNat(0), aa, ak, atm), c1), func(hc0 proof.Term) proof.Term {
																													return tApps(tC("T.conflict_same0_false"), vc, p, aa, ak, atm, c1, hp0, hc0)
																												}),
																												at, tEqSymm(natTy(), at, mkNat(0), hat))
																										})
																									})
																								})
																							})
																						}), ac, htac, hc)
																					s1 := tCong(boolTy(), boolTy(), tLam("b", boolTy(), func(b proof.Term) proof.Term { return tApps(tC("Bool.or"), b, c2) }), c1, mkBool(false), acEq)
																					return tEqTrans(boolTy(), tApps(tC("Bool.or"), c1, c2), tApps(tC("Bool.or"), mkBool(false), c2), mkBool(false), s1, c2f)
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
										return tApps(tC("CoreGo.HasRaceEq.rec"), mot, mNil2, mCons, ps, vc, acc, b, hR, hA, tRefl(natTy(), mkNat(0)))
									})
								})
							})
						})
					})
				})
			})
		}))

	// Construct HasRaceEq ps vc (mk 0 a k tm) false from AllTid0 ps
	e.def("T.mk_hasRace_false_allTid0",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("a", natTy(), func(a proof.Term) proof.Term {
					return tPi("k", akTy(), func(k proof.Term) proof.Term {
						return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
							return tArr(tApp(tC("T.AllTid0"), ps), mkRaceW7(ps, vc, mkNat(0), a, k, tm, mkBool(false)))
						})
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tApps(tC("List.rec", tL0), accTy(),
				tLam("l", listTy(accTy()), func(l proof.Term) proof.Term {
					return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tPi("a", natTy(), func(a proof.Term) proof.Term {
							return tPi("k", akTy(), func(k proof.Term) proof.Term {
								return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
									return tArr(tApp(tC("T.AllTid0"), l), mkRaceW7(l, vc, mkNat(0), a, k, tm, mkBool(false)))
								})
							})
						})
					})
				}),
				tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tLam("a", natTy(), func(a proof.Term) proof.Term {
						return tLam("k", akTy(), func(k proof.Term) proof.Term {
							return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
								return tLam("_", tTrue(), func(proof.Term) proof.Term {
									return tApps(tC("CoreGo.HasRaceEq.nil"), vc, mkAcc(mkNat(0), a, k, tm))
								})
							})
						})
					})
				}),
				tLam("p", accTy(), func(p proof.Term) proof.Term {
					return tLam("rest", listTy(accTy()), func(rest proof.Term) proof.Term {
						ihTy := tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
							return tPi("a", natTy(), func(a proof.Term) proof.Term {
								return tPi("k", akTy(), func(k proof.Term) proof.Term {
									return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
										return tArr(tApp(tC("T.AllTid0"), rest), mkRaceW7(rest, vc, mkNat(0), a, k, tm, mkBool(false)))
									})
								})
							})
						})
						return tLam("ih", ihTy, func(ih proof.Term) proof.Term {
							return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
								return tLam("a", natTy(), func(a proof.Term) proof.Term {
									return tLam("k", akTy(), func(k proof.Term) proof.Term {
										return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
											return tLam("ha", tAnd(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest)), func(ha proof.Term) proof.Term {
												hp0 := tAndL(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest), ha)
												hrest := tAndR(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), p), mkNat(0)), tApp(tC("T.AllTid0"), rest), ha)
												hC := tApps(tC("CoreGo.Access.rec", tL0),
													tLam("x", accTy(), func(x proof.Term) proof.Term {
														return tArr(tEq(natTy(), tApp(tC("CoreGo.Access.tid"), x), mkNat(0)),
															tApps(tC("CoreGo.ConflictEq"), vc, x, mkAcc(mkNat(0), a, k, tm), mkBool(false)))
													}),
													tLam("pt", natTy(), func(pt proof.Term) proof.Term {
														return tLam("pa", natTy(), func(pa proof.Term) proof.Term {
															return tLam("pk", akTy(), func(pk proof.Term) proof.Term {
																return tLam("ptm", natTy(), func(ptm proof.Term) proof.Term {
																	return tLam("hpt", tEq(natTy(), pt, mkNat(0)), func(hpt proof.Term) proof.Term {
																		return tEqRec(natTy(), mkNat(0),
																			tLam("y", natTy(), func(y proof.Term) proof.Term {
																				return tLam("_", tEq(natTy(), mkNat(0), y), func(proof.Term) proof.Term {
																					return tApps(tC("CoreGo.ConflictEq"), vc, mkAcc(y, pa, pk, ptm), mkAcc(mkNat(0), a, k, tm), mkBool(false))
																				})
																			}),
																			func() proof.Term {
																				seen := tApps(tC("CoreGo.vcGet"), vc, mkNat(0))
																				lt := tApps(tC("Nat.ltb"), seen, ptm)
																				sameA := tApps(tC("Nat.beq"), pa, a)
																				raw := tApps(tC("CoreGo.ConflictEq.mk"), vc,
																					mkNat(0), pa, pk, ptm,
																					mkNat(0), a, k, tm,
																					sameA, mkBool(true), seen, lt,
																					tApps(tC("CoreGo.NatBeqEq.mk"), pa, a),
																					tApps(tC("CoreGo.NatBeqEq.mk"), mkNat(0), mkNat(0)),
																					tApps(tC("CoreGo.VCGetEq.mk"), vc, mkNat(0)),
																					tApps(tC("CoreGo.NatLtbEq.mk"), seen, ptm))
																				return tEqRec(boolTy(), tApps(tC("Bool.and"), sameA, mkBool(false)),
																					tLam("b", boolTy(), func(b proof.Term) proof.Term {
																						return tLam("_", tEq(boolTy(), tApps(tC("Bool.and"), sameA, mkBool(false)), b), func(proof.Term) proof.Term {
																							return tApps(tC("CoreGo.ConflictEq"), vc, mkAcc(mkNat(0), pa, pk, ptm), mkAcc(mkNat(0), a, k, tm), b)
																						})
																					}),
																					raw, mkBool(false), tApp(tC("T.bool_and_false_r"), sameA))
																			}(), pt, tEqSymm(natTy(), pt, mkNat(0), hpt))
																	})
																})
															})
														})
													}), p, hp0)
												return tApps(tC("CoreGo.HasRaceEq.cons"), p, rest, vc, mkAcc(mkNat(0), a, k, tm), mkBool(false), mkBool(false), hC, tApps(ih, vc, a, k, tm, hrest))
											})
										})
									})
								})
							})
						})
					})
				}), ps)
		}))

	// NoCopySliceRace preserves AllTid0
	e.def("T.noCopy_allTid0",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
					return tPi("dst", natTy(), func(dst proof.Term) proof.Term {
						return tPi("src", natTy(), func(src proof.Term) proof.Term {
							return tPi("i", natTy(), func(i proof.Term) proof.Term {
								return tPi("rem", natTy(), func(rem proof.Term) proof.Term {
									return tPi("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
										return tArr(tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, rem, ps2),
											tArr(tApp(tC("T.AllTid0"), ps), tApp(tC("T.AllTid0"), ps2)))
									})
								})
							})
						})
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
					return tLam("dst", natTy(), func(dst proof.Term) proof.Term {
						return tLam("src", natTy(), func(src proof.Term) proof.Term {
							return tLam("i", natTy(), func(i proof.Term) proof.Term {
								return tLam("rem", natTy(), func(rem proof.Term) proof.Term {
									return tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
										return tLam("h", tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, rem, ps2), func(h proof.Term) proof.Term {
											mot := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
												return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
													return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
														return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
															return tLam("dst", natTy(), func(dst proof.Term) proof.Term {
																return tLam("src", natTy(), func(src proof.Term) proof.Term {
																	return tLam("i", natTy(), func(i proof.Term) proof.Term {
																		return tLam("rem", natTy(), func(rem proof.Term) proof.Term {
																			return tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
																				return tLam("_", tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, tid, tm, dst, src, i, rem, ps2), func(proof.Term) proof.Term {
																					return tArr(tEq(natTy(), tid, mkNat(0)), tArr(tApp(tC("T.AllTid0"), ps), tApp(tC("T.AllTid0"), ps2)))
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
											mNil := tLam("ps", listTy(accTy()), func(proof.Term) proof.Term {
												return tLam("vc", vcTy(), func(proof.Term) proof.Term {
													return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
														return tLam("tm", natTy(), func(proof.Term) proof.Term {
															return tLam("dst", natTy(), func(proof.Term) proof.Term {
																return tLam("src", natTy(), func(proof.Term) proof.Term {
																	return tLam("i", natTy(), func(proof.Term) proof.Term {
																		return tLam("_", tEq(natTy(), tid, mkNat(0)), func(proof.Term) proof.Term {
																			return tLam("ha", tApp(tC("T.AllTid0"), ps), func(ha proof.Term) proof.Term { return ha })
																		})
																	})
																})
															})
														})
													})
												})
											})
											_ = mNil
											mNil2 := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
												return tLam("vc", vcTy(), func(proof.Term) proof.Term {
													return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
														return tLam("tm", natTy(), func(proof.Term) proof.Term {
															return tLam("dst", natTy(), func(proof.Term) proof.Term {
																return tLam("src", natTy(), func(proof.Term) proof.Term {
																	return tLam("i", natTy(), func(proof.Term) proof.Term {
																		return tLam("_", tEq(natTy(), tid, mkNat(0)), func(proof.Term) proof.Term {
																			return tLam("ha", tApp(tC("T.AllTid0"), p0), func(ha proof.Term) proof.Term { return ha })
																		})
																	})
																})
															})
														})
													})
												})
											})
											mCons := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
												return tLam("pOut", listTy(accTy()), func(pOut proof.Term) proof.Term {
													return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
														return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
															return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
																return tLam("dst", natTy(), func(dst proof.Term) proof.Term {
																	return tLam("src", natTy(), func(src proof.Term) proof.Term {
																		return tLam("i", natTy(), func(i proof.Term) proof.Term {
																			return tLam("rem", natTy(), func(rem proof.Term) proof.Term {
																				return tLam("da", natTy(), func(da proof.Term) proof.Term {
																					return tLam("sa", natTy(), func(sa proof.Term) proof.Term {
																						rAcc := mkAcc(tid, sa, tC("CoreGo.AccessKind.read"), tm)
																						wAcc := mkAcc(tid, da, tC("CoreGo.AccessKind.write"), tm)
																						p1 := mkCons(accTy(), rAcc, p0)
																						p2 := mkCons(accTy(), wAcc, p1)
																						return tLam("_", tApps(tC("CoreGo.NatAddEq"), dst, i, da), func(proof.Term) proof.Term {
																							return tLam("_", tApps(tC("CoreGo.NatAddEq"), src, i, sa), func(proof.Term) proof.Term {
																								return tLam("_", tApps(tC("CoreGo.HasRaceEq"), p0, vc, rAcc, mkBool(false)), func(proof.Term) proof.Term {
																									return tLam("_", tApps(tC("CoreGo.HasRaceEq"), p1, vc, wAcc, mkBool(false)), func(proof.Term) proof.Term {
																										return tLam("_", tApps(tC("CoreGo.NoCopySliceRace"), p2, vc, tid, tm, dst, src, tApp(tC("Nat.succ"), i), rem, pOut), func(proof.Term) proof.Term {
																											return tLam("ih", tArr(tEq(natTy(), tid, mkNat(0)), tArr(tApp(tC("T.AllTid0"), p2), tApp(tC("T.AllTid0"), pOut))), func(ih proof.Term) proof.Term {
																												return tLam("ht", tEq(natTy(), tid, mkNat(0)), func(ht proof.Term) proof.Term {
																													return tLam("ha", tApp(tC("T.AllTid0"), p0), func(ha proof.Term) proof.Term {
																														ha1 := tAndI(tEq(natTy(), tid, mkNat(0)), tApp(tC("T.AllTid0"), p0), ht, ha)
																														ha2 := tAndI(tEq(natTy(), tid, mkNat(0)), tApp(tC("T.AllTid0"), p1), ht, ha1)
																														return tApps(ih, ht, ha2)
																													})
																												})
																											})
																										})
																									})
																								})
																							})
																						})
																					})
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
											return tApps(tC("CoreGo.NoCopySliceRace.rec"), mot, mNil2, mCons, ps, vc, mkNat(0), tm, dst, src, i, rem, ps2, h, tRefl(natTy(), mkNat(0)))
										})
									})
								})
							})
						})
					})
				})
			})
		}))

	// Construct NoCopySliceRace witness for any AllTid0 ps
	e.def("T.mk_noCopy_allTid0",
		tPi("rem", natTy(), func(rem proof.Term) proof.Term {
			return tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
					return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
						return tPi("dst", natTy(), func(dst proof.Term) proof.Term {
							return tPi("src", natTy(), func(src proof.Term) proof.Term {
								return tPi("i", natTy(), func(i proof.Term) proof.Term {
									return tArr(tApp(tC("T.AllTid0"), ps),
										tEx(listTy(accTy()), tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
											return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, rem, ps2)
										})))
								})
							})
						})
					})
				})
			})
		}),
		tLam("rem", natTy(), func(rem proof.Term) proof.Term {
			return tApps(tC("Nat.rec", tL0),
				tLam("r", natTy(), func(r proof.Term) proof.Term {
					return tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
						return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
							return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
								return tPi("dst", natTy(), func(dst proof.Term) proof.Term {
									return tPi("src", natTy(), func(src proof.Term) proof.Term {
										return tPi("i", natTy(), func(i proof.Term) proof.Term {
											return tArr(tApp(tC("T.AllTid0"), ps),
												tEx(listTy(accTy()), tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
													return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, r, ps2)
												})))
										})
									})
								})
							})
						})
					})
				}),
				tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
							return tLam("dst", natTy(), func(dst proof.Term) proof.Term {
								return tLam("src", natTy(), func(src proof.Term) proof.Term {
									return tLam("i", natTy(), func(i proof.Term) proof.Term {
										return tLam("_", tApp(tC("T.AllTid0"), ps), func(proof.Term) proof.Term {
											return tExI(listTy(accTy()),
												tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
													return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, mkNat(0), ps2)
												}),
												ps, tApps(tC("CoreGo.NoCopySliceRace.nil"), ps, vc, mkNat(0), tm, dst, src, i))
										})
									})
								})
							})
						})
					})
				}),
				tLam("k", natTy(), func(k proof.Term) proof.Term {
					ihTy := tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
						return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
							return tPi("tm", natTy(), func(tm proof.Term) proof.Term {
								return tPi("dst", natTy(), func(dst proof.Term) proof.Term {
									return tPi("src", natTy(), func(src proof.Term) proof.Term {
										return tPi("i", natTy(), func(i proof.Term) proof.Term {
											return tArr(tApp(tC("T.AllTid0"), ps),
												tEx(listTy(accTy()), tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
													return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, k, ps2)
												})))
										})
									})
								})
							})
						})
					})
					return tLam("ih", ihTy, func(ih proof.Term) proof.Term {
						return tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
							return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
								return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
									return tLam("dst", natTy(), func(dst proof.Term) proof.Term {
										return tLam("src", natTy(), func(src proof.Term) proof.Term {
											return tLam("i", natTy(), func(i proof.Term) proof.Term {
												return tLam("ha", tApp(tC("T.AllTid0"), ps), func(ha proof.Term) proof.Term {
													da := tApps(tC("Nat.add"), dst, i)
													sa := tApps(tC("Nat.add"), src, i)
													rAcc := mkAcc(mkNat(0), sa, tC("CoreGo.AccessKind.read"), tm)
													wAcc := mkAcc(mkNat(0), da, tC("CoreGo.AccessKind.write"), tm)
													p1 := mkCons(accTy(), rAcc, ps)
													p2 := mkCons(accTy(), wAcc, p1)
													ha1 := tAndI(tEq(natTy(), mkNat(0), mkNat(0)), tApp(tC("T.AllTid0"), ps), tRefl(natTy(), mkNat(0)), ha)
													ha2 := tAndI(tEq(natTy(), mkNat(0), mkNat(0)), tApp(tC("T.AllTid0"), p1), tRefl(natTy(), mkNat(0)), ha1)
													hr1 := tApps(tC("T.mk_hasRace_false_allTid0"), ps, vc, sa, tC("CoreGo.AccessKind.read"), tm, ha)
													hr2 := tApps(tC("T.mk_hasRace_false_allTid0"), p1, vc, da, tC("CoreGo.AccessKind.write"), tm, ha1)
													goal := tEx(listTy(accTy()), tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
														return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, tApp(tC("Nat.succ"), k), ps2)
													}))
													pred := tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
														return tApps(tC("CoreGo.NoCopySliceRace"), p2, vc, mkNat(0), tm, dst, src, tApp(tC("Nat.succ"), i), k, ps2)
													})
													return tExRec(listTy(accTy()), pred, goal,
														tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
															return tLam("hrest", tApps(tC("CoreGo.NoCopySliceRace"), p2, vc, mkNat(0), tm, dst, src, tApp(tC("Nat.succ"), i), k, ps2), func(hrest proof.Term) proof.Term {
																w := tApps(tC("CoreGo.NoCopySliceRace.cons"),
																	ps, ps2, vc, mkNat(0), tm, dst, src, i, k, da, sa,
																	tApps(tC("CoreGo.NatAddEq.mk"), dst, i),
																	tApps(tC("CoreGo.NatAddEq.mk"), src, i),
																	hr1, hr2, hrest)
																return tExI(listTy(accTy()),
																	tLam("po", listTy(accTy()), func(po proof.Term) proof.Term {
																		return tApps(tC("CoreGo.NoCopySliceRace"), ps, vc, mkNat(0), tm, dst, src, i, tApp(tC("Nat.succ"), k), po)
																	}), ps2, w)
															})
														}),
														tApps(ih, p2, vc, tm, dst, src, tApp(tC("Nat.succ"), i), ha2))
												})
											})
										})
									})
								})
							})
						})
					})
				}), rem)
		}))

	// NoGlobExpr / NoGlobList + race exclusion/identity
	e.def("T.NoGlobExpr", tArr(exprTy(), tProp),
		tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
			return tExprRec0(tLam("_", exprTy(), func(proof.Term) proof.Term { return tProp }), tFalse(),
				map[int]func(args, ihs []proof.Term) proof.Term{
					1:  func(_, _ []proof.Term) proof.Term { return tTrue() },                    // ident
					3:  func(_, _ []proof.Term) proof.Term { return tTrue() },                    // lit
					4:  func(_, _ []proof.Term) proof.Term { return tTrue() },                    // nil
					5:  func(_, ihs []proof.Term) proof.Term { return tAnd(ihs[0], ihs[1]) },     // binary
					6:  func(_, ihs []proof.Term) proof.Term { return ihs[0] },                   // unary
					10: func(_, ihs []proof.Term) proof.Term { return ihs[0] },                   // conv
					12: func(_, _ []proof.Term) proof.Term { return tTrue() },
					11: func(_, _ []proof.Term) proof.Term { return tTrue() },
					13: func(_, _ []proof.Term) proof.Term { return tTrue() },
					14: func(_, _ []proof.Term) proof.Term { return tTrue() },                    // closure
				}, ex)
		}))
	e.def("T.NoGlobList", tArr(listTy(exprTy()), tProp),
		tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
			return tApps(tC("List.rec", tL1), exprTy(),
				tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				tTrue(),
				tLam("x", exprTy(), func(x proof.Term) proof.Term {
					return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term {
						return tLam("ih", tProp, func(ih proof.Term) proof.Term {
							return tAnd(tApp(tC("T.NoGlobExpr"), x), ih)
						})
					})
				}), es)
		}))

	e.def("T.noHasExprRace_noglob",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("tid", natTy(), func(tid proof.Term) proof.Term {
					return tPi("ex", exprTy(), func(ex proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), ps, vc, tid, ex),
							tArr(tApp(tC("T.NoGlobExpr"), ex), tFalse()))
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
					return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), ps, vc, tid, ex), func(hr proof.Term) proof.Term {
							mot := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), ps, vc, tid, ex), func(proof.Term) proof.Term {
												return tArr(tApp(tC("T.NoGlobExpr"), ex), tFalse())
											})
										})
									})
								})
							})
							mGlob := tLam("ps", listTy(accTy()), func(proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("addr", natTy(), func(addr proof.Term) proof.Term {
											return tLam("ty", tyTy(), func(proof.Term) proof.Term {
												return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc, tid, tm), func(proof.Term) proof.Term {
														return tLam("_", mkRaceW7(ps, vc, tid, addr, tC("CoreGo.AccessKind.read"), tm, mkBool(true)), func(proof.Term) proof.Term {
															return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf })
														})
													})
												})
											})
										})
									})
								})
							})
							_ = mGlob
							mGlob2 := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("addr", natTy(), func(addr proof.Term) proof.Term {
											return tLam("ty", tyTy(), func(proof.Term) proof.Term {
												return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc, tid, tm), func(proof.Term) proof.Term {
														return tLam("_", mkRaceW7(p0, vc, tid, addr, tC("CoreGo.AccessKind.read"), tm, mkBool(true)), func(proof.Term) proof.Term {
															return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf })
														})
													})
												})
											})
										})
									})
								})
							})
							mConv := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("ty", tyTy(), func(proof.Term) proof.Term {
											return tLam("x", exprTy(), func(x proof.Term) proof.Term {
												return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc, tid, x), func(proof.Term) proof.Term {
													return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), x), tFalse()), func(ih proof.Term) proof.Term { return ih })
												})
											})
										})
									})
								})
							})
							mBinL := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("op", bopTy(), func(proof.Term) proof.Term {
											return tLam("l", exprTy(), func(l proof.Term) proof.Term {
												return tLam("r", exprTy(), func(r proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc, tid, l), func(proof.Term) proof.Term {
														return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), l), tFalse()), func(ih proof.Term) proof.Term {
															return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r)), func(ng proof.Term) proof.Term {
																return tApp(ih, tAndL(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r), ng))
															})
														})
													})
												})
											})
										})
									})
								})
							})
							mBinR := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("op", bopTy(), func(proof.Term) proof.Term {
											return tLam("l", exprTy(), func(l proof.Term) proof.Term {
												return tLam("r", exprTy(), func(r proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc, tid, r), func(proof.Term) proof.Term {
														return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), r), tFalse()), func(ih proof.Term) proof.Term {
															return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r)), func(ng proof.Term) proof.Term {
																return tApp(ih, tAndR(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r), ng))
															})
														})
													})
												})
											})
										})
									})
								})
							})
							mUn := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("op", uopTy(), func(proof.Term) proof.Term {
											return tLam("x", exprTy(), func(x proof.Term) proof.Term {
												return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc, tid, x), func(proof.Term) proof.Term {
													return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), x), tFalse()), func(ih proof.Term) proof.Term { return ih })
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.HasExprGlobalRace.rec"), mot, mGlob2, mConv, mBinL, mBinR, mUn, ps, vc, tid, ex, hr)
						})
					})
				})
			})
		}))

	e.def("T.noExprRace_id_noglob",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("tid", natTy(), func(tid proof.Term) proof.Term {
					return tPi("ex", exprTy(), func(ex proof.Term) proof.Term {
						return tPi("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.NoExprGlobalRace"), ps, vc, tid, ex, ps2),
								tArr(tApp(tC("T.NoGlobExpr"), ex), tEq(listTy(accTy()), ps2, ps)))
						})
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
					return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
						return tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
							return tLam("hn", tApps(tC("CoreGo.NoExprGlobalRace"), ps, vc, tid, ex, ps2), func(hn proof.Term) proof.Term {
								mot := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
										return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
											return tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
												return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), p0, vc, tid, ex, p1), func(proof.Term) proof.Term {
														return tArr(tApp(tC("T.NoGlobExpr"), ex), tEq(listTy(accTy()), p1, p0))
													})
												})
											})
										})
									})
								})
								mIdent := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(proof.Term) proof.Term {
										return tLam("tid", natTy(), func(proof.Term) proof.Term {
											return tLam("id", natTy(), func(proof.Term) proof.Term {
												return tLam("ty", tyTy(), func(proof.Term) proof.Term {
													return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(listTy(accTy()), p0) })
												})
											})
										})
									})
								})
								mGlob := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
										return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
											return tLam("addr", natTy(), func(addr proof.Term) proof.Term {
												return tLam("ty", tyTy(), func(proof.Term) proof.Term {
													return tLam("tm", natTy(), func(tm proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.VCGetEq"), vc, tid, tm), func(proof.Term) proof.Term {
															return tLam("_", mkRaceW7(p0, vc, tid, addr, tC("CoreGo.AccessKind.read"), tm, mkBool(false)), func(proof.Term) proof.Term {
																p1 := mkCons(accTy(), mkAcc(tid, addr, tC("CoreGo.AccessKind.read"), tm), p0)
																return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(listTy(accTy()), p1, p0), hf) })
															})
														})
													})
												})
											})
										})
									})
								})
								mLit := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(proof.Term) proof.Term {
										return tLam("tid", natTy(), func(proof.Term) proof.Term {
											return tLam("l", litTy(), func(proof.Term) proof.Term {
												return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(listTy(accTy()), p0) })
											})
										})
									})
								})
								mNil := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(proof.Term) proof.Term {
										return tLam("tid", natTy(), func(proof.Term) proof.Term {
											return tLam("ty", tyTy(), func(proof.Term) proof.Term {
												return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(listTy(accTy()), p0) })
											})
										})
									})
								})
								mClos := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(proof.Term) proof.Term {
										return tLam("tid", natTy(), func(proof.Term) proof.Term {
											return tLam("fid", natTy(), func(proof.Term) proof.Term {
												return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(listTy(accTy()), p0) })
											})
										})
									})
								})
								mConv := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
										return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
											return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
												return tLam("ty", tyTy(), func(proof.Term) proof.Term {
													return tLam("x", exprTy(), func(x proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), p0, vc, tid, x, p1), func(proof.Term) proof.Term {
															return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), x), tEq(listTy(accTy()), p1, p0)), func(ih proof.Term) proof.Term { return ih })
														})
													})
												})
											})
										})
									})
								})
								mBin := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
										return tLam("p2", listTy(accTy()), func(p2 proof.Term) proof.Term {
											return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
												return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
													return tLam("op", bopTy(), func(proof.Term) proof.Term {
														return tLam("l", exprTy(), func(l proof.Term) proof.Term {
															return tLam("r", exprTy(), func(r proof.Term) proof.Term {
																return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), p0, vc, tid, l, p1), func(proof.Term) proof.Term {
																	return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), p1, vc, tid, r, p2), func(proof.Term) proof.Term {
																		return tLam("ihl", tArr(tApp(tC("T.NoGlobExpr"), l), tEq(listTy(accTy()), p1, p0)), func(ihl proof.Term) proof.Term {
																			return tLam("ihr", tArr(tApp(tC("T.NoGlobExpr"), r), tEq(listTy(accTy()), p2, p1)), func(ihr proof.Term) proof.Term {
																				return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r)), func(ng proof.Term) proof.Term {
																					e1 := tApp(ihl, tAndL(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r), ng))
																					e2 := tApp(ihr, tAndR(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r), ng))
																					return tEqTrans(listTy(accTy()), p2, p1, p0, e2, e1)
																				})
																			})
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
									})
								})
								mUn := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
										return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
											return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
												return tLam("op", uopTy(), func(proof.Term) proof.Term {
													return tLam("x", exprTy(), func(x proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.NoExprGlobalRace"), p0, vc, tid, x, p1), func(proof.Term) proof.Term {
															return tLam("ih", tArr(tApp(tC("T.NoGlobExpr"), x), tEq(listTy(accTy()), p1, p0)), func(ih proof.Term) proof.Term { return ih })
														})
													})
												})
											})
										})
									})
								})
								return tApps(tC("CoreGo.NoExprGlobalRace.rec"), mot, mIdent, mGlob, mLit, mNil, mClos, mConv, mBin, mUn, ps, vc, tid, ex, ps2, hn)
							})
						})
					})
				})
			})
		}))

	e.def("T.noHasListRace_noglob",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("tid", natTy(), func(tid proof.Term) proof.Term {
					return tPi("es", listTy(exprTy()), func(es proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.HasExprListGlobalRace"), ps, vc, tid, es),
							tArr(tApp(tC("T.NoGlobList"), es), tFalse()))
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
					return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
						return tLam("hr", tApps(tC("CoreGo.HasExprListGlobalRace"), ps, vc, tid, es), func(hr proof.Term) proof.Term {
							mot := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.HasExprListGlobalRace"), p0, vc, tid, es), func(proof.Term) proof.Term {
												return tArr(tApp(tC("T.NoGlobList"), es), tFalse())
											})
										})
									})
								})
							})
							mHead := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("x", exprTy(), func(x proof.Term) proof.Term {
											return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
												return tLam("hx", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc, tid, x), func(hx proof.Term) proof.Term {
													return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs)), func(ng proof.Term) proof.Term {
														return tApps(tC("T.noHasExprRace_noglob"), p0, vc, tid, x, hx, tAndL(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs), ng))
													})
												})
											})
										})
									})
								})
							})
							mTail := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
								return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
									return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
										return tLam("x", exprTy(), func(x proof.Term) proof.Term {
											return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
												return tLam("_", tApps(tC("CoreGo.HasExprListGlobalRace"), p0, vc, tid, xs), func(proof.Term) proof.Term {
													return tLam("ih", tArr(tApp(tC("T.NoGlobList"), xs), tFalse()), func(ih proof.Term) proof.Term {
														return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs)), func(ng proof.Term) proof.Term {
															return tApp(ih, tAndR(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs), ng))
														})
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.HasExprListGlobalRace.rec"), mot, mHead, mTail, ps, vc, tid, es, hr)
						})
					})
				})
			})
		}))

	e.def("T.noListRace_id_noglob",
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tPi("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tPi("tid", natTy(), func(tid proof.Term) proof.Term {
					return tPi("es", listTy(exprTy()), func(es proof.Term) proof.Term {
						return tPi("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.NoExprListGlobalRace"), ps, vc, tid, es, ps2),
								tArr(tApp(tC("T.NoGlobList"), es), tEq(listTy(accTy()), ps2, ps)))
						})
					})
				})
			})
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
				return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
					return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
						return tLam("ps2", listTy(accTy()), func(ps2 proof.Term) proof.Term {
							return tLam("hn", tApps(tC("CoreGo.NoExprListGlobalRace"), ps, vc, tid, es, ps2), func(hn proof.Term) proof.Term {
								mot := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
										return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
											return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
												return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.NoExprListGlobalRace"), p0, vc, tid, es, p1), func(proof.Term) proof.Term {
														return tArr(tApp(tC("T.NoGlobList"), es), tEq(listTy(accTy()), p1, p0))
													})
												})
											})
										})
									})
								})
								mNil := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("vc", vcTy(), func(proof.Term) proof.Term {
										return tLam("tid", natTy(), func(proof.Term) proof.Term {
											return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(listTy(accTy()), p0) })
										})
									})
								})
								mCons := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
									return tLam("p1", listTy(accTy()), func(p1 proof.Term) proof.Term {
										return tLam("p2", listTy(accTy()), func(p2 proof.Term) proof.Term {
											return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
												return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
													return tLam("x", exprTy(), func(x proof.Term) proof.Term {
														return tLam("xs", listTy(exprTy()), func(xs proof.Term) proof.Term {
															return tLam("hx", tApps(tC("CoreGo.NoExprGlobalRace"), p0, vc, tid, x, p1), func(hx proof.Term) proof.Term {
																return tLam("_", tApps(tC("CoreGo.NoExprListGlobalRace"), p1, vc, tid, xs, p2), func(proof.Term) proof.Term {
																	return tLam("ih", tArr(tApp(tC("T.NoGlobList"), xs), tEq(listTy(accTy()), p2, p1)), func(ih proof.Term) proof.Term {
																		return tLam("ng", tAnd(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs)), func(ng proof.Term) proof.Term {
																			e1 := tApps(tC("T.noExprRace_id_noglob"), p0, vc, tid, x, p1, hx, tAndL(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs), ng))
																			e2 := tApp(ih, tAndR(tApp(tC("T.NoGlobExpr"), x), tApp(tC("T.NoGlobList"), xs), ng))
																			return tEqTrans(listTy(accTy()), p2, p1, p0, e2, e1)
																		})
																	})
																})
															})
														})
													})
												})
											})
										})
									})
								})
								return tApps(tC("CoreGo.NoExprListGlobalRace.rec"), mot, mNil, mCons, ps, vc, tid, es, ps2, hn)
							})
						})
					})
				})
			})
		}))

	// NoGoStmt: true for every Stmt that cannot trigger GoMatch
	e.def("T.NoGoStmt", tArr(stmtTy(), tProp),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			args := []proof.Term{tLam("_", stmtTy(), func(proof.Term) proof.Term { return tProp })}
			for i := 0; i < 37; i++ {
				switch i {
				case 12: // StmtGo
					args = append(args, tStmtBranch(i, tProp, func([]proof.Term) proof.Term { return tFalse() }))
				case 4: // StmtSeq: recurse into left only!
					args = append(args, tLam("_", stmtTy(), func(proof.Term) proof.Term {
						return tLam("_", stmtTy(), func(proof.Term) proof.Term {
							return tLam("ih1", tProp, func(ih1 proof.Term) proof.Term {
								return tLam("_", tProp, func(proof.Term) proof.Term { return ih1 })
							})
						})
					}))
				case 27: // StmtCallRun: recurse into body
					args = append(args, tLam("_", listTy(natTy()), func(proof.Term) proof.Term {
						return tLam("_", stmtTy(), func(proof.Term) proof.Term {
							return tLam("ih", tProp, func(ih proof.Term) proof.Term { return ih })
						})
					}))
				case 28: // StmtForRun: recurse into cur (ih2)
					args = append(args, tLam("_", optTy(exprTy()), func(proof.Term) proof.Term {
						return tLam("_", stmtTy(), func(proof.Term) proof.Term {
							return tLam("_", stmtTy(), func(proof.Term) proof.Term {
								return tLam("_", tProp, func(proof.Term) proof.Term {
									return tLam("ih2", tProp, func(ih2 proof.Term) proof.Term { return ih2 })
								})
							})
						})
					}))
				default:
					args = append(args, tStmtBranch(i, tProp, func([]proof.Term) proof.Term { return tTrue() }))
				}
			}
			args = append(args, s)
			return tApps(tC("CoreGo.Stmt.rec", tL1), args...)
		}))
	e.def("T.noGoMatch",
		tPi("s", stmtTy(), func(s proof.Term) proof.Term {
			return tPi("fid", natTy(), func(fid proof.Term) proof.Term {
				return tPi("es", listTy(exprTy()), func(es proof.Term) proof.Term {
					return tPi("s2", stmtTy(), func(s2 proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.GoMatch"), s, fid, es, s2),
							tArr(tApp(tC("T.NoGoStmt"), s), tFalse()))
					})
				})
			})
		}),
		tLam("s", stmtTy(), func(s proof.Term) proof.Term {
			return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
				return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
					return tLam("s2", stmtTy(), func(s2 proof.Term) proof.Term {
						return tLam("hg", tApps(tC("CoreGo.GoMatch"), s, fid, es, s2), func(hg proof.Term) proof.Term {
							mot := tLam("s", stmtTy(), func(s proof.Term) proof.Term {
								return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
									return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
										return tLam("s2", stmtTy(), func(s2 proof.Term) proof.Term {
											return tLam("_", tApps(tC("CoreGo.GoMatch"), s, fid, es, s2), func(proof.Term) proof.Term {
												return tArr(tApp(tC("T.NoGoStmt"), s), tFalse())
											})
										})
									})
								})
							})
							mStmt := tLam("fid", natTy(), func(proof.Term) proof.Term {
								return tLam("es", listTy(exprTy()), func(proof.Term) proof.Term {
									return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf })
								})
							})
							mSeq := tLam("s1", stmtTy(), func(s1 proof.Term) proof.Term {
								return tLam("s1p", stmtTy(), func(s1p proof.Term) proof.Term {
									return tLam("s2", stmtTy(), func(proof.Term) proof.Term {
										return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
											return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
												return tLam("_", tApps(tC("CoreGo.GoMatch"), s1, fid, es, s1p), func(proof.Term) proof.Term {
													return tLam("ih", tArr(tApp(tC("T.NoGoStmt"), s1), tFalse()), func(ih proof.Term) proof.Term { return ih })
												})
											})
										})
									})
								})
							})
							mCall := tLam("ds", listTy(natTy()), func(proof.Term) proof.Term {
								return tLam("b", stmtTy(), func(b proof.Term) proof.Term {
									return tLam("bp", stmtTy(), func(bp proof.Term) proof.Term {
										return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
											return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
												return tLam("_", tApps(tC("CoreGo.GoMatch"), b, fid, es, bp), func(proof.Term) proof.Term {
													return tLam("ih", tArr(tApp(tC("T.NoGoStmt"), b), tFalse()), func(ih proof.Term) proof.Term { return ih })
												})
											})
										})
									})
								})
							})
							mFor := tLam("c", optTy(exprTy()), func(proof.Term) proof.Term {
								return tLam("b", stmtTy(), func(proof.Term) proof.Term {
									return tLam("cur", stmtTy(), func(cur proof.Term) proof.Term {
										return tLam("curp", stmtTy(), func(curp proof.Term) proof.Term {
											return tLam("fid", natTy(), func(fid proof.Term) proof.Term {
												return tLam("es", listTy(exprTy()), func(es proof.Term) proof.Term {
													return tLam("_", tApps(tC("CoreGo.GoMatch"), cur, fid, es, curp), func(proof.Term) proof.Term {
														return tLam("ih", tArr(tApp(tC("T.NoGoStmt"), cur), tFalse()), func(ih proof.Term) proof.Term { return ih })
													})
												})
											})
										})
									})
								})
							})
							return tApps(tC("CoreGo.GoMatch.rec"), mot, mStmt, mSeq, mCall, mFor, s, fid, es, s2, hg)
						})
					})
				})
			})
		}))
}




// =========================================================================
// Modular combinators + SysStep.rec + Step.rec inversions for tenant
// =========================================================================

func tLocLH(l proof.Term) proof.Term  { return tApp(tC("CoreGo.LocalState.locals"), l) }
func tLocDS(l proof.Term) proof.Term  { return tApp(tC("CoreGo.LocalState.defers"), l) }
func tLocPan(l proof.Term) proof.Term { return tApp(tC("CoreGo.LocalState.panic"), l) }
func tLocVC(l proof.Term) proof.Term  { return tApp(tC("CoreGo.LocalState.vc"), l) }
func tLocFS(l proof.Term) proof.Term  { return tApp(tC("CoreGo.LocalState.frames"), l) }
func tGGH(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.heap"), g) }
func tGMS(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.mutexes"), g) }
func tGCS(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.chans"), g) }
func tGAV(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.atomicVC"), g) }
func tGPS(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.pending"), g) }
func tGNA(g proof.Term) proof.Term    { return tApp(tC("CoreGo.GlobalState.nextAddr"), g) }
func tGObs(g proof.Term) proof.Term   { return tApp(tC("CoreGo.GlobalState.obs"), g) }

func tPis(bs []tBnd, body func(v func(string) proof.Term) proof.Term) proof.Term {
	env := make(map[string]proof.Term, len(bs))
	var goFn func(i int) proof.Term
	goFn = func(i int) proof.Term {
		if i == len(bs) {
			return body(func(n string) proof.Term { return env[n] })
		}
		return tPi(bs[i].n, bs[i].ty, func(x proof.Term) proof.Term {
			env[bs[i].n] = x
			return goFn(i + 1)
		})
	}
	return goFn(0)
}

func tLams(bs []tBnd, body func(v func(string) proof.Term) proof.Term) proof.Term {
	env := make(map[string]proof.Term, len(bs))
	var goFn func(i int) proof.Term
	goFn = func(i int) proof.Term {
		if i == len(bs) {
			return body(func(n string) proof.Term { return env[n] })
		}
		return tLam(bs[i].n, bs[i].ty, func(x proof.Term) proof.Term {
			env[bs[i].n] = x
			return goFn(i + 1)
		})
	}
	return goFn(0)
}

func tArrows(ps []proof.Term, concl proof.Term) proof.Term {
	out := concl
	for i := len(ps) - 1; i >= 0; i-- {
		out = tArr(ps[i], out)
	}
	return out
}

func tLamPrems(ps []proof.Term, body func(h []proof.Term) proof.Term) proof.Term {
	hs := make([]proof.Term, len(ps))
	var goFn func(i int) proof.Term
	goFn = func(i int) proof.Term {
		if i == len(ps) {
			return body(hs)
		}
		return tLam("_h", ps[i], func(x proof.Term) proof.Term {
			hs[i] = x
			return goFn(i + 1)
		})
	}
	return goFn(0)
}

func (e *tEnv) defInv(name string, bs []tBnd, prems func(v func(string) proof.Term) []proof.Term, goal func(v func(string) proof.Term) proof.Term, body func(v func(string) proof.Term, h []proof.Term) proof.Term) {
	switch name {
	case "T.inv_for_true", "T.inv_for_false", "T.inv_assert_true",
		"T.inv_forRun_skip", "T.inv_len_ok", "T.inv_copy_ok", "T.det_forRun_lift":
		return
	}
	ty := tPis(bs, func(v func(string) proof.Term) proof.Term {
		return tArrows(prems(v), goal(v))
	})
	val := tLams(bs, func(v func(string) proof.Term) proof.Term {
		return tLamPrems(prems(v), func(h []proof.Term) proof.Term { return body(v, h) })
	})
	e.def(name, ty, val)
}

func tEqSubst(ty, a, b proof.Term, pred func(proof.Term) proof.Term, pa, hab proof.Term) proof.Term {
	return tEqRec(ty, a, tLam("x", ty, func(x proof.Term) proof.Term {
		return tLam("_", tEq(ty, a, x), func(proof.Term) proof.Term { return pred(x) })
	}), pa, b, hab)
}

func tStepMotStmt(tag int, body func(p, tid proof.Term, sa []proof.Term, l, g, c2 proof.Term) proof.Term) proof.Term {
	return tLam("p", progTy(), func(p proof.Term) proof.Term {
		return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
			return tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("_", mkStep(p, tid, c1, c2), func(proof.Term) proof.Term {
						return tCfgMatchRunProp(tTrue(), func(s, l, g proof.Term) proof.Term {
							return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								tag: func(sa []proof.Term) proof.Term { return body(p, tid, sa, l, g, c2) },
							}, s)
						}, c1)
					})
				})
			})
		})
	})
}

func tLocUnpack(l proof.Term, fn func(lh, ds, pan, vc, fs proof.Term) proof.Term) proof.Term {
	return tApps(tC("CoreGo.LocalState.rec", tL1),
		tLam("_", locTy(), func(proof.Term) proof.Term { return tProp }),
		tLam("lh", heapTy(), func(lh proof.Term) proof.Term {
			return tLam("ds", listTy(defTy()), func(ds proof.Term) proof.Term {
				return tLam("pan", panTy(), func(pan proof.Term) proof.Term {
					return tLam("vc", vcTy(), func(vc proof.Term) proof.Term {
						return tLam("fs", listTy(frTy()), func(fs proof.Term) proof.Term {
							return fn(lh, ds, pan, vc, fs)
						})
					})
				})
			})
		}), l)
}

func tLocEq(lh1, lh2, ds, pan, vc1, vc2, fs, hl, hv proof.Term) proof.Term {
	return tApps(tC("T.loc_eq"), lh1, lh2, ds, pan, vc1, vc2, fs, hl, hv)
}

func tRunEq(s, l1, l2, g1, g2, hl, hg proof.Term) proof.Term {
	return tApps(tC("T.run_eq"), s, l1, l2, g1, g2, hl, hg)
}

func tEqCongGField(gh, ms, cs, av, ps1, ps2, na1, na2, obs1, obs2, hps, hna, hobs proof.Term) proof.Term {
	g0 := mkG(gh, ms, cs, av, ps1, na1, obs1)
	g1 := mkG(gh, ms, cs, av, ps2, na1, obs1)
	g2 := mkG(gh, ms, cs, av, ps2, na2, obs1)
	g3 := mkG(gh, ms, cs, av, ps2, na2, obs2)
	s1 := tCong(listTy(accTy()), gTy(), tLam("p", listTy(accTy()), func(p proof.Term) proof.Term { return mkG(gh, ms, cs, av, p, na1, obs1) }), ps1, ps2, hps)
	s2 := tCong(natTy(), gTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return mkG(gh, ms, cs, av, ps2, n, obs1) }), na1, na2, hna)
	s3 := tCong(listTy(valTy()), gTy(), tLam("o", listTy(valTy()), func(o proof.Term) proof.Term { return mkG(gh, ms, cs, av, ps2, na2, o) }), obs1, obs2, hobs)
	return tEqTrans(gTy(), g0, g1, g3, s1, tEqTrans(gTy(), g1, g2, g3, s2, s3))
}

func tEvalEqToFn(lh, gh, ex, r, h proof.Term) proof.Term {
	return tApps(tC("T.evalEq_sound"), lh, gh, ex, r, h)
}
func tEvalListEqToFn(lh, gh, es, r, h proof.Term) proof.Term {
	return tApps(tC("T.evalListEq_sound"), lh, gh, es, r, h)
}
func tVCTickToFn(vc, tid, vcp, h proof.Term) proof.Term {
	return tApps(tC("T.vcTickEq_sound"), vc, tid, vcp, h)
}
func tVCGetToFn(vc, tid, tm, h proof.Term) proof.Term {
	return tApps(tC("T.vcGetEq_sound"), vc, tid, tm, h)
}
func tHeapLookupToFn(hp, a, r, h proof.Term) proof.Term {
	return tApps(tC("T.heapLookupEq_sound"), hp, a, r, h)
}
func tHeapWriteToFn(hp, a, v, hp2, h proof.Term) proof.Term {
	return tApps(tC("T.heapWriteEq_sound"), hp, a, v, hp2, h)
}
func tNatAddToFn(a, b, r, h proof.Term) proof.Term {
	return tApps(tC("T.natAddEq_sound"), a, b, r, h)
}
func tNatMinToFn(a, b, r, h proof.Term) proof.Term {
	return tApps(tC("T.natMinEq_sound"), a, b, r, h)
}
func tBVToNatToFn(bv, r, h proof.Term) proof.Term {
	return tApps(tC("T.bvToNatEq_sound"), bv, r, h)
}
func tZeroValToFn(ty, v, h proof.Term) proof.Term {
	return tApps(tC("T.zeroValEq_sound"), ty, v, h)
}
func tFuncLookupToFn(p, fid, r, h proof.Term) proof.Term {
	return tApps(tC("T.funcLookupEq_sound"), p, fid, r, h)
}
func tBindParamsToFn(base, ps, vs, out, h proof.Term) proof.Term {
	return tApps(tC("T.bindParamsEq_sound"), base, ps, vs, out, h)
}
func tInitSliceToFn(gh, base, n, zv, gh2, h proof.Term) proof.Term {
	return tApps(tC("T.initSliceHeapEq_sound"), gh, base, n, zv, gh2, h)
}
func tCopySliceToFn(gh, db, sb, n, gh2, h proof.Term) proof.Term {
	return tApps(tC("T.copySliceHeapEq_sound"), gh, db, sb, n, gh2, h)
}
func tMutexLookupToFn(ms, a, r, h proof.Term) proof.Term {
	return tApps(tC("T.mutexLookupEq_sound"), ms, a, r, h)
}
func tMutexWriteToFn(ms, a, v, ms2, h proof.Term) proof.Term {
	return tApps(tC("T.mutexWriteEq_sound"), ms, a, v, ms2, h)
}
func tVCJoinToFn(a, b, r, h proof.Term) proof.Term {
	return tApps(tC("T.vcJoinEq_sound"), a, b, r, h)
}
func tVCMapGetToFn(m, a, r, h proof.Term) proof.Term {
	return tApps(tC("T.vcMapGetEq_sound"), m, a, r, h)
}
func tVCMapSetToFn(m, a, v, m2, h proof.Term) proof.Term {
	return tApps(tC("T.vcMapSetEq_sound"), m, a, v, m2, h)
}
func tEvalBinOpToFn(op, v1, v2, r, h proof.Term) proof.Term {
	return tApps(tC("T.evalBinOpEq_sound"), op, v1, v2, r, h)
}

func tBuildSysStepRec(motive proof.Term, handlers map[int]func(v func(string) proof.Term, prems []proof.Term) proof.Term, p, c1, c2, hSys proof.Term) proof.Term {
	mk := func(idx int, binders []tBnd, build func(v func(string) proof.Term) []proof.Term) proof.Term {
		return tLams(binders, func(v func(string) proof.Term) proof.Term {
			ps := build(v)
			return tLamPrems(ps, func(h []proof.Term) proof.Term {
				if fn, ok := handlers[idx]; ok {
					return fn(v, h)
				}
				return tTrueIntro()
			})
		})
	}
	ths := listTy(thTy())
	split := func(b, th, a proof.Term) proof.Term {
		return tApps(tC("List.append"), thTy(), b, mkCons(thTy(), th, a))
	}
	minors := []proof.Term{
		mk(0, []tBnd{{"p", progTy()}, {"before", ths}, {"after", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}, {"gp", gTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), mkRunCfg(v("sp"), v("lp"), v("gp")))}
			}),
		mk(1, []tBnd{{"p", progTy()}, {"before", ths}, {"after", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub"))}
			}),
		mk(2, []tBnd{
			{"p", progTy()}, {"t1", natTy()}, {"s1", stmtTy()}, {"s1p", stmtTy()}, {"chE1", exprTy()}, {"vE", exprTy()},
			{"lh1", heapTy()}, {"ds1", listTy(defTy())}, {"pan1", panTy()}, {"vc1", vcTy()}, {"fs1", listTy(frTy())},
			{"t2", natTy()}, {"s2", stmtTy()}, {"s2p", stmtTy()}, {"chE2", exprTy()}, {"dst", natTy()},
			{"lh2", heapTy()}, {"lh2p", heapTy()}, {"ds2", listTy(defTy())}, {"pan2", panTy()}, {"vc2", vcTy()}, {"fs2", listTy(frTy())},
			{"addr", natTy()}, {"val", valTy()}, {"closeVC", vcTy()}, {"rest", ths}, {"g", gTy()},
			{"vc1t", vcTy()}, {"vc2t", vcTy()}, {"syncVC", vcTy()},
		}, func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.SendMatch"), v("s1"), v("chE1"), v("vE"), v("s1p")),
				tApps(tC("CoreGo.RecvMatch"), v("s2"), v("chE2"), v("dst"), v("s2p")),
				tApps(tC("CoreGo.NotTidEq"), v("t1"), v("t2"), mkBool(true)),
				mkEvalW(v("lh1"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("chE1"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
				mkEvalW(v("lh2"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("chE2"), mkSome(valTy(), tApp(tC("CoreGo.Val.chan"), v("addr")))),
				mkEvalW(v("lh1"), tApp(tC("CoreGo.GlobalState.heap"), v("g")), v("vE"), mkSome(valTy(), v("val"))),
				tApps(tC("CoreGo.ChanLookupEq"), tApp(tC("CoreGo.GlobalState.chans"), v("g")), v("addr"), mkSome(chTy(), tApps(tC("CoreGo.ChanState.mk"), tC("Nat.zero"), mkBool(false), mkNil(chEntryTy()), v("closeVC")))),
				tApps(tC("CoreGo.HeapWriteEq"), v("lh2"), v("dst"), v("val"), v("lh2p")),
				tApps(tC("CoreGo.VCTickEq"), v("vc1"), v("t1"), v("vc1t")),
				tApps(tC("CoreGo.VCTickEq"), v("vc2"), v("t2"), v("vc2t")),
				tApps(tC("CoreGo.VCJoinEq"), v("vc1t"), v("vc2t"), v("syncVC")),
			}
		}),
		mk(3, []tBnd{
			{"p", progTy()}, {"before", ths}, {"after", ths},
			{"tid", natTy()}, {"newTid", natTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())},
			{"fn", funcTy()}, {"newH", heapTy()},
			{"s", stmtTy()}, {"sp", stmtTy()},
			{"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"vcp", vcTy()}, {"childVC", vcTy()}, {"fs", listTy(frTy())},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"ps", listTy(accTy())}, {"psp", listTy(accTy())}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(v func(string) proof.Term) []proof.Term {
			parent := mkTh(v("tid"), v("s"), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")))
			allBefore := split(v("before"), parent, v("after"))
			return []proof.Term{
				tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
				tApps(tC("CoreGo.FuncLookupEq"), v("p"), v("funcId"), mkSome(funcTy(), v("fn"))),
				mkEvalLW(v("lh"), v("gh"), v("argEs"), mkSome(listTy(valTy()), v("argVs"))),
				tApps(tC("CoreGo.TidInEq"), v("newTid"), allBefore, mkBool(false)),
				tApps(tC("CoreGo.BindParamsEq"), mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), v("newH")),
				tApps(tC("CoreGo.VCTickEq"), v("vc"), v("tid"), v("vcp")),
				tApps(tC("CoreGo.NoExprListGlobalRace"), v("ps"), v("vcp"), v("tid"), v("argEs"), v("psp")),
				tApps(tC("CoreGo.VCTickEq"), v("vcp"), v("newTid"), v("childVC")),
			}
		}),
		mk(4, []tBnd{
			{"p", progTy()}, {"before", ths}, {"after", ths},
			{"tid", natTy()}, {"s", stmtTy()}, {"sp", stmtTy()}, {"funcId", natTy()}, {"argEs", listTy(exprTy())},
			{"l", locTy()}, {"g", gTy()},
		}, func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.GoMatch"), v("s"), v("funcId"), v("argEs"), v("sp")),
				tApps(tC("CoreGo.HasExprListGlobalRace"), tApp(tC("CoreGo.GlobalState.pending"), v("g")), tApp(tC("CoreGo.LocalState.vc"), v("l")), v("tid"), v("argEs")),
			}
		}),
		mk(5, []tBnd{{"p", progTy()}, {"before", ths}, {"after", ths}, {"tid", natTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}}, func(func(string) proof.Term) []proof.Term { return nil }),
		mk(6, []tBnd{{"p", progTy()}, {"before", ths}, {"after", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"rv", valTy()}, {"g", gTy()}, {"gp", gTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")))}
			}),
		mk(7, []tBnd{{"p", progTy()}, {"before", ths}, {"after", ths}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"pv", valTy()}, {"g", gTy()}, {"gp", gTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")))}
			}),
		mk(8, []tBnd{{"p", progTy()}, {"g", gTy()}}, func(func(string) proof.Term) []proof.Term { return nil }),
	}
	args := []proof.Term{motive}
	args = append(args, minors...)
	args = append(args, p, c1, c2, hSys)
	return tApps(tC("CoreGo.SysStep.rec"), args...)
}

func tStmtCases(s proof.Term, motFn func(x proof.Term) proof.Term, brFn func(idx int, sExpr proof.Term, args []proof.Term) proof.Term, args ...proof.Term) proof.Term {
	mot := tLam("x", stmtTy(), motFn)
	ctorNames := []string{
		"CoreGo.Stmt.skip", "CoreGo.Stmt.decl", "CoreGo.Stmt.assign", "CoreGo.Stmt.expr",
		"CoreGo.Stmt.seq", "CoreGo.Stmt.if", "CoreGo.Stmt.for", "CoreGo.Stmt.select",
		"CoreGo.Stmt.return", "CoreGo.Stmt.returnRun", "CoreGo.Stmt.send", "CoreGo.Stmt.close",
		"CoreGo.Stmt.go", "CoreGo.Stmt.defer", "CoreGo.Stmt.panic", "CoreGo.Stmt.panicRun",
		"CoreGo.Stmt.lock", "CoreGo.Stmt.unlock", "CoreGo.Stmt.atomicStore", "CoreGo.Stmt.atomicLoad",
		"CoreGo.Stmt.atomicAdd", "CoreGo.Stmt.atomicCAS", "CoreGo.Stmt.label", "CoreGo.Stmt.branch",
		"CoreGo.Stmt.assert", "CoreGo.Stmt.observe", "CoreGo.Stmt.call", "CoreGo.Stmt.callRun",
		"CoreGo.Stmt.forRun", "CoreGo.Stmt.recvOk", "CoreGo.Stmt.allocStruct", "CoreGo.Stmt.initMutex",
		"CoreGo.Stmt.makeSlice", "CoreGo.Stmt.len", "CoreGo.Stmt.copy", "CoreGo.Stmt.atomicLoadPtr",
		"CoreGo.Stmt.atomicAddPtr",
	}
	recArgs := []proof.Term{mot}
	for i := 0; i < 37; i++ {
		idx := i
		codes := tStmtCtorTys[i]
		var recIdx []int
		for j := 0; j < len(codes); j++ {
			if codes[j] == 's' {
				recIdx = append(recIdx, j)
			}
		}
		var wrap func(j int, vs []proof.Term) proof.Term
		wrap = func(j int, vs []proof.Term) proof.Term {
			if j == len(codes) {
				var ihw func(k int) proof.Term
				ihw = func(k int) proof.Term {
					if k == len(recIdx) {
						sExpr := tC(ctorNames[idx])
						if len(vs) > 0 {
							sExpr = tApps(sExpr, vs...)
						}
						return brFn(idx, sExpr, vs)
					}
					return tLam("_ih", motFn(vs[recIdx[k]]), func(proof.Term) proof.Term { return ihw(k + 1) })
				}
				return ihw(0)
			}
			return tLam("_", tCodeTy[codes[j]](), func(x proof.Term) proof.Term { return wrap(j+1, append(vs, x)) })
		}
		recArgs = append(recArgs, wrap(0, nil))
	}
	recArgs = append(recArgs, s)
	recArgs = append(recArgs, args...)
	return tApps(tC("CoreGo.Stmt.rec", tL0), recArgs...)
}

func (e *tEnv) buildTenantInvsAndSys() {
	// ---- 1. Config / Option / Val / List discriminators ----
	e.defInv("T.cfg_run_not_ub",
		[]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub"))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tC("CoreGo.Config.ub"),
				func(c proof.Term) proof.Term { return tCfgMatchRunProp(tFalse(), func(_, _, _ proof.Term) proof.Term { return tTrue() }, c) },
				tTrueIntro(), h[0])
		})
	e.defInv("T.cfg_run_not_ret",
		[]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"rv", valTy()}, {"gp", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")),
				func(c proof.Term) proof.Term { return tCfgMatchRunProp(tFalse(), func(_, _, _ proof.Term) proof.Term { return tTrue() }, c) },
				tTrueIntro(), h[0])
		})
	e.defInv("T.cfg_run_not_pan",
		[]tBnd{{"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"pv", valTy()}, {"gp", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(cfgTy(), mkRunCfg(v("s"), v("l"), v("g")), tApps(tC("CoreGo.Config.panicked"), v("pv"), v("gp")),
				func(c proof.Term) proof.Term { return tCfgMatchRunProp(tFalse(), func(_, _, _ proof.Term) proof.Term { return tTrue() }, c) },
				tTrueIntro(), h[0])
		})
	e.defInv("T.cfg_ret_not_ub",
		[]tBnd{{"rv", valTy()}, {"gp", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")), tC("CoreGo.Config.ub"))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(cfgTy(), tApps(tC("CoreGo.Config.returned"), v("rv"), v("gp")), tC("CoreGo.Config.ub"),
				func(c proof.Term) proof.Term {
					return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return tProp }),
						tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }) }),
						tFalse(),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }),
						tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }) }), c)
				}, tTrueIntro(), h[0])
		})
	e.defInv("T.cfg_run_inj",
		[]tBnd{{"s1", stmtTy()}, {"s2", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(cfgTy(), mkRunCfg(v("s1"), v("l1"), v("g1")), mkRunCfg(v("s2"), v("l2"), v("g2")))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tAnd(tEq(stmtTy(), v("s1"), v("s2")), tAnd(tEq(locTy(), v("l1"), v("l2")), tEq(gTy(), v("g1"), v("g2"))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			sFn := tLam("c", cfgTy(), func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return stmtTy() }),
					tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return s }) }) }),
					v("s1"),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("s1") }) }),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("s1") }) }), c)
			})
			lFn := tLam("c", cfgTy(), func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return locTy() }),
					tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("l", locTy(), func(l proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return l }) }) }),
					v("l1"),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("l1") }) }),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("l1") }) }), c)
			})
			gFn := tLam("c", cfgTy(), func(c proof.Term) proof.Term {
				return tApps(tC("CoreGo.Config.rec", tL1), tLam("_", cfgTy(), func(proof.Term) proof.Term { return gTy() }),
					tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return g }) }) }),
					v("g1"),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("g1") }) }),
					tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return v("g1") }) }), c)
			})
			c1 := mkRunCfg(v("s1"), v("l1"), v("g1"))
			c2 := mkRunCfg(v("s2"), v("l2"), v("g2"))
			return tAndI(tEq(stmtTy(), v("s1"), v("s2")), tAnd(tEq(locTy(), v("l1"), v("l2")), tEq(gTy(), v("g1"), v("g2"))),
				tCong(cfgTy(), stmtTy(), sFn, c1, c2, h[0]),
				tAndI(tEq(locTy(), v("l1"), v("l2")), tEq(gTy(), v("g1"), v("g2")),
					tCong(cfgTy(), locTy(), lFn, c1, c2, h[0]),
					tCong(cfgTy(), gTy(), gFn, c1, c2, h[0])))
		})
	e.defInv("T.loc_eq",
		[]tBnd{{"lh1", heapTy()}, {"lh2", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc1", vcTy()}, {"vc2", vcTy()}, {"fs", listTy(frTy())}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(heapTy(), v("lh1"), v("lh2")), tEq(vcTy(), v("vc1"), v("vc2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(locTy(), mkLoc(v("lh1"), v("ds"), v("pan"), v("vc1"), v("fs")), mkLoc(v("lh2"), v("ds"), v("pan"), v("vc2"), v("fs")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			s1 := tCong(heapTy(), locTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return mkLoc(x, v("ds"), v("pan"), v("vc1"), v("fs")) }), v("lh1"), v("lh2"), h[0])
			s2 := tCong(vcTy(), locTy(), tLam("c", vcTy(), func(c proof.Term) proof.Term { return mkLoc(v("lh2"), v("ds"), v("pan"), c, v("fs")) }), v("vc1"), v("vc2"), h[1])
			return tEqTrans(locTy(), mkLoc(v("lh1"), v("ds"), v("pan"), v("vc1"), v("fs")), mkLoc(v("lh2"), v("ds"), v("pan"), v("vc1"), v("fs")), mkLoc(v("lh2"), v("ds"), v("pan"), v("vc2"), v("fs")), s1, s2)
		})
	e.defInv("T.run_eq",
		[]tBnd{{"s", stmtTy()}, {"l1", locTy()}, {"l2", locTy()}, {"g1", gTy()}, {"g2", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(locTy(), v("l1"), v("l2")), tEq(gTy(), v("g1"), v("g2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), mkRunCfg(v("s"), v("l1"), v("g1")), mkRunCfg(v("s"), v("l2"), v("g2")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			s1 := tCong(locTy(), cfgTy(), tLam("l", locTy(), func(l proof.Term) proof.Term { return mkRunCfg(v("s"), l, v("g1")) }), v("l1"), v("l2"), h[0])
			s2 := tCong(gTy(), cfgTy(), tLam("g", gTy(), func(g proof.Term) proof.Term { return mkRunCfg(v("s"), v("l2"), g) }), v("g1"), v("g2"), h[1])
			return tEqTrans(cfgTy(), mkRunCfg(v("s"), v("l1"), v("g1")), mkRunCfg(v("s"), v("l2"), v("g1")), mkRunCfg(v("s"), v("l2"), v("g2")), s1, s2)
		})
	e.defInv("T.opt_val_none_ne_some",
		[]tBnd{{"v", valTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), v("v")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tApps(tC("T.opt_val_some_ne_none"), v("v"), tEqSymm(optTy(valTy()), mkNone(valTy()), mkSome(valTy(), v("v")), h[0]))
		})
	e.defInv("T.val_bool_ne_int",
		[]tBnd{{"b", boolTy()}, {"bv", bvTy()}, {"s", boolTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(valTy(), tApp(tC("CoreGo.Val.bool"), v("b")), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(valTy(), tApp(tC("CoreGo.Val.bool"), v("b")), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")),
				func(val proof.Term) proof.Term {
					return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return tProp }),
						tFalse(), tLam("_", boolTy(), func(proof.Term) proof.Term { return tTrue() }),
						tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return tFalse() }) }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
						tFalse(),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return tFalse() }), val)
				}, tTrueIntro(), h[0])
		})
	e.defInv("T.val_ptr_ne_int_r",
		[]tBnd{{"a", natTy()}, {"bv", bvTy()}, {"s", boolTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(valTy(), tApp(tC("CoreGo.Val.ptr"), v("a")), tApps(tC("CoreGo.Val.int"), v("bv"), v("s")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tApps(tC("T.val_ptr_ne_int"), v("a"), v("bv"), v("s"), h[0])
		})
	e.defInv("T.val_nil_ne_ptr",
		[]tBnd{{"a", natTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(valTy(), tC("CoreGo.Val.nil"), tApp(tC("CoreGo.Val.ptr"), v("a")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tApps(tC("T.val_ptr_ne_nil"), v("a"), tEqSymm(valTy(), tC("CoreGo.Val.nil"), tApp(tC("CoreGo.Val.ptr"), v("a")), h[0]))
		})
	e.defInv("T.noHasCopyRace_allTid0",
		[]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApps(tC("CoreGo.HasCopySliceRace"), v("ps"), v("vc"), mkNat(0), v("tm"), v("db"), v("sb"), v("i"), v("rem")),
				tApp(tC("T.AllTid0"), v("ps")),
			}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}},
				func(vv func(string) proof.Term) proof.Term {
					return tLam("_", tApps(tC("CoreGo.HasCopySliceRace"), vv("ps"), vv("vc"), vv("tid"), vv("tm"), vv("db"), vv("sb"), vv("i"), vv("rem")), func(proof.Term) proof.Term {
						return tArr(tEq(natTy(), vv("tid"), mkNat(0)), tArr(tApp(tC("T.AllTid0"), vv("ps")), tFalse()))
					})
				})
			mHeadR := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}, {"sa", natTy()}},
				func(vv func(string) proof.Term) proof.Term {
					rAcc := mkAcc(vv("tid"), vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm"))
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NatAddEq"), vv("sb"), vv("i"), vv("sa")),
						tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), rAcc, mkBool(true)),
						tEq(natTy(), vv("tid"), mkNat(0)),
						tApp(tC("T.AllTid0"), vv("ps")),
					}, func(ph []proof.Term) proof.Term {
						return tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), mkAcc(t, vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm")), mkBool(true)), tFalse())
						}, tLam("hr", tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), rAcc, mkBool(true)), func(hr proof.Term) proof.Term {
							return tFalseRec(tFalse(), tTrueIntro())
						}), ph[2])
					})
				})
			_ = mHeadR
			// Clean direct version rewriting tid=0 into hasRace_allTid0_false:
			mHR := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}, {"sa", natTy()}},
				func(vv func(string) proof.Term) proof.Term {
					rAcc := mkAcc(vv("tid"), vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm"))
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NatAddEq"), vv("sb"), vv("i"), vv("sa")),
						tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), rAcc, mkBool(true)),
						tEq(natTy(), vv("tid"), mkNat(0)),
						tApp(tC("T.AllTid0"), vv("ps")),
					}, func(ph []proof.Term) proof.Term {
						hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
							return tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), mkAcc(t, vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm")), mkBool(true))
						}, ph[1], ph[2])
						return tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), vv("ps"), vv("vc"), vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm"), mkBool(true), ph[3], hr0))
					})
				})
			mHW := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}, {"da", natTy()}, {"sa", natTy()}},
				func(vv func(string) proof.Term) proof.Term {
					rAcc := mkAcc(vv("tid"), vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm"))
					wAcc := mkAcc(vv("tid"), vv("da"), tC("CoreGo.AccessKind.write"), vv("tm"))
					ps1 := mkCons(accTy(), rAcc, vv("ps"))
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NatAddEq"), vv("db"), vv("i"), vv("da")),
						tApps(tC("CoreGo.NatAddEq"), vv("sb"), vv("i"), vv("sa")),
						tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), rAcc, mkBool(false)),
						tApps(tC("CoreGo.HasRaceEq"), ps1, vv("vc"), wAcc, mkBool(true)),
						tEq(natTy(), vv("tid"), mkNat(0)),
						tApp(tC("T.AllTid0"), vv("ps")),
					}, func(ph []proof.Term) proof.Term {
						all1 := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("ps")), ph[4], ph[5])
						hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
							return tApps(tC("CoreGo.HasRaceEq"), ps1, vv("vc"), mkAcc(t, vv("da"), tC("CoreGo.AccessKind.write"), vv("tm")), mkBool(true))
						}, ph[3], ph[4])
						return tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), ps1, vv("vc"), vv("da"), tC("CoreGo.AccessKind.write"), vv("tm"), mkBool(true), all1, hr0))
					})
				})
			mTail := tLams([]tBnd{{"ps", listTy(accTy())}, {"vc", vcTy()}, {"tid", natTy()}, {"tm", natTy()}, {"db", natTy()}, {"sb", natTy()}, {"i", natTy()}, {"rem", natTy()}, {"da", natTy()}, {"sa", natTy()}},
				func(vv func(string) proof.Term) proof.Term {
					rAcc := mkAcc(vv("tid"), vv("sa"), tC("CoreGo.AccessKind.read"), vv("tm"))
					wAcc := mkAcc(vv("tid"), vv("da"), tC("CoreGo.AccessKind.write"), vv("tm"))
					ps1 := mkCons(accTy(), rAcc, vv("ps"))
					ps2 := mkCons(accTy(), wAcc, ps1)
					return tLamPrems([]proof.Term{
						tApps(tC("CoreGo.NatAddEq"), vv("db"), vv("i"), vv("da")),
						tApps(tC("CoreGo.NatAddEq"), vv("sb"), vv("i"), vv("sa")),
						tApps(tC("CoreGo.HasRaceEq"), vv("ps"), vv("vc"), rAcc, mkBool(false)),
						tApps(tC("CoreGo.HasRaceEq"), ps1, vv("vc"), wAcc, mkBool(false)),
						tApps(tC("CoreGo.HasCopySliceRace"), ps2, vv("vc"), vv("tid"), vv("tm"), vv("db"), vv("sb"), tApp(tC("Nat.succ"), vv("i")), vv("rem")),
						tArr(tEq(natTy(), vv("tid"), mkNat(0)), tArr(tApp(tC("T.AllTid0"), ps2), tFalse())),
						tEq(natTy(), vv("tid"), mkNat(0)),
						tApp(tC("T.AllTid0"), vv("ps")),
					}, func(ph []proof.Term) proof.Term {
						all1 := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("ps")), ph[6], ph[7])
						all2 := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), ps1), ph[6], all1)
						return tApps(ph[5], ph[6], all2)
					})
				})
			return tApps(tC("CoreGo.HasCopySliceRace.rec"), mot, mHR, mHW, mTail,
				v("ps"), v("vc"), mkNat(0), v("tm"), v("db"), v("sb"), v("i"), v("rem"), h[0], tRefl(natTy(), mkNat(0)), h[1])
		})

	// ---- 2. T.IsSkip / T.IsRetRun / T.IsPanicRun / T.StepDet ----
	mkStmtTag := func(name string, tag int) {
		e.def(name, tArr(stmtTy(), tProp),
			tLam("s", stmtTy(), func(s proof.Term) proof.Term {
				return tStmtMatchProp(tFalse(), map[int]func([]proof.Term) proof.Term{
					tag: func([]proof.Term) proof.Term { return tTrue() },
				}, s)
			}))
	}
	mkStmtTag("T.IsSkip", 0)
	mkStmtTag("T.IsRetRun", 9)
	mkStmtTag("T.IsPanicRun", 15)

	e.defInv("T.isRetRun_canSeqLeft_false",
		[]tBnd{{"s", stmtTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{tApp(tC("T.IsRetRun"), v("s"))} },
		func(v func(string) proof.Term) proof.Term { return tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), v("s")), mkBool(false)) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tStmtCases(v("s"),
				func(x proof.Term) proof.Term { return tArr(tApp(tC("T.IsRetRun"), x), tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), x), mkBool(false))) },
				func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
					if idx == 9 {
						return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(boolTy(), mkBool(false)) })
					}
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term {
						return tFalseRec(tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), sExpr), mkBool(false)), hf)
					})
				}, h[0])
		})
	e.defInv("T.isSkip_noStep",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tApp(tC("T.IsSkip"), v("s")), mkStep(v("p"), v("tid"), mkRunCfg(v("s"), v("l"), v("g")), v("c2"))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tStmtCases(v("s"),
				func(x proof.Term) proof.Term {
					return tArr(tApp(tC("T.IsSkip"), x), tArr(mkStep(v("p"), v("tid"), mkRunCfg(x, v("l"), v("g")), v("c2")), tFalse()))
				},
				func(idx int, sExpr proof.Term, _ []proof.Term) proof.Term {
					if idx == 0 {
						return tLam("_", tTrue(), func(proof.Term) proof.Term {
							return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2")), func(hs proof.Term) proof.Term {
								return tApps(tC("T.StepInv"), v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"), hs)
							})
						})
					}
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term {
						return tLam("_", mkStep(v("p"), v("tid"), mkRunCfg(sExpr, v("l"), v("g")), v("c2")), func(proof.Term) proof.Term { return hf })
					})
				}, h[0], h[1])
		})
	e.defInv("T.isRetRun_noUB",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobList"), v("res")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), tC("CoreGo.Config.ub")),
			}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(9, func(_, _ proof.Term, sa []proof.Term, _, _, cc2 proof.Term) proof.Term {
				return tArr(tApp(tC("T.NoGlobList"), sa[0]), tNot(tEq(cfgTy(), cc2, tC("CoreGo.Config.ub"))))
			})
			hs := map[int]tStepMinorHandler{
				44: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					lhs := mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Func.body"), vv("fn")), tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))),
						mkLoc(vv("lh'"), vv("rest"), vv("pan"), vv("vc"), vv("fs")), vv("g"))
					return tLam("_", tApp(tC("T.NoGlobList"), vv("res")), func(proof.Term) proof.Term {
						return tLam("hu", tEq(cfgTy(), lhs, tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							return tApps(tC("T.cfg_run_not_ub"), tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Func.body"), vv("fn")), tApp(tC("CoreGo.Stmt.returnRun"), vv("res"))),
								mkLoc(vv("lh'"), vv("rest"), vv("pan"), vv("vc"), vv("fs")), vv("g"), hu)
						})
					})
				},
				45: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					res := mkCons(exprTy(), vv("re"), vv("rest"))
					return tLam("_", tApp(tC("T.NoGlobList"), res), func(proof.Term) proof.Term {
						return tLam("hu", tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), vv("val"), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							return tApps(tC("T.cfg_ret_not_ub"), vv("val"), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), hu)
						})
					})
				},
				46: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					res := mkCons(exprTy(), vv("re"), vv("rest"))
					return tLam("hng", tApp(tC("T.NoGlobList"), res), func(hng proof.Term) proof.Term {
						return tLam("_", tEq(cfgTy(), tC("CoreGo.Config.ub"), tC("CoreGo.Config.ub")), func(proof.Term) proof.Term {
							return tApps(tC("T.noHasListRace_noglob"), tGPS(vv("g")), vv("vc'"), vv("tid"), res, ps[1], hng)
						})
					})
				},
				47: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term {
						return tLam("hu", tEq(cfgTy(), tApps(tC("CoreGo.Config.returned"), tC("CoreGo.Val.nil"), vv("g")), tC("CoreGo.Config.ub")), func(hu proof.Term) proof.Term {
							return tApps(tC("T.cfg_ret_not_ub"), tC("CoreGo.Val.nil"), vv("g"), hu)
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")), tC("CoreGo.Config.ub"), h[1]),
				h[0], tRefl(cfgTy(), tC("CoreGo.Config.ub")))
		})

	e.def("T.StepDet",
		tArrs(progTy(), stmtTy(), locTy(), heapTy(), muMapTy(), chMapTy(), vcMapTy(), natTy(), listTy(valTy()),
			stmtTy(), locTy(), heapTy(), muMapTy(), chMapTy(), vcMapTy(), natTy(), listTy(valTy()), tProp),
		tLams([]tBnd{
			{"p", progTy()}, {"s", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"sp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		}, func(v func(string) proof.Term) proof.Term {
			return tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tArr(tApp(tC("T.AllTid0"), ps),
					tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tArr(mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps, v("na"), v("obs"))), c2),
							tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
								return tAnd(tApp(tC("T.AllTid0"), psp),
									tEq(cfgTy(), c2, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
							})))
					}))
			})
		}))

	// Helper: convert `∀ c2, Step -> c2 = target` (preserving ps) into StepDet.
	e.defInv("T.det_same_ps",
		[]tBnd{
			{"p", progTy()}, {"s", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"sp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return tPi("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tArr(mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps, v("na"), v("obs"))), c2),
							tEq(cfgTy(), c2, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), ps, v("nap"), v("obsp")))))
					})
				}),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tApps(tC("T.StepDet"), v("p"), v("s"), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				v("sp"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
								return tAnd(tApp(tC("T.AllTid0"), psp),
									tEq(cfgTy(), c2, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
							})
							eq := tApps(h[0], ps, c2, hs)
							return tExI(listTy(accTy()), pred, ps, tAndI(tApp(tC("T.AllTid0"), ps),
								tEq(cfgTy(), c2, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), ps, v("nap"), v("obsp")))),
								hAll, eq))
						})
					})
				})
			})
		})

	// ---- 3. Atomic Step inversions (preserving ps) ----
	e.defInv("T.inv_declZero",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"lh", heapTy()}, {"ds", listTy(defTy())}, {"pan", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy())), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), v("lh"), v("id"), tApp(tC("CoreGo.zeroVal"), v("ty"))), v("ds"), v("pan"), v("vc"), v("fs")), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(1, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tLocUnpack(ll, func(lh, ds, pan, vc, fs proof.Term) proof.Term {
						return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("CoreGo.heapWrite"), lh, sa[0], tApp(tC("CoreGo.zeroVal"), sa[1])), ds, pan, vc, fs), gg))
					}),
					tLam("_", exprTy(), func(proof.Term) proof.Term { return tTrue() }), sa[2])
			})
			hs := map[int]tStepMinorHandler{
				55: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					hz := tZeroValToFn(vv("ty"), vv("zv"), ps[0])
					hw := tHeapWriteToFn(vv("lh"), vv("id"), vv("zv"), vv("lh'"), ps[1])
					lhs := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), tApp(tC("CoreGo.zeroVal"), vv("ty")))
					eqL := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")), lhs,
						tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")), vv("lh'"), hw),
						tEqSymm(heapTy(), lhs, tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("zv")),
							tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), z) }), tApp(tC("CoreGo.zeroVal"), vv("ty")), vv("zv"), hz)))
					return tCong(heapTy(), cfgTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term {
						return mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(hh, vv("ds"), vv("pan"), vv("vc"), vv("fs")), vv("g"))
					}), vv("lh'"), lhs, eqL)
				},
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.decl"), v("id"), v("ty"), mkNone(exprTy())), mkLoc(v("lh"), v("ds"), v("pan"), v("vc"), v("fs")), v("g")), v("c2"), h[0])
		})

	e.defInv("T.inv_allocStruct",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"stride", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.allocStruct"), v("dst"), v("stride")), v("l"), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			lExp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), tApp(tC("CoreGo.Val.ptr"), tGNA(v("g")))),
				tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l")))
			gExp := mkG(tGGH(v("g")), tGMS(v("g")), tGCS(v("g")), tGAV(v("g")), tGPS(v("g")), tApps(tC("Nat.add"), tGNA(v("g")), v("stride")), tGObs(v("g")))
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), lExp, gExp))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(30, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				lExp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), sa[0], tApp(tC("CoreGo.Val.ptr"), tGNA(gg))),
					tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
				gExp := mkG(tGGH(gg), tGMS(gg), tGCS(gg), tGAV(gg), tGPS(gg), tApps(tC("Nat.add"), tGNA(gg), sa[1]), tGObs(gg))
				return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lExp, gExp))
			})
			hs := map[int]tStepMinorHandler{
				99: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
					hlh := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na"))), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na")), vv("lh'"), ps[2]))
					hna := tEqSymm(natTy(), tApps(tC("Nat.add"), vv("na"), vv("stride")), vv("na'"), tNatAddToFn(vv("na"), vv("stride"), vv("na'"), ps[1]))
					eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na"))), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
					eqG := tCong(natTy(), gTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), n, vv("obs")) }), vv("na'"), tApps(tC("Nat.add"), vv("na"), vv("stride")), hna)
					return tRunEq(tC("CoreGo.Stmt.skip"),
						mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")),
						mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), vv("na"))), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
						mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na'"), vv("obs")),
						mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), tApps(tC("Nat.add"), vv("na"), vv("stride")), vv("obs")), eqL, eqG)
				},
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.allocStruct"), v("dst"), v("stride")), v("l"), v("g")), v("c2"), h[0])
		})

	mkInvIf := func(name string, b bool, matchIdx, oppIdx int) {
		e.defInv(name,
			[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{
					tApp(tC("T.NoGlobExpr"), v("c")),
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))),
					mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), v("l"), v("g")), v("c2")),
				}
			},
			func(v func(string) proof.Term) proof.Term {
				tgt := v("s1")
				if !b {
					tgt = v("s2")
				}
				return tEq(cfgTy(), v("c2"), mkRunCfg(tgt, mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))), v("g")))
			},
			func(v func(string) proof.Term, h []proof.Term) proof.Term {
				mot := tStepMotStmt(5, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					cA, s1A, s2A := sa[0], sa[1], sa[2]
					tgt := s1A
					if !b {
						tgt = s2A
					}
					return tArr(tApp(tC("T.NoGlobExpr"), cA),
						tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), cA), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))),
							tEq(cfgTy(), cc2, mkRunCfg(tgt, mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)), gg))))
				})
				hs := map[int]tStepMinorHandler{
					matchIdx: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						tgt := vv("s1")
						if !b {
							tgt = vv("s2")
						}
						return tLam("hng", tApp(tC("T.NoGlobExpr"), vv("c")), func(hng proof.Term) proof.Term {
							return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))), func(proof.Term) proof.Term {
								hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
								hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("c"), vv("ps'"), ps[1], hng)
								eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
								eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("ps'"), vv("ps"), hps)
								return tRunEq(tgt, mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
									mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
							})
						})
					},
					oppIdx: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						tgt, opp := vv("s1"), vv("s2")
						bad := "T.true_ne_false"
						if !b {
							tgt, opp = vv("s2"), vv("s1")
							bad = "T.false_ne_true"
						}
						return tLam("_", tApp(tC("T.NoGlobExpr"), vv("c")), func(proof.Term) proof.Term {
							return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))), func(hev proof.Term) proof.Term {
								hOpp := tEvalEqToFn(vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(!b))), ps[2])
								beq := tApps(tC("T.val_bool_inj"), mkBool(b), mkBool(!b),
									tApps(tC("T.opt_val_some_inj"), tApp(tC("CoreGo.Val.bool"), mkBool(b)), tApp(tC("CoreGo.Val.bool"), mkBool(!b)),
										tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(!b))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b))), hev), hOpp)))
								return tFalseRec(tEq(cfgTy(), mkRunCfg(opp, mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
									mkRunCfg(tgt, mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))),
									tApp(tC(bad), beq))
							})
						})
					},
					14: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						tgt := vv("s1")
						if !b {
							tgt = vv("s2")
						}
						return tLam("hng", tApp(tC("T.NoGlobExpr"), vv("c")), func(hng proof.Term) proof.Term {
							return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))), func(proof.Term) proof.Term {
								return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tgt, mkLoc(tLocLH(vv("l")), tLocDS(vv("l")), tLocPan(vv("l")), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), tLocFS(vv("l"))), vv("g"))),
									tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("c"), ps[0], hng))
							})
						})
					},
				}
				return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.if"), v("c"), v("s1"), v("s2")), v("l"), v("g")), v("c2"), h[2]), h[0], h[1])
			})
	}
	mkInvIf("T.inv_if_true", true, 12, 13)
	mkInvIf("T.inv_if_false", false, 13, 12)

	mkInvFor := func(name string, b bool, matchIdx, oppIdx int) {
		e.defInv(name,
			[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
			func(v func(string) proof.Term) []proof.Term {
				return []proof.Term{
					tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))),
					mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("bd")), v("l"), v("g")), v("c2")),
				}
			},
			func(v func(string) proof.Term) proof.Term {
				next := tC("CoreGo.Stmt.skip")
				if b {
					next = tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), v("c")), v("bd"), v("bd"))
				}
				return tEq(cfgTy(), v("c2"), mkRunCfg(next, v("l"), v("g")))
			},
			func(v func(string) proof.Term, h []proof.Term) proof.Term {
				mot := tStepMotStmt(6, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
						tTrue(),
						tLam("cA", exprTy(), func(cA proof.Term) proof.Term {
							next := tC("CoreGo.Stmt.skip")
							if b {
								next = tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), cA), sa[1], sa[1])
							}
							return tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), cA), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))),
								tEq(cfgTy(), cc2, mkRunCfg(next, ll, gg)))
						}), sa[0])
				})
				hs := map[int]tStepMinorHandler{
					matchIdx: func(vv func(string) proof.Term, _ []proof.Term, _ []proof.Term) proof.Term {
						next := tC("CoreGo.Stmt.skip")
						if b {
							next = tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b"))
						}
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))), func(proof.Term) proof.Term {
							return tRefl(cfgTy(), mkRunCfg(next, vv("l"), vv("g")))
						})
					},
					oppIdx: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						next, opp := tC("CoreGo.Stmt.skip"), tApps(tC("CoreGo.Stmt.forRun"), mkSome(exprTy(), vv("c")), vv("b"), vv("b"))
						bad := "T.false_ne_true"
						if b {
							next, opp = opp, next
							bad = "T.true_ne_false"
						}
						return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b)))), func(hev proof.Term) proof.Term {
							hOpp := tEvalEqToFn(tLocLH(vv("l")), tGGH(vv("g")), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(!b))), ps[0])
							beq := tApps(tC("T.val_bool_inj"), mkBool(b), mkBool(!b),
								tApps(tC("T.opt_val_some_inj"), tApp(tC("CoreGo.Val.bool"), mkBool(b)), tApp(tC("CoreGo.Val.bool"), mkBool(!b)),
									tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b))), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(!b))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(b))), hev), hOpp)))
							return tFalseRec(tEq(cfgTy(), mkRunCfg(opp, vv("l"), vv("g")), mkRunCfg(next, vv("l"), vv("g"))), tApp(tC(bad), beq))
						})
					},
				}
				return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), mkSome(exprTy(), v("c")), v("bd")), v("l"), v("g")), v("c2"), h[1]), h[0])
			})
	}
	mkInvFor("T.inv_for_true", true, 15, 16)
	mkInvFor("T.inv_for_false", false, 16, 15)

	e.defInv("T.inv_assert_true",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", exprTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("c")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(24, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tApp(tC("T.NoGlobExpr"), sa[0]),
					tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))),
						tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)), gg))))
			})
			hs := map[int]tStepMinorHandler{
				58: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hng", tApp(tC("T.NoGlobExpr"), vv("c")), func(hng proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(proof.Term) proof.Term {
							hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
							hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("c"), vv("ps'"), ps[1], hng)
							eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
							eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("ps'"), vv("ps"), hps)
							return tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
								mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
						})
					})
				},
				59: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("_", tApp(tC("T.NoGlobExpr"), vv("c")), func(proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(hev proof.Term) proof.Term {
							hf := tEvalEqToFn(vv("lh"), vv("gh"), vv("c"), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), ps[2])
							beq := tApps(tC("T.val_bool_inj"), mkBool(true), mkBool(false), tApps(tC("T.opt_val_some_inj"), tApp(tC("CoreGo.Val.bool"), mkBool(true)), tApp(tC("CoreGo.Val.bool"), mkBool(false)),
								tEqTrans(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(false))), tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true))), hev), hf)))
							return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tC("CoreGo.assertFailedExpr")), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
								mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))),
								tApp(tC("T.true_ne_false"), beq))
						})
					})
				},
				60: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hng", tApp(tC("T.NoGlobExpr"), vv("c")), func(hng proof.Term) proof.Term {
						return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("c")), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(true)))), func(proof.Term) proof.Term {
							return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tLocLH(vv("l")), tLocDS(vv("l")), tLocPan(vv("l")), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), tLocFS(vv("l"))), vv("g"))),
								tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("c"), ps[0], hng))
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.assert"), v("c")), v("l"), v("g")), v("c2"), h[2]), h[0], h[1])
		})

	e.defInv("T.inv_observe",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"es", listTy(exprTy())}, {"vs", listTy(valTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobList"), v("es")),
				tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(v("l")), tGGH(v("g")), v("es")), mkSome(listTy(valTy()), v("vs"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.observe"), v("es")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
				mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))),
				mkG(tGGH(v("g")), tGMS(v("g")), tGCS(v("g")), tGAV(v("g")), tGPS(v("g")), tGNA(v("g")), tApps(tC("List.append"), valTy(), tGObs(v("g")), v("vs")))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(25, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tPi("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
					return tArr(tApp(tC("T.NoGlobList"), sa[0]),
						tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(ll), tGGH(gg), sa[0]), mkSome(listTy(valTy()), vsA)),
							tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
								mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)),
								mkG(tGGH(gg), tGMS(gg), tGCS(gg), tGAV(gg), tGPS(gg), tGNA(gg), tApps(tC("List.append"), valTy(), tGObs(gg), vsA))))))
				})
			})
			hs := map[int]tStepMinorHandler{
				61: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("hng", tApp(tC("T.NoGlobList"), vv("es")), func(hng proof.Term) proof.Term {
							return tLam("hev", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("es")), mkSome(listTy(valTy()), vsA)), func(hev proof.Term) proof.Term {
								hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
								hps := tApps(tC("T.noListRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("es"), vv("ps'"), ps[1], hng)
								hvs := tApps(tC("T.opt_vals_some_inj"), vv("vs"), vsA, tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("vs")), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("es")), mkSome(listTy(valTy()), vsA),
									tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("es")), mkSome(listTy(valTy()), vv("vs")), tEvalListEqToFn(vv("lh"), vv("gh"), vv("es"), mkSome(listTy(valTy()), vv("vs")), ps[2])), hev))
								eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
								eqObs := tCong(listTy(valTy()), listTy(valTy()), tLam("x", listTy(valTy()), func(x proof.Term) proof.Term { return tApps(tC("List.append"), valTy(), vv("obs"), x) }), vv("vs"), vsA, hvs)
								eqG := tEqCongGField(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("ps"), vv("na"), vv("na"),
									tApps(tC("List.append"), valTy(), vv("obs"), vv("vs")), tApps(tC("List.append"), valTy(), vv("obs"), vsA), hps, tRefl(natTy(), vv("na")), eqObs)
								return tRunEq(tC("CoreGo.Stmt.skip"),
									mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
									mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), tApps(tC("List.append"), valTy(), vv("obs"), vv("vs"))),
									mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), tApps(tC("List.append"), valTy(), vv("obs"), vsA)), eqL, eqG)
							})
						})
					})
				},
				62: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("hng", tApp(tC("T.NoGlobList"), vv("es")), func(hng proof.Term) proof.Term {
							return tLam("_", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(vv("l")), tGGH(vv("g")), vv("es")), mkSome(listTy(valTy()), vsA)), func(proof.Term) proof.Term {
								return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
									mkLoc(tLocLH(vv("l")), tLocDS(vv("l")), tLocPan(vv("l")), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), tLocFS(vv("l"))),
									mkG(tGGH(vv("g")), tGMS(vv("g")), tGCS(vv("g")), tGAV(vv("g")), tGPS(vv("g")), tGNA(vv("g")), tApps(tC("List.append"), valTy(), tGObs(vv("g")), vsA)))),
									tApps(tC("T.noHasListRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("es"), ps[0], hng))
							})
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.observe"), v("es")), v("l"), v("g")), v("c2"), h[2]), v("vs"), h[0], h[1])
		})

	e.defInv("T.inv_call",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"fid", natTy()}, {"argEs", listTy(exprTy())}, {"argVs", listTy(valTy())}, {"fn", funcTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobList"), v("argEs")),
				tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), v("p"), v("fid")), mkSome(funcTy(), v("fn"))),
				tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(v("l")), tGGH(v("g")), v("argEs")), mkSome(listTy(valTy()), v("argVs"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")))
			ch := tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), v("fn")), v("argVs"), mkNil(prodTy(natTy(), valTy())))
			return tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Func.body"), v("fn"))),
				mkLoc(ch, mkNil(defTy()), tC("CoreGo.PanicState.none"), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), mkCons(frTy(), fr, tLocFS(v("l")))), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(26, func(pA, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tPi("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
					return tPi("fnA", funcTy(), func(fnA proof.Term) proof.Term {
						fr := tApps(tC("CoreGo.CallFrame.mk"), sa[0], tLocLH(ll), tLocDS(ll), tLocPan(ll))
						ch := tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), fnA), vsA, mkNil(prodTy(natTy(), valTy())))
						return tArr(tApp(tC("T.NoGlobList"), sa[2]),
							tArr(tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), pA, sa[1]), mkSome(funcTy(), fnA)),
								tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(ll), tGGH(gg), sa[2]), mkSome(listTy(valTy()), vsA)),
									tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), sa[0], tApp(tC("CoreGo.Func.body"), fnA)),
										mkLoc(ch, mkNil(defTy()), tC("CoreGo.PanicState.none"), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), mkCons(frTy(), fr, tLocFS(ll))), gg)))))
					})
				})
			})
			hs := map[int]tStepMinorHandler{
				63: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("fnA", funcTy(), func(fnA proof.Term) proof.Term {
							return tLam("hng", tApp(tC("T.NoGlobList"), vv("argEs")), func(hng proof.Term) proof.Term {
								return tLam("hfl", tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), fnA)), func(hfl proof.Term) proof.Term {
									return tLam("hev", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vsA)), func(hev proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hps := tApps(tC("T.noListRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("argEs"), vv("ps'"), ps[1], hng)
										hfn := tApps(tC("T.opt_fn_some_inj"), vv("fn"), fnA, tEqTrans(optTy(funcTy()), mkSome(funcTy(), vv("fn")), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), fnA),
											tEqSymm(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), vv("fn")), tFuncLookupToFn(vv("p"), vv("funcId"), mkSome(funcTy(), vv("fn")), ps[2])), hfl))
										hvs := tApps(tC("T.opt_vals_some_inj"), vv("argVs"), vsA, tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("argVs")), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vsA),
											tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("lh"), vv("gh"), vv("argEs")), mkSome(listTy(valTy()), vv("argVs")), tEvalListEqToFn(vv("lh"), vv("gh"), vv("argEs"), mkSome(listTy(valTy()), vv("argVs")), ps[3])), hev))
										hbp := tEqSymm(heapTy(), tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), mkNil(prodTy(natTy(), valTy()))), vv("calleeH"),
											tBindParamsToFn(mkNil(prodTy(natTy(), valTy())), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), vv("calleeH"), ps[4]))
										chA := tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), fnA), vsA, mkNil(prodTy(natTy(), valTy())))
										eqCH1 := tCong(funcTy(), heapTy(), tLam("f", funcTy(), func(f proof.Term) proof.Term { return tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), f), vv("argVs"), mkNil(prodTy(natTy(), valTy()))) }), vv("fn"), fnA, hfn)
										eqCH2 := tCong(listTy(valTy()), heapTy(), tLam("w", listTy(valTy()), func(w proof.Term) proof.Term { return tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), fnA), w, mkNil(prodTy(natTy(), valTy()))) }), vv("argVs"), vsA, hvs)
										eqCH := tEqTrans(heapTy(), vv("calleeH"), tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), mkNil(prodTy(natTy(), valTy()))), chA, hbp, tEqTrans(heapTy(), tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), vv("fn")), vv("argVs"), mkNil(prodTy(natTy(), valTy()))), tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), fnA), vv("argVs"), mkNil(prodTy(natTy(), valTy()))), chA, eqCH1, eqCH2))
										fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("lh"), vv("ds"), vv("pan"))
										eqL := tLocEq(vv("calleeH"), chA, mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), mkCons(frTy(), fr, vv("fs")), eqCH, hvc)
										eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("ps'"), vv("ps"), hps)
										eqS := tCong(funcTy(), stmtTy(), tLam("f", funcTy(), func(f proof.Term) proof.Term { return tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), f)) }), vv("fn"), fnA, hfn)
										s1 := tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
											return mkRunCfg(sx, mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
										}), tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), fnA)), eqS)
										s2 := tRunEq(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), fnA)),
											mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc'"), mkCons(frTy(), fr, vv("fs"))),
											mkLoc(chA, mkNil(defTy()), tC("CoreGo.PanicState.none"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), mkCons(frTy(), fr, vv("fs"))),
											mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
										return tEqTrans(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
											mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), fnA)), mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc'"), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))),
											mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), fnA)), mkLoc(chA, mkNil(defTy()), tC("CoreGo.PanicState.none"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), mkCons(frTy(), fr, vv("fs"))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))), s1, s2)
									})
								})
							})
						})
					})
				},
				64: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("fnA", funcTy(), func(fnA proof.Term) proof.Term {
							return tLam("hng", tApp(tC("T.NoGlobList"), vv("argEs")), func(hng proof.Term) proof.Term {
								return tLam("_", tEq(optTy(funcTy()), tApps(tC("CoreGo.lookupFunc"), vv("p"), vv("funcId")), mkSome(funcTy(), fnA)), func(proof.Term) proof.Term {
									return tLam("_", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), tLocLH(vv("l")), tGGH(vv("g")), vv("argEs")), mkSome(listTy(valTy()), vsA)), func(proof.Term) proof.Term {
										fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), tLocLH(vv("l")), tLocDS(vv("l")), tLocPan(vv("l")))
										ch := tApps(tC("T.bpAux"), tApp(tC("CoreGo.Func.params"), fnA), vsA, mkNil(prodTy(natTy(), valTy())))
										return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), fnA)), mkLoc(ch, mkNil(defTy()), tC("CoreGo.PanicState.none"), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), mkCons(frTy(), fr, tLocFS(vv("l")))), vv("g"))),
											tApps(tC("T.noHasListRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("argEs"), ps[0], hng))
									})
								})
							})
						})
					})
				},
			}
			return tApps(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.call"), v("dsts"), v("fid"), v("argEs")), v("l"), v("g")), v("c2"), h[3]), v("argVs"), v("fn"), h[0], h[1], h[2])
		})

	e.defInv("T.inv_returnStart",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"re", exprTy()}, {"rest", listTy(exprTy())}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.return"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(8, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tTrue(),
					tLam("reA", exprTy(), func(reA proof.Term) proof.Term {
						return tLam("restA", listTy(exprTy()), func(restA proof.Term) proof.Term {
							return tLam("_", tProp, func(proof.Term) proof.Term {
								return tEq(cfgTy(), cc2, mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), reA, restA)), ll, gg))
							})
						})
					}), sa[0])
			})
			hs := map[int]tStepMinorHandler{
				42: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), mkCons(exprTy(), vv("re"), vv("rest"))), vv("l"), vv("g")))
				},
			}
			return tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.return"), mkCons(exprTy(), v("re"), v("rest"))), v("l"), v("g")), v("c2"), h[0])
		})

	e.defInv("T.inv_seq_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(v("s2"), v("l"), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tApp(tC("T.IsSkip"), sa[0]), tEq(cfgTy(), cc2, mkRunCfg(sa[1], ll, gg)))
			})
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hSk", tApp(tC("T.IsSkip"), vv("s1")), func(hSk proof.Term) proof.Term {
						goal := tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(vv("s2"), vv("l"), vv("g")))
						return tFalseRec(goal, tApps(tC("T.isSkip_noStep"), vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g"), mkRunCfg(vv("s1'"), vv("l'"), vv("g'")), hSk, ps[1]))
					})
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hSk", tApp(tC("T.IsSkip"), vv("s1")), func(hSk proof.Term) proof.Term {
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(vv("s2"), vv("l"), vv("g")))
						return tFalseRec(goal, tApps(tC("T.isSkip_noStep"), vv("p"), vv("tid"), vv("s1"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), hSk, ps[0]))
					})
				},
				2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(vv("s2"), vv("l"), vv("g"))) })
				},
				3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), hf) })
				},
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), hf) })
				},
				89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")), mkRunCfg(vv("s2"), vv("l"), vv("g"))), hf) })
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tC("CoreGo.Stmt.skip"), v("s2")), v("l"), v("g")), v("c2"), h[0]), tTrueIntro())
		})

	e.defInv("T.inv_seq_retRun",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"s2", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobList"), v("res")),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("l"), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(4, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					9: func(ra []proof.Term) proof.Term {
						return tArr(tApp(tC("T.NoGlobList"), ra[0]), tEq(cfgTy(), cc2, mkRunCfg(sa[0], ll, gg)))
					},
				}, sa[0])
			})
			hs := map[int]tStepMinorHandler{
				0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"),
						func(x proof.Term) proof.Term {
							return tArr(tApps(tC("CoreGo.CanSeqLeftEq"), x, mkBool(true)),
								tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
									9: func(ra []proof.Term) proof.Term {
										return tArr(tApp(tC("T.NoGlobList"), ra[0]), tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(x, vv("l"), vv("g"))))
									},
								}, x))
						},
						func(idx int, sExpr proof.Term, ra []proof.Term) proof.Term {
							return tLam("hc", tApps(tC("CoreGo.CanSeqLeftEq"), sExpr, mkBool(true)), func(hc proof.Term) proof.Term {
								if idx != 9 {
									return tTrueIntro()
								}
								return tLam("_", tApp(tC("T.NoGlobList"), ra[0]), func(proof.Term) proof.Term {
									goal := tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'")), mkRunCfg(sExpr, vv("l"), vv("g")))
									eqF := tApps(tC("T.isRetRun_canSeqLeft_false"), sExpr, tTrueIntro())
									return tFalseRec(goal, tApp(tC("T.false_ne_true"), tEqTrans(boolTy(), mkBool(false), tApp(tC("CoreGo.canSeqLeft"), sExpr), mkBool(true), tEqSymm(boolTy(), tApp(tC("CoreGo.canSeqLeft"), sExpr), mkBool(false), eqF), hc)))
								})
							})
						}), ps[0])
				},
				1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(tStmtCases(vv("s1"),
						func(x proof.Term) proof.Term {
							return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(x, vv("l"), vv("g")), tC("CoreGo.Config.ub")),
								tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
									9: func(ra []proof.Term) proof.Term {
										return tArr(tApp(tC("T.NoGlobList"), ra[0]), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(x, vv("l"), vv("g"))))
									},
								}, x))
						},
						func(idx int, sExpr proof.Term, ra []proof.Term) proof.Term {
							return tLam("hs", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), tC("CoreGo.Config.ub")), func(hs proof.Term) proof.Term {
								if idx != 9 {
									return tTrueIntro()
								}
								return tLam("hng", tApp(tC("T.NoGlobList"), ra[0]), func(hng proof.Term) proof.Term {
									goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(sExpr, vv("l"), vv("g")))
									return tFalseRec(goal, tApps(tC("T.isRetRun_noUB"), vv("p"), vv("tid"), ra[0], vv("l"), vv("g"), hng, hs))
								})
							})
						}), ps[0])
				},
				4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tApp(tC("T.NoGlobList"), vv("res")), func(proof.Term) proof.Term {
						return tRefl(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")))
					})
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), tApp(tC("CoreGo.Stmt.returnRun"), v("res")), v("s2")), v("l"), v("g")), v("c2"), h[1]), h[0])
		})

	e.defInv("T.inv_forRun_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c", optTy(exprTy())}, {"bd", stmtTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), tC("CoreGo.Stmt.skip")), v("l"), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), v("c"), v("bd")), v("l"), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(28, func(_, _ proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tArr(tApp(tC("T.IsSkip"), sa[2]), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.for"), sa[0], sa[1]), ll, gg)))
			})
			hs := map[int]tStepMinorHandler{
				90: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hSk", tApp(tC("T.IsSkip"), vv("cur")), func(hSk proof.Term) proof.Term {
						goal := tEq(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g")))
						return tFalseRec(goal, tApps(tC("T.isSkip_noStep"), vv("p"), vv("tid"), vv("cur"), vv("l"), vv("g"), mkRunCfg(vv("cur'"), vv("l'"), vv("g'")), hSk, ps[1]))
					})
				},
				91: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tLam("hSk", tApp(tC("T.IsSkip"), vv("cur")), func(hSk proof.Term) proof.Term {
						goal := tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g")))
						return tFalseRec(goal, tApps(tC("T.isSkip_noStep"), vv("p"), vv("tid"), vv("cur"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), hSk, ps[0]))
					})
				},
				92: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("_", tTrue(), func(proof.Term) proof.Term { return tRefl(cfgTy(), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))) })
				},
				93: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))), hf) })
				},
				94: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))), hf) })
				},
				95: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					return tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return tFalseRec(tEq(cfgTy(), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g"))), hf) })
				},
			}
			return tApp(tStepRec(mot, hs, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), tC("CoreGo.Stmt.skip")), v("l"), v("g")), v("c2"), h[0]), tTrueIntro())
		})
}

func (e *tEnv) buildTenantInvsAndSys2() {
	// Helper: prove `False` from `Eq (Option Val) none (some v)`.
	evalNoneNeSome := func(v, h proof.Term) proof.Term {
		return tApps(tC("T.opt_val_none_ne_some"), v, h)
	}
	// Helper: prove `False` from `Eq Bool false true`.
	
	// Helper: `tEvalDet` given `h1 : evalExpr lh gh e = some v1` and `h2 : EvalEq lh gh e (some v2)` => `v1 = v2`.
	tEvalDet := func(lh, gh, ex, v1, v2, h1, h2 proof.Term) proof.Term {
		return tEqSymm(valTy(), v1, v2, tApps(tC("T.opt_val_some_inj"), v1, v2,
			tEqTrans(optTy(valTy()), mkSome(valTy(), v1), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v2),
				tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v1), h1),
				tEvalEqToFn(lh, gh, ex, mkSome(valTy(), v2), h2))))
	}
	tHLookupDet := func(hp, a, v1, v2, h1, h2 proof.Term) proof.Term {
		return tApps(tC("T.opt_val_some_inj"), v1, v2,
			tEqTrans(optTy(valTy()), mkSome(valTy(), v1), tApps(tC("CoreGo.heapLookup"), hp, a), mkSome(valTy(), v2),
				tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), hp, a), mkSome(valTy(), v1), h1),
				tHeapLookupToFn(hp, a, mkSome(valTy(), v2), h2)))
	}
	tExprIsNotSelIdx := func(name string, badTag1, badTag2 int) {
		e.def(name, tArr(exprTy(), tProp),
			tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
				return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
					badTag1: func([]proof.Term, []proof.Term) proof.Term { return tFalse() },
					badTag2: func([]proof.Term, []proof.Term) proof.Term { return tFalse() },
				}, ex)
			}))
	}
	_ = tExprIsNotSelIdx
	// Helper: `T.IsIdentExpr` (tag 0), `T.IsSelExpr` (tag 8), `T.IsIdxExpr` (tag 9)
	mkExprTag := func(name string, tag int) {
		e.def(name, tArr(exprTy(), tProp),
			tLam("ex", exprTy(), func(ex proof.Term) proof.Term {
				return tExprMatchProp(tFalse(), map[int]func([]proof.Term, []proof.Term) proof.Term{
					tag: func([]proof.Term, []proof.Term) proof.Term { return tTrue() },
				}, ex)
			}))
	}
	mkExprTag("T.IsIdentExpr", 1)
	mkExprTag("T.IsSelExpr", 8)
	mkExprTag("T.IsIdxExpr", 9)

	// ---- 4. T.inv_assign_local ----
	// Matches `Stmt.assign (Expr.ident id ty) rhs` where `evalExpr lh gh rhs = some v`.
	// Note: `evalExpr` returns `none` on selector/index, ruling out 73..75 and 80..83!
	e.defInv("T.inv_assign_local",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"id", natTy()}, {"ty", tyTy()}, {"rhs", exprTy()}, {"v", valTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("rhs")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("rhs")), mkSome(valTy(), v("v"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), v("rhs")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
				mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("id"), v("v")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))),
				v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(2, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
					1: func(ea, _ []proof.Term) proof.Term {
						return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
							return tArr(tApp(tC("T.NoGlobExpr"), sa[1]),
								tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sa[1]), mkSome(valTy(), vA)),
									tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
										mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), ea[0], vA), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)),
										gg))))
						})
					},
				}, sa[0])
			})
			goalOf := func(rhs proof.Term) proof.Term {
				return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("id"), v("v")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))),
					v("g")))
			}
			// Factor the G_assign_loc eliminator once via tLet so all 7 valid RHS tags share it.
			elimTy := tPi("r", exprTy(), func(r proof.Term) proof.Term {
				c1 := mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), r), v("l"), v("g"))
				return tArr(tApps(tC("T.G_assign_loc"), v("p"), v("tid"), c1, v("c2")),
					tArr(tApp(tC("T.NoGlobExpr"), r),
						tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), r), mkSome(valTy(), v("v"))),
							goalOf(r))))
			})
			elimVal := tLam("r", exprTy(), func(r proof.Term) proof.Term {
				c1 := mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), r), v("l"), v("g"))
				return tLam("hG", tApps(tC("T.G_assign_loc"), v("p"), v("tid"), c1, v("c2")), func(hG proof.Term) proof.Term {
					return tLam("hng", tApp(tC("T.NoGlobExpr"), r), func(hng proof.Term) proof.Term {
						return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), r), mkSome(valTy(), v("v"))), func(hev proof.Term) proof.Term {
							mkCase := func(idx int, fn tStepMinorHandler) proof.Term {
								sp := tGetStepSpec(idx)
								return tLams(sp.binders, func(vv func(string) proof.Term) proof.Term {
									psL, concl := sp.build(vv)
									_, ca := tUnfold(concl)
									return tLamPrems(psL, func(pa []proof.Term) proof.Term {
										return fn(vv, pa, ca)
									})
								})
							}
							c5 := mkCase(5, func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
								return tLam("vA", valTy(), func(vA proof.Term) proof.Term {
									return tLam("hng2", tApp(tC("T.NoGlobExpr"), vv("rhs")), func(hng2 proof.Term) proof.Term {
										return tLam("hev2", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("rhs")), mkSome(valTy(), vA)), func(hev2 proof.Term) proof.Term {
											hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
											hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("rhs"), vv("ps'"), ps[1], hng2)
											hv := tEvalDet(vv("lh"), vv("gh"), vv("rhs"), vA, vv("v"), hev2, ps[2])
											hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("v")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vA),
												tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vv("v")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("id"), vv("v"), vv("lh'"), ps[3])),
												tCong(valTy(), heapTy(), tLam("w", valTy(), func(w proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), w) }), vv("v"), vA, hv))
											eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vA), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
											eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("ps'"), vv("ps"), hps)
											return tRunEq(tC("CoreGo.Stmt.skip"),
												mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")),
												mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("id"), vA), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
												mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")),
												mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
										})
									})
								})
							})
							c6 := mkCase(6, func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
								return tLam("vA", valTy(), func(vA proof.Term) proof.Term {
									return tLam("hng2", tApp(tC("T.NoGlobExpr"), vv("rhs")), func(hng2 proof.Term) proof.Term {
										return tLam("_", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), vv("rhs")), mkSome(valTy(), vA)), func(proof.Term) proof.Term {
											return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
												mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(vv("l")), vv("id"), vA), tLocDS(vv("l")), tLocPan(vv("l")), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), tLocFS(vv("l"))),
												vv("g"))),
												tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("rhs"), ps[0], hng2))
										})
									})
								})
							})
							return tApps(tApps(hG, tStripStepArg(mot), c5, c6), v("v"), hng, hev)
						})
					})
				})
			})
			return proof.LetIn("elim", elimTy, elimVal, func(elim proof.Term) proof.Term {
				return tApps(tExprCases(v("rhs"),
					func(r proof.Term) proof.Term {
						return tArr(tApp(tC("T.NoGlobExpr"), r),
							tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), r), mkSome(valTy(), v("v"))),
								tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), r), v("l"), v("g")), v("c2")),
									goalOf(r))))
					},
					func(eIdx int, eExpr proof.Term, _ []proof.Term) proof.Term {
						return tLam("hng", tApp(tC("T.NoGlobExpr"), eExpr), func(hng proof.Term) proof.Term {
							return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), eExpr), mkSome(valTy(), v("v"))), func(hev proof.Term) proof.Term {
								return tLam("hst", mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), eExpr), v("l"), v("g")), v("c2")), func(hst proof.Term) proof.Term {
									switch eIdx {
									case 2:
										return tFalseRec(goalOf(eExpr), hng)
									case 0, 7, 8, 9, 11, 13, 14, 15, 16, 17:
										return tFalseRec(goalOf(eExpr), evalNoneNeSome(v("v"), hev))
									default:
										hG := tApps(tC("T.StepInv"), v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("id"), v("ty")), eExpr), v("l"), v("g")), v("c2"), hst)
										return tApps(elim, eExpr, hG, hng, hev)
									}
								})
							})
						})
					}), h[0], h[1], h[2])
			})
		})

	// ---- 5. T.inv_read_field (returns StepDet!) ----
	e.defInv("T.inv_read_field",
		[]tBnd{
			{"p", progTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"field", natTy()},
			{"bAddr", natTy()}, {"val", valTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), tApps(tC("Nat.add"), v("bAddr"), v("field"))), mkSome(valTy(), v("val"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")))
			lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), v("val")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(dstA, baseA, fieldA, bAddrA, valA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, valA), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(tGGH(gg), tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mot := tStepMotStmt(2, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									1: func(ea, _ []proof.Term) proof.Term {
										return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
											8: func(ra, _ []proof.Term) proof.Term {
												return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
													return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
														return tArr(tEq(natTy(), tidA, mkNat(0)),
															tArr(tApp(tC("T.AllTid0"), tGPS(gg)),
																tArr(tApp(tC("T.NoGlobExpr"), ra[0]),
																	tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
																		tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), bA, ra[1])), mkSome(valTy(), vA)),
																			mkGoal(ea[0], ra[0], ra[1], bA, vA, tidA, ll, gg, cc2))))))
													})
												})
											},
										}, sa[1])
									},
								}, sa[0])
							})
							killAssign := func(vv func(string) proof.Term, isRace bool, ps []proof.Term) proof.Term {
								return tLam("bA", natTy(), func(bA proof.Term) proof.Term {
									return tLam("vA", valTy(), func(vA proof.Term) proof.Term {
										goal := mkGoal(vv("id"), vv("base"), vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), c2)
										if isRace {
											_ = goal
											g0 := mkGoal(vv("id"), vv("base"), vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"))
											return tLam("_", tEq(natTy(), vv("tid"), mkNat(0)), func(proof.Term) proof.Term {
												return tLam("_", tApp(tC("T.AllTid0"), tGPS(vv("g"))), func(proof.Term) proof.Term {
													return tLam("_", tApp(tC("T.NoGlobExpr"), tApps(tC("CoreGo.Expr.selector"), vv("base"), vv("field"))), func(proof.Term) proof.Term {
														return tLam("_", tTrue(), func(proof.Term) proof.Term { return tLam("_", tTrue(), func(proof.Term) proof.Term { return tFalseRec(g0, tTrueIntro()) }) })
													})
												})
											})
										}
										return tTrueIntro()
									})
								})
							}
							_ = killAssign
							// Even cleaner: notice T.NoGlobExpr (Expr.selector ...) is False!
							// And StepAssignLocal requires EvalEq on selector which is none = some v!
							mkPrems5 := func(dstA, baseA, fieldA, tidA, ll, gg, cc2 proof.Term, k func(bA, vA, hT, hA, hng, hev, hlk proof.Term) proof.Term) proof.Term {
								return tLam("bA", natTy(), func(bA proof.Term) proof.Term {
									return tLam("vA", valTy(), func(vA proof.Term) proof.Term {
										return tLam("hT", tEq(natTy(), tidA, mkNat(0)), func(hT proof.Term) proof.Term {
											return tLam("hA", tApp(tC("T.AllTid0"), tGPS(gg)), func(hA proof.Term) proof.Term {
												return tLam("hng", tApp(tC("T.NoGlobExpr"), baseA), func(hng proof.Term) proof.Term {
													return tLam("hev", tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))), func(hev proof.Term) proof.Term {
														return tLam("hlk", tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), bA, fieldA)), mkSome(valTy(), vA)), func(hlk proof.Term) proof.Term {
															return k(bA, vA, hT, hA, hng, hev, hlk)
														})
													})
												})
											})
										})
									})
								})
							}
							// In StepAssignLocal/Race, `sa[1]` is `Expr.selector base field`, so match on `sa[1]` inside the handler!
														hsMap := map[int]tStepMinorHandler{
								5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
									return tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), rx, mkSome(valTy(), vv("v"))),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													8: func(ra, _ []proof.Term) proof.Term {
														return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
															return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
																return tArr(tEq(natTy(), vv("tid"), mkNat(0)),
																	tArr(tApp(tC("T.AllTid0"), vv("ps")),
																		tArr(tApp(tC("T.NoGlobExpr"), ra[0]),
																			tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
																				tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), tApps(tC("Nat.add"), bA, ra[1])), mkSome(valTy(), vA)),
																					mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), ll, gg, cc2))))))
															})
														})
													},
												}, rx))
										},
										func(idx int, _ proof.Term, ra []proof.Term) proof.Term {
											if idx != 8 {
												return tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hevS", tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1]), mkSome(valTy(), vv("v"))), func(hevS proof.Term) proof.Term {
												return mkPrems5(vv("id"), ra[0], ra[1], vv("tid"), ll, gg, cc2, func(bA, vA, _, _, _, _, _ proof.Term) proof.Term {
													goal := mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), ll, gg, cc2)
													return tFalseRec(goal, evalNoneNeSome(vv("v"), tEvalEqToFn(vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1]), mkSome(valTy(), vv("v")), hevS)))
												})
											})
										})
								},
								6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									// Wait: ps[0] mentions vv("rhs"), so match on rhs carrying HasExprGlobalRace!
									return tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), rx),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													8: func(ra, _ []proof.Term) proof.Term {
														return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
															return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
																return tArr(tEq(natTy(), vv("tid"), mkNat(0)),
																	tArr(tApp(tC("T.AllTid0"), tGPS(vv("g"))),
																		tArr(tApp(tC("T.NoGlobExpr"), ra[0]),
																			tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
																				tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(vv("g")), tApps(tC("Nat.add"), bA, ra[1])), mkSome(valTy(), vA)),
																					mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")))))))
															})
														})
													},
												}, rx))
										},
										func(idx int, _ proof.Term, ra []proof.Term) proof.Term {
											if idx != 8 {
												return tLam("_", tTrue(), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1])), func(hr proof.Term) proof.Term {
												return mkPrems5(vv("id"), ra[0], ra[1], vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA, _, _, _, _, _ proof.Term) proof.Term {
													goal := mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"))
													return tFalseRec(goal, tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1]), hr, tTrueIntro()))
												})
											})
										})
								},
								73: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psB"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
									return mkPrems5(vv("dst"), vv("base"), vv("field"), vv("tid"), ll, gg, cc2, func(bA, vA, hT, hA, hng, hev, hlk proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], hng)
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), bA, tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), bA), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), hev, ps[3]))
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), tApps(tC("Nat.add"), bA, vv("field")),
											tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("field"), vv("addr"), ps[4])),
											tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), bA, hb))
										hLook := tEqSubst(natTy(), vv("addr"), tApps(tC("Nat.add"), bA, vv("field")), func(a proof.Term) proof.Term {
											return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), a, mkSome(valTy(), vv("val")))
										}, ps[6], hAddr)
										hv := tHLookupDet(vv("gh"), tApps(tC("Nat.add"), bA, vv("field")), vA, vv("val"), hlk, hLook)
										hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA),
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[7])),
											tCong(valTy(), heapTy(), tLam("w", valTy(), func(w proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w) }), vv("val"), vA, tEqSymm(valTy(), vA, vv("val"), hv)))
										eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
										eqC := tCong(locTy(), cfgTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
											return mkRunCfg(tC("CoreGo.Stmt.skip"), lx, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
										}), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), eqL)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psB")), hT,
											tEqSubst(listTy(accTy()), vv("ps"), vv("psB"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, hA, tEqSymm(listTy(accTy()), vv("psB"), vv("ps"), hpsB)))
										lp := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))), allPsp, eqC))
									})
								},
								74: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkPrems5(vv("dst"), vv("base"), vv("field"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA, hT, hA, _, _, _ proof.Term) proof.Term {
										goal := mkGoal(vv("dst"), vv("base"), vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"))
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), tLocVC(vv("l")), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), mkBool(true))
										}, ps[3], hT)
										return tFalseRec(goal, tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), tLocVC(vv("l")), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"), mkBool(true), hA, hr0)))
									})
								},
								75: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkPrems5(vv("dst"), vv("base"), vv("field"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA, _, _, hng, _, _ proof.Term) proof.Term {
										goal := mkGoal(vv("dst"), vv("base"), vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"))
										return tFalseRec(goal, tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], hng))
									})
								},
							}
							// Wait: ctors 5 and 6 took an extra arg (ps[0]/ps[2]) via tExprRec0, so handle via a tiny fix below!
							_ = hsMap
							return tApps(tStepRec(mot, map[int]tStepMinorHandler{
								5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
									return tApp(tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), rx, mkSome(valTy(), vv("v"))),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													8: func(ra, _ []proof.Term) proof.Term {
														return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
															return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
																return tArr(tEq(natTy(), vv("tid"), mkNat(0)),
																	tArr(tApp(tC("T.AllTid0"), vv("ps")),
																		tArr(tApp(tC("T.NoGlobExpr"), ra[0]),
																			tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
																				tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), tApps(tC("Nat.add"), bA, ra[1])), mkSome(valTy(), vA)),
																					mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), ll, gg, cc2))))))
															})
														})
													},
												}, rx))
										},
										func(idx int, eExpr proof.Term, ra []proof.Term) proof.Term {
											if idx != 8 {
												return tLam("_", tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), eExpr, mkSome(valTy(), vv("v"))), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hevS", tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1]), mkSome(valTy(), vv("v"))), func(hevS proof.Term) proof.Term {
												return mkPrems5(vv("id"), ra[0], ra[1], vv("tid"), ll, gg, cc2, func(bA, vA, _, _, _, _, _ proof.Term) proof.Term {
													goal := mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), ll, gg, cc2)
													return tFalseRec(goal, evalNoneNeSome(vv("v"), tEvalEqToFn(vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1]), mkSome(valTy(), vv("v")), hevS)))
												})
											})
										}), ps[2])
								},
								6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return tApp(tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), rx),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													8: func(ra, _ []proof.Term) proof.Term {
														return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
															return tPi("vA", valTy(), func(vA proof.Term) proof.Term {
																return tArr(tEq(natTy(), vv("tid"), mkNat(0)),
																	tArr(tApp(tC("T.AllTid0"), tGPS(vv("g"))),
																		tArr(tApp(tC("T.NoGlobExpr"), ra[0]),
																			tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(vv("l")), tGGH(vv("g")), ra[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
																				tArr(tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(vv("g")), tApps(tC("Nat.add"), bA, ra[1])), mkSome(valTy(), vA)),
																					mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")))))))
															})
														})
													},
												}, rx))
										},
										func(idx int, eExpr proof.Term, ra []proof.Term) proof.Term {
											if idx != 8 {
												return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), eExpr), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1])), func(hr proof.Term) proof.Term {
												return mkPrems5(vv("id"), ra[0], ra[1], vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA, _, _, _, _, _ proof.Term) proof.Term {
													goal := mkGoal(vv("id"), ra[0], ra[1], bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"))
													motHR := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
														return tLam("vc0", vcTy(), func(vc0 proof.Term) proof.Term {
															return tLam("t0", natTy(), func(t0 proof.Term) proof.Term {
																return tLam("e0", exprTy(), func(e0 proof.Term) proof.Term {
																	return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc0, t0, e0), func(proof.Term) proof.Term {
																		return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
																			8: func(_, _ []proof.Term) proof.Term { return tFalse() },
																			9: func(_, _ []proof.Term) proof.Term { return tFalse() },
																		}, e0)
																	})
																})
															})
														})
													})
													sel := tApps(tC("CoreGo.Expr.selector"), ra[0], ra[1])
													mG := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.VCGetEq"), w("vc0"), w("t0"), w("tm")), func(proof.Term) proof.Term {
															return tLam("_", mkRaceW7(w("p0"), w("vc0"), w("t0"), w("a"), tC("CoreGo.AccessKind.read"), w("tm"), mkBool(true)), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mC := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hx", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("x")), func(hx proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("x"), hx), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mBL := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", bopTy()}, {"l0", exprTy()}, {"r0", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hl", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("l0")), func(hl proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("l0"), hl), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mBR := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", bopTy()}, {"l0", exprTy()}, {"r0", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hr0", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("r0")), func(hr0 proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("r0"), hr0), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mU := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hx", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("x")), func(hx proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("x"), hx), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													return tFalseRec(goal, tApps(tC("CoreGo.HasExprGlobalRace.rec"), motHR, mG, mC, mBL, mBR, mU, tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), sel, hr))
												})
											})
										}), ps[0])
								},
								73: hsMap[73],
								74: hsMap[74],
								75: hsMap[75],
							}, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("val"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2])
						})
					})
				})
			})
		})
}

func tExprCases(ex proof.Term, motFn func(x proof.Term) proof.Term, brFn func(idx int, eExpr proof.Term, args []proof.Term) proof.Term, args ...proof.Term) proof.Term {
	mot := tLam("x", exprTy(), motFn)
	ctorNames := []string{
		"CoreGo.Expr.invalid", "CoreGo.Expr.ident", "CoreGo.Expr.global", "CoreGo.Expr.lit",
		"CoreGo.Expr.nil", "CoreGo.Expr.binary", "CoreGo.Expr.unary", "CoreGo.Expr.call",
		"CoreGo.Expr.selector", "CoreGo.Expr.index", "CoreGo.Expr.conv", "CoreGo.Expr.makeChan",
		"CoreGo.Expr.closure", "CoreGo.Expr.recv", "CoreGo.Expr.recover", "CoreGo.Expr.panic",
		"CoreGo.Expr.close", "CoreGo.Expr.other",
	}
	recArgs := []proof.Term{mot}
	for i := 0; i < 18; i++ {
		idx := i
		codes := tExprCtorTys[i]
		var recIdx []int
		for j := 0; j < len(codes); j++ {
			if codes[j] == 'e' {
				recIdx = append(recIdx, j)
			}
		}
		var wrap func(j int, vs []proof.Term) proof.Term
		wrap = func(j int, vs []proof.Term) proof.Term {
			if j == len(codes) {
				var ihw func(k int) proof.Term
				ihw = func(k int) proof.Term {
					if k == len(recIdx) {
						eExpr := tC(ctorNames[idx])
						if len(vs) > 0 {
							eExpr = tApps(eExpr, vs...)
						}
						return brFn(idx, eExpr, vs)
					}
					return tLam("_ih", motFn(vs[recIdx[k]]), func(proof.Term) proof.Term { return ihw(k + 1) })
				}
				return ihw(0)
			}
			return tLam("_", tExprCodeTy[codes[j]](), func(x proof.Term) proof.Term { return wrap(j+1, append(vs, x)) })
		}
		recArgs = append(recArgs, wrap(0, nil))
	}
	recArgs = append(recArgs, ex)
	recArgs = append(recArgs, args...)
	return tApps(tC("CoreGo.Expr.rec", tL0), recArgs...)
}

func (e *tEnv) buildTenantInvsAndSys3() {
	evalNoneNeSome := func(v, h proof.Term) proof.Term {
		return tApps(tC("T.opt_val_none_ne_some"), v, h)
	}
	tEvalDet := func(lh, gh, ex, v1, v2, h1, h2 proof.Term) proof.Term {
		return tEqSymm(valTy(), v1, v2, tApps(tC("T.opt_val_some_inj"), v1, v2,
			tEqTrans(optTy(valTy()), mkSome(valTy(), v1), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v2),
				tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v1), h1),
				tEvalEqToFn(lh, gh, ex, mkSome(valTy(), v2), h2))))
	}
	tHLookupDet := func(hp, a, v1, v2, h1, h2 proof.Term) proof.Term {
		return tApps(tC("T.opt_val_some_inj"), v1, v2,
			tEqTrans(optTy(valTy()), mkSome(valTy(), v1), tApps(tC("CoreGo.heapLookup"), hp, a), mkSome(valTy(), v2),
				tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), hp, a), mkSome(valTy(), v1), h1),
				tHeapLookupToFn(hp, a, mkSome(valTy(), v2), h2)))
	}
	tNatAddDet := func(a, b, r1, r2, h1, h2 proof.Term) proof.Term {
		return tEqTrans(natTy(), r1, tApps(tC("Nat.add"), a, b), r2,
			tEqSymm(natTy(), tApps(tC("Nat.add"), a, b), r1, h1),
			tNatAddToFn(a, b, r2, h2))
	}
	tBVToNatDet := func(bv, r1, r2, h1, h2 proof.Term) proof.Term {
		return tEqTrans(natTy(), r1, tApp(tC("CoreGo.bvToNat"), bv), r2,
			tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), bv), r1, h1),
			tBVToNatToFn(bv, r2, h2))
	}
	tIntInjBV := func(bv1, s1, bv2, s2, h proof.Term) proof.Term {
		return tApps(tC("T.val_int_inj_bv"), bv1, s1, bv2, s2, h)
	}
	tIntInjS := func(bv1, s1, bv2, s2, h proof.Term) proof.Term {
		return tApps(tC("T.val_int_inj_s"), bv1, s1, bv2, s2, h)
	}
	_ = tIntInjS
	_ = tNatAddDet
	_ = tBVToNatDet

	// ---- 6. T.inv_read_index (StepDet) ----
	e.defInv("T.inv_read_index",
		[]tBnd{
			{"p", progTy()}, {"dst", natTy()}, {"dstTy", tyTy()}, {"base", exprTy()}, {"idxE", exprTy()},
			{"bAddr", natTy()}, {"bv", bvTy()}, {"sgn", boolTy()}, {"idx", natTy()}, {"val", valTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tApp(tC("T.NoGlobExpr"), v("idxE")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("sgn")))),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), tApps(tC("Nat.add"), v("bAddr"), v("idx"))), mkSome(valTy(), v("val"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")))
			lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), v("val")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), v("dst"), v("dstTy")), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(dstA, valA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, valA), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(tGGH(gg), tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkPremsTy := func(baseA, idxEA, dstA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								return tPis([]tBnd{{"bA", natTy()}, {"bvA", bvTy()}, {"sA", boolTy()}, {"iA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tArrows([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tApp(tC("T.NoGlobExpr"), idxEA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), idxEA), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
										tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA")),
										tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), w("bA"), w("iA"))), mkSome(valTy(), w("vA"))),
									}, mkGoal(dstA, w("vA"), tidA, ll, gg, cc2))
								})
							}
							mkLamPrems := func(baseA, idxEA, dstA, tidA, ll, gg, cc2 proof.Term, k func(w func(string) proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams([]tBnd{{"bA", natTy()}, {"bvA", bvTy()}, {"sA", boolTy()}, {"iA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tApp(tC("T.NoGlobExpr"), idxEA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), idxEA), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
										tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA")),
										tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), w("bA"), w("iA"))), mkSome(valTy(), w("vA"))),
									}, func(ph []proof.Term) proof.Term { return k(w, ph) })
								})
							}
							mot := tStepMotStmt(2, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									1: func(ea, _ []proof.Term) proof.Term {
										return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
											9: func(ra, _ []proof.Term) proof.Term { return mkPremsTy(ra[0], ra[1], ea[0], tidA, ll, gg, cc2) },
										}, sa[1])
									},
								}, sa[0])
							})
							hsMap := map[int]tStepMinorHandler{
								5: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
									return tApp(tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), rx, mkSome(valTy(), vv("v"))),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													9: func(ra, _ []proof.Term) proof.Term { return mkPremsTy(ra[0], ra[1], vv("id"), vv("tid"), ll, gg, cc2) },
												}, rx))
										},
										func(idx int, eExpr proof.Term, ra []proof.Term) proof.Term {
											if idx != 9 {
												return tLam("_", tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), eExpr, mkSome(valTy(), vv("v"))), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hevI", tApps(tC("CoreGo.EvalEq"), vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.index"), ra[0], ra[1]), mkSome(valTy(), vv("v"))), func(hevI proof.Term) proof.Term {
												return mkLamPrems(ra[0], ra[1], vv("id"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, _ []proof.Term) proof.Term {
													return tFalseRec(mkGoal(vv("id"), w("vA"), vv("tid"), ll, gg, cc2),
														evalNoneNeSome(vv("v"), tEvalEqToFn(vv("lh"), vv("gh"), tApps(tC("CoreGo.Expr.index"), ra[0], ra[1]), mkSome(valTy(), vv("v")), hevI)))
												})
											})
										}), ps[2])
								},
								6: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return tApp(tExprCases(vv("rhs"),
										func(rx proof.Term) proof.Term {
											return tArr(tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), rx),
												tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
													9: func(ra, _ []proof.Term) proof.Term { return mkPremsTy(ra[0], ra[1], vv("id"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")) },
												}, rx))
										},
										func(idx int, eExpr proof.Term, ra []proof.Term) proof.Term {
											if idx != 9 {
												return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), eExpr), func(proof.Term) proof.Term { return tTrueIntro() })
											}
											return tLam("hr", tApps(tC("CoreGo.HasExprGlobalRace"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), tApps(tC("CoreGo.Expr.index"), ra[0], ra[1])), func(hr proof.Term) proof.Term {
												return mkLamPrems(ra[0], ra[1], vv("id"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, _ []proof.Term) proof.Term {
													motHR := tLam("p0", listTy(accTy()), func(p0 proof.Term) proof.Term {
														return tLam("vc0", vcTy(), func(vc0 proof.Term) proof.Term {
															return tLam("t0", natTy(), func(t0 proof.Term) proof.Term {
																return tLam("e0", exprTy(), func(e0 proof.Term) proof.Term {
																	return tLam("_", tApps(tC("CoreGo.HasExprGlobalRace"), p0, vc0, t0, e0), func(proof.Term) proof.Term {
																		return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
																			8: func(_, _ []proof.Term) proof.Term { return tFalse() },
																			9: func(_, _ []proof.Term) proof.Term { return tFalse() },
																		}, e0)
																	})
																})
															})
														})
													})
													idxExpr := tApps(tC("CoreGo.Expr.index"), ra[0], ra[1])
													mG := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"a", natTy()}, {"ty", tyTy()}, {"tm", natTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("_", tApps(tC("CoreGo.VCGetEq"), w("vc0"), w("t0"), w("tm")), func(proof.Term) proof.Term {
															return tLam("_", mkRaceW7(w("p0"), w("vc0"), w("t0"), w("a"), tC("CoreGo.AccessKind.read"), w("tm"), mkBool(true)), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mC := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"ty", tyTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hx", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("x")), func(hx proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("x"), hx), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mBL := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", bopTy()}, {"l0", exprTy()}, {"r0", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hl", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("l0")), func(hl proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("l0"), hl), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mBR := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", bopTy()}, {"l0", exprTy()}, {"r0", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hr0", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("r0")), func(hr0 proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("r0"), hr0), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													mU := tLams([]tBnd{{"p0", listTy(accTy())}, {"vc0", vcTy()}, {"t0", natTy()}, {"op", uopTy()}, {"x", exprTy()}}, func(w func(string) proof.Term) proof.Term {
														return tLam("hx", tApps(tC("CoreGo.HasExprGlobalRace"), w("p0"), w("vc0"), w("t0"), w("x")), func(hx proof.Term) proof.Term {
															return tLam("_", tApps(motHR, w("p0"), w("vc0"), w("t0"), w("x"), hx), func(proof.Term) proof.Term { return tTrueIntro() })
														})
													})
													return tFalseRec(mkGoal(vv("id"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
														tApps(tC("CoreGo.HasExprGlobalRace.rec"), motHR, mG, mC, mBL, mBR, mU, tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), idxExpr, hr))
												})
											})
										}), ps[0])
								},
								80: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psI"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
									return mkLamPrems(vv("base"), vv("idxE"), vv("dst"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], ph[2])
										hpsI := tApps(tC("T.noExprRace_id_noglob"), vv("psB"), vv("vc'"), vv("tid"), vv("idxE"), vv("psI"), ps[3], ph[3])
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), w("bA"), tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), w("bA")), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[4], ps[4]))
										hbv := tIntInjBV(vv("bv"), vv("s"), w("bvA"), w("sA"), tEvalDet(vv("lh"), vv("gh"), vv("idxE"), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s")), ph[5], ps[5]))
										hidx := tEqTrans(natTy(), vv("idx"), tApp(tC("CoreGo.bvToNat"), vv("bv")), w("iA"),
											tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), vv("idx"), tBVToNatToFn(vv("bv"), vv("idx"), ps[6])),
											tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA"),
												tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("bv"), w("bvA"), hbv), ph[6]))
										hAddr1 := tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("idx"), vv("addr"), ps[7]))
										hAddr2 := tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("idx")) }), vv("bAddr"), w("bA"), hb)
										hAddr3 := tCong(natTy(), natTy(), tLam("y", natTy(), func(y proof.Term) proof.Term { return tApps(tC("Nat.add"), w("bA"), y) }), vv("idx"), w("iA"), hidx)
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), tApps(tC("Nat.add"), w("bA"), w("iA")), hAddr1,
											tEqTrans(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), tApps(tC("Nat.add"), w("bA"), vv("idx")), tApps(tC("Nat.add"), w("bA"), w("iA")), hAddr2, hAddr3))
										hLook := tEqSubst(natTy(), vv("addr"), tApps(tC("Nat.add"), w("bA"), w("iA")), func(a proof.Term) proof.Term {
											return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), a, mkSome(valTy(), vv("val")))
										}, ps[9], hAddr)
										hv := tHLookupDet(vv("gh"), tApps(tC("Nat.add"), w("bA"), w("iA")), w("vA"), vv("val"), ph[7], hLook)
										hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("vA")),
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[10])),
											tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), z) }), vv("val"), w("vA"), tEqSymm(valTy(), w("vA"), vv("val"), hv)))
										eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("vA")), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
										lp := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("vA")), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										eqC := tCong(locTy(), cfgTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term {
											return mkRunCfg(tC("CoreGo.Stmt.skip"), lx, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
										}), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, eqL)
										hpsAll := tEqTrans(listTy(accTy()), vv("psI"), vv("psB"), vv("ps"), hpsI, hpsB)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psI")), ph[0],
											tEqSubst(listTy(accTy()), vv("ps"), vv("psI"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psI"), vv("ps"), hpsAll)))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))), allPsp, eqC))
									})
								},
								81: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamPrems(vv("base"), vv("idxE"), vv("dst"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), tLocVC(vv("l")), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm")), mkBool(true))
										}, ps[5], ph[0])
										return tFalseRec(mkGoal(vv("dst"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), tLocVC(vv("l")), vv("addr"), tC("CoreGo.AccessKind.read"), vv("tm"), mkBool(true), ph[1], hr0)))
									})
								},
								82: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamPrems(vv("base"), vv("idxE"), vv("dst"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("dst"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[2]))
									})
								},
								83: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamPrems(vv("base"), vv("idxE"), vv("dst"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("dst"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("idxE"), ps[0], ph[3]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("bv"), v("sgn"), v("idx"), v("val"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2], h[3], h[4], h[5])
						})
					})
				})
			})
		})

	// ---- 7. T.inv_write_field (StepDet) ----
	e.defInv("T.inv_write_field",
		[]tBnd{
			{"p", progTy()}, {"base", exprTy()}, {"field", natTy()}, {"rhs", exprTy()},
			{"bAddr", natTy()}, {"val", valTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tApp(tC("T.NoGlobExpr"), v("rhs")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs"))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			ghp := tApps(tC("CoreGo.heapWrite"), v("gh"), tApps(tC("Nat.add"), v("bAddr"), v("field")), v("val"))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, ghp, v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.selector"), v("base"), v("field")), v("rhs"))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(fieldA, bAddrA, valA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								ghp := tApps(tC("CoreGo.heapWrite"), tGGH(gg), tApps(tC("Nat.add"), bAddrA, fieldA), valA)
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkLamP := func(baseA, fieldA, rhsA, tidA, ll, gg, cc2 proof.Term, k func(bA, vA proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams([]tBnd{{"bA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tApp(tC("T.NoGlobExpr"), rhsA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), rhsA), mkSome(valTy(), w("vA"))),
									}, func(ph []proof.Term) proof.Term { return k(w("bA"), w("vA"), ph) })
								})
							}
							mot := tStepMotStmt(2, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									8: func(la, _ []proof.Term) proof.Term {
										return tPis([]tBnd{{"bA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
											return tArrows([]proof.Term{
												tEq(natTy(), tidA, mkNat(0)),
												tApp(tC("T.AllTid0"), tGPS(gg)),
												tApp(tC("T.NoGlobExpr"), la[0]),
												tApp(tC("T.NoGlobExpr"), sa[1]),
												tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), la[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
												tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sa[1]), mkSome(valTy(), w("vA"))),
											}, mkGoal(la[1], w("bA"), w("vA"), tidA, ll, gg, cc2))
										})
									},
								}, sa[0])
							})
							hsMap := map[int]tStepMinorHandler{
								76: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psR"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
									return mkLamP(vv("base"), vv("field"), vv("rhs"), vv("tid"), ll, gg, cc2, func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], ph[2])
										hpsR := tApps(tC("T.noExprRace_id_noglob"), vv("psB"), vv("vc'"), vv("tid"), vv("rhs"), vv("psR"), ps[3], ph[3])
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), bA, tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), bA), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[4], ps[4]))
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), tApps(tC("Nat.add"), bA, vv("field")),
											tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("field"), vv("addr"), ps[5])),
											tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), bA, hb))
										hv := tEvalDet(vv("lh"), vv("gh"), vv("rhs"), vA, vv("val"), ph[5], ps[7])
										ghp := tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), bA, vv("field")), vA)
										hgh1 := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), vv("gh'"), tHeapWriteToFn(vv("gh"), vv("addr"), vv("val"), vv("gh'"), ps[8]))
										hgh2 := tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), a, vv("val")) }), vv("addr"), tApps(tC("Nat.add"), bA, vv("field")), hAddr)
										hgh3 := tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), bA, vv("field")), z) }), vv("val"), vA, hv)
										hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), ghp, hgh1, tEqTrans(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), bA, vv("field")), vv("val")), ghp, hgh2, hgh3))
										eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
										eqG := tCong(heapTy(), gTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkG(hh, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")) }), vv("gh'"), ghp, hgh)
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
											mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")), mkG(ghp, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")), eqL, eqG)
										hpsAll := tEqTrans(listTy(accTy()), vv("psR"), vv("psB"), vv("ps"), hpsR, hpsB)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psR")), ph[0],
											tEqSubst(listTy(accTy()), vv("ps"), vv("psR"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psR"), vv("ps"), hpsAll)))
										lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))), allPsp, eqC))
									})
								},
								77: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("field"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), tLocVC(vv("l")), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm")), mkBool(true))
										}, ps[3], ph[0])
										return tFalseRec(mkGoal(vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), tLocVC(vv("l")), vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm"), mkBool(true), ph[1], hr0)))
									})
								},
								78: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("field"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[2]))
									})
								},
								79: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("field"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("field"), bA, vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("rhs"), ps[0], ph[3]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("val"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2], h[3])
						})
					})
				})
			})
		})

	// ---- 8. T.inv_write_index (StepDet) ----
	e.defInv("T.inv_write_index",
		[]tBnd{
			{"p", progTy()}, {"base", exprTy()}, {"idxE", exprTy()}, {"rhs", exprTy()},
			{"bAddr", natTy()}, {"bv", bvTy()}, {"sgn", boolTy()}, {"idx", natTy()}, {"val", valTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tApp(tC("T.NoGlobExpr"), v("idxE")),
				tApp(tC("T.NoGlobExpr"), v("rhs")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("idxE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("sgn")))),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("idx")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("rhs")), mkSome(valTy(), v("val"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs"))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			ghp := tApps(tC("CoreGo.heapWrite"), v("gh"), tApps(tC("Nat.add"), v("bAddr"), v("idx")), v("val"))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, ghp, v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.index"), v("base"), v("idxE")), v("rhs"))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(bAddrA, idxA, valA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								ghp := tApps(tC("CoreGo.heapWrite"), tGGH(gg), tApps(tC("Nat.add"), bAddrA, idxA), valA)
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkLamP := func(baseA, idxEA, rhsA, tidA, ll, gg, cc2 proof.Term, k func(w func(string) proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams([]tBnd{{"bA", natTy()}, {"bvA", bvTy()}, {"sA", boolTy()}, {"iA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tApp(tC("T.NoGlobExpr"), idxEA),
										tApp(tC("T.NoGlobExpr"), rhsA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), idxEA), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
										tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA")),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), rhsA), mkSome(valTy(), w("vA"))),
									}, func(ph []proof.Term) proof.Term { return k(w, ph) })
								})
							}
							mot := tStepMotStmt(2, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
									9: func(la, _ []proof.Term) proof.Term {
										return tPis([]tBnd{{"bA", natTy()}, {"bvA", bvTy()}, {"sA", boolTy()}, {"iA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
											return tArrows([]proof.Term{
												tEq(natTy(), tidA, mkNat(0)),
												tApp(tC("T.AllTid0"), tGPS(gg)),
												tApp(tC("T.NoGlobExpr"), la[0]),
												tApp(tC("T.NoGlobExpr"), la[1]),
												tApp(tC("T.NoGlobExpr"), sa[1]),
												tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), la[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
												tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), la[1]), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
												tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA")),
												tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sa[1]), mkSome(valTy(), w("vA"))),
											}, mkGoal(w("bA"), w("iA"), w("vA"), tidA, ll, gg, cc2))
										})
									},
								}, sa[0])
							})
							hsMap := map[int]tStepMinorHandler{
								84: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psR"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
									return mkLamP(vv("base"), vv("idxE"), vv("rhs"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[2], ph[2])
										hpsI := tApps(tC("T.noExprRace_id_noglob"), vv("psB"), vv("vc'"), vv("tid"), vv("idxE"), vv("psI"), ps[3], ph[3])
										hpsR := tApps(tC("T.noExprRace_id_noglob"), vv("psI"), vv("vc'"), vv("tid"), vv("rhs"), vv("psR"), ps[4], ph[4])
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), w("bA"), tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), w("bA")), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[5], ps[5]))
										hbv := tIntInjBV(vv("bv"), vv("s"), w("bvA"), w("sA"), tEvalDet(vv("lh"), vv("gh"), vv("idxE"), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s")), ph[6], ps[6]))
										hidx := tEqTrans(natTy(), vv("idx"), tApp(tC("CoreGo.bvToNat"), vv("bv")), w("iA"),
											tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), vv("idx"), tBVToNatToFn(vv("bv"), vv("idx"), ps[7])),
											tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("iA"),
												tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("bv"), w("bvA"), hbv), ph[7]))
										hAddr1 := tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("idx"), vv("addr"), ps[8]))
										hAddr2 := tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("idx")) }), vv("bAddr"), w("bA"), hb)
										hAddr3 := tCong(natTy(), natTy(), tLam("y", natTy(), func(y proof.Term) proof.Term { return tApps(tC("Nat.add"), w("bA"), y) }), vv("idx"), w("iA"), hidx)
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), tApps(tC("Nat.add"), w("bA"), w("iA")), hAddr1,
											tEqTrans(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("idx")), tApps(tC("Nat.add"), w("bA"), vv("idx")), tApps(tC("Nat.add"), w("bA"), w("iA")), hAddr2, hAddr3))
										hv := tEvalDet(vv("lh"), vv("gh"), vv("rhs"), w("vA"), vv("val"), ph[8], ps[10])
										ghp := tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), w("bA"), w("iA")), w("vA"))
										hgh1 := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), vv("gh'"), tHeapWriteToFn(vv("gh"), vv("addr"), vv("val"), vv("gh'"), ps[11]))
										hgh2 := tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), a, vv("val")) }), vv("addr"), tApps(tC("Nat.add"), w("bA"), w("iA")), hAddr)
										hgh3 := tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), w("bA"), w("iA")), z) }), vv("val"), w("vA"), hv)
										hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), ghp, hgh1, tEqTrans(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("gh"), tApps(tC("Nat.add"), w("bA"), w("iA")), vv("val")), ghp, hgh2, hgh3))
										eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
										eqG := tCong(heapTy(), gTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkG(hh, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")) }), vv("gh'"), ghp, hgh)
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
											mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")), mkG(ghp, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")), eqL, eqG)
										hpsAll := tEqTrans(listTy(accTy()), vv("psR"), vv("psB"), vv("ps"), tEqTrans(listTy(accTy()), vv("psR"), vv("psI"), vv("psB"), hpsR, hpsI), hpsB)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psR")), ph[0],
											tEqSubst(listTy(accTy()), vv("ps"), vv("psR"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psR"), vv("ps"), hpsAll)))
										lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))), allPsp, eqC))
									})
								},
								85: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("idxE"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), tLocVC(vv("l")), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm")), mkBool(true))
										}, ps[5], ph[0])
										return tFalseRec(mkGoal(w("bA"), w("iA"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), tLocVC(vv("l")), vv("addr"), tC("CoreGo.AccessKind.write"), vv("tm"), mkBool(true), ph[1], hr0)))
									})
								},
								86: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("idxE"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("bA"), w("iA"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[2]))
									})
								},
								87: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("idxE"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("bA"), w("iA"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("idxE"), ps[0], ph[3]))
									})
								},
								88: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("idxE"), vv("rhs"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("bA"), w("iA"), w("vA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("rhs"), ps[0], ph[4]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("bv"), v("sgn"), v("idx"), v("val"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2], h[3], h[4], h[5], h[6])
						})
					})
				})
			})
		})

	// ---- 9. T.inv_makeSlice_ok ----
	e.defInv("T.inv_makeSlice_ok",
		[]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"lenE", exprTy()}, {"elemTy", tyTy()},
			{"bv", bvTy()}, {"sgn", boolTy()}, {"lenN", natTy()}, {"lenBV", bvTy()}, {"zv", valTy()},
			{"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("lenE")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("lenE")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("bv"), v("sgn")))),
				tEq(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), v("bv"))), mkBool(false)),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("bv")), v("lenN")),
				tEq(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), v("lenN")), v("lenBV")),
				tEq(valTy(), tApp(tC("CoreGo.zeroVal"), v("elemTy")), v("zv")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			base := tApp(tC("Nat.succ"), tGNA(v("g")))
			gh1 := tApps(tC("CoreGo.heapWrite"), tGGH(v("g")), tGNA(v("g")), tApps(tC("CoreGo.Val.int"), v("lenBV"), mkBool(true)))
			ghp := tApps(tC("CoreGo.initSliceHeap"), gh1, base, v("lenN"), v("zv"))
			nap := tApps(tC("Nat.add"), base, v("lenN"))
			lhp := tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), tApp(tC("CoreGo.Val.ptr"), base))
			return tArr(mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")), v("c2")),
				tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
					mkLoc(lhp, tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))),
					mkG(ghp, tGMS(v("g")), tGCS(v("g")), tGAV(v("g")), tGPS(v("g")), nap, tGObs(v("g"))))))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("hs", mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")), v("c2")), func(hs proof.Term) proof.Term {
				mkGoal := func(dstA, lenEA, elemTyA, tidA, ll, gg, cc2 proof.Term, w func(string) proof.Term) proof.Term {
					base := tApp(tC("Nat.succ"), tGNA(gg))
					gh1 := tApps(tC("CoreGo.heapWrite"), tGGH(gg), tGNA(gg), tApps(tC("CoreGo.Val.int"), w("lenBVA"), mkBool(true)))
					ghp := tApps(tC("CoreGo.initSliceHeap"), gh1, base, w("lenNA"), w("zvA"))
					nap := tApps(tC("Nat.add"), base, w("lenNA"))
					lhp := tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, tApp(tC("CoreGo.Val.ptr"), base))
					return tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(lhp, tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)),
						mkG(ghp, tGMS(gg), tGCS(gg), tGAV(gg), tGPS(gg), nap, tGObs(gg))))
				}
				mkPremsTy := func(dstA, lenEA, elemTyA, tidA, ll, gg, cc2 proof.Term) proof.Term {
					return tPis([]tBnd{{"bvA", bvTy()}, {"sA", boolTy()}, {"lenNA", natTy()}, {"lenBVA", bvTy()}, {"zvA", valTy()}}, func(w func(string) proof.Term) proof.Term {
						return tArrows([]proof.Term{
							tApp(tC("T.NoGlobExpr"), lenEA),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), lenEA), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
							tEq(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), w("bvA"))), mkBool(false)),
							tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("lenNA")),
							tEq(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), w("lenNA")), w("lenBVA")),
							tEq(valTy(), tApp(tC("CoreGo.zeroVal"), elemTyA), w("zvA")),
						}, mkGoal(dstA, lenEA, elemTyA, tidA, ll, gg, cc2, w))
					})
				}
				mkLamP := func(dstA, lenEA, elemTyA, tidA, ll, gg, cc2 proof.Term, k func(w func(string) proof.Term, ph []proof.Term) proof.Term) proof.Term {
					return tLams([]tBnd{{"bvA", bvTy()}, {"sA", boolTy()}, {"lenNA", natTy()}, {"lenBVA", bvTy()}, {"zvA", valTy()}}, func(w func(string) proof.Term) proof.Term {
						return tLamPrems([]proof.Term{
							tApp(tC("T.NoGlobExpr"), lenEA),
							tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), lenEA), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")))),
							tEq(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), w("bvA"))), mkBool(false)),
							tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("lenNA")),
							tEq(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), w("lenNA")), w("lenBVA")),
							tEq(valTy(), tApp(tC("CoreGo.zeroVal"), elemTyA), w("zvA")),
						}, func(ph []proof.Term) proof.Term { return k(w, ph) })
					})
				}
				mot := tStepMotStmt(32, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
					return mkPremsTy(sa[0], sa[1], sa[2], tidA, ll, gg, cc2)
				})
				hsMap := map[int]tStepMinorHandler{
					101: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
						gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
						cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")))
						return mkLamP(vv("dst"), vv("lenE"), vv("elemTy"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
							base := tApp(tC("Nat.succ"), vv("na"))
							hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
							hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("lenE"), vv("psL"), ps[1], ph[0])
							hbv := tIntInjBV(vv("bv"), vv("s"), w("bvA"), w("sA"), tEvalDet(vv("lh"), vv("gh"), vv("lenE"), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")), tApps(tC("CoreGo.Val.int"), vv("bv"), vv("s")), ph[1], ps[2]))
							hlen := tEqTrans(natTy(), vv("len"), tApp(tC("CoreGo.bvToNat"), vv("bv")), w("lenNA"),
								tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), vv("len"), tBVToNatToFn(vv("bv"), vv("len"), ps[4])),
								tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("bv")), tApp(tC("CoreGo.bvToNat"), w("bvA")), w("lenNA"),
									tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("bv"), w("bvA"), hbv), ph[3]))
							hlenBV := tEqTrans(bvTy(), vv("lenBV"), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), w("lenBVA"),
								tEqSymm(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), vv("lenBV"), ps[5]),
								tEqTrans(bvTy(), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), vv("len")), tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), w("lenNA")), w("lenBVA"),
									tCong(natTy(), bvTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return tApps(tC("CoreGo.natToBV"), tC("CoreGo.BitWidth.w64"), n) }), vv("len"), w("lenNA"), hlen), ph[4]))
							hzv := tEqTrans(valTy(), vv("zv"), tApp(tC("CoreGo.zeroVal"), vv("elemTy")), w("zvA"),
								tEqSymm(valTy(), tApp(tC("CoreGo.zeroVal"), vv("elemTy")), vv("zv"), tZeroValToFn(vv("elemTy"), vv("zv"), ps[6])), ph[5])
							gh1A := tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), w("lenBVA"), mkBool(true)))
							hgh1 := tEqTrans(heapTy(), vv("gh1"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true))), gh1A,
								tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true))), vv("gh1"), tHeapWriteToFn(vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), vv("lenBV"), mkBool(true)), vv("gh1"), ps[7])),
								tCong(bvTy(), heapTy(), tLam("b", bvTy(), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("na"), tApps(tC("CoreGo.Val.int"), b, mkBool(true))) }), vv("lenBV"), w("lenBVA"), hlenBV))
							ghpA := tApps(tC("CoreGo.initSliceHeap"), gh1A, base, w("lenNA"), w("zvA"))
							sInit0 := tEqSymm(heapTy(), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), vv("gh'"), tInitSliceToFn(vv("gh1"), base, vv("len"), vv("zv"), vv("gh'"), ps[8]))
							sInit1 := tCong(heapTy(), heapTy(), tLam("h", heapTy(), func(h proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), h, base, vv("len"), vv("zv")) }), vv("gh1"), gh1A, hgh1)
							sInit2 := tCong(natTy(), heapTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), gh1A, base, n, vv("zv")) }), vv("len"), w("lenNA"), hlen)
							sInit3 := tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.initSliceHeap"), gh1A, base, w("lenNA"), z) }), vv("zv"), w("zvA"), hzv)
							hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), ghpA, sInit0,
								tEqTrans(heapTy(), tApps(tC("CoreGo.initSliceHeap"), vv("gh1"), base, vv("len"), vv("zv")), tApps(tC("CoreGo.initSliceHeap"), gh1A, base, vv("len"), vv("zv")), ghpA, sInit1,
									tEqTrans(heapTy(), tApps(tC("CoreGo.initSliceHeap"), gh1A, base, vv("len"), vv("zv")), tApps(tC("CoreGo.initSliceHeap"), gh1A, base, w("lenNA"), vv("zv")), ghpA, sInit2, sInit3)))
							hna := tEqTrans(natTy(), vv("na'"), tApps(tC("Nat.add"), base, vv("len")), tApps(tC("Nat.add"), base, w("lenNA")),
								tEqSymm(natTy(), tApps(tC("Nat.add"), base, vv("len")), vv("na'"), tNatAddToFn(base, vv("len"), vv("na'"), ps[9])),
								tCong(natTy(), natTy(), tLam("n", natTy(), func(n proof.Term) proof.Term { return tApps(tC("Nat.add"), base, n) }), vv("len"), w("lenNA"), hlen))
							hlh := tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base), vv("lh'"), ps[10]))
							eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
							g1 := mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs"))
							g2 := mkG(ghpA, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs"))
							g3 := mkG(ghpA, vv("ms"), vv("cs"), vv("av"), vv("ps"), tApps(tC("Nat.add"), base, w("lenNA")), vv("obs"))
							eqG := tEqTrans(gTy(), g1, g2, g3,
								tCong(heapTy(), gTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkG(hh, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na'"), vv("obs")) }), vv("gh'"), ghpA, hgh),
								tEqCongGField(ghpA, vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("ps"), vv("na'"), tApps(tC("Nat.add"), base, w("lenNA")), vv("obs"), vv("obs"), hps, hna, tRefl(listTy(valTy()), vv("obs"))))
							return tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), tApp(tC("CoreGo.Val.ptr"), base)), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), g1, g3, eqL, eqG)
						})
					},
					113: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
						gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
						cOut := mkRunCfg(tApp(tC("CoreGo.Stmt.panic"), tApp(tC("CoreGo.Expr.lit"), tApp(tC("CoreGo.Lit.string"), tC("Nat.zero")))),
							mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psL"), vv("na"), vv("obs")))
						return mkLamP(vv("dst"), vv("lenE"), vv("elemTy"), vv("tid"), ll, gg, cOut, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
							hbv := tIntInjBV(vv("bv"), mkBool(true), w("bvA"), w("sA"), tEvalDet(vv("lh"), vv("gh"), vv("lenE"), tApps(tC("CoreGo.Val.int"), w("bvA"), w("sA")), tApps(tC("CoreGo.Val.int"), vv("bv"), mkBool(true)), ph[1], ps[2]))
							hSign := tEqTrans(boolTy(), mkBool(true), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), mkBool(false),
								tEqSymm(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), mkBool(true), ps[3]),
								tEqTrans(boolTy(), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), vv("bv"))), tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), w("bvA"))), mkBool(false),
									tCong(bvTy(), boolTy(), tLam("b", bvTy(), func(b proof.Term) proof.Term { return tApp(tC("CoreGo.bitsSign"), tApp(tC("CoreGo.BitVec.bits"), b)) }), vv("bv"), w("bvA"), hbv), ph[2]))
							return tFalseRec(mkGoal(vv("dst"), vv("lenE"), vv("elemTy"), vv("tid"), ll, gg, cOut, w), tApp(tC("T.true_ne_false"), hSign))
						})
					},
					114: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
						return mkLamP(vv("dst"), vv("lenE"), vv("elemTy"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
							return tFalseRec(mkGoal(vv("dst"), vv("lenE"), vv("elemTy"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), w),
								tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("lenE"), ps[0], ph[0]))
						})
					},
				}
				return tApps(tStepRec(mot, hsMap, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.makeSlice"), v("dst"), v("lenE"), v("elemTy")), v("l"), v("g")), v("c2"), hs),
					v("bv"), v("sgn"), v("lenN"), v("lenBV"), v("zv"), h[0], h[1], h[2], h[3], h[4], h[5])
			})
		})

	// ---- 10. T.inv_len_ok ----
	e.defInv("T.inv_len_ok",
		[]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dst", natTy()}, {"sliceE", exprTy()},
			{"bp", natTy()}, {"val", valTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("sliceE")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), tGGH(v("g")), v("sliceE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("bp"))))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(v("g")), v("bp")), mkSome(valTy(), v("val"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE")), v("l"), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
				mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), v("val")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), v("tid")), tLocFS(v("l"))),
				v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mkPremsTy := func(dstA, sliceEA, tidA, ll, gg, cc2 proof.Term) proof.Term {
				return tPis([]tBnd{{"bpA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tArrows([]proof.Term{
						tApp(tC("T.NoGlobExpr"), sliceEA),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sliceEA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bpA"))))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), w("bpA")), mkSome(valTy(), w("vA"))),
					}, tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, w("vA")), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll)), gg)))
				})
			}
			mkLamP := func(dstA, sliceEA, tidA, ll, gg, cc2 proof.Term, k func(bpA, vA proof.Term, ph []proof.Term) proof.Term) proof.Term {
				return tLams([]tBnd{{"bpA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
					return tLamPrems([]proof.Term{
						tApp(tC("T.NoGlobExpr"), sliceEA),
						tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sliceEA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("bpA"))))),
						tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), w("bpA")), mkSome(valTy(), w("vA"))),
					}, func(ph []proof.Term) proof.Term { return k(w("bpA"), w("vA"), ph) })
				})
			}
			mot := tStepMotStmt(33, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return mkPremsTy(sa[0], sa[1], tidA, ll, gg, cc2)
			})
			hsMap := map[int]tStepMinorHandler{
				102: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
					gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs")))
					return mkLamP(vv("dst"), vv("sliceE"), vv("tid"), ll, gg, cc2, func(bpA, vA proof.Term, ph []proof.Term) proof.Term {
						hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
						hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("sliceE"), vv("psS"), ps[1], ph[0])
						hsuc := tApps(tC("T.val_ptr_inj"), tApp(tC("Nat.succ"), vv("basePrev")), tApp(tC("Nat.succ"), bpA),
							tEvalDet(vv("lh"), vv("gh"), vv("sliceE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), bpA)), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("basePrev"))), ph[1], ps[2]))
						hbp := tApps(tC("T.nat_succ_inj"), vv("basePrev"), bpA, hsuc)
						hlk := tEqSubst(natTy(), vv("basePrev"), bpA, func(b proof.Term) proof.Term {
							return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), b, mkSome(valTy(), vv("val")))
						}, ps[3], hbp)
						hv := tEqSymm(valTy(), vA, vv("val"), tHLookupDet(vv("gh"), bpA, vA, vv("val"), ph[2], hlk))
						hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA),
							tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[4])),
							tCong(valTy(), heapTy(), tLam("w", valTy(), func(w proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w) }), vv("val"), vA, hv))
						eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hlh, hvc)
						eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("psS"), vv("ps"), hps)
						return tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
							mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs")), gg, eqL, eqG)
					})
				},
				103: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
					gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs")))
					return mkLamP(vv("dst"), vv("sliceE"), vv("tid"), ll, gg, cc2, func(bpA, vA proof.Term, ph []proof.Term) proof.Term {
						hn := tEvalDet(vv("lh"), vv("gh"), vv("sliceE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), bpA)), tC("CoreGo.Val.nil"), ph[1], ps[2])
						return tFalseRec(tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), gg)),
							tApps(tC("T.val_ptr_ne_nil"), tApp(tC("Nat.succ"), bpA), tEqSymm(valTy(), tC("CoreGo.Val.nil"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), bpA)), hn)))
					})
				},
				115: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return mkLamP(vv("dst"), vv("sliceE"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bpA, vA proof.Term, ph []proof.Term) proof.Term {
						return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
							mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(vv("l")), vv("dst"), vA), tLocDS(vv("l")), tLocPan(vv("l")), tApps(tC("CoreGo.vcTick"), tLocVC(vv("l")), vv("tid")), tLocFS(vv("l"))), vv("g"))),
							tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("sliceE"), ps[0], ph[0]))
					})
				},
			}
			return tApps(tStepRec(mot, hsMap, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.len"), v("dst"), v("sliceE")), v("l"), v("g")), v("c2"), h[3]),
				v("bp"), v("val"), h[0], h[1], h[2])
		})

	// ---- 11. T.inv_copy_ok (StepDet) ----
	e.defInv("T.inv_copy_ok",
		[]tBnd{
			{"p", progTy()}, {"dstE", exprTy()}, {"srcE", exprTy()},
			{"dp", natTy()}, {"sp", natTy()}, {"dbv", bvTy()}, {"dsgn", boolTy()}, {"sbv", bvTy()}, {"ssgn", boolTy()},
			{"dlen", natTy()}, {"slen", natTy()}, {"n", natTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("dstE")),
				tApp(tC("T.NoGlobExpr"), v("srcE")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("dstE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("dp"))))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("srcE")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), v("sp"))))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), v("dp")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("dbv"), v("dsgn")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), v("sp")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), v("sbv"), v("ssgn")))),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("dbv")), v("dlen")),
				tEq(natTy(), tApp(tC("CoreGo.bvToNat"), v("sbv")), v("slen")),
				tEq(natTy(), tApps(tC("Nat.min"), v("dlen"), v("slen")), v("n")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE"))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			ghp := tApps(tC("CoreGo.copySliceHeap"), v("gh"), tApp(tC("Nat.succ"), v("dp")), tApp(tC("Nat.succ"), v("sp")), v("n"))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, ghp, v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.copy"), v("dstE"), v("srcE"))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(dpA, spA, nA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								ghp := tApps(tC("CoreGo.copySliceHeap"), tGGH(gg), tApp(tC("Nat.succ"), dpA), tApp(tC("Nat.succ"), spA), nA)
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							bnds := []tBnd{{"dpA", natTy()}, {"spA", natTy()}, {"dbvA", bvTy()}, {"dsA", boolTy()}, {"sbvA", bvTy()}, {"ssA", boolTy()}, {"dlA", natTy()}, {"slA", natTy()}, {"nA", natTy()}}
							mkPrems := func(dstEA, srcEA, tidA, ll, gg proof.Term, w func(string) proof.Term) []proof.Term {
								return []proof.Term{
									tEq(natTy(), tidA, mkNat(0)),
									tApp(tC("T.AllTid0"), tGPS(gg)),
									tApp(tC("T.NoGlobExpr"), dstEA),
									tApp(tC("T.NoGlobExpr"), srcEA),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), dstEA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("dpA"))))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), srcEA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("spA"))))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), w("dpA")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("dbvA"), w("dsA")))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), w("spA")), mkSome(valTy(), tApps(tC("CoreGo.Val.int"), w("sbvA"), w("ssA")))),
									tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("dbvA")), w("dlA")),
									tEq(natTy(), tApp(tC("CoreGo.bvToNat"), w("sbvA")), w("slA")),
									tEq(natTy(), tApps(tC("Nat.min"), w("dlA"), w("slA")), w("nA")),
								}
							}
							mkLamP := func(dstEA, srcEA, tidA, ll, gg, cc2 proof.Term, k func(w func(string) proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams(bnds, func(w func(string) proof.Term) proof.Term {
									return tLamPrems(mkPrems(dstEA, srcEA, tidA, ll, gg, w), func(ph []proof.Term) proof.Term { return k(w, ph) })
								})
							}
							mot := tStepMotStmt(34, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tPis(bnds, func(w func(string) proof.Term) proof.Term {
									return tArrows(mkPrems(sa[0], sa[1], tidA, ll, gg, w), mkGoal(w("dpA"), w("spA"), w("nA"), tidA, ll, gg, cc2))
								})
							})
							hsMap := map[int]tStepMinorHandler{
								104: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hpsD := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("dstE"), vv("psD"), ps[1], ph[2])
										hpsS := tApps(tC("T.noExprRace_id_noglob"), vv("psD"), vv("vc'"), vv("tid"), vv("srcE"), vv("psS"), ps[2], ph[3])
										hpsEq := tEqTrans(listTy(accTy()), vv("psS"), vv("psD"), vv("ps"), hpsS, hpsD)
										hAllS := tEqSubst(listTy(accTy()), vv("ps"), vv("psS"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psS"), vv("ps"), hpsEq))
										hdp := tApps(tC("T.nat_succ_inj"), vv("dstPrev"), w("dpA"), tApps(tC("T.val_ptr_inj"), tApp(tC("Nat.succ"), vv("dstPrev")), tApp(tC("Nat.succ"), w("dpA")), tEvalDet(vv("lh"), vv("gh"), vv("dstE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("dpA"))), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("dstPrev"))), ph[4], ps[3])))
										hsp := tApps(tC("T.nat_succ_inj"), vv("srcPrev"), w("spA"), tApps(tC("T.val_ptr_inj"), tApp(tC("Nat.succ"), vv("srcPrev")), tApp(tC("Nat.succ"), w("spA")), tEvalDet(vv("lh"), vv("gh"), vv("srcE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("spA"))), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), vv("srcPrev"))), ph[5], ps[4])))
										hlD := tEqSubst(natTy(), vv("dstPrev"), w("dpA"), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), b, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("dbv"), vv("dsgn")))) }, ps[5], hdp)
										hlS := tEqSubst(natTy(), vv("srcPrev"), w("spA"), func(b proof.Term) proof.Term { return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), b, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), vv("sbv"), vv("ssgn")))) }, ps[6], hsp)
										hdbv := tIntInjBV(vv("dbv"), vv("dsgn"), w("dbvA"), w("dsA"), tEqSymm(valTy(), tApps(tC("CoreGo.Val.int"), w("dbvA"), w("dsA")), tApps(tC("CoreGo.Val.int"), vv("dbv"), vv("dsgn")), tHLookupDet(vv("gh"), w("dpA"), tApps(tC("CoreGo.Val.int"), w("dbvA"), w("dsA")), tApps(tC("CoreGo.Val.int"), vv("dbv"), vv("dsgn")), ph[6], hlD)))
										hsbv := tIntInjBV(vv("sbv"), vv("ssgn"), w("sbvA"), w("ssA"), tEqSymm(valTy(), tApps(tC("CoreGo.Val.int"), w("sbvA"), w("ssA")), tApps(tC("CoreGo.Val.int"), vv("sbv"), vv("ssgn")), tHLookupDet(vv("gh"), w("spA"), tApps(tC("CoreGo.Val.int"), w("sbvA"), w("ssA")), tApps(tC("CoreGo.Val.int"), vv("sbv"), vv("ssgn")), ph[7], hlS)))
										hdl := tEqTrans(natTy(), vv("dlen"), tApp(tC("CoreGo.bvToNat"), vv("dbv")), w("dlA"), tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("dbv")), vv("dlen"), tBVToNatToFn(vv("dbv"), vv("dlen"), ps[7])),
											tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("dbv")), tApp(tC("CoreGo.bvToNat"), w("dbvA")), w("dlA"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("dbv"), w("dbvA"), hdbv), ph[8]))
										hsl := tEqTrans(natTy(), vv("slen"), tApp(tC("CoreGo.bvToNat"), vv("sbv")), w("slA"), tEqSymm(natTy(), tApp(tC("CoreGo.bvToNat"), vv("sbv")), vv("slen"), tBVToNatToFn(vv("sbv"), vv("slen"), ps[8])),
											tEqTrans(natTy(), tApp(tC("CoreGo.bvToNat"), vv("sbv")), tApp(tC("CoreGo.bvToNat"), w("sbvA")), w("slA"), tCong(bvTy(), natTy(), tC("CoreGo.bvToNat"), vv("sbv"), w("sbvA"), hsbv), ph[9]))
										hn := tEqTrans(natTy(), vv("n"), tApps(tC("Nat.min"), vv("dlen"), vv("slen")), w("nA"),
											tEqSymm(natTy(), tApps(tC("Nat.min"), vv("dlen"), vv("slen")), vv("n"), tNatMinToFn(vv("dlen"), vv("slen"), vv("n"), ps[9])),
											tEqTrans(natTy(), tApps(tC("Nat.min"), vv("dlen"), vv("slen")), tApps(tC("Nat.min"), w("dlA"), w("slA")), w("nA"),
												tEqTrans(natTy(), tApps(tC("Nat.min"), vv("dlen"), vv("slen")), tApps(tC("Nat.min"), w("dlA"), vv("slen")), tApps(tC("Nat.min"), w("dlA"), w("slA")),
													tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.min"), x, vv("slen")) }), vv("dlen"), w("dlA"), hdl),
													tCong(natTy(), natTy(), tLam("y", natTy(), func(y proof.Term) proof.Term { return tApps(tC("Nat.min"), w("dlA"), y) }), vv("slen"), w("slA"), hsl)), ph[10]))
										dB1, sB1 := tApp(tC("Nat.succ"), vv("dstPrev")), tApp(tC("Nat.succ"), vv("srcPrev"))
										dB2, sB2 := tApp(tC("Nat.succ"), w("dpA")), tApp(tC("Nat.succ"), w("spA"))
										ghp := tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, sB2, w("nA"))
										hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB1, sB1, vv("n")), ghp,
											tEqSymm(heapTy(), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB1, sB1, vv("n")), vv("gh'"), tCopySliceToFn(vv("gh"), dB1, sB1, vv("n"), vv("gh'"), ps[12])),
											tEqTrans(heapTy(), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB1, sB1, vv("n")), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, sB1, vv("n")), ghp,
												tCong(natTy(), heapTy(), tLam("d", natTy(), func(d proof.Term) proof.Term { return tApps(tC("CoreGo.copySliceHeap"), vv("gh"), d, sB1, vv("n")) }), dB1, dB2, tCong(natTy(), natTy(), tC("Nat.succ"), vv("dstPrev"), w("dpA"), hdp)),
												tEqTrans(heapTy(), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, sB1, vv("n")), tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, sB2, vv("n")), ghp,
													tCong(natTy(), heapTy(), tLam("s", natTy(), func(s proof.Term) proof.Term { return tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, s, vv("n")) }), sB1, sB2, tCong(natTy(), natTy(), tC("Nat.succ"), vv("srcPrev"), w("spA"), hsp)),
													tCong(natTy(), heapTy(), tLam("k", natTy(), func(k proof.Term) proof.Term { return tApps(tC("CoreGo.copySliceHeap"), vv("gh"), dB2, sB2, k) }), vv("n"), w("nA"), hn))))
										hNC0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.NoCopySliceRace"), vv("psS"), vv("vc'"), t, vv("tm"), dB1, sB1, tC("Nat.zero"), vv("n"), vv("ps'"))
										}, ps[11], ph[0])
										hAllPsp := tApps(tC("T.noCopy_allTid0"), vv("psS"), vv("vc'"), vv("tm"), dB1, sB1, tC("Nat.zero"), vv("n"), vv("ps'"), hNC0, hAllS)
										eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
										eqG := tCong(heapTy(), gTy(), tLam("hh", heapTy(), func(hh proof.Term) proof.Term { return mkG(hh, vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")) }), vv("gh'"), ghp, hgh)
										lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), mkG(ghp, vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")), eqL, eqG)
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, vv("ps'"), tAndI(tApp(tC("T.AllTid0"), vv("ps'")), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))), hAllPsp, eqC))
									})
								},
								116: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs")))
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("dpA"), w("spA"), w("nA"), vv("tid"), ll, gg, cc2),
											tApps(tC("T.val_ptr_ne_nil"), tApp(tC("Nat.succ"), w("dpA")), tEqSymm(valTy(), tC("CoreGo.Val.nil"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("dpA"))), tEvalDet(vv("lh"), vv("gh"), vv("dstE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("dpA"))), tC("CoreGo.Val.nil"), ph[4], ps[3]))))
									})
								},
								117: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psS"), vv("na"), vv("obs")))
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("dpA"), w("spA"), w("nA"), vv("tid"), ll, gg, cc2),
											tApps(tC("T.val_ptr_ne_nil"), tApp(tC("Nat.succ"), w("spA")), tEqSymm(valTy(), tC("CoreGo.Val.nil"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("spA"))), tEvalDet(vv("lh"), vv("gh"), vv("srcE"), tApp(tC("CoreGo.Val.ptr"), tApp(tC("Nat.succ"), w("spA"))), tC("CoreGo.Val.nil"), ph[5], ps[3]))))
									})
								},
								118: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("dpA"), w("spA"), w("nA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("dstE"), ps[0], ph[2]))
									})
								},
								119: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(w("dpA"), w("spA"), w("nA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("srcE"), ps[0], ph[3]))
									})
								},
								120: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dstE"), vv("srcE"), vv("tid"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hpsD := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("dstE"), vv("psD"), ps[1], ph[2])
										hpsS := tApps(tC("T.noExprRace_id_noglob"), vv("psD"), vv("vc'"), vv("tid"), vv("srcE"), vv("psS"), ps[2], ph[3])
										hpsEq := tEqTrans(listTy(accTy()), vv("psS"), vv("psD"), vv("ps"), hpsS, hpsD)
										hAllS := tEqSubst(listTy(accTy()), vv("ps"), vv("psS"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psS"), vv("ps"), hpsEq))
										hR0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasCopySliceRace"), vv("psS"), vv("vc'"), t, vv("tm"), tApp(tC("Nat.succ"), vv("dstPrev")), tApp(tC("Nat.succ"), vv("srcPrev")), tC("Nat.zero"), vv("n"))
										}, ps[11], ph[0])
										return tFalseRec(mkGoal(w("dpA"), w("spA"), w("nA"), vv("tid"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasCopyRace_allTid0"), vv("psS"), vv("vc'"), vv("tm"), tApp(tC("Nat.succ"), vv("dstPrev")), tApp(tC("Nat.succ"), vv("srcPrev")), tC("Nat.zero"), vv("n"), hR0, hAllS))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("dp"), v("sp"), v("dbv"), v("dsgn"), v("sbv"), v("ssgn"), v("dlen"), v("slen"), v("n"),
								tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8])
						})
					})
				})
			})
		})

}

func (e *tEnv) buildTenantLiftsAndSys() {
	// Helper: T.list_def_nil_ne_cons & T.list_fr_nil_ne_cons
	e.defInv("T.list_def_nil_ne_cons",
		[]tBnd{{"x", defTy()}, {"xs", listTy(defTy())}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(listTy(defTy()), mkNil(defTy()), mkCons(defTy(), v("x"), v("xs")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(listTy(defTy()), mkNil(defTy()), mkCons(defTy(), v("x"), v("xs")),
				func(l proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }),
						tTrue(), tLam("_", defTy(), func(proof.Term) proof.Term { return tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), l)
				}, tTrueIntro(), h[0])
		})
	e.defInv("T.list_fr_nil_ne_cons",
		[]tBnd{{"x", frTy()}, {"xs", listTy(frTy())}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(listTy(frTy()), mkNil(frTy()), mkCons(frTy(), v("x"), v("xs")))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tEqSubst(listTy(frTy()), mkNil(frTy()), mkCons(frTy(), v("x"), v("xs")),
				func(l proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
						tTrue(), tLam("_", frTy(), func(proof.Term) proof.Term { return tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), l)
				}, tTrueIntro(), h[0])
		})

	// T.retRun_noDef_consFr_noStep: `returnRun res` with `ds = []` and `fs = f0 :: fs` cannot step!
	e.defInv("T.retRun_noDef_consFr_noStep",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"res", listTy(exprTy())}, {"lh", heapTy()}, {"pan", panTy()}, {"vc", vcTy()}, {"f0", frTy()}, {"fs", listTy(frTy())}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				mkStep(v("p"), v("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), mkLoc(v("lh"), mkNil(defTy()), v("pan"), v("vc"), mkCons(frTy(), v("f0"), v("fs"))), v("g")), v("c2")),
			}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tStepMotStmt(9, func(_, _ proof.Term, _ []proof.Term, ll, _, _ proof.Term) proof.Term {
				return tLocUnpack(ll, func(_, dsA, _, _, fsA proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }),
						tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
							tTrue(),
							tLam("_", frTy(), func(proof.Term) proof.Term { return tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tFalse() }) }) }), fsA),
						tLam("_", defTy(), func(proof.Term) proof.Term { return tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }), dsA)
				})
			})
			return tStepRec(mot, nil, v("p"), v("tid"),
				mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), v("res")), mkLoc(v("lh"), mkNil(defTy()), v("pan"), v("vc"), mkCons(frTy(), v("f0"), v("fs"))), v("g")), v("c2"), h[0])
		})

	// T.isRetRun_noRun (for ds = [], fs = f0 :: fs inside callRun) — T.inv_callRun_return uses T.retRun_noDef_consFr_noStep!
	e.defInv("T.inv_callRun_ret",
		[]tBnd{
			{"p", progTy()}, {"tid", natTy()}, {"dsts", listTy(natTy())}, {"res", listTy(exprTy())}, {"vals", listTy(valTy())},
			{"ch", heapTy()}, {"slh", heapTy()}, {"sds", listTy(defTy())}, {"span", panTy()}, {"vc", vcTy()}, {"fs", listTy(frTy())},
			{"g", gTy()}, {"c2", cfgTy()},
		},
		func(v func(string) proof.Term) []proof.Term {
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), v("sds"), v("span"))
			isConsRes := tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
				tFalse(),
				tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }),
				v("res"))
			return []proof.Term{
				isConsRes,
				tApp(tC("T.NoGlobList"), v("res")),
				tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), v("ch"), tGGH(v("g")), v("res")), mkSome(listTy(valTy()), v("vals"))),
				mkStep(v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
					mkLoc(v("ch"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), fr, v("fs"))), v("g")), v("c2")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(cfgTy(), v("c2"), mkRunCfg(tC("CoreGo.Stmt.skip"),
				mkLoc(tApps(tC("T.bpAux"), v("dsts"), v("vals"), v("slh")), v("sds"), v("span"), tApps(tC("CoreGo.vcTick"), v("vc"), v("tid")), v("fs")), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			fr := tApps(tC("CoreGo.CallFrame.mk"), v("dsts"), v("slh"), v("sds"), v("span"))
			mkGoalProp := func(tidA, ll, gg, cc2 proof.Term, ra0 proof.Term) proof.Term {
				return tLocUnpack(ll, func(chA, dsA, _, vcA, fsA proof.Term) proof.Term {
					return tApps(tC("List.rec", tL1), defTy(), tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tProp }),
						tApps(tC("List.rec", tL1), frTy(), tLam("_", listTy(frTy()), func(proof.Term) proof.Term { return tProp }),
							tTrue(),
							tLam("f0", frTy(), func(f0 proof.Term) proof.Term {
								return tLam("fsR", listTy(frTy()), func(fsR proof.Term) proof.Term {
									return tLam("_", tProp, func(proof.Term) proof.Term {
										return tApps(tC("CoreGo.CallFrame.rec", tL1), tLam("_", frTy(), func(proof.Term) proof.Term { return tProp }),
											tLam("fd", listTy(natTy()), func(fd proof.Term) proof.Term {
												return tLam("flh", heapTy(), func(flh proof.Term) proof.Term {
													return tLam("fds", listTy(defTy()), func(fds proof.Term) proof.Term {
														return tLam("fpan", panTy(), func(fpan proof.Term) proof.Term {
															isCons := tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
																tFalse(),
																tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }),
																ra0)
															return tPi("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
																return tArr(isCons,
																	tArr(tApp(tC("T.NoGlobList"), ra0),
																		tArr(tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), chA, tGGH(gg), ra0), mkSome(listTy(valTy()), vsA)),
																			tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"),
																				mkLoc(tApps(tC("T.bpAux"), fd, vsA, flh), fds, fpan, tApps(tC("CoreGo.vcTick"), vcA, tidA), fsR), gg)))))
															})
														})
													})
												})
											}), f0)
									})
								})
							}), fsA),
						tLam("_", defTy(), func(proof.Term) proof.Term { return tLam("_", listTy(defTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }),
						dsA)
				})
			}
			killInner := func(vv func(string) proof.Term, cIn, cOut proof.Term) proof.Term {
				return tStmtCases(vv("b"),
					func(bx proof.Term) proof.Term {
						return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(bx, vv("l"), vv("g")), cIn),
							tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
								9: func(ra []proof.Term) proof.Term {
									return mkGoalProp(vv("tid"), vv("l"), vv("g"), cOut, ra[0])
								},
							}, bx))
					},
					func(idx int, sExpr proof.Term, ra []proof.Term) proof.Term {
						if idx != 9 {
							return tLam("_", mkStep(vv("p"), vv("tid"), mkRunCfg(sExpr, vv("l"), vv("g")), cIn), func(proof.Term) proof.Term { return tTrueIntro() })
						}
						return tLam("hSt", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), vv("l"), vv("g")), cIn), func(hSt proof.Term) proof.Term {
							return tApps(tC("CoreGo.LocalState.rec", tL0),
								tLam("lx", locTy(), func(lx proof.Term) proof.Term {
									return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), lx, vv("g")), cIn),
										mkGoalProp(vv("tid"), lx, vv("g"), cOut, ra[0]))
								}),
								tLam("chA", heapTy(), func(chA proof.Term) proof.Term {
									return tLam("dsA", listTy(defTy()), func(dsA proof.Term) proof.Term {
										return tLam("panA", panTy(), func(panA proof.Term) proof.Term {
											return tLam("vcA", vcTy(), func(vcA proof.Term) proof.Term {
												return tLam("fsA", listTy(frTy()), func(fsA proof.Term) proof.Term {
													return tLam("hStL", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, dsA, panA, vcA, fsA), vv("g")), cIn), func(hStL proof.Term) proof.Term {
														dMot := tLam("dx", listTy(defTy()), func(dx proof.Term) proof.Term {
															return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, dx, panA, vcA, fsA), vv("g")), cIn),
																mkGoalProp(vv("tid"), mkLoc(chA, dx, panA, vcA, fsA), vv("g"), cOut, ra[0]))
														})
														fMot := tLam("fx", listTy(frTy()), func(fx proof.Term) proof.Term {
															return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, mkNil(defTy()), panA, vcA, fx), vv("g")), cIn),
																mkGoalProp(vv("tid"), mkLoc(chA, mkNil(defTy()), panA, vcA, fx), vv("g"), cOut, ra[0]))
														})
														return tApps(tC("List.rec", tL0), defTy(), dMot,
															tLam("hSt0", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, mkNil(defTy()), panA, vcA, fsA), vv("g")), cIn), func(hSt0 proof.Term) proof.Term {
																return tApps(tC("List.rec", tL0), frTy(), fMot,
																	tLam("_", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, mkNil(defTy()), panA, vcA, mkNil(frTy())), vv("g")), cIn), func(proof.Term) proof.Term { return tTrueIntro() }),
																	tLam("f0", frTy(), func(f0 proof.Term) proof.Term {
																		return tLam("fsR", listTy(frTy()), func(fsR proof.Term) proof.Term {
																			return tLam("_ih", tApp(fMot, fsR), func(proof.Term) proof.Term {
																				return tLam("hSt1", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, mkNil(defTy()), panA, vcA, mkCons(frTy(), f0, fsR)), vv("g")), cIn), func(hSt1 proof.Term) proof.Term {
																					hFalse := tApps(tC("T.retRun_noDef_consFr_noStep"), vv("p"), vv("tid"), ra[0], chA, panA, vcA, f0, fsR, vv("g"), cIn, hSt1)
																					return tFalseRec(mkGoalProp(vv("tid"), mkLoc(chA, mkNil(defTy()), panA, vcA, mkCons(frTy(), f0, fsR)), vv("g"), cOut, ra[0]), hFalse)
																				})
																			})
																		})
																	}), fsA, hSt0)
															}),
															tLam("d0", defTy(), func(d0 proof.Term) proof.Term {
																return tLam("dsR", listTy(defTy()), func(dsR proof.Term) proof.Term {
																	return tLam("_ih", tApp(dMot, dsR), func(proof.Term) proof.Term {
																		return tLam("_", mkStep(vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), ra[0]), mkLoc(chA, mkCons(defTy(), d0, dsR), panA, vcA, fsA), vv("g")), cIn), func(proof.Term) proof.Term { return tTrueIntro() })
																	})
																})
															}),
															dsA, hStL)
													})
												})
											})
										})
									})
								}), vv("l"), hSt)
						})
					})
			}
			mot := tStepMotStmt(27, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
				return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
					9: func(ra []proof.Term) proof.Term { return mkGoalProp(tidA, ll, gg, cc2, ra[0]) },
				}, sa[1])
			})
			hsMap := map[int]tStepMinorHandler{
				65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					cIn := mkRunCfg(vv("b'"), vv("l'"), vv("g'"))
					cOut := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
					return tApp(killInner(vv, cIn, cOut), ps[0])
				},
				66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					return tApp(killInner(vv, tC("CoreGo.Config.ub"), tC("CoreGo.Config.ub")), ps[0])
				},
				67: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					isCons := tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
						tFalse(),
						tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }),
						vv("res"))
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("_hc", isCons, func(proof.Term) proof.Term {
							return tLam("hng", tApp(tC("T.NoGlobList"), vv("res")), func(hng proof.Term) proof.Term {
								return tLam("hev", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), vsA)), func(hev proof.Term) proof.Term {
									hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
									hps := tApps(tC("T.noListRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("res"), vv("ps'"), ps[1], hng)
									hvs := tApps(tC("T.opt_vals_some_inj"), vv("vals"), vsA, tEqTrans(optTy(listTy(valTy())), mkSome(listTy(valTy()), vv("vals")), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), vsA),
										tEqSymm(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), vv("gh"), vv("res")), mkSome(listTy(valTy()), vv("vals")), tEvalListEqToFn(vv("calleeH"), vv("gh"), vv("res"), mkSome(listTy(valTy()), vv("vals")), ps[2])), hev))
									hbp := tEqTrans(heapTy(), vv("savedLh'"), tApps(tC("T.bpAux"), vv("dsts"), vv("vals"), vv("savedLh")), tApps(tC("T.bpAux"), vv("dsts"), vsA, vv("savedLh")),
										tEqSymm(heapTy(), tApps(tC("T.bpAux"), vv("dsts"), vv("vals"), vv("savedLh")), vv("savedLh'"), tBindParamsToFn(vv("savedLh"), vv("dsts"), vv("vals"), vv("savedLh'"), ps[3])),
										tCong(listTy(valTy()), heapTy(), tLam("w", listTy(valTy()), func(w proof.Term) proof.Term { return tApps(tC("T.bpAux"), vv("dsts"), w, vv("savedLh")) }), vv("vals"), vsA, hvs))
									eqL := tLocEq(vv("savedLh'"), tApps(tC("T.bpAux"), vv("dsts"), vsA, vv("savedLh")), vv("savedDs"), vv("savedPan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), hbp, hvc)
									eqG := tCong(listTy(accTy()), gTy(), tLam("q", listTy(accTy()), func(q proof.Term) proof.Term { return mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")) }), vv("ps'"), vv("ps"), hps)
									return tRunEq(tC("CoreGo.Stmt.skip"),
										mkLoc(vv("savedLh'"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs")),
										mkLoc(tApps(tC("T.bpAux"), vv("dsts"), vsA, vv("savedLh")), vv("savedDs"), vv("savedPan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")),
										mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")),
										mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
								})
							})
						})
					})
				},
				68: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
					isCons := tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
						tFalse(),
						tLam("_", exprTy(), func(proof.Term) proof.Term { return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tLam("_", tProp, func(proof.Term) proof.Term { return tTrue() }) }) }),
						vv("res"))
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("_hc", isCons, func(proof.Term) proof.Term {
							return tLam("hng", tApp(tC("T.NoGlobList"), vv("res")), func(hng proof.Term) proof.Term {
								return tLam("_", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), tGGH(vv("g")), vv("res")), mkSome(listTy(valTy()), vsA)), func(proof.Term) proof.Term {
									return tFalseRec(tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(tC("CoreGo.Stmt.skip"),
										mkLoc(tApps(tC("T.bpAux"), vv("dsts"), vsA, vv("savedLh")), vv("savedDs"), vv("savedPan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), vv("g"))),
										tApps(tC("T.noHasListRace_noglob"), tGPS(vv("g")), vv("vc"), vv("tid"), vv("res"), ps[0], hng))
								})
							})
						})
					})
				},
				69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
					nilE := mkNil(exprTy())
					return tLam("vsA", listTy(valTy()), func(vsA proof.Term) proof.Term {
						return tLam("hf", tFalse(), func(hf proof.Term) proof.Term {
							return tLam("_", tApp(tC("T.NoGlobList"), nilE), func(proof.Term) proof.Term {
								return tLam("_", tEq(optTy(listTy(valTy())), tApps(tC("CoreGo.evalExprList"), vv("calleeH"), tGGH(vv("g")), nilE), mkSome(listTy(valTy()), vsA)), func(proof.Term) proof.Term {
									return tFalseRec(tEq(cfgTy(), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g")),
										mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(tApps(tC("T.bpAux"), vv("dsts"), vsA, vv("savedLh")), vv("savedDs"), vv("savedPan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs")), vv("g"))), hf)
								})
							})
						})
					})
				},
			}
			return tApps(tStepRec(mot, hsMap, v("p"), v("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), tApp(tC("CoreGo.Stmt.returnRun"), v("res"))),
				mkLoc(v("ch"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkCons(frTy(), fr, v("fs"))), v("g")), v("c2"), h[3]),
				v("vals"), h[0], h[1], h[2])
		})


	// ---- KVMap extra inversions: initMutex, lock, unlock, atomicLoadPtr, atomicAddPtr ----
	tEvalDet := func(lh, gh, ex, v1, v2, h1, h2 proof.Term) proof.Term {
		return tEqSymm(valTy(), v1, v2, tApps(tC("T.opt_val_some_inj"), v1, v2,
			tEqTrans(optTy(valTy()), mkSome(valTy(), v1), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v2),
				tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), lh, gh, ex), mkSome(valTy(), v1), h1),
				tEvalEqToFn(lh, gh, ex, mkSome(valTy(), v2), h2))))
	}
	e.defInv("T.inv_initMutex",
		[]tBnd{
			{"p", progTy()}, {"base", exprTy()}, {"field", natTy()}, {"bAddr", natTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field"))
			addr := tApps(tC("Nat.add"), v("bAddr"), v("field"))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0)), tLocFS(v("l")))
			ghp := tApps(tC("CoreGo.heapWrite"), v("gh"), addr, tApp(tC("CoreGo.Val.mutex"), addr))
			msp := tApps(tC("CoreGo.mutexWrite"), v("ms"), addr, tApp(tC("CoreGo.MutexState.unlocked"), mkNil(prodTy(natTy(), natTy()))))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, ghp, msp, v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.initMutex"), v("base"), v("field"))
			emptyVC := mkNil(prodTy(natTy(), natTy()))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(baseA, fieldA, bA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								addrA := tApps(tC("Nat.add"), bA, fieldA)
								lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA), tLocFS(ll))
								ghp := tApps(tC("CoreGo.heapWrite"), tGGH(gg), addrA, tApp(tC("CoreGo.Val.mutex"), addrA))
								msp := tApps(tC("CoreGo.mutexWrite"), tGMS(gg), addrA, tApp(tC("CoreGo.MutexState.unlocked"), emptyVC))
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, msp, tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkPremsTy := func(baseA, fieldA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								return tPi("bA", natTy(), func(bA proof.Term) proof.Term {
									return tArrows([]proof.Term{
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
									}, mkGoal(baseA, fieldA, bA, tidA, ll, gg, cc2))
								})
							}
							mkLamP := func(baseA, fieldA, tidA, ll, gg, cc2 proof.Term, k func(bA proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLam("bA", natTy(), func(bA proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), bA))),
									}, func(ph []proof.Term) proof.Term { return k(bA, ph) })
								})
							}
							mot := tStepMotStmt(31, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return mkPremsTy(sa[0], sa[1], tidA, ll, gg, cc2)
							})
							hsMap := map[int]tStepMinorHandler{
								100: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")))
									return mkLamP(vv("base"), vv("field"), vv("tid"), ll, gg, cc2, func(bA proof.Term, ph []proof.Term) proof.Term {
										hvc := tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[0]))
										hps := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc'"), vv("tid"), vv("base"), vv("psB"), ps[1], ph[1])
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), bA, tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), bA), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[2], ps[2]))
										addrA := tApps(tC("Nat.add"), bA, vv("field"))
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addrA,
											tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("field"), vv("addr"), ps[3])),
											tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), bA, hb))
										ghp := tApps(tC("CoreGo.heapWrite"), vv("gh"), addrA, tApp(tC("CoreGo.Val.mutex"), addrA))
										msp := tApps(tC("CoreGo.mutexWrite"), vv("ms"), addrA, tApp(tC("CoreGo.MutexState.unlocked"), emptyVC))
										hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), ghp,
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr"))), vv("gh'"), tHeapWriteToFn(vv("gh"), vv("addr"), tApp(tC("CoreGo.Val.mutex"), vv("addr")), vv("gh'"), ps[4])),
											tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), a, tApp(tC("CoreGo.Val.mutex"), a)) }), vv("addr"), addrA, hAddr))
										hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), emptyVC)), msp,
											tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), emptyVC)), vv("ms'"), tMutexWriteToFn(vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), emptyVC), vv("ms'"), ps[5])),
											tCong(natTy(), muMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), a, tApp(tC("CoreGo.MutexState.unlocked"), emptyVC)) }), vv("addr"), addrA, hAddr))
										lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"))
										eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid")), vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
										g0 := mkG(vv("gh'"), vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))
										g1 := mkG(ghp, vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))
										g2 := mkG(ghp, msp, vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs"))
										eqG := tEqTrans(gTy(), g0, g1, g2,
											tCong(heapTy(), gTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return mkG(x, vv("ms'"), vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")) }), vv("gh'"), ghp, hgh),
											tCong(muMapTy(), gTy(), tLam("x", muMapTy(), func(x proof.Term) proof.Term { return mkG(ghp, x, vv("cs"), vv("av"), vv("psB"), vv("na"), vv("obs")) }), vv("ms'"), msp, hms))
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, g0, g2, eqL, eqG)
										allB := tEqSubst(listTy(accTy()), vv("ps"), vv("psB"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[0], tEqSymm(listTy(accTy()), vv("psB"), vv("ps"), hps))
										pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, msp, vv("cs"), vv("av"), psp, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, vv("psB"), tAndI(tApp(tC("T.AllTid0"), vv("psB")), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, g2)), allB, eqC))
									})
								},
								112: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("base"), vv("field"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("base"), vv("field"), bA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[1]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), v("bAddr"), hAll, h[0], h[1])
						})
					})
				})
			})
		})

	e.defInv("T.inv_lock",
		[]tBnd{
			{"p", progTy()}, {"muE", exprTy()}, {"addr", natTy()}, {"relVC", vcTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
				tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), v("relVC")))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(v("l")), v("relVC")), mkNat(0))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), vcN, tLocFS(v("l")))
			msp := tApps(tC("CoreGo.mutexWrite"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.locked"), mkNat(0)))
			return tApps(tC("T.StepDet"), v("p"), tApp(tC("CoreGo.Stmt.lock"), v("muE")), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, v("gh"), msp, v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(tApp(tC("CoreGo.Stmt.lock"), v("muE")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mot := tStepMotStmt(16, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tPi("aA", natTy(), func(aA proof.Term) proof.Term {
									return tPi("rA", vcTy(), func(rA proof.Term) proof.Term {
										vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(ll), rA), tidA)
										lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), vcN, tLocFS(ll))
										msp := tApps(tC("CoreGo.mutexWrite"), tGMS(gg), aA, tApp(tC("CoreGo.MutexState.locked"), tidA))
										return tArrows([]proof.Term{
											tApp(tC("T.AllTid0"), tGPS(gg)),
											tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), sa[0]), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), aA))),
											tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tGMS(gg), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), rA))),
										}, tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(tGGH(gg), msp, tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
										})))
									})
								})
							})
							hsMap := map[int]tStepMinorHandler{
								28: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return tLams([]tBnd{{"aA", natTy()}, {"rA", vcTy()}}, func(w func(string) proof.Term) proof.Term {
										return tLamPrems([]proof.Term{
											tApp(tC("T.AllTid0"), vv("ps")),
											tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), vv("lh"), vv("gh"), vv("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), w("aA")))),
											tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("aA")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), w("rA")))),
										}, func(ph []proof.Term) proof.Term {
											muInj := tLam("x", valTy(), func(x proof.Term) proof.Term {
												return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return natTy() }),
													vv("addr"),
													tLam("_", boolTy(), func(proof.Term) proof.Term { return vv("addr") }),
													tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return vv("addr") }) }),
													tLam("_", natTy(), func(proof.Term) proof.Term { return vv("addr") }),
													tLam("_", natTy(), func(proof.Term) proof.Term { return vv("addr") }),
													vv("addr"),
													tLam("_", natTy(), func(proof.Term) proof.Term { return vv("addr") }),
													tLam("n", natTy(), func(n proof.Term) proof.Term { return n }),
													tLam("_", natTy(), func(proof.Term) proof.Term { return vv("addr") }), x)
											})
											ha := tCong(valTy(), natTy(), muInj, tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), w("aA")), tEvalDet(vv("lh"), vv("gh"), vv("muE"), tApp(tC("CoreGo.Val.mutex"), w("aA")), tApp(tC("CoreGo.Val.mutex"), vv("addr")), ph[1], ps[0]))
											hLook := tEqSubst(natTy(), vv("addr"), w("aA"), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.MutexLookupEq"), vv("ms"), a, mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")))) }, ps[1], ha)
											hMu := tApps(tC("T.opt_mu_some_inj"), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")), tApp(tC("CoreGo.MutexState.unlocked"), w("rA")),
												tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("aA")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), w("rA"))),
													tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), vv("ms"), w("aA")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tMutexLookupToFn(vv("ms"), w("aA"), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), hLook)),
													ph[2]))
											hr := tApps(tC("T.mu_unlocked_inj"), vv("relVC"), w("rA"), hMu)
											hvcJ := tEqTrans(vcTy(), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("relVC")), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("rA")),
												tEqSymm(vcTy(), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("relVC")), vv("vcJ"), tVCJoinToFn(vv("vc"), vv("relVC"), vv("vcJ"), ps[2])),
												tCong(vcTy(), vcTy(), tLam("r", vcTy(), func(r proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), vv("vc"), r) }), vv("relVC"), w("rA"), hr))
											vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("rA")), vv("tid"))
											hvc := tEqTrans(vcTy(), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vcN,
												tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vcJ"), vv("tid"), vv("vc'"), ps[3])),
												tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), x, vv("tid")) }), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), w("rA")), hvcJ))
											msp := tApps(tC("CoreGo.mutexWrite"), vv("ms"), w("aA"), tApp(tC("CoreGo.MutexState.locked"), vv("tid")))
											hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))), msp,
												tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))), vv("ms'"), tMutexWriteToFn(vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.locked"), vv("tid")), vv("ms'"), ps[4])),
												tCong(natTy(), muMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), a, tApp(tC("CoreGo.MutexState.locked"), vv("tid"))) }), vv("addr"), w("aA"), ha))
											lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), vcN, vv("fs"))
											eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vcN, vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
											eqG := tCong(muMapTy(), gTy(), tLam("x", muMapTy(), func(x proof.Term) proof.Term { return mkG(vv("gh"), x, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")) }), vv("ms'"), msp, hms)
											cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))
											eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), mkG(vv("gh"), msp, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), msp, vv("cs"), vv("av"), psp, vv("na"), vv("obs")))))
											})
											return tExI(listTy(accTy()), pred, vv("ps"), tAndI(tApp(tC("T.AllTid0"), vv("ps")), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), msp, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))), ph[0], eqC))
										})
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(tApp(tC("CoreGo.Stmt.lock"), v("muE")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), v("addr"), v("relVC"), hAll, h[0], h[1])
						})
					})
				})
			})
		})

	e.defInv("T.inv_unlock",
		[]tBnd{
			{"p", progTy()}, {"muE", exprTy()}, {"addr", natTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("muE")), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), v("addr")))),
				tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), v("ms"), v("addr")), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), mkNat(0)))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			vcN := tApps(tC("CoreGo.vcTick"), tLocVC(v("l")), mkNat(0))
			lp := mkLoc(tLocLH(v("l")), tLocDS(v("l")), tLocPan(v("l")), vcN, tLocFS(v("l")))
			msp := tApps(tC("CoreGo.mutexWrite"), v("ms"), v("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vcN))
			return tApps(tC("T.StepDet"), v("p"), tApp(tC("CoreGo.Stmt.unlock"), v("muE")), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, v("gh"), msp, v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			muInjOf := func(dflt proof.Term) proof.Term {
				return tLam("x", valTy(), func(x proof.Term) proof.Term {
					return tApps(tC("CoreGo.Val.rec", tL1), tLam("_", valTy(), func(proof.Term) proof.Term { return natTy() }),
						dflt,
						tLam("_", boolTy(), func(proof.Term) proof.Term { return dflt }),
						tLam("_", bvTy(), func(proof.Term) proof.Term { return tLam("_", boolTy(), func(proof.Term) proof.Term { return dflt }) }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return dflt }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return dflt }),
						dflt,
						tLam("_", natTy(), func(proof.Term) proof.Term { return dflt }),
						tLam("n", natTy(), func(n proof.Term) proof.Term { return n }),
						tLam("_", natTy(), func(proof.Term) proof.Term { return dflt }), x)
				})
			}
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(tApp(tC("CoreGo.Stmt.unlock"), v("muE")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(aA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								vcN := tApps(tC("CoreGo.vcTick"), tLocVC(ll), tidA)
								lp := mkLoc(tLocLH(ll), tLocDS(ll), tLocPan(ll), vcN, tLocFS(ll))
								msp := tApps(tC("CoreGo.mutexWrite"), tGMS(gg), aA, tApp(tC("CoreGo.MutexState.unlocked"), vcN))
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(tGGH(gg), msp, tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkPremsTy := func(muEA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								return tPi("aA", natTy(), func(aA proof.Term) proof.Term {
									return tArrows([]proof.Term{
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), muEA), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), aA))),
										tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tGMS(gg), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), tidA))),
									}, mkGoal(aA, tidA, ll, gg, cc2))
								})
							}
							mkLamP := func(muEA, tidA, ll, gg, cc2 proof.Term, k func(aA proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLam("aA", natTy(), func(aA proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), muEA), mkSome(valTy(), tApp(tC("CoreGo.Val.mutex"), aA))),
										tEq(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tGMS(gg), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), tidA))),
									}, func(ph []proof.Term) proof.Term { return k(aA, ph) })
								})
							}
							mot := tStepMotStmt(17, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return mkPremsTy(sa[0], tidA, ll, gg, cc2)
							})
							hsMap := map[int]tStepMinorHandler{
								29: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))
									return mkLamP(vv("muE"), vv("tid"), ll, gg, cc2, func(aA proof.Term, ph []proof.Term) proof.Term {
										ha := tCong(valTy(), natTy(), muInjOf(vv("addr")), tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), aA), tEvalDet(vv("lh"), vv("gh"), vv("muE"), tApp(tC("CoreGo.Val.mutex"), aA), tApp(tC("CoreGo.Val.mutex"), vv("addr")), ph[1], ps[0]))
										vcN := tApps(tC("CoreGo.vcTick"), vv("vc"), vv("tid"))
										hvc := tEqSymm(vcTy(), vcN, vv("vc'"), tVCTickToFn(vv("vc"), vv("tid"), vv("vc'"), ps[2]))
										msp := tApps(tC("CoreGo.mutexWrite"), vv("ms"), aA, tApp(tC("CoreGo.MutexState.unlocked"), vcN))
										hms1 := tEqSymm(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), vv("ms'"), tMutexWriteToFn(vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'")), vv("ms'"), ps[3]))
										hms2 := tCong(natTy(), muMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), a, tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))) }), vv("addr"), aA, ha)
										hms3 := tCong(vcTy(), muMapTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.mutexWrite"), vv("ms"), aA, tApp(tC("CoreGo.MutexState.unlocked"), x)) }), vv("vc'"), vcN, hvc)
										hms := tEqTrans(muMapTy(), vv("ms'"), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), msp, hms1, tEqTrans(muMapTy(), tApps(tC("CoreGo.mutexWrite"), vv("ms"), vv("addr"), tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), tApps(tC("CoreGo.mutexWrite"), vv("ms"), aA, tApp(tC("CoreGo.MutexState.unlocked"), vv("vc'"))), msp, hms2, hms3))
										lp := mkLoc(vv("lh"), vv("ds"), vv("pan"), vcN, vv("fs"))
										eqL := tLocEq(vv("lh"), vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vcN, vv("fs"), tRefl(heapTy(), vv("lh")), hvc)
										eqG := tCong(muMapTy(), gTy(), tLam("x", muMapTy(), func(x proof.Term) proof.Term { return mkG(vv("gh"), x, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")) }), vv("ms'"), msp, hms)
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, mkG(vv("gh"), vv("ms'"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), mkG(vv("gh"), msp, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")), eqL, eqG)
										pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), msp, vv("cs"), vv("av"), psp, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, vv("ps"), tAndI(tApp(tC("T.AllTid0"), vv("ps")), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), msp, vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))), ph[0], eqC))
									})
								},
								30: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("muE"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(aA proof.Term, ph []proof.Term) proof.Term {
										ha := tCong(valTy(), natTy(), muInjOf(vv("addr")), tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), aA), tEvalDet(tLocLH(vv("l")), tGGH(vv("g")), vv("muE"), tApp(tC("CoreGo.Val.mutex"), aA), tApp(tC("CoreGo.Val.mutex"), vv("addr")), ph[1], ps[0]))
										hLook := tEqSubst(natTy(), vv("addr"), aA, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.MutexLookupEq"), tGMS(vv("g")), a, mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")))) }, ps[1], ha)
										hMu := tApps(tC("T.opt_mu_some_inj"), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC")), tApp(tC("CoreGo.MutexState.locked"), vv("tid")),
											tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tApps(tC("CoreGo.mutexLookup"), tGMS(vv("g")), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))),
												tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tGMS(vv("g")), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), tMutexLookupToFn(tGMS(vv("g")), aA, mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), vv("relVC"))), hLook)),
												ph[2]))
										return tFalseRec(mkGoal(aA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")), tApps(tC("T.mu_unlocked_ne_locked"), vv("relVC"), vv("tid"), hMu))
									})
								},
								31: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("muE"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(aA proof.Term, ph []proof.Term) proof.Term {
										ha := tCong(valTy(), natTy(), muInjOf(vv("addr")), tApp(tC("CoreGo.Val.mutex"), vv("addr")), tApp(tC("CoreGo.Val.mutex"), aA), tEvalDet(tLocLH(vv("l")), tGGH(vv("g")), vv("muE"), tApp(tC("CoreGo.Val.mutex"), aA), tApp(tC("CoreGo.Val.mutex"), vv("addr")), ph[1], ps[0]))
										hLook := tEqSubst(natTy(), vv("addr"), aA, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.MutexLookupEq"), tGMS(vv("g")), a, mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other")))) }, ps[1], ha)
										hMu := tApps(tC("T.opt_mu_some_inj"), tApp(tC("CoreGo.MutexState.locked"), vv("other")), tApp(tC("CoreGo.MutexState.locked"), vv("tid")),
											tEqTrans(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))), tApps(tC("CoreGo.mutexLookup"), tGMS(vv("g")), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("tid"))),
												tEqSymm(optTy(muTy()), tApps(tC("CoreGo.mutexLookup"), tGMS(vv("g")), aA), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))), tMutexLookupToFn(tGMS(vv("g")), aA, mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), vv("other"))), hLook)),
												ph[2]))
										hSame := tApps(tC("T.mu_locked_inj"), vv("other"), vv("tid"), hMu)
										hNotEq := tApps(tC("T.notTidEq_sound"), vv("tid"), vv("other"), mkBool(true), ps[2])
										hSelf := tEqSubst(natTy(), vv("other"), vv("tid"), func(x proof.Term) proof.Term { return tEq(boolTy(), tApp(tC("Bool.not"), tApps(tC("Nat.beq"), vv("tid"), x)), mkBool(true)) }, hNotEq, hSame)
										hBeqSelf := tEqSubst(boolTy(), tApps(tC("Nat.beq"), vv("tid"), vv("tid")), mkBool(true), func(b proof.Term) proof.Term { return tEq(boolTy(), tApp(tC("Bool.not"), b), mkBool(true)) }, hSelf, tApp(tC("T.nat_beq_self"), vv("tid")))
										return tFalseRec(mkGoal(aA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")), tApp(tC("T.false_ne_true"), hBeqSelf))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(tApp(tC("CoreGo.Stmt.unlock"), v("muE")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), v("addr"), hAll, h[0], h[1])
						})
					})
				})
			})
		})

	e.defInv("T.inv_atomicLoadPtr",
		[]tBnd{
			{"p", progTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()},
			{"bAddr", natTy()}, {"val", valTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			addr := tApps(tC("Nat.add"), v("bAddr"), v("field"))
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("val"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field"))
			addr := tApps(tC("Nat.add"), v("bAddr"), v("field"))
			vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(v("l")), tApps(tC("CoreGo.vcMapGet"), v("av"), addr)), mkNat(0))
			lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), v("val")), tLocDS(v("l")), tLocPan(v("l")), vcN, tLocFS(v("l")))
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.atomicLoadPtr"), v("dst"), v("base"), v("field"))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(dstA, bA, fieldA, vA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								addrA := tApps(tC("Nat.add"), bA, fieldA)
								vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(ll), tApps(tC("CoreGo.vcMapGet"), tGAV(gg), addrA)), tidA)
								lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, vA), tLocDS(ll), tLocPan(ll), vcN, tLocFS(ll))
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(tGGH(gg), tGMS(gg), tGCS(gg), tGAV(gg), psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							mkPremsTy := func(dstA, baseA, fieldA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								return tPis([]tBnd{{"bA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tArrows([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), w("bA"), fieldA)), mkSome(valTy(), w("vA"))),
									}, mkGoal(dstA, w("bA"), fieldA, w("vA"), tidA, ll, gg, cc2))
								})
							}
							mkLamP := func(dstA, baseA, fieldA, tidA, ll, gg, cc2 proof.Term, k func(bA, vA proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams([]tBnd{{"bA", natTy()}, {"vA", valTy()}}, func(w func(string) proof.Term) proof.Term {
									return tLamPrems([]proof.Term{
										tEq(natTy(), tidA, mkNat(0)),
										tApp(tC("T.AllTid0"), tGPS(gg)),
										tApp(tC("T.NoGlobExpr"), baseA),
										tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
										tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), w("bA"), fieldA)), mkSome(valTy(), w("vA"))),
									}, func(ph []proof.Term) proof.Term { return k(w("bA"), w("vA"), ph) })
								})
							}
							mot := tStepMotStmt(35, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return mkPremsTy(sa[0], sa[1], sa[2], tidA, ll, gg, cc2)
							})
							hsMap := map[int]tStepMinorHandler{
								105: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.atomicRead"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psB"))
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("tid"), ll, gg, cc2, func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc"), vv("tid"), vv("base"), vv("psB"), ps[0], ph[2])
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), bA, tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), bA), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[3], ps[1]))
										addrA := tApps(tC("Nat.add"), bA, vv("field"))
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addrA,
											tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("field"), vv("addr"), ps[2])),
											tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), bA, hb))
										hLook := tEqSubst(natTy(), vv("addr"), addrA, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), a, mkSome(valTy(), vv("val"))) }, ps[3], hAddr)
										hv := tApps(tC("T.opt_val_some_inj"), vA, vv("val"), tEqTrans(optTy(valTy()), mkSome(valTy(), vA), tApps(tC("CoreGo.heapLookup"), vv("gh"), addrA), mkSome(valTy(), vv("val")),
											tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), addrA), mkSome(valTy(), vA), ph[4]),
											tHeapLookupToFn(vv("gh"), addrA, mkSome(valTy(), vv("val")), hLook)))
										hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA),
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("val")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), vv("val"), vv("lh'"), ps[4])),
											tCong(valTy(), heapTy(), tLam("w", valTy(), func(w proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w) }), vv("val"), vA, tEqSymm(valTy(), vA, vv("val"), hv)))
										havc := tEqTrans(vcTy(), vv("avc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), vv("addr")), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA),
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcMapGet"), vv("av"), vv("addr")), vv("avc"), tVCMapGetToFn(vv("av"), vv("addr"), vv("avc"), ps[5])),
											tCong(natTy(), vcTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapGet"), vv("av"), a) }), vv("addr"), addrA, hAddr))
										hvcJ := tEqTrans(vcTy(), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("avc")), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)),
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("avc")), vv("vcJ"), tVCJoinToFn(vv("vc"), vv("avc"), vv("vcJ"), ps[6])),
											tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), vv("vc"), x) }), vv("avc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA), havc))
										vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)), vv("tid"))
										hvc := tEqTrans(vcTy(), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vcN,
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vcJ"), vv("tid"), vv("vc'"), ps[7])),
											tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), x, vv("tid")) }), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)), hvcJ))
										lp := mkLoc(tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), vcN, vv("fs"))
										eqL := tLocEq(vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vA), vv("ds"), vv("pan"), vv("vc'"), vcN, vv("fs"), hlh, hvc)
										eqC := tCong(locTy(), cfgTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkRunCfg(tC("CoreGo.Stmt.skip"), lx, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs"))) }), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, eqL)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psB")), ph[0],
											tEqSubst(listTy(accTy()), vv("ps"), vv("psB"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psB"), vv("ps"), hpsB)))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), psp, vv("na"), vv("obs")))), allPsp, eqC))
									})
								},
								106: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), vv("vc'"), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.atomicRead"), vv("tm")), mkBool(true))
										}, ps[6], ph[0])
										return tFalseRec(mkGoal(vv("dst"), bA, vv("field"), vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), vv("vc'"), vv("addr"), tC("CoreGo.AccessKind.atomicRead"), vv("tm"), mkBool(true), ph[1], hr0)))
									})
								},
								107: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(bA, vA proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("dst"), bA, vv("field"), vA, vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[2]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("val"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2])
						})
					})
				})
			})
		})

	e.defInv("T.inv_atomicAddPtr",
		[]tBnd{
			{"p", progTy()}, {"dst", natTy()}, {"base", exprTy()}, {"field", natTy()}, {"de", exprTy()},
			{"bAddr", natTy()}, {"oldV", valTy()}, {"dV", valTy()}, {"newV", valTy()},
			{"l", locTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			addr := tApps(tC("Nat.add"), v("bAddr"), v("field"))
			return []proof.Term{
				tApp(tC("T.NoGlobExpr"), v("base")),
				tApp(tC("T.NoGlobExpr"), v("de")),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("base")), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), v("bAddr")))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), v("gh"), addr), mkSome(valTy(), v("oldV"))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(v("l")), v("gh"), v("de")), mkSome(valTy(), v("dV"))),
				tEq(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), v("oldV"), v("dV")), mkSome(valTy(), v("newV"))),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de"))
			addr := tApps(tC("Nat.add"), v("bAddr"), v("field"))
			vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(v("l")), tApps(tC("CoreGo.vcMapGet"), v("av"), addr)), mkNat(0))
			lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(v("l")), v("dst"), v("newV")), tLocDS(v("l")), tLocPan(v("l")), vcN, tLocFS(v("l")))
			ghp := tApps(tC("CoreGo.heapWrite"), v("gh"), addr, v("newV"))
			avp := tApps(tC("CoreGo.vcMapSet"), v("av"), addr, vcN)
			return tApps(tC("T.StepDet"), v("p"), stmt, v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tC("CoreGo.Stmt.skip"), lp, ghp, v("ms"), v("cs"), avp, v("na"), v("obs"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			stmt := tApps(tC("CoreGo.Stmt.atomicAddPtr"), v("dst"), v("base"), v("field"), v("de"))
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							mkGoal := func(dstA, bA, fieldA, newVA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								addrA := tApps(tC("Nat.add"), bA, fieldA)
								vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), tLocVC(ll), tApps(tC("CoreGo.vcMapGet"), tGAV(gg), addrA)), tidA)
								lp := mkLoc(tApps(tC("CoreGo.heapWrite"), tLocLH(ll), dstA, newVA), tLocDS(ll), tLocPan(ll), vcN, tLocFS(ll))
								ghp := tApps(tC("CoreGo.heapWrite"), tGGH(gg), addrA, newVA)
								avp := tApps(tC("CoreGo.vcMapSet"), tGAV(gg), addrA, vcN)
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghp, tGMS(gg), tGCS(gg), avp, psp, tGNA(gg), tGObs(gg)))))
								}))
							}
							premsFor := func(baseA, fieldA, deA, tidA, ll, gg proof.Term, w func(string) proof.Term) []proof.Term {
								return []proof.Term{
									tEq(natTy(), tidA, mkNat(0)),
									tApp(tC("T.AllTid0"), tGPS(gg)),
									tApp(tC("T.NoGlobExpr"), baseA),
									tApp(tC("T.NoGlobExpr"), deA),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), baseA), mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), w("bA")))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), tGGH(gg), tApps(tC("Nat.add"), w("bA"), fieldA)), mkSome(valTy(), w("oA"))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalExpr"), tLocLH(ll), tGGH(gg), deA), mkSome(valTy(), w("dA"))),
									tEq(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), w("oA"), w("dA")), mkSome(valTy(), w("nA"))),
								}
							}
							bnds := []tBnd{{"bA", natTy()}, {"oA", valTy()}, {"dA", valTy()}, {"nA", valTy()}}
							mkPremsTy := func(dstA, baseA, fieldA, deA, tidA, ll, gg, cc2 proof.Term) proof.Term {
								return tPis(bnds, func(w func(string) proof.Term) proof.Term {
									return tArrows(premsFor(baseA, fieldA, deA, tidA, ll, gg, w), mkGoal(dstA, w("bA"), fieldA, w("nA"), tidA, ll, gg, cc2))
								})
							}
							mkLamP := func(dstA, baseA, fieldA, deA, tidA, ll, gg, cc2 proof.Term, k func(w func(string) proof.Term, ph []proof.Term) proof.Term) proof.Term {
								return tLams(bnds, func(w func(string) proof.Term) proof.Term {
									return tLamPrems(premsFor(baseA, fieldA, deA, tidA, ll, gg, w), func(ph []proof.Term) proof.Term { return k(w, ph) })
								})
							}
							mot := tStepMotStmt(36, func(_, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return mkPremsTy(sa[0], sa[1], sa[2], sa[3], tidA, ll, gg, cc2)
							})
							hsMap := map[int]tStepMinorHandler{
								108: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									acc := mkAcc(vv("tid"), vv("addr"), tC("CoreGo.AccessKind.atomicWrite"), vv("tm"))
									psp := mkCons(accTy(), acc, vv("psD"))
									ll := mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs"))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									cc2 := mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av'"), psp, vv("na"), vv("obs")))
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("de"), vv("tid"), ll, gg, cc2, func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hpsB := tApps(tC("T.noExprRace_id_noglob"), vv("ps"), vv("vc"), vv("tid"), vv("base"), vv("psB"), ps[0], ph[2])
										hpsD := tApps(tC("T.noExprRace_id_noglob"), vv("psB"), vv("vc"), vv("tid"), vv("de"), vv("psD"), ps[1], ph[3])
										hpsAll := tEqTrans(listTy(accTy()), vv("psD"), vv("psB"), vv("ps"), hpsD, hpsB)
										hb := tApps(tC("T.val_ptr_inj"), vv("bAddr"), w("bA"), tEvalDet(vv("lh"), vv("gh"), vv("base"), tApp(tC("CoreGo.Val.ptr"), w("bA")), tApp(tC("CoreGo.Val.ptr"), vv("bAddr")), ph[4], ps[2]))
										addrA := tApps(tC("Nat.add"), w("bA"), vv("field"))
										hAddr := tEqTrans(natTy(), vv("addr"), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), addrA,
											tEqSymm(natTy(), tApps(tC("Nat.add"), vv("bAddr"), vv("field")), vv("addr"), tNatAddToFn(vv("bAddr"), vv("field"), vv("addr"), ps[3])),
											tCong(natTy(), natTy(), tLam("x", natTy(), func(x proof.Term) proof.Term { return tApps(tC("Nat.add"), x, vv("field")) }), vv("bAddr"), w("bA"), hb))
										hLook := tEqSubst(natTy(), vv("addr"), addrA, func(a proof.Term) proof.Term { return tApps(tC("CoreGo.HeapLookupEq"), vv("gh"), a, mkSome(valTy(), vv("oldV"))) }, ps[4], hAddr)
										ho := tApps(tC("T.opt_val_some_inj"), vv("oldV"), w("oA"), tEqTrans(optTy(valTy()), mkSome(valTy(), vv("oldV")), tApps(tC("CoreGo.heapLookup"), vv("gh"), addrA), mkSome(valTy(), w("oA")),
											tEqSymm(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), vv("gh"), addrA), mkSome(valTy(), vv("oldV")), tHeapLookupToFn(vv("gh"), addrA, mkSome(valTy(), vv("oldV")), hLook)), ph[5]))
										hd := tEvalDet(vv("lh"), vv("gh"), vv("de"), w("dA"), vv("dV"), ph[6], ps[5])
										hBin1 := tEvalBinOpToFn(tC("CoreGo.BinOp.add"), vv("oldV"), vv("dV"), mkSome(valTy(), vv("newV")), ps[6])
										hBin2 := tCong(valTy(), optTy(valTy()), tLam("x", valTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), x, vv("dV")) }), vv("oldV"), w("oA"), ho)
										hBin3 := tCong(valTy(), optTy(valTy()), tLam("y", valTy(), func(y proof.Term) proof.Term { return tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), w("oA"), y) }), vv("dV"), w("dA"), hd)
										hn := tApps(tC("T.opt_val_some_inj"), vv("newV"), w("nA"), tEqTrans(optTy(valTy()), mkSome(valTy(), vv("newV")), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), vv("oldV"), vv("dV")), mkSome(valTy(), w("nA")),
											tEqSymm(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), vv("oldV"), vv("dV")), mkSome(valTy(), vv("newV")), hBin1),
											tEqTrans(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), vv("oldV"), vv("dV")), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), w("oA"), vv("dV")), mkSome(valTy(), w("nA")), hBin2,
												tEqTrans(optTy(valTy()), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), w("oA"), vv("dV")), tApps(tC("CoreGo.evalBinOp"), tC("CoreGo.BinOp.add"), w("oA"), w("dA")), mkSome(valTy(), w("nA")), hBin3, ph[7]))))
										lhP := tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), w("nA"))
										hlh := tEqTrans(heapTy(), vv("lh'"), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("newV")), lhP,
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), vv("newV")), vv("lh'"), tHeapWriteToFn(vv("lh"), vv("dst"), vv("newV"), vv("lh'"), ps[7])),
											tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("lh"), vv("dst"), z) }), vv("newV"), w("nA"), hn))
										ghP := tApps(tC("CoreGo.heapWrite"), vv("gh"), addrA, w("nA"))
										hgh := tEqTrans(heapTy(), vv("gh'"), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("newV")), ghP,
											tEqSymm(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("newV")), vv("gh'"), tHeapWriteToFn(vv("gh"), vv("addr"), vv("newV"), vv("gh'"), ps[8])),
											tEqTrans(heapTy(), tApps(tC("CoreGo.heapWrite"), vv("gh"), vv("addr"), vv("newV")), tApps(tC("CoreGo.heapWrite"), vv("gh"), addrA, vv("newV")), ghP,
												tCong(natTy(), heapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), a, vv("newV")) }), vv("addr"), addrA, hAddr),
												tCong(valTy(), heapTy(), tLam("z", valTy(), func(z proof.Term) proof.Term { return tApps(tC("CoreGo.heapWrite"), vv("gh"), addrA, z) }), vv("newV"), w("nA"), hn)))
										havc := tEqTrans(vcTy(), vv("oldAvc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), vv("addr")), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA),
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcMapGet"), vv("av"), vv("addr")), vv("oldAvc"), tVCMapGetToFn(vv("av"), vv("addr"), vv("oldAvc"), ps[9])),
											tCong(natTy(), vcTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapGet"), vv("av"), a) }), vv("addr"), addrA, hAddr))
										hvcJ := tEqTrans(vcTy(), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("oldAvc")), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)),
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcJoin"), vv("vc"), vv("oldAvc")), vv("vcJ"), tVCJoinToFn(vv("vc"), vv("oldAvc"), vv("vcJ"), ps[10])),
											tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcJoin"), vv("vc"), x) }), vv("oldAvc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA), havc))
										vcN := tApps(tC("CoreGo.vcTick"), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)), vv("tid"))
										hvc := tEqTrans(vcTy(), vv("vc'"), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vcN,
											tEqSymm(vcTy(), tApps(tC("CoreGo.vcTick"), vv("vcJ"), vv("tid")), vv("vc'"), tVCTickToFn(vv("vcJ"), vv("tid"), vv("vc'"), ps[11])),
											tCong(vcTy(), vcTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcTick"), x, vv("tid")) }), vv("vcJ"), tApps(tC("CoreGo.vcJoin"), vv("vc"), tApps(tC("CoreGo.vcMapGet"), vv("av"), addrA)), hvcJ))
										avP := tApps(tC("CoreGo.vcMapSet"), vv("av"), addrA, vcN)
										hav := tEqTrans(vcMapTy(), vv("av'"), tApps(tC("CoreGo.vcMapSet"), vv("av"), vv("addr"), vv("vc'")), avP,
											tEqSymm(vcMapTy(), tApps(tC("CoreGo.vcMapSet"), vv("av"), vv("addr"), vv("vc'")), vv("av'"), tVCMapSetToFn(vv("av"), vv("addr"), vv("vc'"), vv("av'"), ps[14])),
											tEqTrans(vcMapTy(), tApps(tC("CoreGo.vcMapSet"), vv("av"), vv("addr"), vv("vc'")), tApps(tC("CoreGo.vcMapSet"), vv("av"), addrA, vv("vc'")), avP,
												tCong(natTy(), vcMapTy(), tLam("a", natTy(), func(a proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapSet"), vv("av"), a, vv("vc'")) }), vv("addr"), addrA, hAddr),
												tCong(vcTy(), vcMapTy(), tLam("x", vcTy(), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.vcMapSet"), vv("av"), addrA, x) }), vv("vc'"), vcN, hvc)))
										lp := mkLoc(lhP, vv("ds"), vv("pan"), vcN, vv("fs"))
										eqL := tLocEq(vv("lh'"), lhP, vv("ds"), vv("pan"), vv("vc'"), vcN, vv("fs"), hlh, hvc)
										g0 := mkG(vv("gh'"), vv("ms"), vv("cs"), vv("av'"), psp, vv("na"), vv("obs"))
										g1 := mkG(ghP, vv("ms"), vv("cs"), vv("av'"), psp, vv("na"), vv("obs"))
										g2 := mkG(ghP, vv("ms"), vv("cs"), avP, psp, vv("na"), vv("obs"))
										eqG := tEqTrans(gTy(), g0, g1, g2,
											tCong(heapTy(), gTy(), tLam("x", heapTy(), func(x proof.Term) proof.Term { return mkG(x, vv("ms"), vv("cs"), vv("av'"), psp, vv("na"), vv("obs")) }), vv("gh'"), ghP, hgh),
											tCong(vcMapTy(), gTy(), tLam("x", vcMapTy(), func(x proof.Term) proof.Term { return mkG(ghP, vv("ms"), vv("cs"), x, psp, vv("na"), vv("obs")) }), vv("av'"), avP, hav))
										eqC := tRunEq(tC("CoreGo.Stmt.skip"), mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")), lp, g0, g2, eqL, eqG)
										allPsp := tAndI(tEq(natTy(), vv("tid"), mkNat(0)), tApp(tC("T.AllTid0"), vv("psD")), ph[0],
											tEqSubst(listTy(accTy()), vv("ps"), vv("psD"), func(q proof.Term) proof.Term { return tApp(tC("T.AllTid0"), q) }, ph[1], tEqSymm(listTy(accTy()), vv("psD"), vv("ps"), hpsAll)))
										pred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, mkG(ghP, vv("ms"), vv("cs"), avP, q, vv("na"), vv("obs")))))
										})
										return tExI(listTy(accTy()), pred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tC("CoreGo.Stmt.skip"), lp, g2)), allPsp, eqC))
									})
								},
								109: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("de"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										hr0 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(t proof.Term) proof.Term {
											return tApps(tC("CoreGo.HasRaceEq"), tGPS(vv("g")), vv("vc'"), mkAcc(t, vv("addr"), tC("CoreGo.AccessKind.atomicWrite"), vv("tm")), mkBool(true))
										}, ps[6], ph[0])
										return tFalseRec(mkGoal(vv("dst"), w("bA"), vv("field"), w("nA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApp(tC("T.true_ne_false"), tApps(tC("T.hasRace_allTid0_false"), tGPS(vv("g")), vv("vc'"), vv("addr"), tC("CoreGo.AccessKind.atomicWrite"), vv("tm"), mkBool(true), ph[1], hr0)))
									})
								},
								110: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("de"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("dst"), w("bA"), vv("field"), w("nA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("base"), ps[0], ph[2]))
									})
								},
								111: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return mkLamP(vv("dst"), vv("base"), vv("field"), vv("de"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub"), func(w func(string) proof.Term, ph []proof.Term) proof.Term {
										return tFalseRec(mkGoal(vv("dst"), w("bA"), vv("field"), w("nA"), vv("tid"), vv("l"), vv("g"), tC("CoreGo.Config.ub")),
											tApps(tC("T.noHasExprRace_noglob"), tGPS(vv("g")), tLocVC(vv("l")), vv("tid"), vv("de"), ps[0], ph[3]))
									})
								},
							}
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(stmt, v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs),
								v("bAddr"), v("oldV"), v("dV"), v("newV"), tRefl(natTy(), mkNat(0)), hAll, h[0], h[1], h[2], h[3], h[4], h[5])
						})
					})
				})
			})
		})

	// ---- 13. Lift lemmas: T.det_seq_lift, T.det_callRun_lift, T.det_forRun_lift ----
	e.defInv("T.det_seq_lift",
		[]tBnd{
			{"p", progTy()}, {"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"s1p", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tApp(tC("T.IsSkip"), v("s1"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), v("s1")), mkBool(true)),
				tApps(tC("T.StepDet"), v("p"), v("s1"), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
					v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tApps(tC("T.StepDet"), v("p"), tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tApps(tC("CoreGo.Stmt.seq"), v("s1p"), v("s2")), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							goalOf := func(cc2, s2A, s1pA, lpA, ghpA, mspA, cspA, avpA, napA, obspA proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), s1pA, s2A), lpA, mkG(ghpA, mspA, cspA, avpA, psp, napA, obspA))))
								}))
							}
							mot := tStepMotStmt(4, func(pA, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tArr(tNot(tApp(tC("T.IsSkip"), sa[0])),
									tArr(tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), sa[0]), mkBool(true)),
										tArr(tPi("cInner", cfgTy(), func(ci proof.Term) proof.Term {
											return tArr(mkStep(pA, tidA, mkRunCfg(sa[0], ll, gg), ci),
												tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													return tAnd(tApp(tC("T.AllTid0"), psp),
														tEq(cfgTy(), ci, mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
												})))
										}), goalOf(cc2, sa[1], v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")))))
							})
							mkDetTy := func(pA, tidA, sA, ll, gg proof.Term) proof.Term {
								return tPi("cInner", cfgTy(), func(ci proof.Term) proof.Term {
									return tArr(mkStep(pA, tidA, mkRunCfg(sA, ll, gg), ci),
										tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp),
												tEq(cfgTy(), ci, mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
										})))
								})
							}
							killFalseCSL := func(pA, tidA, ll, gg, s1Bad, s2A, cc2 proof.Term) proof.Term {
								return tLam("_", tNot(tApp(tC("T.IsSkip"), s1Bad)), func(proof.Term) proof.Term {
									return tLam("hc", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), s1Bad), mkBool(true)), func(hc proof.Term) proof.Term {
										return tLam("_", mkDetTy(pA, tidA, s1Bad, ll, gg), func(proof.Term) proof.Term {
											return tFalseRec(goalOf(cc2, s2A, v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
												tApp(tC("T.false_ne_true"), hc))
										})
									})
								})
							}
							hsMap := map[int]tStepMinorHandler{
								0: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ci := mkRunCfg(vv("s1'"), vv("l'"), vv("g'"))
									cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), vv("s1'"), vv("s2")), vv("l'"), vv("g'"))
									detTy := tPi("cInner", cfgTy(), func(cx proof.Term) proof.Term {
										return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), cx),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cx, mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									})
									return tLam("_", tNot(tApp(tC("T.IsSkip"), vv("s1"))), func(proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), vv("s1")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("hD", detTy, func(hD proof.Term) proof.Term {
												hEx := tApps(hD, ci, ps[1])
											goal := goalOf(cc2, vv("s2"), v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goal,
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes)), func(hPair proof.Term) proof.Term {
														hAP := tAndL(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
														inj := tApps(tC("T.cfg_run_inj"), vv("s1'"), v("s1p"), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hEq)
														hsEq := tAndL(tEq(stmtTy(), vv("s1'"), v("s1p")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlg := tAndR(tEq(stmtTy(), vv("s1'"), v("s1p")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlEq := tAndL(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														hgEq := tAndR(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														sStep1 := tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
															return mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), sx, vv("s2")), vv("l'"), vv("g'"))
														}), vv("s1'"), v("s1p"), hsEq)
														sStep2 := tRunEq(tApps(tC("CoreGo.Stmt.seq"), v("s1p"), vv("s2")), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hlEq, hgEq)
														eqOut := tEqTrans(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1p"), vv("s2")), vv("l'"), vv("g'")),
															mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1p"), vv("s2")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), sStep1, sStep2)
														outPred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
															return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1p"), vv("s2")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), q, v("nap"), v("obsp")))))
														})
														return tExI(listTy(accTy()), outPred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1p"), vv("s2")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), hAP, eqOut))
													})
												}), hEx)
											})
										})
									})
								},
								1: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									detTy := tPi("cInner", cfgTy(), func(cx proof.Term) proof.Term {
										return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("s1"), vv("l"), vv("g")), cx),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cx, mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									})
									return tLam("_", tNot(tApp(tC("T.IsSkip"), vv("s1"))), func(proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), vv("s1")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("hD", detTy, func(hD proof.Term) proof.Term {
												hEx := tApps(hD, tC("CoreGo.Config.ub"), ps[0])
											goal := goalOf(tC("CoreGo.Config.ub"), vv("s2"), v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goal,
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes)), func(hPair proof.Term) proof.Term {
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes), hPair)
														return tFalseRec(goal, tApps(tC("T.cfg_run_not_ub"), v("s1p"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), tRes, hEq)))
													})
												}), hEx)
											})
										})
									})
								},
								2: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return tLam("hns", tNot(tApp(tC("T.IsSkip"), tC("CoreGo.Stmt.skip"))), func(hns proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), tC("CoreGo.Stmt.skip")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("_", mkDetTy(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), func(proof.Term) proof.Term {
												return tFalseRec(goalOf(mkRunCfg(vv("s2"), vv("l"), vv("g")), vv("s2"), v("s1p"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
													tApp(hns, tTrueIntro()))
											})
										})
									})
								},
								3: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("s2"), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")))
								},
								4: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("s2"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")))
								},
								89: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("s2"), mkRunCfg(tApp(tC("CoreGo.Stmt.branch"), vv("lbl")), vv("l"), vv("g")))
								},
							}
							hD0 := tApps(h[2], ps0, hAll)
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), v("s1"), v("s2")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), h[0], h[1], hD0)
						})
					})
				})
			})
		})

	e.defInv("T.det_forRun_lift",
		[]tBnd{
			{"p", progTy()}, {"c", optTy(exprTy())}, {"bd", stmtTy()}, {"cur", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"curp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tApp(tC("T.IsSkip"), v("cur"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), v("cur")), mkBool(true)),
				tApps(tC("T.StepDet"), v("p"), v("cur"), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
					v("curp"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tApps(tC("T.StepDet"), v("p"), tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), v("cur")), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), v("curp")), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), v("cur")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							goalOf := func(cc2, cA, bA, curpA proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), cA, bA, curpA), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
								}))
							}
							mot := tStepMotStmt(28, func(pA, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tArr(tNot(tApp(tC("T.IsSkip"), sa[2])),
									tArr(tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), sa[2]), mkBool(true)),
										tArr(tPi("cInner", cfgTy(), func(ci proof.Term) proof.Term {
											return tArr(mkStep(pA, tidA, mkRunCfg(sa[2], ll, gg), ci),
												tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													return tAnd(tApp(tC("T.AllTid0"), psp),
														tEq(cfgTy(), ci, mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
												})))
										}), goalOf(cc2, sa[0], sa[1], v("curp")))))
							})
							mkDetTy := func(pA, tidA, sA, ll, gg proof.Term) proof.Term {
								return tPi("cInner", cfgTy(), func(ci proof.Term) proof.Term {
									return tArr(mkStep(pA, tidA, mkRunCfg(sA, ll, gg), ci),
										tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp),
												tEq(cfgTy(), ci, mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
										})))
								})
							}
							killFalseCSL := func(pA, tidA, ll, gg, curBad, cA, bA, cc2 proof.Term) proof.Term {
								return tLam("_", tNot(tApp(tC("T.IsSkip"), curBad)), func(proof.Term) proof.Term {
									return tLam("hc", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), curBad), mkBool(true)), func(hc proof.Term) proof.Term {
										return tLam("_", mkDetTy(pA, tidA, curBad, ll, gg), func(proof.Term) proof.Term {
											return tFalseRec(goalOf(cc2, cA, bA, v("curp")), tApp(tC("T.false_ne_true"), hc))
										})
									})
								})
							}
							hsMap := map[int]tStepMinorHandler{
								90: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ci := mkRunCfg(vv("cur'"), vv("l'"), vv("g'"))
									cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), vv("cur'")), vv("l'"), vv("g'"))
									detTy := tPi("cInner", cfgTy(), func(cx proof.Term) proof.Term {
										return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("cur"), vv("l"), vv("g")), cx),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cx, mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									})
									return tLam("_", tNot(tApp(tC("T.IsSkip"), vv("cur"))), func(proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), vv("cur")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("hD", detTy, func(hD proof.Term) proof.Term {
												hEx := tApps(hD, ci, ps[1])
											goal := goalOf(cc2, vv("c"), vv("b"), v("curp"))
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goal,
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes)), func(hPair proof.Term) proof.Term {
														hAP := tAndL(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
														inj := tApps(tC("T.cfg_run_inj"), vv("cur'"), v("curp"), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hEq)
														hsEq := tAndL(tEq(stmtTy(), vv("cur'"), v("curp")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlg := tAndR(tEq(stmtTy(), vv("cur'"), v("curp")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlEq := tAndL(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														hgEq := tAndR(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														sStep1 := tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
															return mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), sx), vv("l'"), vv("g'"))
														}), vv("cur'"), v("curp"), hsEq)
														sStep2 := tRunEq(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), v("curp")), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hlEq, hgEq)
														eqOut := tEqTrans(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), v("curp")), vv("l'"), vv("g'")),
															mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), v("curp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), sStep1, sStep2)
														outPred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
															return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), v("curp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), q, v("nap"), v("obsp")))))
														})
														return tExI(listTy(accTy()), outPred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), vv("c"), vv("b"), v("curp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), hAP, eqOut))
													})
												}), hEx)
											})
										})
									})
								},
								91: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									detTy := tPi("cInner", cfgTy(), func(cx proof.Term) proof.Term {
										return tArr(mkStep(vv("p"), vv("tid"), mkRunCfg(vv("cur"), vv("l"), vv("g")), cx),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cx, mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									})
									return tLam("_", tNot(tApp(tC("T.IsSkip"), vv("cur"))), func(proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), vv("cur")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("hD", detTy, func(hD proof.Term) proof.Term {
												hEx := tApps(hD, tC("CoreGo.Config.ub"), ps[0])
											goal := goalOf(tC("CoreGo.Config.ub"), vv("c"), vv("b"), v("curp"))
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goal,
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes)), func(hPair proof.Term) proof.Term {
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes), hPair)
														return tFalseRec(goal, tApps(tC("T.cfg_run_not_ub"), v("curp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), tRes, hEq)))
													})
												}), hEx)
											})
										})
									})
								},
								92: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return tLam("hns", tNot(tApp(tC("T.IsSkip"), tC("CoreGo.Stmt.skip"))), func(hns proof.Term) proof.Term {
										return tLam("_", tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), tC("CoreGo.Stmt.skip")), mkBool(true)), func(proof.Term) proof.Term {
											return tLam("_", mkDetTy(vv("p"), vv("tid"), tC("CoreGo.Stmt.skip"), vv("l"), vv("g")), func(proof.Term) proof.Term {
												return tFalseRec(goalOf(mkRunCfg(tApps(tC("CoreGo.Stmt.for"), vv("c"), vv("b")), vv("l"), vv("g")), vv("c"), vv("b"), v("curp")),
													tApp(hns, tTrueIntro()))
											})
										})
									})
								},
								93: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.branch"), tC("Nat.zero")), vv("c"), vv("b"), mkRunCfg(tC("CoreGo.Stmt.skip"), vv("l"), vv("g")))
								},
								94: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("c"), vv("b"), mkRunCfg(tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("l"), vv("g")))
								},
								95: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									return killFalseCSL(vv("p"), vv("tid"), vv("l"), vv("g"), tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("c"), vv("b"), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("l"), vv("g")))
								},
							}
							hD0 := tApps(h[2], ps0, hAll)
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.forRun"), v("c"), v("bd"), v("cur")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), h[0], h[1], hD0)
						})
					})
				})
			})
		})

	e.defInv("T.det_callRun_lift",
		[]tBnd{
			{"p", progTy()}, {"dsts", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"bp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tApp(tC("T.IsSkip"), v("b"))),
				tNot(tApp(tC("T.IsRetRun"), v("b"))),
				tNot(tApp(tC("T.IsPanicRun"), v("b"))),
				tApps(tC("T.StepDet"), v("p"), v("b"), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
					v("bp"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tApps(tC("T.StepDet"), v("p"), tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
				tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("bp")), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp"))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hs", mkStep(v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2), func(hs proof.Term) proof.Term {
							goalOf := func(cc2, dstsA, bpA proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), dstsA, bpA), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
								}))
							}
							mot := tStepMotStmt(27, func(pA, tidA proof.Term, sa []proof.Term, ll, gg, cc2 proof.Term) proof.Term {
								return tArrows([]proof.Term{
									tNot(tApp(tC("T.IsSkip"), sa[1])),
									tNot(tApp(tC("T.IsRetRun"), sa[1])),
									tNot(tApp(tC("T.IsPanicRun"), sa[1])),
									tPi("cInner", cfgTy(), func(ci proof.Term) proof.Term {
										return tArr(mkStep(pA, tidA, mkRunCfg(sa[1], ll, gg), ci),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp),
													tEq(cfgTy(), ci, mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									}),
								}, goalOf(cc2, sa[0], v("bp")))
							})
							killTag := func(which int, dstsA, cc2 proof.Term) proof.Term {
								return tLam("h0", tNot(tApp(tC("T.IsSkip"), map[int]proof.Term{0: tC("CoreGo.Stmt.skip"), 1: tC("CoreGo.Stmt.skip"), 2: tC("CoreGo.Stmt.skip")}[which])), func(h0 proof.Term) proof.Term {
									return tLam("h1", tTrue(), func(h1 proof.Term) proof.Term {
										return tLam("h2", tTrue(), func(h2 proof.Term) proof.Term {
											return tLam("_", tTrue(), func(proof.Term) proof.Term {
												hp := []proof.Term{h0, h1, h2}[which]
												return tFalseRec(goalOf(cc2, dstsA, v("bp")), tApp(hp, tTrueIntro()))
											})
										})
									})
								})
							}
							_ = killTag
							mkDetPrems := func(bA, ll, gg, pA, tidA proof.Term) []proof.Term {
								return []proof.Term{
									tNot(tApp(tC("T.IsSkip"), bA)),
									tNot(tApp(tC("T.IsRetRun"), bA)),
									tNot(tApp(tC("T.IsPanicRun"), bA)),
									tPi("cInner", cfgTy(), func(cx proof.Term) proof.Term {
										return tArr(mkStep(pA, tidA, mkRunCfg(bA, ll, gg), cx),
											tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cx, mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})))
									}),
								}
							}
							mkKill := func(which int, bBad, dstsA, ll, gg, pA, tidA, cc2 proof.Term) proof.Term {
								return tLamPrems(mkDetPrems(bBad, ll, gg, pA, tidA), func(ph []proof.Term) proof.Term {
									return tFalseRec(goalOf(cc2, dstsA, v("bp")), tApp(ph[which], tTrueIntro()))
								})
							}
							hsMap := map[int]tStepMinorHandler{
								65: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									ci := mkRunCfg(vv("b'"), vv("l'"), vv("g'"))
									cc2 := mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), vv("b'")), vv("l'"), vv("g'"))
									return tLamPrems(mkDetPrems(vv("b"), vv("l"), vv("g"), vv("p"), vv("tid")), func(ph []proof.Term) proof.Term {
										hEx := tApps(ph[3], ci, ps[0])
										goal := goalOf(cc2, vv("dsts"), v("bp"))
										pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
										})
										return tExRec(listTy(accTy()), pred, goal,
											tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												tRes := mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
												return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes)), func(hPair proof.Term) proof.Term {
													hAP := tAndL(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
													hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), ci, tRes), hPair)
													inj := tApps(tC("T.cfg_run_inj"), vv("b'"), v("bp"), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hEq)
													hsEq := tAndL(tEq(stmtTy(), vv("b'"), v("bp")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
													hlg := tAndR(tEq(stmtTy(), vv("b'"), v("bp")), tAnd(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
													hlEq := tAndL(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
													hgEq := tAndR(tEq(locTy(), vv("l'"), v("lp")), tEq(gTy(), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
													sStep1 := tCong(stmtTy(), cfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term {
														return mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), sx), vv("l'"), vv("g'"))
													}), vv("b'"), v("bp"), hsEq)
													sStep2 := tRunEq(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), v("bp")), vv("l'"), v("lp"), vv("g'"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hlEq, hgEq)
													eqOut := tEqTrans(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), v("bp")), vv("l'"), vv("g'")),
														mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), v("bp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), sStep1, sStep2)
													outPred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
														return tAnd(tApp(tC("T.AllTid0"), q), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), v("bp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), q, v("nap"), v("obsp")))))
													})
													return tExI(listTy(accTy()), outPred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cc2, mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), v("bp")), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), hAP, eqOut))
												})
											}), hEx)
									})
								},
								66: func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
									return tLamPrems(mkDetPrems(vv("b"), vv("l"), vv("g"), vv("p"), vv("tid")), func(ph []proof.Term) proof.Term {
										hEx := tApps(ph[3], tC("CoreGo.Config.ub"), ps[0])
										goal := goalOf(tC("CoreGo.Config.ub"), vv("dsts"), v("bp"))
										pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
											return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
										})
										return tExRec(listTy(accTy()), pred, goal,
											tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												tRes := mkRunCfg(v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
												return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes)), func(hPair proof.Term) proof.Term {
													hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes), hPair)
													return tFalseRec(goal, tApps(tC("T.cfg_run_not_ub"), v("bp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), tRes, hEq)))
												})
											}), hEx)
									})
								},
								67: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
									ll := mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkCons(frTy(), fr, vv("fs")))
									gg := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									return mkKill(1, tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("dsts"), ll, gg, vv("p"), vv("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh'"), vv("savedDs"), vv("savedPan"), vv("vc'"), vv("fs")), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs"))))
								},
								68: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
									ll := mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkCons(frTy(), fr, vv("fs")))
									return mkKill(1, tApp(tC("CoreGo.Stmt.returnRun"), vv("res")), vv("dsts"), ll, vv("g"), vv("p"), vv("tid"), tC("CoreGo.Config.ub"))
								},
								69: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
									ll := mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkCons(frTy(), fr, vv("fs")))
									return mkKill(1, tApp(tC("CoreGo.Stmt.returnRun"), mkNil(exprTy())), vv("dsts"), ll, vv("g"), vv("p"), vv("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g")))
								},
								70: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
									ll := mkLoc(vv("calleeH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkCons(frTy(), fr, vv("fs")))
									return mkKill(0, tC("CoreGo.Stmt.skip"), vv("dsts"), ll, vv("g"), vv("p"), vv("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), mkLoc(vv("savedLh"), vv("savedDs"), vv("savedPan"), vv("vc"), vv("fs")), vv("g")))
								},
								71: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									ll := mkLoc(vv("calleeH"), mkCons(defTy(), tApps(tC("CoreGo.DeferFrame.mk"), vv("funcId"), vv("argVs")), vv("rest")), tC("CoreGo.PanicState.none"), vv("vc"), vv("fs"))
									return mkKill(0, tC("CoreGo.Stmt.skip"), vv("dsts"), ll, vv("g"), vv("p"), vv("tid"), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), vv("dsts"), tApp(tC("CoreGo.Func.body"), vv("fn"))), mkLoc(vv("calleeH'"), vv("rest"), tC("CoreGo.PanicState.none"), vv("vc"), vv("fs")), vv("g")))
								},
								72: func(vv func(string) proof.Term, _, _ []proof.Term) proof.Term {
									fr := tApps(tC("CoreGo.CallFrame.mk"), vv("dsts"), vv("savedLh"), vv("savedDs"), vv("savedPan"))
									ll := mkLoc(vv("calleeH"), mkNil(defTy()), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), mkCons(frTy(), fr, vv("fs")))
									return mkKill(2, tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), vv("dsts"), ll, vv("g"), vv("p"), vv("tid"), mkRunCfg(tApp(tC("CoreGo.Stmt.panicRun"), vv("ve")), mkLoc(vv("savedLh"), vv("savedDs"), tApp(tC("CoreGo.PanicState.panicking"), vv("pv")), vv("vc"), vv("fs")), vv("g")))
								},
							}
							hD0 := tApps(h[3], ps0, hAll)
							return tApps(tStepRec(mot, hsMap, v("p"), mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), v("dsts"), v("b")), v("l"), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))), c2, hs), h[0], h[1], h[2], hD0)
						})
					})
				})
			})
		})

}

func (e *tEnv) buildTenantSysRest() {
	thsTy := listTy(thTy())
	// T.sys_step_term: SysStep p (terminated g) c2 -> False
	e.defInv("T.sys_step_term_false",
		[]tBnd{{"p", progTy()}, {"g", gTy()}, {"c2", sysCfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tApps(tC("CoreGo.SysStep"), v("p"), tApp(tC("CoreGo.SysConfig.terminated"), v("g")), v("c2"))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tLam("p", progTy(), func(p proof.Term) proof.Term {
				return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(proof.Term) proof.Term {
							return tApps(tC("CoreGo.SysConfig.rec", tL1), tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tProp }),
								tLam("_", sysStTy(), func(proof.Term) proof.Term { return tTrue() }),
								tTrue(),
								tLam("_", gTy(), func(proof.Term) proof.Term { return tFalse() }),
								tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return tTrue() }) }),
								c1)
						})
					})
				})
			})
			return tBuildSysStepRec(mot, nil, v("p"), tApp(tC("CoreGo.SysConfig.terminated"), v("g")), v("c2"), h[0])
		})

	// T.sysrun_mk_inj: running (SysState.mk ts1 g1) = running (SysState.mk ts2 g2) -> ts1 = ts2 /\ g1 = g2
	e.defInv("T.sysrun_mk_inj",
		[]tBnd{{"ts1", thsTy}, {"ts2", thsTy}, {"g1", gTy()}, {"g2", gTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tEq(sysCfgTy(), mkSysRun(v("ts1"), v("g1")), mkSysRun(v("ts2"), v("g2")))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tAnd(tEq(thsTy, v("ts1"), v("ts2")), tEq(gTy(), v("g1"), v("g2")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			s1 := tApps(tC("CoreGo.SysState.mk"), v("ts1"), v("g1"))
			s2 := tApps(tC("CoreGo.SysState.mk"), v("ts2"), v("g2"))
			hs := tApps(tC("T.sysrun_inj"), s1, s2, h[0])
			pTs := tLam("st", sysStTy(), func(st proof.Term) proof.Term {
				return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", sysStTy(), func(proof.Term) proof.Term { return thsTy }),
					tLam("ts", thsTy, func(ts proof.Term) proof.Term { return tLam("_", gTy(), func(proof.Term) proof.Term { return ts }) }), st)
			})
			pG := tLam("st", sysStTy(), func(st proof.Term) proof.Term {
				return tApps(tC("CoreGo.SysState.rec", tL1), tLam("_", sysStTy(), func(proof.Term) proof.Term { return gTy() }),
					tLam("_", thsTy, func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return g }) }), st)
			})
			return tAndI(tEq(thsTy, v("ts1"), v("ts2")), tEq(gTy(), v("g1"), v("g2")),
				tCong(sysStTy(), thsTy, pTs, s1, s2, hs),
				tCong(sysStTy(), gTy(), pG, s1, s2, hs))
		})

	// T.sys_step_empty: SysStep p (running [] g) c2 -> c2 = terminated g
	e.defInv("T.sys_step_empty",
		[]tBnd{{"p", progTy()}, {"g", gTy()}, {"c2", sysCfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{tApps(tC("CoreGo.SysStep"), v("p"), mkSysRun(mkNil(thTy()), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(sysCfgTy(), v("c2"), tApp(tC("CoreGo.SysConfig.terminated"), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tLam("p", progTy(), func(p proof.Term) proof.Term {
				return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(proof.Term) proof.Term {
							return tPi("gX", gTy(), func(gX proof.Term) proof.Term {
								return tArr(tEq(sysCfgTy(), c1, mkSysRun(mkNil(thTy()), gX)),
									tEq(sysCfgTy(), c2, tApp(tC("CoreGo.SysConfig.terminated"), gX)))
							})
						})
					})
				})
			})
			// Helper: `before ++ (th :: after) = []` is absurd!
			killSplit := func(before, th, after, gg, cOut proof.Term) proof.Term {
				return tLam("gX", gTy(), func(gX proof.Term) proof.Term {
					lhs := tApps(tC("List.append"), thTy(), before, mkCons(thTy(), th, after))
					return tLam("heq", tEq(sysCfgTy(), mkSysRun(lhs, gg), mkSysRun(mkNil(thTy()), gX)), func(heq proof.Term) proof.Term {
						inj := tApps(tC("T.sysrun_mk_inj"), lhs, mkNil(thTy()), gg, gX, heq)
						hTs := tAndL(tEq(thsTy, lhs, mkNil(thTy())), tEq(gTy(), gg, gX), inj)
						return tFalseRec(tEq(sysCfgTy(), cOut, tApp(tC("CoreGo.SysConfig.terminated"), gX)),
							tApps(tC("List.rec", tL0), thTy(),
								tLam("b", thsTy, func(b proof.Term) proof.Term {
									return tArr(tEq(thsTy, tApps(tC("List.append"), thTy(), b, mkCons(thTy(), th, after)), mkNil(thTy())), tFalse())
								}),
								tLam("h0", tEq(thsTy, mkCons(thTy(), th, after), mkNil(thTy())), func(h0 proof.Term) proof.Term {
									return tApps(tC("T.th_nil_ne_cons"), th, after, tEqSymm(thsTy, mkCons(thTy(), th, after), mkNil(thTy()), h0))
								}),
								tLam("hd", thTy(), func(hd proof.Term) proof.Term {
									return tLam("tl", thsTy, func(tl proof.Term) proof.Term {
										return tLam("_", tArr(tEq(thsTy, tApps(tC("List.append"), thTy(), tl, mkCons(thTy(), th, after)), mkNil(thTy())), tFalse()), func(proof.Term) proof.Term {
											return tLam("h0", tEq(thsTy, mkCons(thTy(), hd, tApps(tC("List.append"), thTy(), tl, mkCons(thTy(), th, after))), mkNil(thTy())), func(h0 proof.Term) proof.Term {
												return tApps(tC("T.th_nil_ne_cons"), hd, tApps(tC("List.append"), thTy(), tl, mkCons(thTy(), th, after)),
													tEqSymm(thsTy, mkCons(thTy(), hd, tApps(tC("List.append"), thTy(), tl, mkCons(thTy(), th, after))), mkNil(thTy()), h0))
											})
										})
									})
								}), before, hTs))
					})
				})
			}
			hs := map[int]func(func(string) proof.Term, []proof.Term) proof.Term{
				0: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"), vv("g"),
						mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")))
				},
				1: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"), vv("g"), tC("CoreGo.SysConfig.ub"))
				},
				2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
					th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
					th1N := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
					th2N := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
					cOut := mkSysRun(mkCons(thTy(), th1N, mkCons(thTy(), th2N, vv("rest"))), vv("g"))
					lhs := mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest")))
					return tLam("gX", gTy(), func(gX proof.Term) proof.Term {
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(lhs, vv("g")), mkSysRun(mkNil(thTy()), gX)), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), lhs, mkNil(thTy()), vv("g"), gX, heq)
							hTs := tAndL(tEq(thsTy, lhs, mkNil(thTy())), tEq(gTy(), vv("g"), gX), inj)
							return tFalseRec(tEq(sysCfgTy(), cOut, tApp(tC("CoreGo.SysConfig.terminated"), gX)),
								tApps(tC("T.th_nil_ne_cons"), th1, mkCons(thTy(), th2, vv("rest")), tEqSymm(thsTy, lhs, mkNil(thTy()), hTs)))
						})
					})
				},
				3: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
					parentP := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
					child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("childVC"), mkNil(frTy())))
					return killSplit(vv("before"), parent, vv("after"), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")),
						mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, vv("after")))), mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))))
				},
				4: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"), vv("g"), tC("CoreGo.SysConfig.ub"))
				},
				5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkNil(frTy()))), vv("after"), vv("g"),
						mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("g")))
				},
				6: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"), vv("g"),
						mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("gp")))
				},
				7: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return killSplit(vv("before"), mkTh(vv("tid"), vv("s"), vv("l")), vv("after"), vv("g"),
						tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
				},
				8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return tLam("gX", gTy(), func(gX proof.Term) proof.Term {
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), mkSysRun(mkNil(thTy()), gX)), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), mkNil(thTy()), mkNil(thTy()), vv("g"), gX, heq)
							hG := tAndR(tEq(thsTy, mkNil(thTy()), mkNil(thTy())), tEq(gTy(), vv("g"), gX), inj)
							return tCong(gTy(), sysCfgTy(), tC("CoreGo.SysConfig.terminated"), vv("g"), gX, hG)
						})
					})
				},
			}
			return tApps(tBuildSysStepRec(mot, hs, v("p"), mkSysRun(mkNil(thTy()), v("g")), v("c2"), h[0]),
				v("g"), tRefl(sysCfgTy(), mkSysRun(mkNil(thTy()), v("g"))))
		})

	// T.sys_step_doneSkip_run: SysStep p (running [th 0 skip (mkLoc lh [] none vc [])] g) c2 -> c2 = running [] g
	e.defInv("T.sys_step_doneSkip_run",
		[]tBnd{{"p", progTy()}, {"lh", heapTy()}, {"vc", vcTy()}, {"g", gTy()}, {"c2", sysCfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			th := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(v("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkNil(frTy())))
			return []proof.Term{tApps(tC("CoreGo.SysStep"), v("p"), mkSysRun(mkList(thTy(), th), v("g")), v("c2"))}
		},
		func(v func(string) proof.Term) proof.Term {
			return tEq(sysCfgTy(), v("c2"), mkSysRun(mkNil(thTy()), v("g")))
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			mot := tLam("p", progTy(), func(p proof.Term) proof.Term {
				return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("_", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(proof.Term) proof.Term {
							return tPi("lhX", heapTy(), func(lhX proof.Term) proof.Term {
								return tPi("vcX", vcTy(), func(vcX proof.Term) proof.Term {
									return tPi("gX", gTy(), func(gX proof.Term) proof.Term {
										thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(lhX, mkNil(defTy()), tC("CoreGo.PanicState.none"), vcX, mkNil(frTy())))
										return tArr(tEq(sysCfgTy(), c1, mkSysRun(mkList(thTy(), thX), gX)),
											tEq(sysCfgTy(), c2, mkSysRun(mkNil(thTy()), gX)))
									})
								})
							})
						})
					})
				})
			})
			killStep := func(vv func(string) proof.Term, hStep, cIn, cOut proof.Term) proof.Term {
				return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
					thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
					thCur := mkTh(vv("tid"), vv("s"), vv("l"))
					return tLam("heq", tEq(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), vv("g")), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
						inj := tApps(tC("T.sysrun_mk_inj"), tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX), vv("g"), w("gX"), heq)
						hTs := tAndL(tEq(thsTy, tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
						sp := tApps(tC("T.split_singleton"), vv("before"), thCur, vv("after"), thX, hTs)
						hThEq := tAndL(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy())), tAndR(tEq(thsTy, vv("before"), mkNil(thTy())), tAnd(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy()))), sp))
						hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), thCur, thX, hThEq)
						hSt := tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(sx proof.Term) proof.Term {
							return mkStep(vv("p"), vv("tid"), mkRunCfg(sx, vv("l"), vv("g")), cIn)
						}, hStep, hS)
						return tFalseRec(tEq(sysCfgTy(), cOut, mkSysRun(mkNil(thTy()), w("gX"))), tApps(tC("T.inv_skip"), vv("p"), vv("tid"), vv("l"), vv("g"), cIn, hSt))
					})
				})
			}
			hs := map[int]func(func(string) proof.Term, []proof.Term) proof.Term{
				0: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					return killStep(vv, ps[0], mkRunCfg(vv("sp"), vv("lp"), vv("gp")), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), mkTh(vv("tid"), vv("sp"), vv("lp")), vv("after"))), vv("gp")))
				},
				1: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					return killStep(vv, ps[0], tC("CoreGo.Config.ub"), tC("CoreGo.SysConfig.ub"))
				},
				2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
					th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
					th1N := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
					th2N := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
					cOut := mkSysRun(mkCons(thTy(), th1N, mkCons(thTy(), th2N, vv("rest"))), vv("g"))
					lhs := mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest")))
					return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
						thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(lhs, vv("g")), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), lhs, mkList(thTy(), thX), vv("g"), w("gX"), heq)
							hTs := tAndL(tEq(thsTy, lhs, mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
							ci := tApps(tC("T.th_cons_inj"), th1, mkCons(thTy(), th2, vv("rest")), thX, mkNil(thTy()), hTs)
							hNil := tEqSymm(thsTy, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), tAndR(tEq(thTy(), th1, thX), tEq(thsTy, mkCons(thTy(), th2, vv("rest")), mkNil(thTy())), ci))
							return tFalseRec(tEq(sysCfgTy(), cOut, mkSysRun(mkNil(thTy()), w("gX"))), tApps(tC("T.th_nil_ne_cons"), th2, vv("rest"), hNil))
						})
					})
				},
				3: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
					parentP := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
					child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("childVC"), mkNil(frTy())))
					gIn := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
					gOut := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))
					cOut := mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, vv("after")))), gOut)
					return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
						thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parent, vv("after"))), gIn), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parent, vv("after"))), mkList(thTy(), thX), gIn, w("gX"), heq)
							hTs := tAndL(tEq(thsTy, tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parent, vv("after"))), mkList(thTy(), thX)), tEq(gTy(), gIn, w("gX")), inj)
							sp := tApps(tC("T.split_singleton"), vv("before"), parent, vv("after"), thX, hTs)
							hThEq := tAndL(tEq(thTy(), parent, thX), tEq(thsTy, vv("after"), mkNil(thTy())), tAndR(tEq(thsTy, vv("before"), mkNil(thTy())), tAnd(tEq(thTy(), parent, thX), tEq(thsTy, vv("after"), mkNil(thTy()))), sp))
							hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), parent, thX, hThEq)
							hG0 := tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(sx proof.Term) proof.Term {
								return tApps(tC("CoreGo.GoMatch"), sx, vv("funcId"), vv("argEs"), vv("sp"))
							}, ps[0], hS)
							return tFalseRec(tEq(sysCfgTy(), cOut, mkSysRun(mkNil(thTy()), w("gX"))), tApps(tC("T.noGoMatch"), tC("CoreGo.Stmt.skip"), vv("funcId"), vv("argEs"), vv("sp"), hG0, tTrueIntro()))
						})
					})
				},
				4: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
						thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
						thCur := mkTh(vv("tid"), vv("s"), vv("l"))
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), vv("g")), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX), vv("g"), w("gX"), heq)
							hTs := tAndL(tEq(thsTy, tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
							sp := tApps(tC("T.split_singleton"), vv("before"), thCur, vv("after"), thX, hTs)
							hThEq := tAndL(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy())), tAndR(tEq(thsTy, vv("before"), mkNil(thTy())), tAnd(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy()))), sp))
							hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), thCur, thX, hThEq)
							hG0 := tEqSubst(stmtTy(), vv("s"), tC("CoreGo.Stmt.skip"), func(sx proof.Term) proof.Term {
								return tApps(tC("CoreGo.GoMatch"), sx, vv("funcId"), vv("argEs"), vv("sp"))
							}, ps[0], hS)
							return tFalseRec(tEq(sysCfgTy(), tC("CoreGo.SysConfig.ub"), mkSysRun(mkNil(thTy()), w("gX"))), tApps(tC("T.noGoMatch"), tC("CoreGo.Stmt.skip"), vv("funcId"), vv("argEs"), vv("sp"), hG0, tTrueIntro()))
						})
					})
				},
				5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
						thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
						thCur := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkNil(frTy())))
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), vv("g")), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX), vv("g"), w("gX"), heq)
							hTs := tAndL(tEq(thsTy, tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
							hG := tAndR(tEq(thsTy, tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thCur, vv("after"))), mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
							sp := tApps(tC("T.split_singleton"), vv("before"), thCur, vv("after"), thX, hTs)
							hB := tAndL(tEq(thsTy, vv("before"), mkNil(thTy())), tAnd(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy()))), sp)
							hA := tAndR(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy())), tAndR(tEq(thsTy, vv("before"), mkNil(thTy())), tAnd(tEq(thTy(), thCur, thX), tEq(thsTy, vv("after"), mkNil(thTy()))), sp))
							eq1 := tCong(thsTy, sysCfgTy(), tLam("b", thsTy, func(b proof.Term) proof.Term { return mkSysRun(tApps(tC("List.append"), thTy(), b, vv("after")), vv("g")) }), vv("before"), mkNil(thTy()), hB)
							eq2 := tCong(thsTy, sysCfgTy(), tLam("a", thsTy, func(a proof.Term) proof.Term { return mkSysRun(a, vv("g")) }), vv("after"), mkNil(thTy()), hA)
							eq3 := tCong(gTy(), sysCfgTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkSysRun(mkNil(thTy()), gx) }), vv("g"), w("gX"), hG)
							return tEqTrans(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("g")), mkSysRun(vv("after"), vv("g")), mkSysRun(mkNil(thTy()), w("gX")), eq1,
								tEqTrans(sysCfgTy(), mkSysRun(vv("after"), vv("g")), mkSysRun(mkNil(thTy()), vv("g")), mkSysRun(mkNil(thTy()), w("gX")), eq2, eq3))
						})
					})
				},
				6: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					return killStep(vv, ps[0], tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp")), mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("gp")))
				},
				7: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
					return killStep(vv, ps[0], tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp")), tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp")))
				},
				8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
					return tLams([]tBnd{{"lhX", heapTy()}, {"vcX", vcTy()}, {"gX", gTy()}}, func(w func(string) proof.Term) proof.Term {
						thX := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(w("lhX"), mkNil(defTy()), tC("CoreGo.PanicState.none"), w("vcX"), mkNil(frTy())))
						return tLam("heq", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), mkSysRun(mkList(thTy(), thX), w("gX"))), func(heq proof.Term) proof.Term {
							inj := tApps(tC("T.sysrun_mk_inj"), mkNil(thTy()), mkList(thTy(), thX), vv("g"), w("gX"), heq)
							hTs := tAndL(tEq(thsTy, mkNil(thTy()), mkList(thTy(), thX)), tEq(gTy(), vv("g"), w("gX")), inj)
							return tFalseRec(tEq(sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), vv("g")), mkSysRun(mkNil(thTy()), w("gX"))),
								tApps(tC("T.th_nil_ne_cons"), thX, mkNil(thTy()), hTs))
						})
					})
				},
			}
			th0 := mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), mkLoc(v("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), v("vc"), mkNil(frTy())))
			return tApps(tBuildSysStepRec(mot, hs, v("p"), mkSysRun(mkList(thTy(), th0), v("g")), v("c2"), h[0]),
				v("lh"), v("vc"), v("g"), tRefl(sysCfgTy(), mkSysRun(mkList(thTy(), th0), v("g"))))
		})

	// T.sys_step_single: single-thread deterministic SysStep inversion using StepDet!
	e.defInv("T.sys_step_single",
		[]tBnd{
			{"p", progTy()}, {"s", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"cs", chMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"sp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"csp", chMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{
				tNot(tApp(tC("T.IsSkip"), v("s"))),
				tApp(tC("T.NoGoStmt"), v("s")),
				tApps(tC("T.StepDet"), v("p"), v("s"), v("l"), v("gh"), v("ms"), v("cs"), v("av"), v("na"), v("obs"),
					v("sp"), v("lp"), v("ghp"), v("msp"), v("csp"), v("avp"), v("nap"), v("obsp")),
			}
		},
		func(v func(string) proof.Term) proof.Term {
			return tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tArr(tApp(tC("T.AllTid0"), ps),
					tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						th := mkTh(mkNat(0), v("s"), v("l"))
						thp := mkTh(mkNat(0), v("sp"), v("lp"))
						return tArr(tApps(tC("CoreGo.SysStep"), v("p"), mkSysRun(mkList(thTy(), th), mkG(v("gh"), v("ms"), v("cs"), v("av"), ps, v("na"), v("obs"))), c2),
							tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
								return tAnd(tApp(tC("T.AllTid0"), psp),
									tEq(sysCfgTy(), c2, mkSysRun(mkList(thTy(), thp), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
							})))
					}))
			})
		},
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						th0 := mkTh(mkNat(0), v("s"), v("l"))
						thp0 := mkTh(mkNat(0), v("sp"), v("lp"))
						g0 := mkG(v("gh"), v("ms"), v("cs"), v("av"), ps0, v("na"), v("obs"))
						return tLam("hSys", tApps(tC("CoreGo.SysStep"), v("p"), mkSysRun(mkList(thTy(), th0), g0), c2), func(hSys proof.Term) proof.Term {
							goalOf := func(cc2 proof.Term) proof.Term {
								return tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), psp),
										tEq(sysCfgTy(), cc2, mkSysRun(mkList(thTy(), thp0), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
								}))
							}
							detTy := tPi("cIn", cfgTy(), func(cIn proof.Term) proof.Term {
								return tArr(mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), v("l"), g0), cIn),
									tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
										return tAnd(tApp(tC("T.AllTid0"), psp),
											tEq(cfgTy(), cIn, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
									})))
							})
							mot := tLam("p", progTy(), func(p proof.Term) proof.Term {
								return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
									return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(proof.Term) proof.Term {
											return tArr(tEq(sysCfgTy(), c1, mkSysRun(mkList(thTy(), th0), g0)), goalOf(c2))
										})
									})
								})
							})
							splitOne := func(before, thCur, after, gg, cOut proof.Term, k func(hB, hA, hTh, hG proof.Term) proof.Term) proof.Term {
								return tLam("heq", tEq(sysCfgTy(), mkSysRun(tApps(tC("List.append"), thTy(), before, mkCons(thTy(), thCur, after)), gg), mkSysRun(mkList(thTy(), th0), g0)), func(heq proof.Term) proof.Term {
									inj := tApps(tC("T.sysrun_mk_inj"), tApps(tC("List.append"), thTy(), before, mkCons(thTy(), thCur, after)), mkList(thTy(), th0), gg, g0, heq)
									hTs := tAndL(tEq(thsTy, tApps(tC("List.append"), thTy(), before, mkCons(thTy(), thCur, after)), mkList(thTy(), th0)), tEq(gTy(), gg, g0), inj)
									hG := tAndR(tEq(thsTy, tApps(tC("List.append"), thTy(), before, mkCons(thTy(), thCur, after)), mkList(thTy(), th0)), tEq(gTy(), gg, g0), inj)
									sp := tApps(tC("T.split_singleton"), before, thCur, after, th0, hTs)
									hB := tAndL(tEq(thsTy, before, mkNil(thTy())), tAnd(tEq(thTy(), thCur, th0), tEq(thsTy, after, mkNil(thTy()))), sp)
									hRest := tAndR(tEq(thsTy, before, mkNil(thTy())), tAnd(tEq(thTy(), thCur, th0), tEq(thsTy, after, mkNil(thTy()))), sp)
									hTh := tAndL(tEq(thTy(), thCur, th0), tEq(thsTy, after, mkNil(thTy())), hRest)
									hA := tAndR(tEq(thTy(), thCur, th0), tEq(thsTy, after, mkNil(thTy())), hRest)
									_ = cOut
									return k(hB, hA, hTh, hG)
								})
							}
							hD0 := tApps(h[2], ps0, hAll)
							_ = detTy
							// Rewrite c1 = running [th0] g0 into Step premise (wait: also need p = v("p") inside motive!)
							motP := tLam("p", progTy(), func(p proof.Term) proof.Term {
								return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
									return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
										return tLam("_", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(proof.Term) proof.Term {
											return tArr(tEq(progTy(), p, v("p")), tArr(tEq(sysCfgTy(), c1, mkSysRun(mkList(thTy(), th0), g0)), goalOf(c2)))
										})
									})
								})
							})
							_ = mot
							rwStep := func(vv func(string) proof.Term, hSt, hP, hTh, hG, cIn proof.Term) proof.Term {
								thCur := mkTh(vv("tid"), vv("s"), vv("l"))
								hTid := tCong(thTy(), natTy(), tC("CoreGo.ThreadState.tid"), thCur, th0, hTh)
								hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), thCur, th0, hTh)
								hL := tCong(thTy(), locTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return locTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("_", stmtTy(), func(proof.Term) proof.Term { return tLam("l", locTy(), func(l proof.Term) proof.Term { return l }) }) }), th) }), thCur, th0, hTh)
								st1 := tEqSubst(progTy(), vv("p"), v("p"), func(px proof.Term) proof.Term { return mkStep(px, vv("tid"), mkRunCfg(vv("s"), vv("l"), vv("g")), cIn) }, hSt, hP)
								st2 := tEqSubst(natTy(), vv("tid"), mkNat(0), func(tx proof.Term) proof.Term { return mkStep(v("p"), tx, mkRunCfg(vv("s"), vv("l"), vv("g")), cIn) }, st1, hTid)
								st3 := tEqSubst(stmtTy(), vv("s"), v("s"), func(sx proof.Term) proof.Term { return mkStep(v("p"), mkNat(0), mkRunCfg(sx, vv("l"), vv("g")), cIn) }, st2, hS)
								st4 := tEqSubst(locTy(), vv("l"), v("l"), func(lx proof.Term) proof.Term { return mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), lx, vv("g")), cIn) }, st3, hL)
								return tEqSubst(gTy(), vv("g"), g0, func(gx proof.Term) proof.Term { return mkStep(v("p"), mkNat(0), mkRunCfg(v("s"), v("l"), gx), cIn) }, st4, hG)
							}
							hs := map[int]func(func(string) proof.Term, []proof.Term) proof.Term{
								0: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), vv("s"), vv("l"))
									thNew := mkTh(vv("tid"), vv("sp"), vv("lp"))
									cIn := mkRunCfg(vv("sp"), vv("lp"), vv("gp"))
									cOut := mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), thNew, vv("after"))), vv("gp"))
									return tLam("hP", tEq(progTy(), vv("p"), v("p")), func(hP proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), cOut, func(hB, hA, hTh, hG proof.Term) proof.Term {
											hTid := tCong(thTy(), natTy(), tC("CoreGo.ThreadState.tid"), thCur, th0, hTh)
											hSt := rwStep(vv, ps[0], hP, hTh, hG, cIn)
											hEx := tApps(hD0, cIn, hSt)
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goalOf(cOut),
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes)), func(hPair proof.Term) proof.Term {
														hAP := tAndL(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes), hPair)
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes), hPair)
														inj := tApps(tC("T.cfg_run_inj"), vv("sp"), v("sp"), vv("lp"), v("lp"), vv("gp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), hEq)
														hsEq := tAndL(tEq(stmtTy(), vv("sp"), v("sp")), tAnd(tEq(locTy(), vv("lp"), v("lp")), tEq(gTy(), vv("gp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlg := tAndR(tEq(stmtTy(), vv("sp"), v("sp")), tAnd(tEq(locTy(), vv("lp"), v("lp")), tEq(gTy(), vv("gp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))), inj)
														hlEq := tAndL(tEq(locTy(), vv("lp"), v("lp")), tEq(gTy(), vv("gp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														hgEq := tAndR(tEq(locTy(), vv("lp"), v("lp")), tEq(gTy(), vv("gp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))), hlg)
														e1 := tCong(thsTy, sysCfgTy(), tLam("b", thsTy, func(b proof.Term) proof.Term { return mkSysRun(tApps(tC("List.append"), thTy(), b, mkCons(thTy(), thNew, vv("after"))), vv("gp")) }), vv("before"), mkNil(thTy()), hB)
														e2 := tCong(thsTy, sysCfgTy(), tLam("a", thsTy, func(a proof.Term) proof.Term { return mkSysRun(mkCons(thTy(), thNew, a), vv("gp")) }), vv("after"), mkNil(thTy()), hA)
														e3 := tCong(natTy(), sysCfgTy(), tLam("t", natTy(), func(t proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(t, vv("sp"), vv("lp"))), vv("gp")) }), vv("tid"), mkNat(0), hTid)
														e4 := tCong(stmtTy(), sysCfgTy(), tLam("sx", stmtTy(), func(sx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(mkNat(0), sx, vv("lp"))), vv("gp")) }), vv("sp"), v("sp"), hsEq)
														e5 := tCong(locTy(), sysCfgTy(), tLam("lx", locTy(), func(lx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), mkTh(mkNat(0), v("sp"), lx)), vv("gp")) }), vv("lp"), v("lp"), hlEq)
														gTarget := mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp"))
														e6 := tCong(gTy(), sysCfgTy(), tLam("gx", gTy(), func(gx proof.Term) proof.Term { return mkSysRun(mkList(thTy(), thp0), gx) }), vv("gp"), gTarget, hgEq)
														eqFinal := tEqTrans(sysCfgTy(), cOut, mkSysRun(mkCons(thTy(), thNew, vv("after")), vv("gp")), mkSysRun(mkList(thTy(), thp0), gTarget), e1,
															tEqTrans(sysCfgTy(), mkSysRun(mkCons(thTy(), thNew, vv("after")), vv("gp")), mkSysRun(mkList(thTy(), thNew), vv("gp")), mkSysRun(mkList(thTy(), thp0), gTarget), e2,
																tEqTrans(sysCfgTy(), mkSysRun(mkList(thTy(), thNew), vv("gp")), mkSysRun(mkList(thTy(), mkTh(mkNat(0), vv("sp"), vv("lp"))), vv("gp")), mkSysRun(mkList(thTy(), thp0), gTarget), e3,
																	tEqTrans(sysCfgTy(), mkSysRun(mkList(thTy(), mkTh(mkNat(0), vv("sp"), vv("lp"))), vv("gp")), mkSysRun(mkList(thTy(), mkTh(mkNat(0), v("sp"), vv("lp"))), vv("gp")), mkSysRun(mkList(thTy(), thp0), gTarget), e4,
																		tEqTrans(sysCfgTy(), mkSysRun(mkList(thTy(), mkTh(mkNat(0), v("sp"), vv("lp"))), vv("gp")), mkSysRun(mkList(thTy(), thp0), vv("gp")), mkSysRun(mkList(thTy(), thp0), gTarget), e5, e6)))))
														outPred := tLam("q", listTy(accTy()), func(q proof.Term) proof.Term {
															return tAnd(tApp(tC("T.AllTid0"), q), tEq(sysCfgTy(), cOut, mkSysRun(mkList(thTy(), thp0), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), q, v("nap"), v("obsp")))))
														})
														return tExI(listTy(accTy()), outPred, psp, tAndI(tApp(tC("T.AllTid0"), psp), tEq(sysCfgTy(), cOut, mkSysRun(mkList(thTy(), thp0), gTarget)), hAP, eqFinal))
													})
												}), hEx)
										})
									})
								},
								1: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), vv("s"), vv("l"))
									return tLam("hP", tEq(progTy(), vv("p"), v("p")), func(hP proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), tC("CoreGo.SysConfig.ub"), func(_, _, hTh, hG proof.Term) proof.Term {
											hSt := rwStep(vv, ps[0], hP, hTh, hG, tC("CoreGo.Config.ub"))
											hEx := tApps(hD0, tC("CoreGo.Config.ub"), hSt)
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goalOf(tC("CoreGo.SysConfig.ub")),
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes)), func(hPair proof.Term) proof.Term {
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), tC("CoreGo.Config.ub"), tRes), hPair)
														return tFalseRec(goalOf(tC("CoreGo.SysConfig.ub")), tApps(tC("T.cfg_run_not_ub"), v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), tEqSymm(cfgTy(), tC("CoreGo.Config.ub"), tRes, hEq)))
													})
												}), hEx)
										})
									})
								},
								2: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									th1 := mkTh(vv("t1"), vv("s1"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("vc1"), vv("fs1")))
									th2 := mkTh(vv("t2"), vv("s2"), mkLoc(vv("lh2"), vv("ds2"), vv("pan2"), vv("vc2"), vv("fs2")))
									th1N := mkTh(vv("t1"), vv("s1p"), mkLoc(vv("lh1"), vv("ds1"), vv("pan1"), vv("syncVC"), vv("fs1")))
									th2N := mkTh(vv("t2"), vv("s2p"), mkLoc(vv("lh2p"), vv("ds2"), vv("pan2"), vv("syncVC"), vv("fs2")))
									cOut := mkSysRun(mkCons(thTy(), th1N, mkCons(thTy(), th2N, vv("rest"))), vv("g"))
									lhs := mkCons(thTy(), th1, mkCons(thTy(), th2, vv("rest")))
									return tLam("_", tEq(progTy(), vv("p"), v("p")), func(proof.Term) proof.Term {
										return tLam("heq", tEq(sysCfgTy(), mkSysRun(lhs, vv("g")), mkSysRun(mkList(thTy(), th0), g0)), func(heq proof.Term) proof.Term {
											inj := tApps(tC("T.sysrun_mk_inj"), lhs, mkList(thTy(), th0), vv("g"), g0, heq)
											hTs := tAndL(tEq(thsTy, lhs, mkList(thTy(), th0)), tEq(gTy(), vv("g"), g0), inj)
											ci := tApps(tC("T.th_cons_inj"), th1, mkCons(thTy(), th2, vv("rest")), th0, mkNil(thTy()), hTs)
											hNil := tEqSymm(thsTy, mkCons(thTy(), th2, vv("rest")), mkNil(thTy()), tAndR(tEq(thTy(), th1, th0), tEq(thsTy, mkCons(thTy(), th2, vv("rest")), mkNil(thTy())), ci))
											return tFalseRec(goalOf(cOut), tApps(tC("T.th_nil_ne_cons"), th2, vv("rest"), hNil))
										})
									})
								},
								3: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									parent := mkTh(vv("tid"), vv("s"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")))
									parentP := mkTh(vv("tid"), vv("sp"), mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vcp"), vv("fs")))
									child := mkTh(vv("newTid"), tApp(tC("CoreGo.Func.body"), vv("fn")), mkLoc(vv("newH"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("childVC"), mkNil(frTy())))
									gIn := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs"))
									gOut := mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("psp"), vv("na"), vv("obs"))
									cOut := mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), mkCons(thTy(), parentP, mkCons(thTy(), child, vv("after")))), gOut)
									return tLam("_", tEq(progTy(), vv("p"), v("p")), func(proof.Term) proof.Term {
										return splitOne(vv("before"), parent, vv("after"), gIn, cOut, func(_, _, hTh, _ proof.Term) proof.Term {
											hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), parent, th0, hTh)
											hG0 := tEqSubst(stmtTy(), vv("s"), v("s"), func(sx proof.Term) proof.Term {
												return tApps(tC("CoreGo.GoMatch"), sx, vv("funcId"), vv("argEs"), vv("sp"))
											}, ps[0], hS)
											return tFalseRec(goalOf(cOut), tApps(tC("T.noGoMatch"), v("s"), vv("funcId"), vv("argEs"), vv("sp"), hG0, h[1]))
										})
									})
								},
								4: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), vv("s"), vv("l"))
									return tLam("_", tEq(progTy(), vv("p"), v("p")), func(proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), tC("CoreGo.SysConfig.ub"), func(_, _, hTh, _ proof.Term) proof.Term {
											hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), thCur, th0, hTh)
											hG0 := tEqSubst(stmtTy(), vv("s"), v("s"), func(sx proof.Term) proof.Term {
												return tApps(tC("CoreGo.GoMatch"), sx, vv("funcId"), vv("argEs"), vv("sp"))
											}, ps[0], hS)
											return tFalseRec(goalOf(tC("CoreGo.SysConfig.ub")), tApps(tC("T.noGoMatch"), v("s"), vv("funcId"), vv("argEs"), vv("sp"), hG0, h[1]))
										})
									})
								},
								5: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), tC("CoreGo.Stmt.skip"), mkLoc(vv("lh"), mkNil(defTy()), tC("CoreGo.PanicState.none"), vv("vc"), mkNil(frTy())))
									cOut := mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("g"))
									return tLam("_", tEq(progTy(), vv("p"), v("p")), func(proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), cOut, func(_, _, hTh, _ proof.Term) proof.Term {
											hS := tCong(thTy(), stmtTy(), tLam("th", thTy(), func(th proof.Term) proof.Term { return tApps(tC("CoreGo.ThreadState.rec", tL1), tLam("_", thTy(), func(proof.Term) proof.Term { return stmtTy() }), tLam("_", natTy(), func(proof.Term) proof.Term { return tLam("s", stmtTy(), func(s proof.Term) proof.Term { return tLam("_", locTy(), func(proof.Term) proof.Term { return s }) }) }), th) }), thCur, th0, hTh)
											hIs := tEqSubst(stmtTy(), tC("CoreGo.Stmt.skip"), v("s"), func(sx proof.Term) proof.Term { return tApp(tC("T.IsSkip"), sx) }, tTrueIntro(), hS)
											return tFalseRec(goalOf(cOut), tApp(h[0], hIs))
										})
									})
								},
								6: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), vv("s"), vv("l"))
									cIn := tApps(tC("CoreGo.Config.returned"), vv("rv"), vv("gp"))
									cOut := mkSysRun(tApps(tC("List.append"), thTy(), vv("before"), vv("after")), vv("gp"))
									return tLam("hP", tEq(progTy(), vv("p"), v("p")), func(hP proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), cOut, func(_, _, hTh, hG proof.Term) proof.Term {
											hSt := rwStep(vv, ps[0], hP, hTh, hG, cIn)
											hEx := tApps(hD0, cIn, hSt)
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goalOf(cOut),
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes)), func(hPair proof.Term) proof.Term {
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes), hPair)
														return tFalseRec(goalOf(cOut), tApps(tC("T.cfg_run_not_ret"), v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), vv("rv"), vv("gp"), tEqSymm(cfgTy(), cIn, tRes, hEq)))
													})
												}), hEx)
										})
									})
								},
								7: func(vv func(string) proof.Term, ps []proof.Term) proof.Term {
									thCur := mkTh(vv("tid"), vv("s"), vv("l"))
									cIn := tApps(tC("CoreGo.Config.panicked"), vv("pv"), vv("gp"))
									cOut := tApps(tC("CoreGo.SysConfig.panicked"), vv("pv"), vv("gp"))
									return tLam("hP", tEq(progTy(), vv("p"), v("p")), func(hP proof.Term) proof.Term {
										return splitOne(vv("before"), thCur, vv("after"), vv("g"), cOut, func(_, _, hTh, hG proof.Term) proof.Term {
											hSt := rwStep(vv, ps[0], hP, hTh, hG, cIn)
											hEx := tApps(hD0, cIn, hSt)
											pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
												return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))))
											})
											return tExRec(listTy(accTy()), pred, goalOf(cOut),
												tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
													tRes := mkRunCfg(v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")))
													return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes)), func(hPair proof.Term) proof.Term {
														hEq := tAndR(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), cIn, tRes), hPair)
														return tFalseRec(goalOf(cOut), tApps(tC("T.cfg_run_not_pan"), v("sp"), v("lp"), mkG(v("ghp"), v("msp"), v("csp"), v("avp"), psp, v("nap"), v("obsp")), vv("pv"), vv("gp"), tEqSymm(cfgTy(), cIn, tRes, hEq)))
													})
												}), hEx)
										})
									})
								},
								8: func(vv func(string) proof.Term, _ []proof.Term) proof.Term {
									return tLam("_", tEq(progTy(), vv("p"), v("p")), func(proof.Term) proof.Term {
										return tLam("heq", tEq(sysCfgTy(), mkSysRun(mkNil(thTy()), vv("g")), mkSysRun(mkList(thTy(), th0), g0)), func(heq proof.Term) proof.Term {
											inj := tApps(tC("T.sysrun_mk_inj"), mkNil(thTy()), mkList(thTy(), th0), vv("g"), g0, heq)
											hTs := tAndL(tEq(thsTy, mkNil(thTy()), mkList(thTy(), th0)), tEq(gTy(), vv("g"), g0), inj)
											return tFalseRec(goalOf(tApp(tC("CoreGo.SysConfig.terminated"), vv("g"))), tApps(tC("T.th_nil_ne_cons"), th0, mkNil(thTy()), hTs))
										})
									})
								},
							}
							return tApps(tBuildSysStepRec(motP, hs, v("p"), mkSysRun(mkList(thTy(), th0), g0), c2, hSys),
								tRefl(progTy(), v("p")), tRefl(sysCfgTy(), mkSysRun(mkList(thTy(), th0), g0)))
						})
					})
				})
			})
		})
}

// =========================================================================
// Concrete CoreGo-on-proof.Term stepper & VerifyTenantIsolation proof
// =========================================================================

type tKV struct {
	k int
	v proof.Term
}

type tNV struct {
	k int
	v int
}

type tFrame struct {
	dsts []int
	lh   []tKV
	ds   []proof.Term
	pan  proof.Term
}

type tFuncDef struct {
	id     int
	params []int
	body   proof.Term
}

type tMV struct {
	addr   int
	locked bool
	tid    int
	relVC  []tNV
}
type tAV struct {
	addr int
	vc   []tNV
}
type tSimState struct {
	stmt proof.Term
	lh   []tKV
	ds   []proof.Term
	pan  proof.Term
	vc   []tNV
	fs   []tFrame
	gh   []tKV
	ms   []tMV
	av   []tAV
	na   int
	obs  []proof.Term
}
func tMuStateTerm(m tMV) proof.Term {
	if m.locked {
		return tApp(tC("CoreGo.MutexState.locked"), mkNat(m.tid))
	}
	return tApp(tC("CoreGo.MutexState.unlocked"), tBuildVC(m.relVC))
}
func tBuildMuMap(ms []tMV) proof.Term {
	out := mkNil(prodTy(natTy(), muTy()))
	for i := len(ms) - 1; i >= 0; i-- {
		out = mkCons(prodTy(natTy(), muTy()), mkPair(natTy(), muTy(), mkNat(ms[i].addr), tMuStateTerm(ms[i])), out)
	}
	return out
}
func tBuildAVMap(av []tAV) proof.Term {
	out := mkNil(prodTy(natTy(), vcTy()))
	for i := len(av) - 1; i >= 0; i-- {
		out = mkCons(prodTy(natTy(), vcTy()), mkPair(natTy(), vcTy(), mkNat(av[i].addr), tBuildVC(av[i].vc)), out)
	}
	return out
}
func tMuLookup(ms []tMV, addr int) (tMV, bool) {
	for _, m := range ms {
		if m.addr == addr {
			return m, true
		}
	}
	return tMV{}, false
}
func tMuWrite(ms []tMV, m tMV) []tMV {
	out := make([]tMV, len(ms))
	copy(out, ms)
	for i := range out {
		if out[i].addr == m.addr {
			out[i] = m
			return out
		}
	}
	return append(out, m)
}
func tAVGet(av []tAV, addr int) []tNV {
	for _, a := range av {
		if a.addr == addr {
			return a.vc
		}
	}
	return nil
}
func tAVSet(av []tAV, addr int, vc []tNV) []tAV {
	out := make([]tAV, len(av))
	copy(out, av)
	for i := range out {
		if out[i].addr == addr {
			out[i] = tAV{addr: addr, vc: vc}
			return out
		}
	}
	return append(out, tAV{addr: addr, vc: vc})
}
func tVCGetVal(vc []tNV, tid int) int {
	for _, e := range vc {
		if e.k == tid {
			return e.v
		}
	}
	return 0
}
func tVCSetVal(vc []tNV, tid, val int) []tNV {
	out := make([]tNV, len(vc))
	copy(out, vc)
	for i := range out {
		if out[i].k == tid {
			out[i].v = val
			return out
		}
	}
	return append(out, tNV{k: tid, v: val})
}
func tVCJoin(a, b []tNV) []tNV {
	res := make([]tNV, len(a))
	copy(res, a)
	for _, e := range b {
		cv := tVCGetVal(res, e.k)
		if e.v > cv {
			res = tVCSetVal(res, e.k, e.v)
		}
	}
	return res
}



func tNoGlobExprProof(ex proof.Term) proof.Term {
	hd, args := tUnfold(ex)
	nm, _ := tConstName(hd)
	switch nm {
	case "CoreGo.Expr.binary":
		l, r := args[1], args[2]
		return tAndI(tApp(tC("T.NoGlobExpr"), l), tApp(tC("T.NoGlobExpr"), r), tNoGlobExprProof(l), tNoGlobExprProof(r))
	case "CoreGo.Expr.unary":
		return tNoGlobExprProof(args[1])
	case "CoreGo.Expr.conv":
		return tNoGlobExprProof(args[1])
	default:
		return tTrueIntro()
	}
}
func tNoGlobListProof(el proof.Term) proof.Term {
	es, ok := tDecodeList(el)
	if !ok {
		panic("tNoGlobListProof: not a list")
	}
	res := tTrueIntro()
	tail := mkNil(exprTy())
	for i := len(es) - 1; i >= 0; i-- {
		ex := es[i]
		res = tAndI(tApp(tC("T.NoGlobExpr"), ex), tApp(tC("T.NoGlobList"), tail), tNoGlobExprProof(ex), res)
		tail = mkCons(exprTy(), ex, tail)
	}
	return res
}

func tSysConfigObs(c proof.Term) proof.Term {
	valListTy := listTy(valTy())
	thListTy := listTy(thTy())
	sysStTy := tC("CoreGo.SysState")
	sysStateGlobal := func(s proof.Term) proof.Term {
		return tApps(tC("CoreGo.SysState.rec", tL1),
			tLam("_", sysStTy, func(proof.Term) proof.Term { return gTy() }),
			tLam("_", thListTy, func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return g }) }),
			s)
	}
	return tApps(tC("CoreGo.SysConfig.rec", tL1),
		tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return valListTy }),
		tLam("st", sysStTy, func(st proof.Term) proof.Term { return tGObs(sysStateGlobal(st)) }),
		mkNil(valTy()),
		tLam("g", gTy(), func(g proof.Term) proof.Term { return tGObs(g) }),
		tLam("_", valTy(), func(proof.Term) proof.Term { return tLam("g", gTy(), func(g proof.Term) proof.Term { return tGObs(g) }) }),
		c)
}

func tBuildHeap(kvs []tKV) proof.Term {
	out := mkNil(prodTy(natTy(), valTy()))
	for i := len(kvs) - 1; i >= 0; i-- {
		out = mkCons(prodTy(natTy(), valTy()), tApps(tC("Prod.mk"), natTy(), valTy(), mkNat(kvs[i].k), kvs[i].v), out)
	}
	return out
}

func tBuildVC(kvs []tNV) proof.Term {
	out := mkNil(prodTy(natTy(), natTy()))
	for i := len(kvs) - 1; i >= 0; i-- {
		out = mkCons(prodTy(natTy(), natTy()), tApps(tC("Prod.mk"), natTy(), natTy(), mkNat(kvs[i].k), mkNat(kvs[i].v)), out)
	}
	return out
}

func tBuildNatList(ns []int) proof.Term {
	out := mkNil(natTy())
	for i := len(ns) - 1; i >= 0; i-- {
		out = mkCons(natTy(), mkNat(ns[i]), out)
	}
	return out
}

func tBuildFrames(fs []tFrame) proof.Term {
	out := mkNil(frTy())
	for i := len(fs) - 1; i >= 0; i-- {
		f := fs[i]
		ds := mkNil(defTy())
		for j := len(f.ds) - 1; j >= 0; j-- {
			ds = mkCons(defTy(), f.ds[j], ds)
		}
		fr := tApps(tC("CoreGo.CallFrame.mk"), tBuildNatList(f.dsts), tBuildHeap(f.lh), ds, f.pan)
		out = mkCons(frTy(), fr, out)
	}
	return out
}

func tBuildValList(vs []proof.Term) proof.Term {
	out := mkNil(valTy())
	for i := len(vs) - 1; i >= 0; i-- {
		out = mkCons(valTy(), vs[i], out)
	}
	return out
}

func tHeapLookup(kvs []tKV, k int) (proof.Term, bool) {
	for _, kv := range kvs {
		if kv.k == k {
			return kv.v, true
		}
	}
	return proof.Term{}, false
}

func tHeapWrite(kvs []tKV, k int, v proof.Term) []tKV {
	out := make([]tKV, len(kvs))
	copy(out, kvs)
	for i := range out {
		if out[i].k == k {
			out[i].v = v
			return out
		}
	}
	return append(out, tKV{k: k, v: v})
}

func tVCTick(kvs []tNV, tid int) []tNV {
	out := make([]tNV, len(kvs))
	copy(out, kvs)
	for i := range out {
		if out[i].k == tid {
			out[i].v++
			return out
		}
	}
	return append(out, tNV{k: tid, v: 1})
}

func tZeroVal(ty proof.Term) proof.Term {
	hd, _ := tUnfold(ty)
	nm, _ := tConstName(hd)
	switch nm {
	case "CoreGo.Type.bool":
		return tApp(tC("CoreGo.Val.bool"), mkBool(false))
	case "CoreGo.Type.int":
		return tApps(tC("CoreGo.Val.int"), mkBV64(0), mkBool(true))
	case "CoreGo.Type.ptr", "CoreGo.Type.slice", "CoreGo.Type.chan", "CoreGo.Type.func", "CoreGo.Type.interface":
		return tC("CoreGo.Val.nil")
	case "CoreGo.Type.string":
		return tApp(tC("CoreGo.Val.string"), mkNat(0))
	default:
		return tC("CoreGo.Val.unit")
	}
}

func tValEqb(a, b proof.Term) bool {
	ha, aa := tUnfold(a)
	hb, ab := tUnfold(b)
	na, _ := tConstName(ha)
	nb, _ := tConstName(hb)
	if na != nb {
		return false
	}
	switch na {
	case "CoreGo.Val.nil", "CoreGo.Val.unit":
		return true
	case "CoreGo.Val.bool":
		ba, _ := tDecodeBool(aa[0])
		bb, _ := tDecodeBool(ab[0])
		return ba == bb
	case "CoreGo.Val.int":
		va, _ := tDecodeBV64(aa[0])
		vb, _ := tDecodeBV64(ab[0])
		return va == vb
	case "CoreGo.Val.ptr", "CoreGo.Val.chan", "CoreGo.Val.func", "CoreGo.Val.string":
		va, _ := tDecodeNat(aa[0])
		vb, _ := tDecodeNat(ab[0])
		return va == vb
	default:
		return false
	}
}

func tEvalExprGo(lh, gh []tKV, ex proof.Term) proof.Term {
	hd, args := tUnfold(ex)
	nm, ok := tConstName(hd)
	if !ok {
		panic("tEvalExprGo: non-const head")
	}
	switch nm {
	case "CoreGo.Expr.ident":
		id, _ := tDecodeNat(args[0])
		v, found := tHeapLookup(lh, id)
		if !found {
			panic(fmt.Sprintf("unbound local %d", id))
		}
		return v
	case "CoreGo.Expr.nil":
		return tC("CoreGo.Val.nil")
	case "CoreGo.Expr.lit":
		lhd, largs := tUnfold(args[0])
		lnm, _ := tConstName(lhd)
		switch lnm {
		case "CoreGo.Lit.bool":
			return tApp(tC("CoreGo.Val.bool"), largs[0])
		case "CoreGo.Lit.int":
			return tApps(tC("CoreGo.Val.int"), largs[0], largs[1])
		case "CoreGo.Lit.string":
			return tApp(tC("CoreGo.Val.string"), largs[0])
		default:
			panic("unknown lit: " + lnm)
		}
	case "CoreGo.Expr.conv":
		return tEvalExprGo(lh, gh, args[1])
	case "CoreGo.Expr.unary":
		opNm, _ := tConstName(args[0])
		v := tEvalExprGo(lh, gh, args[1])
		if opNm == "CoreGo.UnOp.not" {
			_, va := tUnfold(v)
			b, _ := tDecodeBool(va[0])
			return tApp(tC("CoreGo.Val.bool"), mkBool(!b))
		}
		panic("unknown unop: " + opNm)
	case "CoreGo.Expr.binary":
		opNm, _ := tConstName(args[0])
		v1 := tEvalExprGo(lh, gh, args[1])
		v2 := tEvalExprGo(lh, gh, args[2])
		switch opNm {
		case "CoreGo.BinOp.eq":
			return tApp(tC("CoreGo.Val.bool"), mkBool(tValEqb(v1, v2)))
		case "CoreGo.BinOp.ne":
			return tApp(tC("CoreGo.Val.bool"), mkBool(!tValEqb(v1, v2)))
		case "CoreGo.BinOp.lt":
			_, a1 := tUnfold(v1)
			_, a2 := tUnfold(v2)
			n1, _ := tDecodeBV64(a1[0])
			n2, _ := tDecodeBV64(a2[0])
			return tApp(tC("CoreGo.Val.bool"), mkBool(int64(n1) < int64(n2)))
		case "CoreGo.BinOp.le":
			_, a1 := tUnfold(v1)
			_, a2 := tUnfold(v2)
			n1, _ := tDecodeBV64(a1[0])
			n2, _ := tDecodeBV64(a2[0])
			return tApp(tC("CoreGo.Val.bool"), mkBool(int64(n1) <= int64(n2)))
		case "CoreGo.BinOp.add":
			_, a1 := tUnfold(v1)
			_, a2 := tUnfold(v2)
			n1, _ := tDecodeBV64(a1[0])
			n2, _ := tDecodeBV64(a2[0])
			return tApps(tC("CoreGo.Val.int"), mkBV64(n1+n2), mkBool(true))
		default:
			panic("unknown binop: " + opNm)
		}
	default:
		panic("unsupported evalExpr: " + nm)
	}
}

func tBuildLocTerm(st tSimState, lhRef, vcRef proof.Term) proof.Term {
	ds := mkNil(defTy())
	for i := len(st.ds) - 1; i >= 0; i-- {
		ds = mkCons(defTy(), st.ds[i], ds)
	}
	return mkLoc(lhRef, ds, st.pan, vcRef, tBuildFrames(st.fs))
}

func tParseFuncs(pTerm proof.Term) map[int]tFuncDef {
	_, args := tUnfold(pTerm)
	// Program.mk ptrSize globals funcs
	fnTerms, ok := tDecodeList(args[2])
	if !ok {
		panic("tParseFuncs: cannot decode funcs")
	}
	out := make(map[int]tFuncDef, len(fnTerms))
	for _, ft := range fnTerms {
		_, fargs := tUnfold(ft)
		// Func.mk id params locals isVar body
		id, _ := tDecodeNat(fargs[0])
		pTerms, _ := tDecodeList(fargs[1])
		var params []int
		for _, pt := range pTerms {
			pid, _ := tDecodeNat(pt)
			params = append(params, pid)
		}
		out[id] = tFuncDef{id: id, params: params, body: fargs[4]}
	}
	return out
}

func (e *tEnv) runKVMap(pTerm proof.Term, entryID, modelEntryID int, prop proof.Term) error {
	tEqCache = map[string]proof.Term{}
	tTyCache = map[string]proof.Term{}
	tSMCache = map[string]proof.Term{}
	tEMCache = map[string]proof.Term{}
	tNilCache = map[string]proof.Term{}
	tSBrCache = map[string]proof.Term{}
	tEBrCache = map[string]proof.Term{}
	tTyAliasCnt, tEqAliasCnt, tSMCnt, tEMCnt, tNilCnt, tSBrCnt, tEBrCnt = 0, 0, 0, 0, 0, 0, 0
	tAliasEnv = e
	defer func() { tAliasEnv = nil }()
	e.buildBaseLib()
	bvCache := map[uint64]proof.Term{}
	tBVHook = func(v uint64) proof.Term {
		if c, ok := bvCache[v]; ok {
			return c
		}
		prev := tBVHook
		tBVHook = nil
		raw := mkBV64(v)
		tBVHook = prev
		c := e.def(fmt.Sprintf("T.bv_%d", v), bvTy(), raw)
		bvCache[v] = c
		return c
	}
	defer func() { tBVHook = nil }()
	natCache := map[int]proof.Term{}
	tNatHook = func(n int) proof.Term {
		if c, ok := natCache[n]; ok {
			return c
		}
		var raw proof.Term
		if n >= 3 {
			prevC := tNatHook(n - 1)
			raw = tApp(tC("Nat.succ"), prevC)
		} else {
			prev := tNatHook
			tNatHook = nil
			raw = mkNat(n)
			tNatHook = prev
		}
		c := e.def(fmt.Sprintf("T.n_%d", n), natTy(), raw)
		natCache[n] = c
		return c
	}
	defer func() { tNatHook = nil }()

	var rewriteBVs func(t proof.Term) proof.Term
	rewriteBVs = func(t proof.Term) proof.Term {
		if t.Kind == "app" {
			if v, ok := tDecodeBV64(t); ok {
				return tBVHook(v)
			}
			if n, ok := tDecodeNat(t); ok && n >= 2 {
				return tNatHook(n)
			}
			f := rewriteBVs(*t.Fn)
			a := rewriteBVs(*t.Arg)
			return proof.Term{Kind: "app", Fn: &f, Arg: &a}
		}
		if t.Kind == "lam" {
			ty := rewriteBVs(*t.Type)
			b := rewriteBVs(*t.Body)
			return proof.Term{Kind: "lam", Name: t.Name, Type: &ty, Body: &b}
		}
		if t.Kind == "pi" {
			ty := rewriteBVs(*t.Type)
			b := rewriteBVs(*t.Body)
			return proof.Term{Kind: "pi", Name: t.Name, Type: &ty, Body: &b}
		}
		return t
	}
	p := e.def("T.P", progTy(), rewriteBVs(pTerm))
	e.buildStepInv()
	e.defInv("T.inv_skip",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"l", locTy()}, {"g", gTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term {
			return []proof.Term{mkStep(v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"))}
		},
		func(func(string) proof.Term) proof.Term { return tFalse() },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			return tApps(tC("T.StepInv"), v("p"), v("tid"), mkRunCfg(tC("CoreGo.Stmt.skip"), v("l"), v("g")), v("c2"), h[0])
		})
	e.buildTenantInvsAndSys()
	e.buildTenantInvsAndSys2()
	e.buildTenantInvsAndSys3()
	e.buildTenantLiftsAndSys()
	e.buildTenantSysRest()

	funcs := tParseFuncs(pTerm)
	obsNilDef := e.def("T.obs0", listTy(valTy()), mkNil(valTy()))
	obsTarget := e.def("T.obs1", listTy(valTy()), tBuildValList([]proof.Term{
		tApps(tC("CoreGo.Val.int"), mkBV64(42), mkBool(true)),
		tApp(tC("CoreGo.Val.bool"), mkBool(true)),
		tApps(tC("CoreGo.Val.int"), mkBV64(1), mkBool(true)),
	}))
	emptyMu := e.def("T.eMu", muMapTy(), mkNil(prodTy(natTy(), muTy())))
	emptyCh := e.def("T.eCh", chMapTy(), mkNil(prodTy(natTy(), chTy())))
	emptyAV := e.def("T.eAV", vcMapTy(), mkNil(prodTy(natTy(), vcTy())))
	fnDefs := map[int]proof.Term{}
	{
		_, pArgs := tUnfold(pTerm)
		pFuncs, _ := tDecodeList(pArgs[2])
		for _, pf := range pFuncs {
			_, fargs := tUnfold(pf)
			fid, _ := tDecodeNat(fargs[0])
			fnDefs[fid] = e.def(fmt.Sprintf("T.fn_%d", fid), funcTy(), rewriteBVs(pf))
		}
	}
	internObs := func(obs []proof.Term) proof.Term {
		if len(obs) == 0 {
			return obsNilDef
		}
		return obsTarget
	}

	obsOf := e.def("T.obsOf", tArr(sysCfgTy(), listTy(valTy())),
		tLam("c", sysCfgTy(), func(c proof.Term) proof.Term { return tSysConfigObs(c) }))
	stateOK := e.def("T.StateOK", tArr(sysCfgTy(), tProp),
		tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
			noUB := tNot(tEq(sysCfgTy(), c, tC("CoreGo.SysConfig.ub")))
			noPan := tPi("pv", valTy(), func(pv proof.Term) proof.Term {
				return tPi("g", gTy(), func(g proof.Term) proof.Term {
					return tNot(tEq(sysCfgTy(), c, tApps(tC("CoreGo.SysConfig.panicked"), pv, g)))
				})
			})
			obsOK := tOr(tEq(listTy(valTy()), tApp(obsOf, c), mkNil(valTy())),
				tEq(listTy(valTy()), tApp(obsOf, c), obsTarget))
			termOK := tPi("g", gTy(), func(g proof.Term) proof.Term {
				return tArr(tEq(sysCfgTy(), c, tApp(tC("CoreGo.SysConfig.terminated"), g)),
					tEq(listTy(valTy()), tGObs(g), obsTarget))
			})
			return tAnd(noUB, tAnd(noPan, tAnd(obsOK, termOK)))
		}))

	termCache := map[string]proof.Term{}
	symCnt := map[string]int{}
	intern := func(prefix string, ty proof.Term, tm proof.Term) proof.Term {
		if tm.Kind == "const" && len(tm.Name) >= 2 && tm.Name[:2] == "T." {
			return tm
		}
		if tm.Kind == "const" && len(tm.Levels) == 0 && tm.Name == "CoreGo.Stmt.skip" {
			return tm
		}
		b, _ := json.Marshal(tm)
		key := prefix + ":" + string(b)
		if c, ok := termCache[key]; ok {
			return c
		}
		symCnt[prefix]++
		c := e.def(fmt.Sprintf("T.%s_%d", prefix, symCnt[prefix]), ty, rewriteBVs(tm))
		termCache[key] = c
		return c
	}
	exprRaw := map[string]proof.Term{}
	var internExpr func(ex proof.Term) proof.Term
	internExpr = func(ex proof.Term) proof.Term {
		if ex.Kind == "const" {
			return ex
		}
		hd, args := tUnfold(ex)
		var c proof.Term
		if nm, ok := tConstName(hd); ok {
			switch nm {
			case "CoreGo.Expr.binary":
				c = intern("e", exprTy(), tApps(hd, args[0], internExpr(args[1]), internExpr(args[2])))
			case "CoreGo.Expr.unary", "CoreGo.Expr.conv":
				c = intern("e", exprTy(), tApps(hd, args[0], internExpr(args[1])))
			case "CoreGo.Expr.selector":
				c = intern("e", exprTy(), tApps(hd, internExpr(args[0]), args[1]))
			case "CoreGo.Expr.index":
				c = intern("e", exprTy(), tApps(hd, internExpr(args[0]), internExpr(args[1])))
			default:
				c = intern("e", exprTy(), ex)
			}
		} else {
			c = intern("e", exprTy(), ex)
		}
		if c.Kind == "const" {
			exprRaw[c.Name] = ex
		}
		return c
	}
	var internStmt func(st proof.Term) proof.Term
	internStmt = func(st proof.Term) proof.Term {
		if st.Kind == "const" {
			return st
		}
		hd, args := tUnfold(st)
		if nm, ok := tConstName(hd); ok {
			switch nm {
			case "CoreGo.Stmt.seq":
				return intern("st", stmtTy(), tApps(hd, internStmt(args[0]), internStmt(args[1])))
			case "CoreGo.Stmt.callRun":
				return intern("st", stmtTy(), tApps(hd, args[0], internStmt(args[1])))
			case "CoreGo.Stmt.if":
				return intern("st", stmtTy(), tApps(hd, internExpr(args[0]), internStmt(args[1]), internStmt(args[2])))
			case "CoreGo.Stmt.assign":
				return intern("st", stmtTy(), tApps(hd, internExpr(args[0]), internExpr(args[1])))
			case "CoreGo.Stmt.lock", "CoreGo.Stmt.unlock":
				return intern("st", stmtTy(), tApp(hd, internExpr(args[0])))
			case "CoreGo.Stmt.initMutex":
				return intern("st", stmtTy(), tApps(hd, internExpr(args[0]), args[1]))
			case "CoreGo.Stmt.atomicLoadPtr":
				return intern("st", stmtTy(), tApps(hd, args[0], internExpr(args[1]), args[2]))
			case "CoreGo.Stmt.atomicAddPtr":
				return intern("st", stmtTy(), tApps(hd, args[0], internExpr(args[1]), args[2], internExpr(args[3])))
			case "CoreGo.Stmt.makeSlice":
				return intern("st", stmtTy(), tApps(hd, args[0], internExpr(args[1]), args[2]))
			}
		}
		return intern("st", stmtTy(), st)
	}
	internLoc := func(loc proof.Term) proof.Term { return intern("l", locTy(), loc) }
	internG := func(g proof.Term) proof.Term { return intern("g", gTy(), rewriteBVs(g)) }

	inState := func(sFn, c proof.Term) proof.Term {
		return tEx(listTy(accTy()), tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(sFn, ps)))
		}))
	}

	// Factored property & closure helpers
	runningOK := e.def("T.running_ok",
		tPi("ths", listTy(thTy()), func(ths proof.Term) proof.Term {
			return tPi("g", gTy(), func(g proof.Term) proof.Term {
				return tArr(tOr(tEq(listTy(valTy()), tGObs(g), mkNil(valTy())), tEq(listTy(valTy()), tGObs(g), obsTarget)),
					tApp(stateOK, mkSysRun(ths, g)))
			})
		}),
		tLam("ths", listTy(thTy()), func(ths proof.Term) proof.Term {
			return tLam("g", gTy(), func(g proof.Term) proof.Term {
				return tLam("hObs", tOr(tEq(listTy(valTy()), tGObs(g), mkNil(valTy())), tEq(listTy(valTy()), tGObs(g), obsTarget)), func(hObs proof.Term) proof.Term {
					cx := mkSysRun(ths, g)
					noUBTy := tNot(tEq(sysCfgTy(), cx, tC("CoreGo.SysConfig.ub")))
					noPanTy := tPi("pv", valTy(), func(pv proof.Term) proof.Term {
						return tPi("gx", gTy(), func(gx proof.Term) proof.Term { return tNot(tEq(sysCfgTy(), cx, tApps(tC("CoreGo.SysConfig.panicked"), pv, gx))) })
					})
					obsOKTy := tOr(tEq(listTy(valTy()), tApp(obsOf, cx), mkNil(valTy())), tEq(listTy(valTy()), tApp(obsOf, cx), obsTarget))
					termOKTy := tPi("gx", gTy(), func(gx proof.Term) proof.Term {
						return tArr(tEq(sysCfgTy(), cx, tApp(tC("CoreGo.SysConfig.terminated"), gx)), tEq(listTy(valTy()), tGObs(gx), obsTarget))
					})
					st := tApps(tC("CoreGo.SysState.mk"), ths, g)
					noUB := tApp(tC("T.sysrun_not_ub"), st)
					noPan := tLam("pv", valTy(), func(pv proof.Term) proof.Term {
						return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tApps(tC("T.sysrun_not_pan"), st, pv, gx) })
					})
					termOK := tLam("gx", gTy(), func(gx proof.Term) proof.Term {
						return tLam("ht", tEq(sysCfgTy(), cx, tApp(tC("CoreGo.SysConfig.terminated"), gx)), func(ht proof.Term) proof.Term {
							return tFalseRec(tEq(listTy(valTy()), tGObs(gx), obsTarget), tApps(tC("T.sysrun_not_term"), st, gx, ht))
						})
					})
					return tAndI(noUBTy, tAnd(noPanTy, tAnd(obsOKTy, termOKTy)), noUB,
						tAndI(noPanTy, tAnd(obsOKTy, termOKTy), noPan, tAndI(obsOKTy, termOKTy, hObs, termOK)))
				})
			})
		}))
	terminatedOK := e.def("T.terminated_ok",
		tPi("g", gTy(), func(g proof.Term) proof.Term {
			return tArr(tEq(listTy(valTy()), tGObs(g), obsTarget),
				tApp(stateOK, tApp(tC("CoreGo.SysConfig.terminated"), g)))
		}),
		tLam("g", gTy(), func(g proof.Term) proof.Term {
			return tLam("hObs", tEq(listTy(valTy()), tGObs(g), obsTarget), func(hObs proof.Term) proof.Term {
				cx := tApp(tC("CoreGo.SysConfig.terminated"), g)
				noUBTy := tNot(tEq(sysCfgTy(), cx, tC("CoreGo.SysConfig.ub")))
				noPanTy := tPi("pv", valTy(), func(pv proof.Term) proof.Term {
					return tPi("gx", gTy(), func(gx proof.Term) proof.Term { return tNot(tEq(sysCfgTy(), cx, tApps(tC("CoreGo.SysConfig.panicked"), pv, gx))) })
				})
				obsOKTy := tOr(tEq(listTy(valTy()), tApp(obsOf, cx), mkNil(valTy())), tEq(listTy(valTy()), tApp(obsOf, cx), obsTarget))
				termOKTy := tPi("gx", gTy(), func(gx proof.Term) proof.Term {
					return tArr(tEq(sysCfgTy(), cx, tApp(tC("CoreGo.SysConfig.terminated"), gx)), tEq(listTy(valTy()), tGObs(gx), obsTarget))
				})
				noUB := tApp(tC("T.systerm_not_ub"), g)
				noPan := tLam("pv", valTy(), func(pv proof.Term) proof.Term {
					return tLam("gx", gTy(), func(gx proof.Term) proof.Term { return tApps(tC("T.systerm_not_pan"), g, pv, gx) })
				})
				obsOK := tOrInr(tEq(listTy(valTy()), tGObs(g), mkNil(valTy())), tEq(listTy(valTy()), tGObs(g), obsTarget), hObs)
				termOK := tLam("gx", gTy(), func(gx proof.Term) proof.Term {
					return tLam("ht", tEq(sysCfgTy(), cx, tApp(tC("CoreGo.SysConfig.terminated"), gx)), func(ht proof.Term) proof.Term {
						hG := tApps(tC("T.systerm_inj"), g, gx, ht)
						return tEqTrans(listTy(valTy()), tGObs(gx), tGObs(g), obsTarget,
							tCong(gTy(), listTy(valTy()), tC("CoreGo.GlobalState.obs"), gx, g, tEqSymm(gTy(), g, gx, hG)),
							hObs)
					})
				})
				return tAndI(noUBTy, tAnd(noPanTy, tAnd(obsOKTy, termOKTy)), noUB,
					tAndI(noPanTy, tAnd(obsOKTy, termOKTy), noPan, tAndI(obsOKTy, termOKTy, obsOK, termOK)))
			})
		}))
	inStateRunOK := e.def("T.inState_run_ok",
		tPi("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tPis([]tBnd{{"ths", listTy(thTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(w func(string) proof.Term) proof.Term {
				sEq := tEq(tArr(listTy(accTy()), sysCfgTy()), sFn, tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return mkSysRun(w("ths"), mkG(w("gh"), w("ms"), emptyCh, w("av"), ps, w("na"), w("obs")))
				}))
				hObsTy := tOr(tEq(listTy(valTy()), w("obs"), obsNilDef), tEq(listTy(valTy()), w("obs"), obsTarget))
				return tArr(sEq, tArr(hObsTy, tPi("c", sysCfgTy(), func(c proof.Term) proof.Term {
					return tArr(inState(sFn, c), tApp(stateOK, c))
				})))
			})
		}),
		tLam("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tLams([]tBnd{{"ths", listTy(thTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())}}, func(w func(string) proof.Term) proof.Term {
				sFnDef := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return mkSysRun(w("ths"), mkG(w("gh"), w("ms"), emptyCh, w("av"), ps, w("na"), w("obs")))
				})
				sEq := tEq(tArr(listTy(accTy()), sysCfgTy()), sFn, sFnDef)
				hObsTy := tOr(tEq(listTy(valTy()), w("obs"), obsNilDef), tEq(listTy(valTy()), w("obs"), obsTarget))
				return tLam("hEqF", sEq, func(hEqF proof.Term) proof.Term {
					return tLam("hObs", hObsTy, func(hObs proof.Term) proof.Term {
						return tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
							return tLam("hIn", inState(sFn, c), func(hIn proof.Term) proof.Term {
								pred := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
									return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(sFn, ps)))
								})
								return tExRec(listTy(accTy()), pred, tApp(stateOK, c),
									tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
										return tLam("hp", tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(sFn, ps))), func(hp proof.Term) proof.Term {
											eqC := tEqTrans(sysCfgTy(), c, tApp(sFn, ps), tApp(sFnDef, ps),
												tAndR(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(sFn, ps)), hp),
												tCong(tArr(listTy(accTy()), sysCfgTy()), sysCfgTy(), tLam("f", tArr(listTy(accTy()), sysCfgTy()), func(f proof.Term) proof.Term { return tApp(f, ps) }), sFn, sFnDef, hEqF))
											return tEqSubst(sysCfgTy(), tApp(sFnDef, ps), c, func(x proof.Term) proof.Term { return tApp(stateOK, x) },
												tApps(runningOK, w("ths"), mkG(w("gh"), w("ms"), emptyCh, w("av"), ps, w("na"), w("obs")), hObs),
												tEqSymm(sysCfgTy(), c, tApp(sFnDef, ps), eqC))
										})
									}), hIn)
							})
						})
					})
				})
			})
		}))
	goodStep := e.def("T.good_step",
		tPi("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tPi("nextT", tArr(sysCfgTy(), tProp), func(nextT proof.Term) proof.Term {
				return tArr(tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(inState(sFn, c), tApp(stateOK, c)) }),
					tArr(tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(tApp(nextT, c), tApp(stateOK, c)) }),
						tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(tOr(inState(sFn, c), tApp(nextT, c)), tApp(stateOK, c)) })))
			})
		}),
		tLam("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tLam("nextT", tArr(sysCfgTy(), tProp), func(nextT proof.Term) proof.Term {
				return tLam("hNow", tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(inState(sFn, c), tApp(stateOK, c)) }), func(hNow proof.Term) proof.Term {
					return tLam("hNext", tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(tApp(nextT, c), tApp(stateOK, c)) }), func(hNext proof.Term) proof.Term {
						return tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
							return tLam("h", tOr(inState(sFn, c), tApp(nextT, c)), func(h proof.Term) proof.Term {
								return tOrRec(inState(sFn, c), tApp(nextT, c), tApp(stateOK, c), tApp(hNow, c), tApp(hNext, c), h)
							})
						})
					})
				})
			})
		}))
	closedStep := e.def("T.closed_step",
		tPis([]tBnd{{"sFn", tArr(listTy(accTy()), sysCfgTy())}, {"nFn", tArr(listTy(accTy()), sysCfgTy())}, {"nextT", tArr(sysCfgTy(), tProp)}}, func(w func(string) proof.Term) proof.Term {
			sFn, nFn, nextT := w("sFn"), w("nFn"), w("nextT")
			detTy := tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tArr(tApp(tC("T.AllTid0"), ps), tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.SysStep"), p, tApp(sFn, ps), c2), inState(nFn, c2))
				}))
			})
			liftTy := tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(inState(nFn, c), tApp(nextT, c)) })
			closedNextTy := tPi("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
				return tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApp(nextT, c1), tArr(tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), tApp(nextT, c2)))
				})
			})
			curT := func(c proof.Term) proof.Term { return tOr(inState(sFn, c), tApp(nextT, c)) }
			return tArrows([]proof.Term{detTy, liftTy, closedNextTy}, tPi("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
				return tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(curT(c1), tArr(tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), curT(c2)))
				})
			}))
		}),
		tLams([]tBnd{{"sFn", tArr(listTy(accTy()), sysCfgTy())}, {"nFn", tArr(listTy(accTy()), sysCfgTy())}, {"nextT", tArr(sysCfgTy(), tProp)}}, func(w func(string) proof.Term) proof.Term {
			sFn, nFn, nextT := w("sFn"), w("nFn"), w("nextT")
			detTy := tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tArr(tApp(tC("T.AllTid0"), ps), tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.SysStep"), p, tApp(sFn, ps), c2), inState(nFn, c2))
				}))
			})
			liftTy := tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(inState(nFn, c), tApp(nextT, c)) })
			closedNextTy := tPi("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
				return tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApp(nextT, c1), tArr(tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), tApp(nextT, c2)))
				})
			})
			curT := func(c proof.Term) proof.Term { return tOr(inState(sFn, c), tApp(nextT, c)) }
			return tLamPrems([]proof.Term{detTy, liftTy, closedNextTy}, func(hp []proof.Term) proof.Term {
				hDet, hLift, hCN := hp[0], hp[1], hp[2]
				return tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
					return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hCur", curT(c1), func(hCur proof.Term) proof.Term {
							return tLam("hSOS", tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), func(hSOS proof.Term) proof.Term {
								return tOrRec(inState(sFn, c1), tApp(nextT, c1), curT(c2),
									tLam("hNow", inState(sFn, c1), func(hNow proof.Term) proof.Term {
										return tOrRec(tApps(tC("CoreGo.SysStep"), p, c1, c2), tEq(sysCfgTy(), c1, c2), curT(c2),
											tLam("hStep", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(hStep proof.Term) proof.Term {
												pred := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
													return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(sFn, ps)))
												})
												return tExRec(listTy(accTy()), pred, curT(c2),
													tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
														return tLam("hPair", tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(sFn, ps))), func(hPair proof.Term) proof.Term {
															hA := tAndL(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(sFn, ps)), hPair)
															hE := tAndR(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(sFn, ps)), hPair)
															hSt := tEqSubst(sysCfgTy(), c1, tApp(sFn, ps), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, x, c2) }, hStep, hE)
															return tOrInr(inState(sFn, c2), tApp(nextT, c2), tApps(hLift, c2, tApps(hDet, ps, hA, c2, hSt)))
														})
													}), hNow)
											}),
											tLam("hEq", tEq(sysCfgTy(), c1, c2), func(hEq proof.Term) proof.Term {
												return tOrInl(inState(sFn, c2), tApp(nextT, c2),
													tEqSubst(sysCfgTy(), c1, c2, func(x proof.Term) proof.Term { return inState(sFn, x) }, hNow, hEq))
											}), hSOS)
									}),
									tLam("hNext", tApp(nextT, c1), func(hNext proof.Term) proof.Term {
										return tOrInr(inState(sFn, c2), tApp(nextT, c2), tApps(hCN, c1, c2, hNext, hSOS))
									}), hCur)
							})
						})
					})
				})
			})
		}))

	// Map interners (incremental CoreGo.heapWrite with periodic full checkpoints)
	singleHeapDiff := func(prev, cur []tKV) (int, proof.Term, bool) {
		if len(cur) == len(prev)+1 {
			for i := range prev {
				if prev[i].k != cur[i].k {
					return 0, proof.Term{}, false
				}
				b1, _ := json.Marshal(prev[i].v)
				b2, _ := json.Marshal(cur[i].v)
				if string(b1) != string(b2) {
					return 0, proof.Term{}, false
				}
			}
			last := cur[len(cur)-1]
			return last.k, rewriteBVs(last.v), true
		}
		if len(cur) == len(prev) {
			diff := -1
			for i := range prev {
				if prev[i].k != cur[i].k {
					return 0, proof.Term{}, false
				}
				b1, _ := json.Marshal(prev[i].v)
				b2, _ := json.Marshal(cur[i].v)
				if string(b1) != string(b2) {
					if diff >= 0 {
						return 0, proof.Term{}, false
					}
					diff = i
				}
			}
			if diff >= 0 {
				return cur[diff].k, rewriteBVs(cur[diff].v), true
			}
		}
		return 0, proof.Term{}, false
	}
	type hSnap struct {
		kv    []tKV
		ref   proof.Term
		depth int
	}
	var lhSnaps []hSnap
	lhCache := map[string]proof.Term{}
	lhCnt := 0
	internLH := func(lh []tKV) proof.Term {
		tm := rewriteBVs(tBuildHeap(lh))
		b, _ := json.Marshal(tm)
		k := string(b)
		if c, ok := lhCache[k]; ok {
			return c
		}
		lhCnt++
		val := tm
		depth := 0
		for i := len(lhSnaps) - 1; i >= 0; i-- {
			sn := lhSnaps[i]
			if sn.depth >= 8 {
				continue
			}
			if dk, dv, ok := singleHeapDiff(sn.kv, lh); ok {
				val = tApps(tC("CoreGo.heapWrite"), sn.ref, rewriteBVs(mkNat(dk)), dv)
				depth = sn.depth + 1
				break
			}
		}
		c := e.def(fmt.Sprintf("T.lh_%d", lhCnt), heapTy(), val)
		lhCache[k] = c
		cp := make([]tKV, len(lh))
		copy(cp, lh)
		lhSnaps = append(lhSnaps, hSnap{kv: cp, ref: c, depth: depth})
		return c
	}
	var ghSnaps []hSnap
	ghCache := map[string]proof.Term{}
	ghCnt := 0
	internGH := func(gh []tKV) proof.Term {
		tm := rewriteBVs(tBuildHeap(gh))
		b, _ := json.Marshal(tm)
		k := string(b)
		if c, ok := ghCache[k]; ok {
			return c
		}
		ghCnt++
		val := tm
		depth := 0
		for i := len(ghSnaps) - 1; i >= 0; i-- {
			sn := ghSnaps[i]
			if sn.depth >= 8 {
				continue
			}
			if dk, dv, ok := singleHeapDiff(sn.kv, gh); ok {
				val = tApps(tC("CoreGo.heapWrite"), sn.ref, rewriteBVs(mkNat(dk)), dv)
				depth = sn.depth + 1
				break
			}
		}
		c := e.def(fmt.Sprintf("T.gh_%d", ghCnt), heapTy(), val)
		ghCache[k] = c
		cp := make([]tKV, len(gh))
		copy(cp, gh)
		ghSnaps = append(ghSnaps, hSnap{kv: cp, ref: c, depth: depth})
		return c
	}
	msCache := map[string]proof.Term{}
	msCnt := 0
	internMS := func(ms []tMV) proof.Term {
		if len(ms) == 0 {
			return emptyMu
		}
		tm := rewriteBVs(tBuildMuMap(ms))
		b, _ := json.Marshal(tm)
		k := string(b)
		if c, ok := msCache[k]; ok {
			return c
		}
		msCnt++
		c := e.def(fmt.Sprintf("T.ms_%d", msCnt), muMapTy(), tm)
		msCache[k] = c
		return c
	}
	avCache := map[string]proof.Term{}
	avCnt := 0
	internAV := func(av []tAV) proof.Term {
		if len(av) == 0 {
			return emptyAV
		}
		tm := rewriteBVs(tBuildAVMap(av))
		b, _ := json.Marshal(tm)
		k := string(b)
		if c, ok := avCache[k]; ok {
			return c
		}
		avCnt++
		c := e.def(fmt.Sprintf("T.av_%d", avCnt), vcMapTy(), tm)
		avCache[k] = c
		return c
	}
	vcCache := map[string]proof.Term{}
	vcCnt := 0
	internVC := func(vc []tNV) proof.Term {
		tm := rewriteBVs(tBuildVC(vc))
		b, _ := json.Marshal(tm)
		k := string(b)
		if c, ok := vcCache[k]; ok {
			return c
		}
		vcCnt++
		c := e.def(fmt.Sprintf("T.vc_%d", vcCnt), vcTy(), tm)
		vcCache[k] = c
		return c
	}

	buildLoc := func(st tSimState, lhRef, vcRef proof.Term) proof.Term {
		dsT := mkNil(defTy())
		for i := len(st.ds) - 1; i >= 0; i-- {
			dsT = mkCons(defTy(), st.ds[i], dsT)
		}
		fsT := tBuildFrames(st.fs)
		return mkLoc(lhRef, dsT, st.pan, vcRef, intern("fs", listTy(frTy()), fsT))
	}

	// =========================================================================
	// IMPL STEPPER (produces T.StepDet proofs via T.inv_*)
	// =========================================================================
	notSkipDef := e.def("K.notSkip", tArr(tFalse(), tFalse()), tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf }))
	rTDef := e.def("K.rT", tEq(boolTy(), mkBool(true), mkBool(true)), tRefl(boolTy(), mkBool(true)))
	dSLDef := e.def("K.dSL",
		tPis([]tBnd{
			{"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"s1p", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("s1"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				tApps(tC("T.StepDet"), p, w("s1"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("s1p"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")),
			}, tApps(tC("T.StepDet"), p, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), tApps(tC("CoreGo.Stmt.seq"), w("s1p"), w("s2")), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")))
		}),
		tLams([]tBnd{
			{"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"s1p", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("s1"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				tApps(tC("T.StepDet"), p, w("s1"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("s1p"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")),
			}, func(hp []proof.Term) proof.Term {
				return tApps(tC("T.det_seq_lift"), p, w("s1"), w("s2"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"),
					w("s1p"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp"), hp[0], hp[1], hp[2])
			})
		}))
	dSLgDef := e.def("K.dSLg",
		tPis([]tBnd{
			{"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()},
			{"s1p", stmtTy()}, {"lp", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("s1"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				tApps(tC("T.StepDet"), p, w("s1"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("s1p"), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")),
			}, tApps(tC("T.StepDet"), p, tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), tApps(tC("CoreGo.Stmt.seq"), w("s1p"), w("s2")), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")))
		}),
		tLams([]tBnd{
			{"s1", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()},
			{"s1p", stmtTy()}, {"lp", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("s1"))),
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				tApps(tC("T.StepDet"), p, w("s1"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("s1p"), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")),
			}, func(hp []proof.Term) proof.Term {
				return tApps(dSLDef, w("s1"), w("s2"), w("l"), w("gh"), w("ms"), w("av"), w("na"), w("obs"), w("s1p"), w("lp"), w("gh"), w("ms"), w("av"), w("na"), w("obs"), hp[0], hp[1], hp[2])
			})
		}))
	dCLDef := e.def("K.dCL",
		tPis([]tBnd{
			{"ds", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"bp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("b"))),
				tNot(tApp(tC("T.IsRetRun"), w("b"))),
				tNot(tApp(tC("T.IsPanicRun"), w("b"))),
				tApps(tC("T.StepDet"), p, w("b"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("bp"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")),
			}, tApps(tC("T.StepDet"), p, tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("b")), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("bp")), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")))
		}),
		tLams([]tBnd{
			{"ds", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
			{"bp", stmtTy()}, {"lp", locTy()},
			{"ghp", heapTy()}, {"msp", muMapTy()}, {"avp", vcMapTy()}, {"nap", natTy()}, {"obsp", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("b"))),
				tNot(tApp(tC("T.IsRetRun"), w("b"))),
				tNot(tApp(tC("T.IsPanicRun"), w("b"))),
				tApps(tC("T.StepDet"), p, w("b"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("bp"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp")),
			}, func(hp []proof.Term) proof.Term {
				return tApps(tC("T.det_callRun_lift"), p, w("ds"), w("b"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"),
					w("bp"), w("lp"), w("ghp"), w("msp"), emptyCh, w("avp"), w("nap"), w("obsp"), hp[0], hp[1], hp[2], hp[3])
			})
		}))
	dCLgDef := e.def("K.dCLg",
		tPis([]tBnd{
			{"ds", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()},
			{"bp", stmtTy()}, {"lp", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("b"))),
				tNot(tApp(tC("T.IsRetRun"), w("b"))),
				tNot(tApp(tC("T.IsPanicRun"), w("b"))),
				tApps(tC("T.StepDet"), p, w("b"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("bp"), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")),
			}, tApps(tC("T.StepDet"), p, tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("b")), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("bp")), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")))
		}),
		tLams([]tBnd{
			{"ds", listTy(natTy())}, {"b", stmtTy()}, {"l", locTy()},
			{"bp", stmtTy()}, {"lp", locTy()},
			{"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())},
		}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tNot(tApp(tC("T.IsSkip"), w("b"))),
				tNot(tApp(tC("T.IsRetRun"), w("b"))),
				tNot(tApp(tC("T.IsPanicRun"), w("b"))),
				tApps(tC("T.StepDet"), p, w("b"), w("l"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs"), w("bp"), w("lp"), w("gh"), w("ms"), emptyCh, w("av"), w("na"), w("obs")),
			}, func(hp []proof.Term) proof.Term {
				return tApps(dCLDef, w("ds"), w("b"), w("l"), w("gh"), w("ms"), w("av"), w("na"), w("obs"), w("bp"), w("lp"), w("gh"), w("ms"), w("av"), w("na"), w("obs"), hp[0], hp[1], hp[2], hp[3])
			})
		}))
	var stepStmt func(st tSimState, s proof.Term, lhRef, vcRef, ghRef, msRef, avRef proof.Term, stepIdx int) (tSimState, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term)
	stepStmt = func(st tSimState, s proof.Term, lhRef, vcRef, ghRef, msRef, avRef proof.Term, stepIdx int) (tSimState, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term, proof.Term) {
		hd, args := tUnfold(s)
		nm, _ := tConstName(hd)
		locCur := internLoc(buildLoc(st, lhRef, vcRef))
		obsCur := internObs(st.obs)
		samePs := func(sp, lp, ghp, msp, avp proof.Term, nap int, obsp proof.Term, mk func(ps, c2, hSt proof.Term) proof.Term) proof.Term {
			return tLam("ps0", listTy(accTy()), func(ps0 proof.Term) proof.Term {
				return tLam("hAll", tApp(tC("T.AllTid0"), ps0), func(hAll proof.Term) proof.Term {
					return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
						return tLam("hSt", mkStep(p, mkNat(0), mkRunCfg(internStmt(s), locCur, mkG(ghRef, msRef, emptyCh, avRef, ps0, mkNat(st.na), obsCur)), c2), func(hSt proof.Term) proof.Term {
							eqC := mk(ps0, c2, hSt)
							pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
								return tAnd(tApp(tC("T.AllTid0"), psp), tEq(cfgTy(), c2, mkRunCfg(sp, lp, mkG(ghp, msp, emptyCh, avp, psp, mkNat(nap), obsp))))
							})
							return tExI(listTy(accTy()), pred, ps0, tAndI(tApp(tC("T.AllTid0"), ps0), tEq(cfgTy(), c2, mkRunCfg(sp, lp, mkG(ghp, msp, emptyCh, avp, ps0, mkNat(nap), obsp))), hAll, eqC))
						})
					})
				})
			})
		}

		switch nm {
		case "CoreGo.Stmt.seq":
			s1, s2 := args[0], args[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" {
				st2 := st
				st2.stmt = s2
				prf := samePs(internStmt(s2), locCur, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
					return tApps(tC("T.inv_seq_skip"), p, mkNat(0), internStmt(s2), locCur, mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur), c2, hSt)
				})
				return st2, lhRef, vcRef, ghRef, msRef, avRef, prf
			}
			if nm1 == "CoreGo.Stmt.returnRun" {
				res := a1[0]
				st2 := st
				st2.stmt = s1
				prf := samePs(internStmt(s1), locCur, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
					return tApps(tC("T.inv_seq_retRun"), p, mkNat(0), intern("el", listTy(exprTy()), res), internStmt(s2), locCur, mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur), c2, tNoGlobListProof(res), hSt)
				})
				return st2, lhRef, vcRef, ghRef, msRef, avRef, prf
			}
			st1 := st
			st1.stmt = s1
			stNext, lhN, vcN, ghN, msN, avN, prf1 := stepStmt(st1, s1, lhRef, vcRef, ghRef, msRef, avRef, stepIdx)
			s1p := stNext.stmt
			stNext.stmt = tApps(tC("CoreGo.Stmt.seq"), s1p, s2)
			lp := internLoc(buildLoc(stNext, lhN, vcN))
			obsP := internObs(stNext.obs)
			var prf proof.Term
			if ghN.Name == ghRef.Name && msN.Name == msRef.Name && avN.Name == avRef.Name && stNext.na == st.na && obsP.Name == obsCur.Name {
				prf = tApps(dSLgDef, internStmt(s1), internStmt(s2), locCur, internStmt(s1p), lp, ghRef, msRef, avRef, mkNat(st.na), obsCur, notSkipDef, rTDef, prf1)
			} else {
				prf = tApps(dSLDef, internStmt(s1), internStmt(s2), locCur, ghRef, msRef, avRef, mkNat(st.na), obsCur,
					internStmt(s1p), lp, ghN, msN, avN, mkNat(stNext.na), obsP, notSkipDef, rTDef, prf1)
			}
			return stNext, lhN, vcN, ghN, msN, avN, prf

		case "CoreGo.Stmt.callRun":
			dstsT, bd := args[0], args[1]
			hdB, aB := tUnfold(bd)
			nmB, _ := tConstName(hdB)
			if nmB == "CoreGo.Stmt.returnRun" {
				resT := aB[0]
				resEs, _ := tDecodeList(resT)
				var vals []proof.Term
				for _, re := range resEs {
					vals = append(vals, tEvalExprGo(st.lh, st.gh, re))
				}
				valsT := tBuildValList(vals)
				top := st.fs[0]
				newLH := top.lh
				for i := len(top.dsts) - 1; i >= 0; i-- {
					newLH = tHeapWrite(newLH, top.dsts[i], vals[i])
				}
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.lh = newLH
				st2.ds = top.ds
				st2.pan = top.pan
				st2.vc = tVCTick(st.vc, 0)
				st2.fs = st.fs[1:]
				lhN := internLH(st2.lh)
				vcN := internVC(st2.vc)
				lp := internLoc(buildLoc(st2, lhN, vcN))
				slhT := tBuildHeap(top.lh)
				sdsT := mkNil(defTy())
				for i := len(top.ds) - 1; i >= 0; i-- {
					sdsT = mkCons(defTy(), top.ds[i], sdsT)
				}
				fsRest := tBuildFrames(st.fs[1:])
				prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
					gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
					return tApps(tC("T.inv_callRun_ret"), p, mkNat(0), dstsT, intern("el", listTy(exprTy()), resT), intern("vl", listTy(valTy()), valsT), lhRef, intern("slh", heapTy(), slhT), sdsT, top.pan, vcRef, intern("fs", listTy(frTy()), fsRest), gCur, c2,
						tTrueIntro(), tNoGlobListProof(resT), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), valsT)), hSt)
				})
				return st2, lhN, vcN, ghRef, msRef, avRef, prf
			}
			stB := st
			stB.stmt = bd
			stNext, lhN, vcN, ghN, msN, avN, prfB := stepStmt(stB, bd, lhRef, vcRef, ghRef, msRef, avRef, stepIdx)
			bp := stNext.stmt
			stNext.stmt = tApps(tC("CoreGo.Stmt.callRun"), dstsT, bp)
			lp := internLoc(buildLoc(stNext, lhN, vcN))
			obsP := internObs(stNext.obs)
			dstsR := intern("nl", listTy(natTy()), rewriteBVs(dstsT))
			var prf proof.Term
			if ghN.Name == ghRef.Name && msN.Name == msRef.Name && avN.Name == avRef.Name && stNext.na == st.na && obsP.Name == obsCur.Name {
				prf = tApps(dCLgDef, dstsR, internStmt(bd), locCur, internStmt(bp), lp, ghRef, msRef, avRef, mkNat(st.na), obsCur, notSkipDef, notSkipDef, notSkipDef, prfB)
			} else {
				prf = tApps(dCLDef, dstsR, internStmt(bd), locCur, ghRef, msRef, avRef, mkNat(st.na), obsCur,
					internStmt(bp), lp, ghN, msN, avN, mkNat(stNext.na), obsP, notSkipDef, notSkipDef, notSkipDef, prfB)
			}
			return stNext, lhN, vcN, ghN, msN, avN, prf

		case "CoreGo.Stmt.decl":
			id, ty := args[0], args[1]
			idN, _ := tDecodeNat(id)
			zv := tZeroVal(ty)
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, idN, zv)
			lhN := internLH(st2.lh)
			lp := internLoc(buildLoc(st2, lhN, vcRef))
			dsT := mkNil(defTy())
			for i := len(st.ds) - 1; i >= 0; i-- {
				dsT = mkCons(defTy(), st.ds[i], dsT)
			}
			fsT := intern("fs", listTy(frTy()), tBuildFrames(st.fs))
			prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC("T.inv_declZero"), p, mkNat(0), id, ty, lhRef, dsT, st.pan, vcRef, fsT, gCur, c2, hSt)
			})
			return st2, lhN, vcRef, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.allocStruct":
			stride, _ := tDecodeNat(args[1])
			dst, _ := tDecodeNat(args[0])
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, tApp(tC("CoreGo.Val.ptr"), mkNat(st.na)))
			st2.vc = tVCTick(st.vc, 0)
			st2.na = st.na + stride
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			lp := internLoc(buildLoc(st2, lhN, vcN))
			prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghRef, msRef, avRef, st2.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				return tApps(tC("T.inv_allocStruct"), p, mkNat(0), args[0], args[1], locCur, mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur), c2, hSt)
			})
			return st2, lhN, vcN, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.initMutex":
			baseE, fieldT := args[0], args[1]
			field, _ := tDecodeNat(fieldT)
			bv := tEvalExprGo(st.lh, st.gh, baseE)
			_, bva := tUnfold(bv)
			bAddr, _ := tDecodeNat(bva[0])
			addr := bAddr + field
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.vc = tVCTick(st.vc, 0)
			st2.gh = tHeapWrite(st.gh, addr, tApp(tC("CoreGo.Val.mutex"), mkNat(addr)))
			st2.ms = tMuWrite(st.ms, tMV{addr: addr, locked: false, relVC: nil})
			vcN := internVC(st2.vc)
			ghN := internGH(st2.gh)
			msN := internMS(st2.ms)
			prf := tApps(tC("T.inv_initMutex"), p, internExpr(baseE), fieldT, mkNat(bAddr),
				locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
				tNoGlobExprProof(baseE), tRefl(optTy(valTy()), mkSome(valTy(), bv)))
			return st2, lhRef, vcN, ghN, msN, avRef, prf

		case "CoreGo.Stmt.lock":
			muE := args[0]
			mv := tEvalExprGo(st.lh, st.gh, muE)
			_, mva := tUnfold(mv)
			addr, _ := tDecodeNat(mva[0])
			mst, _ := tMuLookup(st.ms, addr)
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.vc = tVCTick(tVCJoin(st.vc, mst.relVC), 0)
			st2.ms = tMuWrite(st.ms, tMV{addr: addr, locked: true, tid: 0})
			vcN := internVC(st2.vc)
			msN := internMS(st2.ms)
			relVCT := internVC(mst.relVC)
			prf := tApps(tC("T.inv_lock"), p, internExpr(muE), mkNat(addr), relVCT,
				locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
				tRefl(optTy(valTy()), mkSome(valTy(), mv)),
				tRefl(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.unlocked"), relVCT))))
			return st2, lhRef, vcN, ghRef, msN, avRef, prf

		case "CoreGo.Stmt.unlock":
			muE := args[0]
			mv := tEvalExprGo(st.lh, st.gh, muE)
			_, mva := tUnfold(mv)
			addr, _ := tDecodeNat(mva[0])
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.vc = tVCTick(st.vc, 0)
			st2.ms = tMuWrite(st.ms, tMV{addr: addr, locked: false, relVC: st2.vc})
			vcN := internVC(st2.vc)
			msN := internMS(st2.ms)
			prf := tApps(tC("T.inv_unlock"), p, internExpr(muE), mkNat(addr),
				locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
				tRefl(optTy(valTy()), mkSome(valTy(), mv)),
				tRefl(optTy(muTy()), mkSome(muTy(), tApp(tC("CoreGo.MutexState.locked"), mkNat(0)))))
			return st2, lhRef, vcN, ghRef, msN, avRef, prf

		case "CoreGo.Stmt.atomicLoadPtr":
			dst, _ := tDecodeNat(args[0])
			baseE, fieldT := args[1], args[2]
			field, _ := tDecodeNat(fieldT)
			bv := tEvalExprGo(st.lh, st.gh, baseE)
			_, bva := tUnfold(bv)
			bAddr, _ := tDecodeNat(bva[0])
			addr := bAddr + field
			val, _ := tHeapLookup(st.gh, addr)
			avc := tAVGet(st.av, addr)
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, val)
			st2.vc = tVCTick(tVCJoin(st.vc, avc), 0)
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			prf := tApps(tC("T.inv_atomicLoadPtr"), p, args[0], internExpr(baseE), fieldT, mkNat(bAddr), rewriteBVs(val),
				locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
				tNoGlobExprProof(baseE),
				tRefl(optTy(valTy()), mkSome(valTy(), bv)),
				tRefl(optTy(valTy()), mkSome(valTy(), val)))
			return st2, lhN, vcN, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.atomicAddPtr":
			dst, _ := tDecodeNat(args[0])
			baseE, fieldT, de := args[1], args[2], args[3]
			field, _ := tDecodeNat(fieldT)
			bv := tEvalExprGo(st.lh, st.gh, baseE)
			_, bva := tUnfold(bv)
			bAddr, _ := tDecodeNat(bva[0])
			addr := bAddr + field
			oldV, _ := tHeapLookup(st.gh, addr)
			dV := tEvalExprGo(st.lh, st.gh, de)
			_, o1 := tUnfold(oldV)
			_, o2 := tUnfold(dV)
			n1, _ := tDecodeBV64(o1[0])
			n2, _ := tDecodeBV64(o2[0])
			newV := tApps(tC("CoreGo.Val.int"), mkBV64(n1+n2), o1[1])
			avc := tAVGet(st.av, addr)
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, newV)
			st2.gh = tHeapWrite(st.gh, addr, newV)
			st2.vc = tVCTick(tVCJoin(st.vc, avc), 0)
			st2.av = tAVSet(st.av, addr, st2.vc)
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			ghN := internGH(st2.gh)
			avN := internAV(st2.av)
			prf := tApps(tC("T.inv_atomicAddPtr"), p, args[0], internExpr(baseE), fieldT, internExpr(de), mkNat(bAddr), rewriteBVs(oldV), rewriteBVs(dV), rewriteBVs(newV),
				locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
				tNoGlobExprProof(baseE), tNoGlobExprProof(de),
				tRefl(optTy(valTy()), mkSome(valTy(), bv)),
				tRefl(optTy(valTy()), mkSome(valTy(), oldV)),
				tRefl(optTy(valTy()), mkSome(valTy(), dV)),
				tRefl(optTy(valTy()), mkSome(valTy(), newV)))
			return st2, lhN, vcN, ghN, msRef, avN, prf

		case "CoreGo.Stmt.if":
			cExpr, s1, s2 := args[0], args[1], args[2]
			cv := tEvalExprGo(st.lh, st.gh, cExpr)
			_, ca := tUnfold(cv)
			cb, _ := tDecodeBool(ca[0])
			st2 := st
			st2.stmt = s2
			lem := "T.inv_if_false"
			if cb {
				st2.stmt = s1
				lem = "T.inv_if_true"
			}
			st2.vc = tVCTick(st.vc, 0)
			vcN := internVC(st2.vc)
			lp := internLoc(buildLoc(st2, lhRef, vcN))
			prf := samePs(internStmt(st2.stmt), lp, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC(lem), p, mkNat(0), internExpr(cExpr), internStmt(s1), internStmt(s2), locCur, gCur, c2,
					tNoGlobExprProof(cExpr), tRefl(optTy(valTy()), mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(cb)))), hSt)
			})
			return st2, lhRef, vcN, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.observe":
			esT := args[0]
			es, _ := tDecodeList(esT)
			var vs []proof.Term
			for _, ex := range es {
				vs = append(vs, tEvalExprGo(st.lh, st.gh, ex))
			}
			vsT := tBuildValList(vs)
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.vc = tVCTick(st.vc, 0)
			st2.obs = append(append([]proof.Term{}, st.obs...), vs...)
			vcN := internVC(st2.vc)
			lp := internLoc(buildLoc(st2, lhRef, vcN))
			obsP := internObs(st2.obs)
			prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghRef, msRef, avRef, st.na, obsP, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC("T.inv_observe"), p, mkNat(0), intern("el", listTy(exprTy()), esT), intern("vl", listTy(valTy()), vsT), locCur, gCur, c2,
					tNoGlobListProof(esT), tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), vsT)), hSt)
			})
			return st2, lhRef, vcN, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.call":
			dstsT, fidT, argEsT := args[0], args[1], args[2]
			fid, _ := tDecodeNat(fidT)
			fn := funcs[fid]
			dstTerms, _ := tDecodeList(dstsT)
			var dsts []int
			for _, dt := range dstTerms {
				d, _ := tDecodeNat(dt)
				dsts = append(dsts, d)
			}
			argEs, _ := tDecodeList(argEsT)
			var argVs []proof.Term
			for _, ae := range argEs {
				argVs = append(argVs, tEvalExprGo(st.lh, st.gh, ae))
			}
			argVsT := tBuildValList(argVs)
			var calleeH []tKV
			for i := len(fn.params) - 1; i >= 0; i-- {
				calleeH = tHeapWrite(calleeH, fn.params[i], argVs[i])
			}
			exactFn := fnDefs[fid]
			st2 := st
			st2.stmt = tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body)
			st2.lh = calleeH
			st2.ds = nil
			st2.pan = tC("CoreGo.PanicState.none")
			st2.vc = tVCTick(st.vc, 0)
			st2.fs = append([]tFrame{{dsts: dsts, lh: st.lh, ds: st.ds, pan: st.pan}}, st.fs...)
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			lp := internLoc(buildLoc(st2, lhN, vcN))
			prf := samePs(internStmt(st2.stmt), lp, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC("T.inv_call"), p, mkNat(0), dstsT, fidT, intern("el", listTy(exprTy()), argEsT), intern("vl", listTy(valTy()), argVsT), exactFn, locCur, gCur, c2,
					tNoGlobListProof(argEsT),
					tRefl(optTy(funcTy()), mkSome(funcTy(), exactFn)),
					tRefl(optTy(listTy(valTy())), mkSome(listTy(valTy()), argVsT)),
					hSt)
			})
			return st2, lhN, vcN, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.return":
			resT := args[0]
			st2 := st
			st2.stmt = tApp(tC("CoreGo.Stmt.returnRun"), resT)
			resEs, _ := tDecodeList(resT)
			rTail := mkNil(exprTy())
			for i := len(resEs) - 1; i >= 1; i-- {
				rTail = mkCons(exprTy(), resEs[i], rTail)
			}
			prf := samePs(internStmt(st2.stmt), locCur, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC("T.inv_returnStart"), p, mkNat(0), internExpr(resEs[0]), intern("el", listTy(exprTy()), rTail), locCur, gCur, c2, hSt)
			})
			return st2, lhRef, vcRef, ghRef, msRef, avRef, prf

		case "CoreGo.Stmt.makeSlice":
			dst, _ := tDecodeNat(args[0])
			lenE, elemTy := args[1], args[2]
			lenV := tEvalExprGo(st.lh, st.gh, lenE)
			_, lva := tUnfold(lenV)
			lenBV, sgn := lva[0], lva[1]
			lenU64, _ := tDecodeBV64(lenBV)
			lenN := int(lenU64)
			zv := tZeroVal(elemTy)
			base := st.na + 1
			gh1 := tHeapWrite(st.gh, st.na, tApps(tC("CoreGo.Val.int"), mkBV64(lenU64), mkBool(true)))
			for i := 0; i < lenN; i++ {
				gh1 = tHeapWrite(gh1, base+i, zv)
			}
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, tApp(tC("CoreGo.Val.ptr"), mkNat(base)))
			st2.vc = tVCTick(st.vc, 0)
			st2.gh = gh1
			st2.na = base + lenN
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			ghN := internGH(st2.gh)
			lp := internLoc(buildLoc(st2, lhN, vcN))
			prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghN, msRef, avRef, st2.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
				gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
				return tApps(tC("T.inv_makeSlice_ok"), p, mkNat(0), args[0], internExpr(lenE), elemTy, rewriteBVs(lenBV), sgn, mkNat(lenN), mkBV64(lenU64), rewriteBVs(zv), locCur, gCur, c2,
					tNoGlobExprProof(lenE),
					tRefl(optTy(valTy()), mkSome(valTy(), lenV)),
					tRefl(boolTy(), mkBool(false)),
					tRefl(natTy(), mkNat(lenN)),
					tRefl(bvTy(), mkBV64(lenU64)),
					tRefl(valTy(), zv), hSt)
			})
			return st2, lhN, vcN, ghN, msRef, avRef, prf

		case "CoreGo.Stmt.assign":
			lhs, rhs := args[0], args[1]
			lhd, la := tUnfold(lhs)
			lnm, _ := tConstName(lhd)
			rhd, ra := tUnfold(rhs)
			rnm, _ := tConstName(rhd)
			if lnm == "CoreGo.Expr.ident" {
				dst, _ := tDecodeNat(la[0])
				if rnm == "CoreGo.Expr.selector" {
					baseE, fieldT := ra[0], ra[1]
					field, _ := tDecodeNat(fieldT)
					bv := tEvalExprGo(st.lh, st.gh, baseE)
					_, bva := tUnfold(bv)
					bAddr, _ := tDecodeNat(bva[0])
					val, _ := tHeapLookup(st.gh, bAddr+field)
					st2 := st
					st2.stmt = tC("CoreGo.Stmt.skip")
					st2.lh = tHeapWrite(st.lh, dst, val)
					st2.vc = tVCTick(st.vc, 0)
					lhN := internLH(st2.lh)
					vcN := internVC(st2.vc)
					prf := tApps(tC("T.inv_read_field"), p, la[0], la[1], internExpr(baseE), fieldT, mkNat(bAddr), rewriteBVs(val),
						locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
						tNoGlobExprProof(baseE),
						tRefl(optTy(valTy()), mkSome(valTy(), bv)),
						tRefl(optTy(valTy()), mkSome(valTy(), val)))
					return st2, lhN, vcN, ghRef, msRef, avRef, prf
				}
				if rnm == "CoreGo.Expr.index" {
					baseE, idxE := ra[0], ra[1]
					bv := tEvalExprGo(st.lh, st.gh, baseE)
					iv := tEvalExprGo(st.lh, st.gh, idxE)
					_, bva := tUnfold(bv)
					_, iva := tUnfold(iv)
					bAddr, _ := tDecodeNat(bva[0])
					idxBV, idxS := iva[0], iva[1]
					idxU, _ := tDecodeBV64(idxBV)
					val, _ := tHeapLookup(st.gh, bAddr+int(idxU))
					st2 := st
					st2.stmt = tC("CoreGo.Stmt.skip")
					st2.lh = tHeapWrite(st.lh, dst, val)
					st2.vc = tVCTick(st.vc, 0)
					lhN := internLH(st2.lh)
					vcN := internVC(st2.vc)
					prf := tApps(tC("T.inv_read_index"), p, la[0], la[1], internExpr(baseE), internExpr(idxE), mkNat(bAddr), rewriteBVs(idxBV), idxS, mkNat(int(idxU)), rewriteBVs(val),
						locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
						tNoGlobExprProof(baseE), tNoGlobExprProof(idxE),
						tRefl(optTy(valTy()), mkSome(valTy(), bv)),
						tRefl(optTy(valTy()), mkSome(valTy(), iv)),
						tRefl(natTy(), mkNat(int(idxU))),
						tRefl(optTy(valTy()), mkSome(valTy(), val)))
					return st2, lhN, vcN, ghRef, msRef, avRef, prf
				}
				val := tEvalExprGo(st.lh, st.gh, rhs)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.lh = tHeapWrite(st.lh, dst, val)
				st2.vc = tVCTick(st.vc, 0)
				lhN := internLH(st2.lh)
				vcN := internVC(st2.vc)
				lp := internLoc(buildLoc(st2, lhN, vcN))
				prf := samePs(tC("CoreGo.Stmt.skip"), lp, ghRef, msRef, avRef, st.na, obsCur, func(ps, c2, hSt proof.Term) proof.Term {
					gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsCur)
					return tApps(tC("T.inv_assign_local"), p, mkNat(0), la[0], la[1], internExpr(rhs), rewriteBVs(val), locCur, gCur, c2,
						tNoGlobExprProof(rhs), tRefl(optTy(valTy()), mkSome(valTy(), val)), hSt)
				})
				return st2, lhN, vcN, ghRef, msRef, avRef, prf
			}
			if lnm == "CoreGo.Expr.selector" {
				baseE, fieldT := la[0], la[1]
				field, _ := tDecodeNat(fieldT)
				bv := tEvalExprGo(st.lh, st.gh, baseE)
				_, bva := tUnfold(bv)
				bAddr, _ := tDecodeNat(bva[0])
				val := tEvalExprGo(st.lh, st.gh, rhs)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.vc = tVCTick(st.vc, 0)
				st2.gh = tHeapWrite(st.gh, bAddr+field, val)
				vcN := internVC(st2.vc)
				ghN := internGH(st2.gh)
				prf := tApps(tC("T.inv_write_field"), p, internExpr(baseE), fieldT, internExpr(rhs), mkNat(bAddr), rewriteBVs(val),
					locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
					tNoGlobExprProof(baseE), tNoGlobExprProof(rhs),
					tRefl(optTy(valTy()), mkSome(valTy(), bv)),
					tRefl(optTy(valTy()), mkSome(valTy(), val)))
				return st2, lhRef, vcN, ghN, msRef, avRef, prf
			}
			if lnm == "CoreGo.Expr.index" {
				baseE, idxE := la[0], la[1]
				bv := tEvalExprGo(st.lh, st.gh, baseE)
				iv := tEvalExprGo(st.lh, st.gh, idxE)
				_, bva := tUnfold(bv)
				_, iva := tUnfold(iv)
				bAddr, _ := tDecodeNat(bva[0])
				idxBV, idxS := iva[0], iva[1]
				idxU, _ := tDecodeBV64(idxBV)
				val := tEvalExprGo(st.lh, st.gh, rhs)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.vc = tVCTick(st.vc, 0)
				st2.gh = tHeapWrite(st.gh, bAddr+int(idxU), val)
				vcN := internVC(st2.vc)
				ghN := internGH(st2.gh)
				prf := tApps(tC("T.inv_write_index"), p, internExpr(baseE), internExpr(idxE), internExpr(rhs), mkNat(bAddr), rewriteBVs(idxBV), idxS, mkNat(int(idxU)), rewriteBVs(val),
					locCur, ghRef, msRef, emptyCh, avRef, mkNat(st.na), obsCur,
					tNoGlobExprProof(baseE), tNoGlobExprProof(idxE), tNoGlobExprProof(rhs),
					tRefl(optTy(valTy()), mkSome(valTy(), bv)),
					tRefl(optTy(valTy()), mkSome(valTy(), iv)),
					tRefl(natTy(), mkNat(int(idxU))),
					tRefl(optTy(valTy()), mkSome(valTy(), val)))
				return st2, lhRef, vcN, ghN, msRef, avRef, prf
			}
			panic("kvmap assign lhs: " + lnm)
		default:
			panic("kvmap unsupported stmt: " + nm)
		}
	}

	// Run IMPL trace (entryID = 10)
	entry := funcs[entryID]
	st := tSimState{stmt: entry.body, pan: tC("CoreGo.PanicState.none")}
	lhRef := internLH(st.lh)
	vcRef := internVC(st.vc)
	ghRef := internGH(st.gh)
	msRef := internMS(st.ms)
	avRef := internAV(st.av)

	type stepRec struct {
		sFn proof.Term
		obs proof.Term
		ths proof.Term
		gh  proof.Term
		ms  proof.Term
		av  proof.Term
		na  int
		det proof.Term
	}
	var recs []stepRec
	stDef := e.def("K.St",
		tArrs(thTy(), heapTy(), muMapTy(), vcMapTy(), natTy(), listTy(valTy()), listTy(accTy()), sysCfgTy()),
		tLams([]tBnd{{"th", thTy()}, {"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}, {"obs", listTy(valTy())}, {"ps", listTy(accTy())}}, func(w func(string) proof.Term) proof.Term {
			return mkSysRun(mkList(thTy(), w("th")), mkG(w("gh"), w("ms"), emptyCh, w("av"), w("ps"), w("na"), w("obs")))
		}))
	mkSFn := func(idx int, s tSimState, lhr, vcr, ghr, msr, avr proof.Term) proof.Term {
		th := mkTh(mkNat(0), internStmt(s.stmt), internLoc(buildLoc(s, lhr, vcr)))
		obs := internObs(s.obs)
		return e.def(fmt.Sprintf("T.S_%d", idx), tArr(listTy(accTy()), sysCfgTy()),
			tApps(stDef, th, ghr, msr, avr, rewriteBVs(mkNat(s.na)), obs))
	}
	curSFn := mkSFn(0, st, lhRef, vcRef, ghRef, msRef, avRef)
	stepIdx := 0
	for {
		if stepIdx > 400 {
			panic("kvmap impl stepper exceeded 400 steps")
		}
		if nm, ok := tConstName(st.stmt); ok && nm == "CoreGo.Stmt.skip" {
			break
		}
		locCur := internLoc(buildLoc(st, lhRef, vcRef))
		obsCur := internObs(st.obs)
		stNext, lhN, vcN, ghN, msN, avN, detSt := stepStmt(st, st.stmt, lhRef, vcRef, ghRef, msRef, avRef, stepIdx)
		nextSFn := mkSFn(stepIdx+1, stNext, lhN, vcN, ghN, msN, avN)
		locNext := internLoc(buildLoc(stNext, lhN, vcN))
		obsNext := internObs(stNext.obs)
		notSkip := tLam("hf", tFalse(), func(hf proof.Term) proof.Term { return hf })
		detSys := e.def(fmt.Sprintf("T.det_%d", stepIdx),
			tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
				return tArr(tApp(tC("T.AllTid0"), ps),
					tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
						return tArr(tApps(tC("CoreGo.SysStep"), p, tApp(curSFn, ps), c2),
							tEx(listTy(accTy()), tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
								return tAnd(tApp(tC("T.AllTid0"), psp), tEq(sysCfgTy(), c2, tApp(nextSFn, psp)))
							})))
					}))
			}),
			tApps(tC("T.sys_step_single"), p, internStmt(st.stmt), locCur, ghRef, msRef, emptyCh, avRef, rewriteBVs(mkNat(st.na)), obsCur,
				internStmt(stNext.stmt), locNext, ghN, msN, emptyCh, avN, rewriteBVs(mkNat(stNext.na)), obsNext,
				notSkip, tTrueIntro(), rewriteBVs(detSt)))
		recs = append(recs, stepRec{sFn: curSFn, obs: obsCur, ths: mkList(thTy(), mkTh(mkNat(0), internStmt(st.stmt), locCur)), gh: ghRef, ms: msRef, av: avRef, na: st.na, det: detSys})
		st, lhRef, vcRef, ghRef, msRef, avRef, curSFn = stNext, lhN, vcN, ghN, msN, avN, nextSFn
		stepIdx++
	}
	obsFinal := internObs(st.obs)
	if obsFinal.Name != obsTarget.Name {
		panic(fmt.Sprintf("kvmap impl final obs mismatch: got %v", st.obs))
	}
	emptySFn := e.def(fmt.Sprintf("T.S_%d", stepIdx+1), tArr(listTy(accTy()), sysCfgTy()),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return mkSysRun(mkNil(thTy()), mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal))
		}))
	termSFn := e.def(fmt.Sprintf("T.S_%d", stepIdx+2), tArr(listTy(accTy()), sysCfgTy()),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tApp(tC("CoreGo.SysConfig.terminated"), mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal))
		}))
	detDoneSkip := e.def(fmt.Sprintf("T.det_%d", stepIdx),
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tArr(tApp(tC("T.AllTid0"), ps),
				tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.SysStep"), p, tApp(curSFn, ps), c2), inState(emptySFn, c2))
				}))
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("hA", tApp(tC("T.AllTid0"), ps), func(hA proof.Term) proof.Term {
				return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", tApps(tC("CoreGo.SysStep"), p, tApp(curSFn, ps), c2), func(hs proof.Term) proof.Term {
						gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal)
						eq := tApps(tC("T.sys_step_doneSkip_run"), p, lhRef, vcRef, gCur, c2, hs)
						pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
							return tAnd(tApp(tC("T.AllTid0"), psp), tEq(sysCfgTy(), c2, tApp(emptySFn, psp)))
						})
						return tExI(listTy(accTy()), pred, ps, tAndI(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c2, tApp(emptySFn, ps)), hA, eq))
					})
				})
			})
		}))
	detEmpty := e.def(fmt.Sprintf("T.det_%d", stepIdx+1),
		tPi("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tArr(tApp(tC("T.AllTid0"), ps),
				tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApps(tC("CoreGo.SysStep"), p, tApp(emptySFn, ps), c2), inState(termSFn, c2))
				}))
		}),
		tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
			return tLam("hA", tApp(tC("T.AllTid0"), ps), func(hA proof.Term) proof.Term {
				return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("hs", tApps(tC("CoreGo.SysStep"), p, tApp(emptySFn, ps), c2), func(hs proof.Term) proof.Term {
						gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal)
						eq := tApps(tC("T.sys_step_empty"), p, gCur, c2, hs)
						pred := tLam("psp", listTy(accTy()), func(psp proof.Term) proof.Term {
							return tAnd(tApp(tC("T.AllTid0"), psp), tEq(sysCfgTy(), c2, tApp(termSFn, psp)))
						})
						return tExI(listTy(accTy()), pred, ps, tAndI(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c2, tApp(termSFn, ps)), hA, eq))
					})
				})
			})
		}))
	recs = append(recs,
		stepRec{sFn: curSFn, obs: obsFinal, ths: mkList(thTy(), mkTh(mkNat(0), tC("CoreGo.Stmt.skip"), internLoc(buildLoc(st, lhRef, vcRef)))), gh: ghRef, ms: msRef, av: avRef, na: st.na, det: detDoneSkip},
		stepRec{sFn: emptySFn, obs: obsFinal, ths: mkNil(thTy()), gh: ghRef, ms: msRef, av: avRef, na: st.na, det: detEmpty},
	)
	N := len(recs)
	tails := make([]proof.Term, N+1)
	tails[N] = e.def(fmt.Sprintf("T.Tail_%d", N), tArr(sysCfgTy(), tProp),
		tLam("c", sysCfgTy(), func(c proof.Term) proof.Term { return inState(termSFn, c) }))
	for i := N - 1; i >= 0; i-- {
		r := recs[i]
		nextT := tails[i+1]
		tails[i] = e.def(fmt.Sprintf("T.Tail_%d", i), tArr(sysCfgTy(), tProp),
			tLam("c", sysCfgTy(), func(c proof.Term) proof.Term { return tOr(inState(r.sFn, c), tApp(nextT, c)) }))
	}
	closeds := make([]proof.Term, N+1)
	goods := make([]proof.Term, N+1)
	closeds[N] = e.def(fmt.Sprintf("T.closed_%d", N),
		tPi("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
			return tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
				return tArr(tApp(tails[N], c1), tArr(tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), tApp(tails[N], c2)))
			})
		}),
		tLam("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
			return tLam("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
				return tLam("h1", tApp(tails[N], c1), func(h1 proof.Term) proof.Term {
					return tLam("hSOS", tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), func(hSOS proof.Term) proof.Term {
						return tOrRec(tApps(tC("CoreGo.SysStep"), p, c1, c2), tEq(sysCfgTy(), c1, c2), tApp(tails[N], c2),
							tLam("hStep", tApps(tC("CoreGo.SysStep"), p, c1, c2), func(hStep proof.Term) proof.Term {
								pred := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term { return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(termSFn, ps))) })
								return tExRec(listTy(accTy()), pred, tApp(tails[N], c2),
									tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
										return tLam("hp", tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(termSFn, ps))), func(hp proof.Term) proof.Term {
											hE := tAndR(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c1, tApp(termSFn, ps)), hp)
											hSt := tEqSubst(sysCfgTy(), c1, tApp(termSFn, ps), func(x proof.Term) proof.Term { return tApps(tC("CoreGo.SysStep"), p, x, c2) }, hStep, hE)
											return tFalseRec(tApp(tails[N], c2), tApps(tC("T.sys_step_term_false"), p, mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal), c2, hSt))
										})
									}), h1)
							}),
							tLam("hEq", tEq(sysCfgTy(), c1, c2), func(hEq proof.Term) proof.Term {
								return tEqSubst(sysCfgTy(), c1, c2, func(x proof.Term) proof.Term { return tApp(tails[N], x) }, h1, hEq)
							}), hSOS)
					})
				})
			})
		}))
	goods[N] = e.def(fmt.Sprintf("T.good_%d", N),
		tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(tApp(tails[N], c), tApp(stateOK, c)) }),
		tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
			return tLam("h", tApp(tails[N], c), func(h proof.Term) proof.Term {
				pred := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term { return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(termSFn, ps))) })
				return tExRec(listTy(accTy()), pred, tApp(stateOK, c),
					tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
						return tLam("hp", tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(termSFn, ps))), func(hp proof.Term) proof.Term {
							gCur := mkG(ghRef, msRef, emptyCh, avRef, ps, mkNat(st.na), obsFinal)
							hE := tAndR(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), c, tApp(termSFn, ps)), hp)
							return tEqSubst(sysCfgTy(), tApp(termSFn, ps), c, func(x proof.Term) proof.Term { return tApp(stateOK, x) },
								tApps(terminatedOK, gCur, tRefl(listTy(valTy()), obsTarget)),
								tEqSymm(sysCfgTy(), c, tApp(termSFn, ps), hE))
						})
					}), h)
			})
		}))
	liftInl := e.def("K.lift_inl",
		tPi("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tPi("nextT", tArr(sysCfgTy(), tProp), func(nextT proof.Term) proof.Term {
				return tPi("c", sysCfgTy(), func(c proof.Term) proof.Term {
					return tArr(inState(sFn, c), tOr(inState(sFn, c), tApp(nextT, c)))
				})
			})
		}),
		tLam("sFn", tArr(listTy(accTy()), sysCfgTy()), func(sFn proof.Term) proof.Term {
			return tLam("nextT", tArr(sysCfgTy(), tProp), func(nextT proof.Term) proof.Term {
				return tLam("c", sysCfgTy(), func(c proof.Term) proof.Term {
					return tLam("h", inState(sFn, c), func(h proof.Term) proof.Term {
						return tOrInl(inState(sFn, c), tApp(nextT, c), h)
					})
				})
			})
		}))
	mkInStateOK := func(nm string, obsDef, hObs proof.Term) proof.Term {
		return e.def(nm,
			tPis([]tBnd{{"ths", listTy(thTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}}, func(w func(string) proof.Term) proof.Term {
				sFn := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return mkSysRun(w("ths"), mkG(w("gh"), w("ms"), emptyCh, w("av"), ps, w("na"), obsDef))
				})
				return tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(inState(sFn, c), tApp(stateOK, c)) })
			}),
			tLams([]tBnd{{"ths", listTy(thTy())}, {"gh", heapTy()}, {"ms", muMapTy()}, {"av", vcMapTy()}, {"na", natTy()}}, func(w func(string) proof.Term) proof.Term {
				sFn := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
					return mkSysRun(w("ths"), mkG(w("gh"), w("ms"), emptyCh, w("av"), ps, w("na"), obsDef))
				})
				return tApps(inStateRunOK, sFn, w("ths"), w("gh"), w("ms"), w("av"), w("na"), obsDef, tRefl(tArr(listTy(accTy()), sysCfgTy()), sFn), hObs)
			}))
	}
	hObs0 := e.def("K.hObs0", tOr(tEq(listTy(valTy()), obsNilDef, obsNilDef), tEq(listTy(valTy()), obsNilDef, obsTarget)),
		tOrInl(tEq(listTy(valTy()), obsNilDef, obsNilDef), tEq(listTy(valTy()), obsNilDef, obsTarget), tRefl(listTy(valTy()), obsNilDef)))
	hObs1 := e.def("K.hObs1", tOr(tEq(listTy(valTy()), obsTarget, obsNilDef), tEq(listTy(valTy()), obsTarget, obsTarget)),
		tOrInr(tEq(listTy(valTy()), obsTarget, obsNilDef), tEq(listTy(valTy()), obsTarget, obsTarget), tRefl(listTy(valTy()), obsTarget)))
	inStateOK0 := mkInStateOK("K.ok0", obsNilDef, hObs0)
	inStateOK1 := mkInStateOK("K.ok1", obsTarget, hObs1)
	clTyDef := e.def("K.Cl", tArr(tArr(sysCfgTy(), tProp), tProp),
		tLam("T", tArr(sysCfgTy(), tProp), func(T proof.Term) proof.Term {
			return tPi("c1", sysCfgTy(), func(c1 proof.Term) proof.Term {
				return tPi("c2", sysCfgTy(), func(c2 proof.Term) proof.Term {
					return tArr(tApp(T, c1), tArr(tApps(tC("CoreGo.StepOrStutter"), p, c1, c2), tApp(T, c2)))
				})
			})
		}))
	gdTyDef := e.def("K.Gd", tArr(tArr(sysCfgTy(), tProp), tProp),
		tLam("T", tArr(sysCfgTy(), tProp), func(T proof.Term) proof.Term {
			return tPi("c", sysCfgTy(), func(c proof.Term) proof.Term { return tArr(tApp(T, c), tApp(stateOK, c)) })
		}))
	for i := N - 1; i >= 0; i-- {
		r := recs[i]
		curT := tails[i]
		nextT := tails[i+1]
		var hLift proof.Term
		if i == N-1 {
			hLift = tLam("c", sysCfgTy(), func(c proof.Term) proof.Term { return tLam("h", inState(termSFn, c), func(h proof.Term) proof.Term { return h }) })
		} else {
			hLift = tApps(liftInl, recs[i+1].sFn, tails[i+2])
		}
		nextSFn := termSFn
		if i < N-1 {
			nextSFn = recs[i+1].sFn
		}
		closeds[i] = e.def(fmt.Sprintf("T.closed_%d", i),
			tApp(clTyDef, curT),
			tApps(closedStep, r.sFn, nextSFn, nextT, r.det, hLift, closeds[i+1]))
		okFn := inStateOK1
		if r.obs.Kind == "const" && r.obs.Name == "T.obs0" {
			okFn = inStateOK0
		}
		goods[i] = e.def(fmt.Sprintf("T.good_%d", i),
			tApp(gdTyDef, curT),
			tApps(goodStep, r.sFn, nextT,
				tApps(okFn, r.ths, r.gh, r.ms, r.av, rewriteBVs(mkNat(r.na))),
				goods[i+1]))
	}

	// =========================================================================
	// MODEL TRACE WITNESS (forward construction, zero Step.rec!)
	// =========================================================================
	allTid0 := tC("T.AllTid0")
	hasRaceAll0 := tC("T.mk_hasRace_false_allTid0")
	internPS := func(ps proof.Term) proof.Term { return intern("ps", listTy(accTy()), ps) }
	curModelPS := internPS(mkNil(accTy()))
	curModelAll0 := e.def("K.a0_0", tApp(allTid0, curModelPS), tTrueIntro())
	a0Cnt := 0
	pushModelAcc := func(addr, kind, tm proof.Term) {
		acc := mkAcc(mkNat(0), rewriteBVs(addr), kind, rewriteBVs(tm))
		nextPS := internPS(mkCons(accTy(), acc, curModelPS))
		a0Cnt++
		curModelAll0 = e.def(fmt.Sprintf("K.a0_%d", a0Cnt), tApp(allTid0, nextPS),
			tAndI(tEq(natTy(), mkNat(0), mkNat(0)), tApp(allTid0, curModelPS), tRefl(natTy(), mkNat(0)), curModelAll0))
		curModelPS = nextPS
	}
	noExprRaceNil := func(vcT, ex proof.Term) proof.Term {
		var rec func(vcT, e proof.Term) proof.Term
		rec = func(vcT, e proof.Term) proof.Term {
			for e.Kind == "const" {
				raw, ok := exprRaw[e.Name]
				if !ok {
					break
				}
				e = raw
			}
			hd, as := tUnfold(e)
			nm, _ := tConstName(hd)
			switch nm {
			case "CoreGo.Expr.ident":
				return tApps(tC("CoreGo.NoExprGlobalRace.ident"), curModelPS, vcT, mkNat(0), rewriteBVs(as[0]), as[1])
			case "CoreGo.Expr.lit":
				return tApps(tC("CoreGo.NoExprGlobalRace.lit"), curModelPS, vcT, mkNat(0), rewriteBVs(as[0]))
			case "CoreGo.Expr.nil":
				return tApps(tC("CoreGo.NoExprGlobalRace.nil"), curModelPS, vcT, mkNat(0), as[0])
			case "CoreGo.Expr.closure":
				return tApps(tC("CoreGo.NoExprGlobalRace.closure"), curModelPS, vcT, mkNat(0), rewriteBVs(as[0]))
			case "CoreGo.Expr.conv":
				return tApps(tC("CoreGo.NoExprGlobalRace.conv"), curModelPS, curModelPS, vcT, mkNat(0), as[0], as[1], rec(vcT, as[1]))
			case "CoreGo.Expr.unary":
				return tApps(tC("CoreGo.NoExprGlobalRace.unary"), curModelPS, curModelPS, vcT, mkNat(0), as[0], as[1], rec(vcT, as[1]))
			case "CoreGo.Expr.binary":
				return tApps(tC("CoreGo.NoExprGlobalRace.binary"), curModelPS, curModelPS, curModelPS, vcT, mkNat(0), as[0], as[1], as[2], rec(vcT, as[1]), rec(vcT, as[2]))
			default:
				panic("model noExprRaceNil unsupported expr: " + nm)
			}
		}
		return rec(vcT, ex)
	}
	noListRaceNil := func(vcT, el proof.Term) proof.Term {
		es, _ := tDecodeList(el)
		res := tApps(tC("CoreGo.NoExprListGlobalRace.nil"), curModelPS, vcT, mkNat(0))
		tail := mkNil(exprTy())
		for i := len(es) - 1; i >= 0; i-- {
			res = tApps(tC("CoreGo.NoExprListGlobalRace.cons"), curModelPS, curModelPS, curModelPS, vcT, mkNat(0), es[i], tail, noExprRaceNil(vcT, es[i]), res)
			tail = mkCons(exprTy(), es[i], tail)
		}
		return res
	}
	bitListT := listTy(boolTy())
	bitsAddSound := e.def("K.bitsAdd_sound",
		tPi("a", bitListT, func(a proof.Term) proof.Term {
			return tPi("c", boolTy(), func(c proof.Term) proof.Term {
				return tPi("b", bitListT, func(b proof.Term) proof.Term {
					return tApps(tC("CoreGo.BitsAddRel"), c, a, b, tApps(tC("CoreGo.bitsAddCarry"), a, c, b))
				})
			})
		}),
		tLam("a", bitListT, func(a proof.Term) proof.Term {
			motA := tLam("aa", bitListT, func(aa proof.Term) proof.Term {
				return tPi("c", boolTy(), func(c proof.Term) proof.Term {
					return tPi("b", bitListT, func(b proof.Term) proof.Term {
						return tApps(tC("CoreGo.BitsAddRel"), c, aa, b, tApps(tC("CoreGo.bitsAddCarry"), aa, c, b))
					})
				})
			})
			baseA := tLam("c", boolTy(), func(c proof.Term) proof.Term {
				return tLam("b", bitListT, func(b proof.Term) proof.Term {
					return tApps(tC("CoreGo.BitsAddRel.nil"), c, b)
				})
			})
			stepA := tLam("x", boolTy(), func(x proof.Term) proof.Term {
				return tLam("xs", bitListT, func(xs proof.Term) proof.Term {
					return tLam("ih", tApp(motA, xs), func(ih proof.Term) proof.Term {
						return tLam("c", boolTy(), func(c proof.Term) proof.Term {
							return tLam("b", bitListT, func(b proof.Term) proof.Term {
								motB := tLam("bb", bitListT, func(bb proof.Term) proof.Term {
									return tApps(tC("CoreGo.BitsAddRel"), c, mkCons(boolTy(), x, xs), bb, tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), x, xs), c, bb))
								})
								bRec0 := func(b proof.Term, mot func(proof.Term) proof.Term, fBr, tBr proof.Term) proof.Term {
									return tApps(tC("Bool.rec", tL0), tLam("q", boolTy(), mot), fBr, tBr, b)
								}
								baseB := bRec0(x, func(xx proof.Term) proof.Term {
									return tApps(tC("CoreGo.BitsAddRel"), c, mkCons(boolTy(), xx, xs), mkNil(boolTy()), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), xx, xs), c, mkNil(boolTy())))
								},
									bRec0(c, func(cc proof.Term) proof.Term {
										return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(false), xs), mkNil(boolTy()), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(false), xs), cc, mkNil(boolTy())))
									},
										tApps(tC("CoreGo.BitsAddRel.cons0"), mkBool(false), mkBool(false), xs, tApps(tC("CoreGo.bitsAddCarry"), xs, mkBool(false), mkNil(boolTy())), tApps(ih, mkBool(false), mkNil(boolTy()))),
										tApps(tC("CoreGo.BitsAddRel.cons0"), mkBool(true), mkBool(false), xs, tApps(tC("CoreGo.bitsAddCarry"), xs, mkBool(false), mkNil(boolTy())), tApps(ih, mkBool(false), mkNil(boolTy())))),
									bRec0(c, func(cc proof.Term) proof.Term {
										return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(true), xs), mkNil(boolTy()), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(true), xs), cc, mkNil(boolTy())))
									},
										tApps(tC("CoreGo.BitsAddRel.cons0"), mkBool(false), mkBool(true), xs, tApps(tC("CoreGo.bitsAddCarry"), xs, mkBool(false), mkNil(boolTy())), tApps(ih, mkBool(false), mkNil(boolTy()))),
										tApps(tC("CoreGo.BitsAddRel.cons0"), mkBool(true), mkBool(true), xs, tApps(tC("CoreGo.bitsAddCarry"), xs, mkBool(true), mkNil(boolTy())), tApps(ih, mkBool(true), mkNil(boolTy())))))
								stepB := tLam("y", boolTy(), func(y proof.Term) proof.Term {
									return tLam("ys", bitListT, func(ys proof.Term) proof.Term {
										return tLam("_", tApp(motB, ys), func(proof.Term) proof.Term {
											mkC1 := func(xv, yv, cv, cr bool) proof.Term {
												return tApps(tC("CoreGo.BitsAddRel.cons1"), mkBool(cv), mkBool(xv), mkBool(yv), xs, ys,
													tApps(tC("CoreGo.bitsAddCarry"), xs, mkBool(cr), ys), tApps(ih, mkBool(cr), ys))
											}
											return bRec0(x, func(xx proof.Term) proof.Term {
												return tApps(tC("CoreGo.BitsAddRel"), c, mkCons(boolTy(), xx, xs), mkCons(boolTy(), y, ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), xx, xs), c, mkCons(boolTy(), y, ys)))
											},
												bRec0(y, func(yy proof.Term) proof.Term {
													return tApps(tC("CoreGo.BitsAddRel"), c, mkCons(boolTy(), mkBool(false), xs), mkCons(boolTy(), yy, ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(false), xs), c, mkCons(boolTy(), yy, ys)))
												},
													bRec0(c, func(cc proof.Term) proof.Term {
														return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(false), xs), mkCons(boolTy(), mkBool(false), ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(false), xs), cc, mkCons(boolTy(), mkBool(false), ys)))
													}, mkC1(false, false, false, false), mkC1(false, false, true, false)),
													bRec0(c, func(cc proof.Term) proof.Term {
														return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(false), xs), mkCons(boolTy(), mkBool(true), ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(false), xs), cc, mkCons(boolTy(), mkBool(true), ys)))
													}, mkC1(false, true, false, false), mkC1(false, true, true, true))),
												bRec0(y, func(yy proof.Term) proof.Term {
													return tApps(tC("CoreGo.BitsAddRel"), c, mkCons(boolTy(), mkBool(true), xs), mkCons(boolTy(), yy, ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(true), xs), c, mkCons(boolTy(), yy, ys)))
												},
													bRec0(c, func(cc proof.Term) proof.Term {
														return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(true), xs), mkCons(boolTy(), mkBool(false), ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(true), xs), cc, mkCons(boolTy(), mkBool(false), ys)))
													}, mkC1(true, false, false, false), mkC1(true, false, true, true)),
													bRec0(c, func(cc proof.Term) proof.Term {
														return tApps(tC("CoreGo.BitsAddRel"), cc, mkCons(boolTy(), mkBool(true), xs), mkCons(boolTy(), mkBool(true), ys), tApps(tC("CoreGo.bitsAddCarry"), mkCons(boolTy(), mkBool(true), xs), cc, mkCons(boolTy(), mkBool(true), ys)))
													}, mkC1(true, true, false, true), mkC1(true, true, true, true))))
										})
									})
								})
								return tApps(tC("List.rec", tL0), boolTy(), motB, baseB, stepB, b)
							})
						})
					})
				})
			})
			return tApps(tC("List.rec", tL0), boolTy(), motA, baseA, stepA, a)
		}))
	var curModelLH, curModelGH []tKV
	var evalEqBuild func(lhT, ghT proof.Term, lh []tKV, gh []tKV, ex proof.Term) proof.Term
	evalEqBuild = func(lhT, ghT proof.Term, lh []tKV, gh []tKV, ex proof.Term) proof.Term {
		for ex.Kind == "const" {
			raw, ok := exprRaw[ex.Name]
			if !ok {
				break
			}
			ex = raw
		}
		hd, as := tUnfold(ex)
		nm, _ := tConstName(hd)
		switch nm {
		case "CoreGo.Expr.ident":
			idN, _ := tDecodeNat(as[0])
			v, _ := tHeapLookup(lh, idN)
			vR := rewriteBVs(v)
			h0 := tApps(tC("CoreGo.EvalEq.ident"), lhT, ghT, rewriteBVs(as[0]), as[1])
			return tEqSubst(optTy(valTy()), tApps(tC("CoreGo.heapLookup"), lhT, rewriteBVs(as[0])), mkSome(valTy(), vR),
				func(o proof.Term) proof.Term { return tApps(tC("CoreGo.EvalEq"), lhT, ghT, ex, o) },
				h0, tRefl(optTy(valTy()), mkSome(valTy(), vR)))
		case "CoreGo.Expr.lit":
			lhd, las := tUnfold(as[0])
			lnm, _ := tConstName(lhd)
			switch lnm {
			case "CoreGo.Lit.bool":
				return tApps(tC("CoreGo.EvalEq.litBool"), lhT, ghT, las[0])
			case "CoreGo.Lit.int":
				return tApps(tC("CoreGo.EvalEq.litInt"), lhT, ghT, rewriteBVs(las[0]), las[1])
			case "CoreGo.Lit.string":
				return tApps(tC("CoreGo.EvalEq.litString"), lhT, ghT, rewriteBVs(las[0]))
			}
		case "CoreGo.Expr.nil":
			return tApps(tC("CoreGo.EvalEq.nil"), lhT, ghT, as[0])
		case "CoreGo.Expr.closure":
			return tApps(tC("CoreGo.EvalEq.closure"), lhT, ghT, rewriteBVs(as[0]))
		case "CoreGo.Expr.conv":
			v := rewriteBVs(tEvalExprGo(lh, gh, as[1]))
			return tApps(tC("CoreGo.EvalEq.conv"), lhT, ghT, as[0], as[1], mkSome(valTy(), v), evalEqBuild(lhT, ghT, lh, gh, as[1]))
		case "CoreGo.Expr.binary":
			op, e1, e2 := as[0], as[1], as[2]
			v1 := tEvalExprGo(lh, gh, e1)
			v2 := tEvalExprGo(lh, gh, e2)
			v1R, v2R := rewriteBVs(v1), rewriteBVs(v2)
			vr := rewriteBVs(tEvalExprGo(lh, gh, ex))
			opN, _ := tConstName(op)
			var bopPrf proof.Term
			switch opN {
			case "CoreGo.BinOp.eq":
				_, vra := tUnfold(vr)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.eq"), v1R, v2R, vra[0], tRefl(boolTy(), vra[0]))
			case "CoreGo.BinOp.ne":
				_, vra := tUnfold(vr)
				bNot := mkBool(true)
				if nmB, _ := tConstName(vra[0]); nmB == "Bool.true" {
					bNot = mkBool(false)
				}
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.ne"), v1R, v2R, bNot, tRefl(boolTy(), bNot))
			case "CoreGo.BinOp.lt":
				_, a1 := tUnfold(v1)
				_, a2 := tUnfold(v2)
				_, bv1a := tUnfold(a1[0])
				_, bv2a := tUnfold(a2[0])
				_, vra := tUnfold(vr)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.lt"), bv1a[0], a1[1], a2[1], bv1a[1], bv2a[1], vra[0], tRefl(boolTy(), vra[0]))
			case "CoreGo.BinOp.le":
				_, a1 := tUnfold(v1)
				_, a2 := tUnfold(v2)
				_, bv1a := tUnfold(a1[0])
				_, bv2a := tUnfold(a2[0])
				_, vra := tUnfold(vr)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.le"), bv1a[0], a1[1], a2[1], bv1a[1], bv2a[1], vra[0], tRefl(boolTy(), vra[0]))
			case "CoreGo.BinOp.logAnd":
				_, a1 := tUnfold(v1)
				_, a2 := tUnfold(v2)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.logAnd"), a1[0], a2[0])
			case "CoreGo.BinOp.logOr":
				_, a1 := tUnfold(v1)
				_, a2 := tUnfold(v2)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.logOr"), a1[0], a2[0])
			case "CoreGo.BinOp.add":
				_, a1 := tUnfold(v1)
				_, a2 := tUnfold(v2)
				bv1R, bv2R := rewriteBVs(a1[0]), rewriteBVs(a2[0])
				bs1 := tApp(tC("CoreGo.BitVec.bits"), bv1R)
				bs2 := tApp(tC("CoreGo.BitVec.bits"), bv2R)
				bs3 := tApps(tC("CoreGo.bitsAddCarry"), bs1, mkBool(false), bs2)
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.add"), tC("CoreGo.BitWidth.w64"), a1[1], a2[1], bs1, bs2, bs3,
					tApps(bitsAddSound, bs1, mkBool(false), bs2))
			case "CoreGo.BinOp.sub":
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.sub"), v1R, v2R, mkSome(valTy(), vr), tRefl(optTy(valTy()), mkSome(valTy(), vr)))
			case "CoreGo.BinOp.mod":
				bopPrf = tApps(tC("CoreGo.EvalBinOpEq.mod"), v1R, v2R, mkSome(valTy(), vr), tRefl(optTy(valTy()), mkSome(valTy(), vr)))
			default:
				panic("evalEqBuild unsupported binop: " + opN)
			}
			return tApps(tC("CoreGo.EvalEq.binary"), lhT, ghT, op, e1, e2, v1R, v2R, mkSome(valTy(), vr),
				evalEqBuild(lhT, ghT, lh, gh, e1), evalEqBuild(lhT, ghT, lh, gh, e2), bopPrf)
		case "CoreGo.Expr.unary":
			v1 := rewriteBVs(tEvalExprGo(lh, gh, as[1]))
			vr := rewriteBVs(tEvalExprGo(lh, gh, ex))
			return tApps(tC("CoreGo.EvalEq.unary"), lhT, ghT, as[0], as[1], v1, mkSome(valTy(), vr),
				evalEqBuild(lhT, ghT, lh, gh, as[1]),
				tApps(tC("CoreGo.EvalUnOpEq.mk"), as[0], v1, mkSome(valTy(), vr), tRefl(optTy(valTy()), mkSome(valTy(), vr))))
		}
		panic("evalEqBuild unsupported expr: " + nm)
	}
	evalEqRefl := func(lhT, ghT, ex, v proof.Term) proof.Term {
		// Decode lh/gh from the current mst (not available here directly), so we match via EvalEq.rec? No — use tEqSubst over curLH/curGH passed via closure vars set in modelStep!
		_ = v
		return evalEqBuild(lhT, ghT, curModelLH, curModelGH, ex)
	}
	evalListEqBuild := func(lhT, ghT proof.Term, es []proof.Term) proof.Term {
		res := tApps(tC("CoreGo.EvalListEq.nil"), lhT, ghT)
		tailE := mkNil(exprTy())
		tailV := mkNil(valTy())
		for i := len(es) - 1; i >= 0; i-- {
			vR := rewriteBVs(tEvalExprGo(curModelLH, curModelGH, es[i]))
			res = tApps(tC("CoreGo.EvalListEq.cons"), lhT, ghT, es[i], tailE, vR, tailV,
				evalEqBuild(lhT, ghT, curModelLH, curModelGH, es[i]), res)
			tailE = mkCons(exprTy(), es[i], tailE)
			tailV = mkCons(valTy(), vR, tailV)
		}
		return res
	}
	vcTickEqRefl := func(vcT, vcN proof.Term) proof.Term {
		_ = vcN
		return tApps(tC("CoreGo.VCTickEq.mk"), vcT, mkNat(0))
	}
	vcGetEqRefl := func(vcT, tm proof.Term) proof.Term {
		_ = tm
		return tApps(tC("CoreGo.VCGetEq.mk"), vcT, mkNat(0))
	}
	hwEqRefl := func(hp, k, v, hp2 proof.Term) proof.Term {
		_ = hp2
		return tApps(tC("CoreGo.HeapWriteEq.mk"), hp, k, v)
	}
	hlEqRefl := func(hp, k, v proof.Term) proof.Term {
		_ = v
		return tApps(tC("CoreGo.HeapLookupEq.mk"), hp, k)
	}
	naEqRefl := func(a, b, r proof.Term) proof.Term {
		_ = r
		return tApps(tC("CoreGo.NatAddEq.mk"), a, b)
	}
	b2nEqRefl := func(bv, r proof.Term) proof.Term {
		_ = r
		return tApps(tC("CoreGo.BVToNatEq.mk"), bv)
	}
	n2bEqRefl := func(n, bv proof.Term) proof.Term {
		return tApps(tC("CoreGo.NatToBVEq.mk"), tC("CoreGo.BitWidth.w64"), n, bv, tRefl(bvTy(), bv))
	}
	raceFalseNil := func(vcT, addr, kind, tm proof.Term) proof.Term {
		return tApps(hasRaceAll0, curModelPS, vcT, addr, kind, tm, curModelAll0)
	}
	zvEqRefl := func(ty, zv proof.Term) proof.Term {
		return tApps(tC("CoreGo.ZeroValEq.mk"), ty, zv, tRefl(valTy(), zv))
	}
	bpEqBuild := func(base proof.Term, ps []int, vs []proof.Term) proof.Term {
		if len(ps) == 0 {
			return tApps(tC("CoreGo.BindParamsEq.nilL"), base, tBuildValList(vs))
		}
		if len(vs) == 0 {
			pTerms := make([]proof.Term, len(ps))
			for i, pk := range ps {
				pTerms[i] = rewriteBVs(mkNat(pk))
			}
			return tApps(tC("CoreGo.BindParamsEq.nilR"), base, pTerms[0], mkList(natTy(), pTerms[1:]...))
		}
		// BindParamsEq.cons binds tail-first: h = bp(base, ps[1:], vs[1:]), h' = heapWrite h ps[0] vs[0]
		hs := make([]proof.Term, len(ps)+1)
		hs[len(ps)] = base
		for i := len(ps) - 1; i >= 0; i-- {
			hs[i] = tApps(tC("CoreGo.heapWrite"), hs[i+1], rewriteBVs(mkNat(ps[i])), rewriteBVs(vs[i]))
		}
		res := tApps(tC("CoreGo.BindParamsEq.nilL"), base, mkNil(valTy()))
		pTail := mkNil(natTy())
		vTail := mkNil(valTy())
		for i := len(ps) - 1; i >= 0; i-- {
			pk := rewriteBVs(mkNat(ps[i]))
			vk := rewriteBVs(vs[i])
			res = tApps(tC("CoreGo.BindParamsEq.cons"), base, hs[i+1], hs[i], pk, pTail, vk, vTail, res,
				tApps(tC("CoreGo.HeapWriteEq.mk"), hs[i+1], pk, vk))
			pTail = mkCons(natTy(), pk, pTail)
			vTail = mkCons(valTy(), vk, vTail)
		}
		return res
	}
	flEqRefl := func(fid, fn proof.Term) proof.Term {
		_ = fn
		return tApps(tC("CoreGo.FuncLookupEq.mk"), p, fid)
	}
	initSlEqRefl := func(gh1, base, lenN, zv, gh2 proof.Term) proof.Term {
		_ = gh2
		return tApps(tC("CoreGo.InitSliceHeapEq.mk"), gh1, base, lenN, zv)
	}

	sLDef := e.def("K.sL",
		tPis([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				mkStep(p, mkNat(0), mkRunCfg(w("s1"), w("l"), w("g")), mkRunCfg(w("s1p"), w("lp"), w("gp"))),
			}, mkStep(p, mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), w("l"), w("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("s1p"), w("s2")), w("lp"), w("gp"))))
		}),
		tLams([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				mkStep(p, mkNat(0), mkRunCfg(w("s1"), w("l"), w("g")), mkRunCfg(w("s1p"), w("lp"), w("gp"))),
			}, func(hp []proof.Term) proof.Term {
				csl := tApps(tC("CoreGo.CanSeqLeftEq.mk"), w("s1"), mkBool(true), hp[0])
				return tApps(tC("CoreGo.Step.stepSeqLeft"), p, mkNat(0), w("s1"), w("s1p"), w("s2"), w("l"), w("lp"), w("g"), w("gp"), csl, hp[1])
			})
		}))
	sLgDef := e.def("K.sLg",
		tPis([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArrows([]proof.Term{
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				mkStep(p, mkNat(0), mkRunCfg(w("s1"), w("l"), w("g")), mkRunCfg(w("s1p"), w("lp"), w("g"))),
			}, mkStep(p, mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("s1"), w("s2")), w("l"), w("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.seq"), w("s1p"), w("s2")), w("lp"), w("g"))))
		}),
		tLams([]tBnd{{"s1", stmtTy()}, {"s1p", stmtTy()}, {"s2", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLamPrems([]proof.Term{
				tEq(boolTy(), tApp(tC("CoreGo.canSeqLeft"), w("s1")), mkBool(true)),
				mkStep(p, mkNat(0), mkRunCfg(w("s1"), w("l"), w("g")), mkRunCfg(w("s1p"), w("lp"), w("g"))),
			}, func(hp []proof.Term) proof.Term {
				return tApps(sLDef, w("s1"), w("s1p"), w("s2"), w("l"), w("lp"), w("g"), w("g"), hp[0], hp[1])
			})
		}))
	cRDef := e.def("K.cR",
		tPis([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArr(mkStep(p, mkNat(0), mkRunCfg(w("b"), w("l"), w("g")), mkRunCfg(w("bp"), w("lp"), w("gp"))),
				mkStep(p, mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("b")), w("l"), w("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("bp")), w("lp"), w("gp"))))
		}),
		tLams([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}, {"gp", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("h", mkStep(p, mkNat(0), mkRunCfg(w("b"), w("l"), w("g")), mkRunCfg(w("bp"), w("lp"), w("gp"))), func(h proof.Term) proof.Term {
				return tApps(tC("CoreGo.Step.stepCallRunStep"), p, mkNat(0), w("ds"), w("b"), w("bp"), w("l"), w("lp"), w("g"), w("gp"), h)
			})
		}))
	cRgDef := e.def("K.cRg",
		tPis([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tArr(mkStep(p, mkNat(0), mkRunCfg(w("b"), w("l"), w("g")), mkRunCfg(w("bp"), w("lp"), w("g"))),
				mkStep(p, mkNat(0), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("b")), w("l"), w("g")), mkRunCfg(tApps(tC("CoreGo.Stmt.callRun"), w("ds"), w("bp")), w("lp"), w("g"))))
		}),
		tLams([]tBnd{{"ds", listTy(natTy())}, {"b", stmtTy()}, {"bp", stmtTy()}, {"l", locTy()}, {"lp", locTy()}, {"g", gTy()}}, func(w func(string) proof.Term) proof.Term {
			return tLam("h", mkStep(p, mkNat(0), mkRunCfg(w("b"), w("l"), w("g")), mkRunCfg(w("bp"), w("lp"), w("g"))), func(h proof.Term) proof.Term {
				return tApps(cRDef, w("ds"), w("b"), w("bp"), w("l"), w("lp"), w("g"), w("g"), h)
			})
		}))
	var modelStep func(st tSimState, s proof.Term, lhRef, vcRef, ghRef proof.Term) (tSimState, proof.Term, proof.Term, proof.Term, proof.Term)
	modelStep = func(st tSimState, s proof.Term, lhRef, vcRef, ghRef proof.Term) (tSimState, proof.Term, proof.Term, proof.Term, proof.Term) {
		curModelLH, curModelGH = st.lh, st.gh
		hd, args := tUnfold(s)
		nm, _ := tConstName(hd)
		dsT := mkNil(defTy())
		for i := len(st.ds) - 1; i >= 0; i-- {
			dsT = mkCons(defTy(), st.ds[i], dsT)
		}
		fsT := intern("fs", listTy(frTy()), tBuildFrames(st.fs))
		obsCur := internObs(st.obs)
		gCur := internG(mkG(ghRef, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(st.na), obsCur))
		switch nm {
		case "CoreGo.Stmt.seq":
			s1, s2 := args[0], args[1]
			hd1, a1 := tUnfold(s1)
			nm1, _ := tConstName(hd1)
			if nm1 == "CoreGo.Stmt.skip" {
				st2 := st
				st2.stmt = s2
				return st2, lhRef, vcRef, ghRef, tApps(tC("CoreGo.Step.stepSeqSkip"), p, mkNat(0), internStmt(s2), internLoc(buildLoc(st, lhRef, vcRef)), gCur)
			}
			if nm1 == "CoreGo.Stmt.returnRun" {
				st2 := st
				st2.stmt = s1
				return st2, lhRef, vcRef, ghRef, tApps(tC("CoreGo.Step.stepSeqAbortReturn"), p, mkNat(0), intern("el", listTy(exprTy()), a1[0]), internStmt(s2), internLoc(buildLoc(st, lhRef, vcRef)), gCur)
			}
			st1 := st
			st1.stmt = s1
			stN, lhN, vcN, ghN, prf1 := modelStep(st1, s1, lhRef, vcRef, ghRef)
			s1p := stN.stmt
			stN.stmt = tApps(tC("CoreGo.Stmt.seq"), s1p, s2)
			lCur := internLoc(buildLoc(st, lhRef, vcRef))
			lN := internLoc(buildLoc(stN, lhN, vcN))
			gN := internG(mkG(ghN, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(stN.na), internObs(stN.obs)))
			var prf proof.Term
			if gN.Name == gCur.Name {
				prf = tApps(sLgDef, internStmt(s1), internStmt(s1p), internStmt(s2), lCur, lN, gCur, rTDef, prf1)
			} else {
				prf = tApps(sLDef, internStmt(s1), internStmt(s1p), internStmt(s2), lCur, lN, gCur, gN, rTDef, prf1)
			}
			return stN, lhN, vcN, ghN, prf

		case "CoreGo.Stmt.callRun":
			dstsT, bd := intern("nl", listTy(natTy()), rewriteBVs(args[0])), args[1]
			hdB, aB := tUnfold(bd)
			nmB, _ := tConstName(hdB)
			if nmB == "CoreGo.Stmt.returnRun" {
				resT := aB[0]
				resEs, _ := tDecodeList(resT)
				var vals []proof.Term
				for _, re := range resEs {
					vals = append(vals, tEvalExprGo(st.lh, st.gh, re))
				}
				valsT := intern("vl", listTy(valTy()), tBuildValList(vals))
				top := st.fs[0]
				newLH := top.lh
				for i := len(top.dsts) - 1; i >= 0; i-- {
					newLH = tHeapWrite(newLH, top.dsts[i], vals[i])
				}
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.lh = newLH
				st2.ds = top.ds
				st2.pan = top.pan
				st2.vc = tVCTick(st.vc, 0)
				st2.fs = st.fs[1:]
				lhN := internLH(st2.lh)
				vcN := internVC(st2.vc)
				slhT := intern("slh", heapTy(), tBuildHeap(top.lh))
				sdsT := mkNil(defTy())
				for i := len(top.ds) - 1; i >= 0; i-- {
					sdsT = mkCons(defTy(), top.ds[i], sdsT)
				}
				fsRest := intern("fs", listTy(frTy()), tBuildFrames(st.fs[1:]))
				resR := intern("el", listTy(exprTy()), resT)
				return st2, lhN, vcN, ghRef, tApps(tC("CoreGo.Step.stepCallRunReturn"), p, mkNat(0), dstsT, resR, valsT,
					lhRef, slhT, lhN, sdsT, top.pan, vcRef, vcN, fsRest,
					ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, mkNat(st.na), obsCur,
					vcTickEqRefl(vcRef, vcN), noListRaceNil(vcN, resT),
					evalListEqBuild(lhRef, ghRef, resEs),
					bpEqBuild(slhT, top.dsts, vals))
			}
			stB := st
			stB.stmt = bd
			stN, lhN, vcN, ghN, prfB := modelStep(stB, bd, lhRef, vcRef, ghRef)
			bp := stN.stmt
			stN.stmt = tApps(tC("CoreGo.Stmt.callRun"), dstsT, bp)
			lCur := internLoc(buildLoc(st, lhRef, vcRef))
			lN := internLoc(buildLoc(stN, lhN, vcN))
			gN := internG(mkG(ghN, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(stN.na), internObs(stN.obs)))
			var prf proof.Term
			if gN.Name == gCur.Name {
				prf = tApps(cRgDef, dstsT, internStmt(bd), internStmt(bp), lCur, lN, gCur, prfB)
			} else {
				prf = tApps(cRDef, dstsT, internStmt(bd), internStmt(bp), lCur, lN, gCur, gN, prfB)
			}
			return stN, lhN, vcN, ghN, prf

		case "CoreGo.Stmt.decl":
			id, ty := args[0], args[1]
			idN, _ := tDecodeNat(id)
			zv := rewriteBVs(tZeroVal(ty))
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, idN, tZeroVal(ty))
			lhN := internLH(st2.lh)
			return st2, lhN, vcRef, ghRef, tApps(tC("CoreGo.Step.stepDeclZero"), p, mkNat(0), id, ty, zv, lhRef, lhN, dsT, st.pan, vcRef, fsT, gCur, zvEqRefl(ty, zv), hwEqRefl(lhRef, id, zv, lhN))

		case "CoreGo.Stmt.allocStruct":
			dst, _ := tDecodeNat(args[0])
			stride, _ := tDecodeNat(args[1])
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, tApp(tC("CoreGo.Val.ptr"), mkNat(st.na)))
			st2.vc = tVCTick(st.vc, 0)
			st2.na = st.na + stride
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			return st2, lhN, vcN, ghRef, tApps(tC("CoreGo.Step.stepAllocStruct"), p, mkNat(0), args[0], args[1], rewriteBVs(mkNat(st2.na)),
				lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT, ghRef, emptyMu, emptyCh, emptyAV, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
				vcTickEqRefl(vcRef, vcN), naEqRefl(rewriteBVs(mkNat(st.na)), args[1], rewriteBVs(mkNat(st2.na))),
				hwEqRefl(lhRef, args[0], tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(st.na))), lhN))

		case "CoreGo.Stmt.makeSlice":
			dst, _ := tDecodeNat(args[0])
			lenE, elemTy := args[1], args[2]
			lenV := tEvalExprGo(st.lh, st.gh, lenE)
			_, lva := tUnfold(lenV)
			lenBV, sgn := lva[0], lva[1]
			lenU64, _ := tDecodeBV64(lenBV)
			lenN := int(lenU64)
			zv := rewriteBVs(tZeroVal(elemTy))
			base := st.na + 1
			gh1 := tHeapWrite(st.gh, st.na, tApps(tC("CoreGo.Val.int"), mkBV64(lenU64), mkBool(true)))
			gh1Ref := internGH(gh1)
			gh2 := gh1
			for i := 0; i < lenN; i++ {
				gh2 = tHeapWrite(gh2, base+i, tZeroVal(elemTy))
			}
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.lh = tHeapWrite(st.lh, dst, tApp(tC("CoreGo.Val.ptr"), mkNat(base)))
			st2.vc = tVCTick(st.vc, 0)
			st2.gh = gh2
			st2.na = base + lenN
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			ghN := internGH(st2.gh)
			lenER := internExpr(lenE)
			lenBVR := rewriteBVs(lenBV)
			lenNR := rewriteBVs(mkNat(lenN))
			return st2, lhN, vcN, ghN, tApps(tC("CoreGo.Step.stepMakeSlice"), p, mkNat(0), args[0], lenER, elemTy,
				lenBVR, sgn, lenNR, lenBVR, zv, rewriteBVs(mkNat(st2.na)),
				lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT,
				ghRef, gh1Ref, ghN, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS,
				rewriteBVs(mkNat(st.na)), obsCur,
				vcTickEqRefl(vcRef, vcN), noExprRaceNil(vcN, lenE),
				evalEqRefl(lhRef, ghRef, lenER, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), lenBVR, sgn))),
				tRefl(boolTy(), mkBool(true)),
				b2nEqRefl(lenBVR, lenNR), n2bEqRefl(lenNR, lenBVR),
				zvEqRefl(elemTy, zv),
				hwEqRefl(ghRef, rewriteBVs(mkNat(st.na)), tApps(tC("CoreGo.Val.int"), lenBVR, mkBool(true)), gh1Ref),
				initSlEqRefl(gh1Ref, rewriteBVs(mkNat(base)), lenNR, zv, ghN),
				naEqRefl(rewriteBVs(mkNat(base)), lenNR, rewriteBVs(mkNat(st2.na))),
				hwEqRefl(lhRef, args[0], tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(base))), lhN))

		case "CoreGo.Stmt.if":
			cExpr, s1, s2 := args[0], args[1], args[2]
			cv := tEvalExprGo(st.lh, st.gh, cExpr)
			_, ca := tUnfold(cv)
			cb, _ := tDecodeBool(ca[0])
			st2 := st
			st2.vc = tVCTick(st.vc, 0)
			vcN := internVC(st2.vc)
			ctor := "CoreGo.Step.stepIfFalse"
			st2.stmt = s2
			if cb {
				ctor = "CoreGo.Step.stepIfTrue"
				st2.stmt = s1
			}
			cER := internExpr(cExpr)
			return st2, lhRef, vcN, ghRef, tApps(tC(ctor), p, mkNat(0), cER, internStmt(s1), internStmt(s2),
				lhRef, dsT, st.pan, vcRef, vcN, fsT, ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
				vcTickEqRefl(vcRef, vcN), noExprRaceNil(vcN, cExpr),
				evalEqRefl(lhRef, ghRef, cER, mkSome(valTy(), tApp(tC("CoreGo.Val.bool"), mkBool(cb)))))

		case "CoreGo.Stmt.call":
			dstsT, fidT, argEsT := args[0], args[1], args[2]
			fid, _ := tDecodeNat(fidT)
			fn := funcs[fid]
			dstTerms, _ := tDecodeList(dstsT)
			var dsts []int
			for _, dt := range dstTerms {
				d, _ := tDecodeNat(dt)
				dsts = append(dsts, d)
			}
			argEs, _ := tDecodeList(argEsT)
			var argVs []proof.Term
			for _, ae := range argEs {
				argVs = append(argVs, tEvalExprGo(st.lh, st.gh, ae))
			}
			argVsT := intern("vl", listTy(valTy()), tBuildValList(argVs))
			var calleeH []tKV
			for i := len(fn.params) - 1; i >= 0; i-- {
				calleeH = tHeapWrite(calleeH, fn.params[i], argVs[i])
			}
			exactFn := fnDefs[fid]
			st2 := st
			st2.stmt = tApps(tC("CoreGo.Stmt.callRun"), dstsT, fn.body)
			st2.lh = calleeH
			st2.ds = nil
			st2.pan = tC("CoreGo.PanicState.none")
			st2.vc = tVCTick(st.vc, 0)
			st2.fs = append([]tFrame{{dsts: dsts, lh: st.lh, ds: st.ds, pan: st.pan}}, st.fs...)
			lhN := internLH(st2.lh)
			vcN := internVC(st2.vc)
			argEsR := intern("el", listTy(exprTy()), argEsT)
			return st2, lhN, vcN, ghRef, tApps(tC("CoreGo.Step.stepCall"), p, mkNat(0), dstsT, fidT, argEsR, argVsT, exactFn,
				lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT,
				ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
				vcTickEqRefl(vcRef, vcN), noListRaceNil(vcN, argEsT), flEqRefl(fidT, exactFn),
				evalListEqBuild(lhRef, ghRef, argEs),
				bpEqBuild(mkNil(prodTy(natTy(), valTy())), fn.params, argVs))

		case "CoreGo.Stmt.return":
			resT := args[0]
			st2 := st
			st2.stmt = tApp(tC("CoreGo.Stmt.returnRun"), resT)
			resEs, _ := tDecodeList(resT)
			rTail := mkNil(exprTy())
			for i := len(resEs) - 1; i >= 1; i-- {
				rTail = mkCons(exprTy(), resEs[i], rTail)
			}
			return st2, lhRef, vcRef, ghRef, tApps(tC("CoreGo.Step.stepReturnStart"), p, mkNat(0), internExpr(resEs[0]), intern("el", listTy(exprTy()), rTail), buildLoc(st, lhRef, vcRef), gCur)

		case "CoreGo.Stmt.observe":
			esT := args[0]
			es, _ := tDecodeList(esT)
			var vs []proof.Term
			for _, ex := range es {
				vs = append(vs, tEvalExprGo(st.lh, st.gh, ex))
			}
			vsT := intern("vl", listTy(valTy()), tBuildValList(vs))
			st2 := st
			st2.stmt = tC("CoreGo.Stmt.skip")
			st2.vc = tVCTick(st.vc, 0)
			st2.obs = append(append([]proof.Term{}, st.obs...), vs...)
			vcN := internVC(st2.vc)
			esR := intern("el", listTy(exprTy()), esT)
			return st2, lhRef, vcN, ghRef, tApps(tC("CoreGo.Step.stepObserve"), p, mkNat(0), esR, vsT,
				lhRef, dsT, st.pan, vcRef, vcN, fsT,
				ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
				vcTickEqRefl(vcRef, vcN), noListRaceNil(vcN, esT),
				evalListEqBuild(lhRef, ghRef, es))

		case "CoreGo.Stmt.assign":
			lhs, rhs := args[0], args[1]
			lhd, la := tUnfold(lhs)
			lnm, _ := tConstName(lhd)
			rhd, ra := tUnfold(rhs)
			rnm, _ := tConstName(rhd)
			if lnm == "CoreGo.Expr.ident" {
				dst, _ := tDecodeNat(la[0])
				if rnm == "CoreGo.Expr.selector" {
					baseE, fieldT := ra[0], ra[1]
					field, _ := tDecodeNat(fieldT)
					bv := tEvalExprGo(st.lh, st.gh, baseE)
					_, bva := tUnfold(bv)
					bAddr, _ := tDecodeNat(bva[0])
					addr := bAddr + field
					val, _ := tHeapLookup(st.gh, addr)
					valR := rewriteBVs(val)
					st2 := st
					st2.stmt = tC("CoreGo.Stmt.skip")
					st2.lh = tHeapWrite(st.lh, dst, val)
					st2.vc = tVCTick(st.vc, 0)
					lhN := internLH(st2.lh)
					vcN := internVC(st2.vc)
					tm := rewriteBVs(mkNat(tVCGetVal(st2.vc, 0)))
					baseR := internExpr(baseE)
					prf := tApps(tC("CoreGo.Step.stepReadFieldOK"), p, mkNat(0), la[0], la[1], baseR, fieldT,
						rewriteBVs(mkNat(bAddr)), rewriteBVs(mkNat(addr)), valR,
						lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT, tm,
						ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
						vcTickEqRefl(vcRef, vcN), vcGetEqRefl(vcN, tm), noExprRaceNil(vcN, baseE),
						evalEqRefl(lhRef, ghRef, baseR, mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(bAddr))))),
						naEqRefl(rewriteBVs(mkNat(bAddr)), fieldT, rewriteBVs(mkNat(addr))),
						raceFalseNil(vcN, rewriteBVs(mkNat(addr)), tC("CoreGo.AccessKind.read"), tm),
						hlEqRefl(ghRef, rewriteBVs(mkNat(addr)), valR),
						hwEqRefl(lhRef, la[0], valR, lhN))
					pushModelAcc(mkNat(addr), tC("CoreGo.AccessKind.read"), tm)
					return st2, lhN, vcN, ghRef, prf
				}
				if rnm == "CoreGo.Expr.index" {
					baseE, idxE := ra[0], ra[1]
					bv := tEvalExprGo(st.lh, st.gh, baseE)
					iv := tEvalExprGo(st.lh, st.gh, idxE)
					_, bva := tUnfold(bv)
					_, iva := tUnfold(iv)
					bAddr, _ := tDecodeNat(bva[0])
					idxBV, idxS := iva[0], iva[1]
					idxU, _ := tDecodeBV64(idxBV)
					idxN := int(idxU)
					addr := bAddr + idxN
					val, _ := tHeapLookup(st.gh, addr)
					valR := rewriteBVs(val)
					st2 := st
					st2.stmt = tC("CoreGo.Stmt.skip")
					st2.lh = tHeapWrite(st.lh, dst, val)
					st2.vc = tVCTick(st.vc, 0)
					lhN := internLH(st2.lh)
					vcN := internVC(st2.vc)
					tm := rewriteBVs(mkNat(tVCGetVal(st2.vc, 0)))
					baseR, idxR := internExpr(baseE), internExpr(idxE)
					idxBVR := rewriteBVs(idxBV)
					idxNR := rewriteBVs(mkNat(idxN))
					prf := tApps(tC("CoreGo.Step.stepReadIndexOK"), p, mkNat(0), la[0], la[1], baseR, idxR,
						rewriteBVs(mkNat(bAddr)), idxBVR, idxS, idxNR, rewriteBVs(mkNat(addr)), valR,
						lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT, tm,
						ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
						vcTickEqRefl(vcRef, vcN), vcGetEqRefl(vcN, tm), noExprRaceNil(vcN, baseE), noExprRaceNil(vcN, idxE),
						evalEqRefl(lhRef, ghRef, baseR, mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(bAddr))))),
						evalEqRefl(lhRef, ghRef, idxR, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), idxBVR, idxS))),
						b2nEqRefl(idxBVR, idxNR), naEqRefl(rewriteBVs(mkNat(bAddr)), idxNR, rewriteBVs(mkNat(addr))),
						raceFalseNil(vcN, rewriteBVs(mkNat(addr)), tC("CoreGo.AccessKind.read"), tm),
						hlEqRefl(ghRef, rewriteBVs(mkNat(addr)), valR),
						hwEqRefl(lhRef, la[0], valR, lhN))
					pushModelAcc(mkNat(addr), tC("CoreGo.AccessKind.read"), tm)
					return st2, lhN, vcN, ghRef, prf
				}
				val := tEvalExprGo(st.lh, st.gh, rhs)
				valR := rewriteBVs(val)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.lh = tHeapWrite(st.lh, dst, val)
				st2.vc = tVCTick(st.vc, 0)
				lhN := internLH(st2.lh)
				vcN := internVC(st2.vc)
				rhsR := internExpr(rhs)
				return st2, lhN, vcN, ghRef, tApps(tC("CoreGo.Step.stepAssignLocal"), p, mkNat(0), la[0], la[1], rhsR, valR,
					lhRef, lhN, dsT, st.pan, vcRef, vcN, fsT,
					ghRef, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
					vcTickEqRefl(vcRef, vcN), noExprRaceNil(vcN, rhs),
					evalEqRefl(lhRef, ghRef, rhsR, mkSome(valTy(), valR)),
					hwEqRefl(lhRef, la[0], valR, lhN))
			}
			if lnm == "CoreGo.Expr.selector" {
				baseE, fieldT := la[0], la[1]
				field, _ := tDecodeNat(fieldT)
				bv := tEvalExprGo(st.lh, st.gh, baseE)
				_, bva := tUnfold(bv)
				bAddr, _ := tDecodeNat(bva[0])
				addr := bAddr + field
				val := tEvalExprGo(st.lh, st.gh, rhs)
				valR := rewriteBVs(val)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.vc = tVCTick(st.vc, 0)
				st2.gh = tHeapWrite(st.gh, addr, val)
				vcN := internVC(st2.vc)
				ghN := internGH(st2.gh)
				tm := rewriteBVs(mkNat(tVCGetVal(st2.vc, 0)))
				baseR, rhsR := internExpr(baseE), internExpr(rhs)
				prf := tApps(tC("CoreGo.Step.stepWriteFieldOK"), p, mkNat(0), baseR, fieldT, rhsR,
					rewriteBVs(mkNat(bAddr)), rewriteBVs(mkNat(addr)), valR,
					lhRef, dsT, st.pan, vcRef, vcN, fsT, tm,
					ghRef, ghN, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
					vcTickEqRefl(vcRef, vcN), vcGetEqRefl(vcN, tm), noExprRaceNil(vcN, baseE), noExprRaceNil(vcN, rhs),
					evalEqRefl(lhRef, ghRef, baseR, mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(bAddr))))),
					naEqRefl(rewriteBVs(mkNat(bAddr)), fieldT, rewriteBVs(mkNat(addr))),
					raceFalseNil(vcN, rewriteBVs(mkNat(addr)), tC("CoreGo.AccessKind.write"), tm),
					evalEqRefl(lhRef, ghRef, rhsR, mkSome(valTy(), valR)),
					hwEqRefl(ghRef, rewriteBVs(mkNat(addr)), valR, ghN))
				pushModelAcc(mkNat(addr), tC("CoreGo.AccessKind.write"), tm)
				return st2, lhRef, vcN, ghN, prf
			}
			if lnm == "CoreGo.Expr.index" {
				baseE, idxE := la[0], la[1]
				bv := tEvalExprGo(st.lh, st.gh, baseE)
				iv := tEvalExprGo(st.lh, st.gh, idxE)
				_, bva := tUnfold(bv)
				_, iva := tUnfold(iv)
				bAddr, _ := tDecodeNat(bva[0])
				idxBV, idxS := iva[0], iva[1]
				idxU, _ := tDecodeBV64(idxBV)
				idxN := int(idxU)
				addr := bAddr + idxN
				val := tEvalExprGo(st.lh, st.gh, rhs)
				valR := rewriteBVs(val)
				st2 := st
				st2.stmt = tC("CoreGo.Stmt.skip")
				st2.vc = tVCTick(st.vc, 0)
				st2.gh = tHeapWrite(st.gh, addr, val)
				vcN := internVC(st2.vc)
				ghN := internGH(st2.gh)
				tm := rewriteBVs(mkNat(tVCGetVal(st2.vc, 0)))
				baseR, idxR, rhsR := internExpr(baseE), internExpr(idxE), internExpr(rhs)
				idxBVR := rewriteBVs(idxBV)
				idxNR := rewriteBVs(mkNat(idxN))
				prf := tApps(tC("CoreGo.Step.stepWriteIndexOK"), p, mkNat(0), baseR, idxR, rhsR,
					rewriteBVs(mkNat(bAddr)), idxBVR, idxS, idxNR, rewriteBVs(mkNat(addr)), valR,
					lhRef, dsT, st.pan, vcRef, vcN, fsT, tm,
					ghRef, ghN, emptyMu, emptyCh, emptyAV, curModelPS, curModelPS, curModelPS, curModelPS, rewriteBVs(mkNat(st.na)), obsCur,
					vcTickEqRefl(vcRef, vcN), vcGetEqRefl(vcN, tm), noExprRaceNil(vcN, baseE), noExprRaceNil(vcN, idxE), noExprRaceNil(vcN, rhs),
					evalEqRefl(lhRef, ghRef, baseR, mkSome(valTy(), tApp(tC("CoreGo.Val.ptr"), rewriteBVs(mkNat(bAddr))))),
					evalEqRefl(lhRef, ghRef, idxR, mkSome(valTy(), tApps(tC("CoreGo.Val.int"), idxBVR, idxS))),
					b2nEqRefl(idxBVR, idxNR), naEqRefl(rewriteBVs(mkNat(bAddr)), idxNR, rewriteBVs(mkNat(addr))),
					raceFalseNil(vcN, rewriteBVs(mkNat(addr)), tC("CoreGo.AccessKind.write"), tm),
					evalEqRefl(lhRef, ghRef, rhsR, mkSome(valTy(), valR)),
					hwEqRefl(ghRef, rewriteBVs(mkNat(addr)), valR, ghN))
				pushModelAcc(mkNat(addr), tC("CoreGo.AccessKind.write"), tm)
				return st2, lhRef, vcN, ghN, prf
			}
			panic("model assign lhs: " + lnm)
		default:
			panic("model unsupported stmt: " + nm)
		}
	}

	// Build concrete model trace M_0 .. M_L = terminated gM (stuttering at M_L)
	mEntry := funcs[modelEntryID]
	mst := tSimState{stmt: mEntry.body, pan: tC("CoreGo.PanicState.none")}
	mlh := internLH(mst.lh)
	mvc := internVC(mst.vc)
	mgh := internGH(mst.gh)
	type mRec struct {
		cfg  proof.Term
		step proof.Term
		obs  proof.Term
	}
	var mRecs []mRec
	mkMCfg := func(idx int, s tSimState, lhr, vcr, ghr proof.Term) proof.Term {
		th := mkTh(mkNat(0), internStmt(s.stmt), internLoc(buildLoc(s, lhr, vcr)))
		return e.def(fmt.Sprintf("K.M_%d", idx), sysCfgTy(), mkSysRun(mkList(thTy(), th), internG(mkG(ghr, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(s.na), internObs(s.obs)))))
	}
	mIdx := 0
	for {
		if mIdx > 400 {
			panic("kvmap model stepper exceeded 400 steps")
		}
		if nm, ok := tConstName(mst.stmt); ok && nm == "CoreGo.Stmt.skip" {
			break
		}
		cfgC := mkMCfg(mIdx, mst, mlh, mvc, mgh)
		lCur := internLoc(buildLoc(mst, mlh, mvc))
		gCur := internG(mkG(mgh, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(mst.na), internObs(mst.obs)))
		stN, lhN, vcN, ghN, stPrf := modelStep(mst, mst.stmt, mlh, mvc, mgh)
		lN := internLoc(buildLoc(stN, lhN, vcN))
		gN := internG(mkG(ghN, emptyMu, emptyCh, emptyAV, curModelPS, mkNat(stN.na), internObs(stN.obs)))
		sysPrf := rewriteBVs(tApps(tC("CoreGo.SysStep.thread"), p, mkNil(thTy()), mkNil(thTy()), mkNat(0), internStmt(mst.stmt), internStmt(stN.stmt), lCur, lN, gCur, gN, stPrf))
		mRecs = append(mRecs, mRec{cfg: cfgC, step: e.def(fmt.Sprintf("K.ms_%d", mIdx), tApps(tC("CoreGo.SysStep"), p, cfgC, mkSysRun(mkList(thTy(), mkTh(mkNat(0), internStmt(stN.stmt), lN)), gN)), sysPrf), obs: internObs(mst.obs)})
		mst, mlh, mvc, mgh = stN, lhN, vcN, ghN
		mIdx++
	}
	mObsF := internObs(mst.obs)
	if mObsF.Name != obsTarget.Name {
		panic(fmt.Sprintf("kvmap model final obs mismatch: got %v", mst.obs))
	}
	// doneSkip & terminate
	cfgSkip := mkMCfg(mIdx, mst, mlh, mvc, mgh)
	gMF := e.def("K.gM", gTy(), mkG(mgh, emptyMu, emptyCh, emptyAV, curModelPS, rewriteBVs(mkNat(mst.na)), mObsF))
	cfgEmpty := e.def(fmt.Sprintf("K.M_%d", mIdx+1), sysCfgTy(), mkSysRun(mkNil(thTy()), gMF))
	cfgTerm := e.def(fmt.Sprintf("K.M_%d", mIdx+2), sysCfgTy(), tApp(tC("CoreGo.SysConfig.terminated"), gMF))
	stepSkip := e.def(fmt.Sprintf("K.ms_%d", mIdx), tApps(tC("CoreGo.SysStep"), p, cfgSkip, cfgEmpty),
		tApps(tC("CoreGo.SysStep.doneSkip"), p, mkNil(thTy()), mkNil(thTy()), mkNat(0), mlh, mvc, gMF))
	stepTerm := e.def(fmt.Sprintf("K.ms_%d", mIdx+1), tApps(tC("CoreGo.SysStep"), p, cfgEmpty, cfgTerm),
		tApps(tC("CoreGo.SysStep.terminate"), p, gMF))
	mRecs = append(mRecs,
		mRec{cfg: cfgSkip, step: stepSkip, obs: mObsF},
		mRec{cfg: cfgEmpty, step: stepTerm, obs: mObsF},
	)
	L := len(mRecs)
	// O(L) trace builder via K.traceCons / K.validCons / K.traceConst
	infTrTy := tC("CoreGo.InfTrace")
	traceCons := e.def("K.traceCons", tArr(sysCfgTy(), tArr(infTrTy, infTrTy)),
		tLam("h", sysCfgTy(), func(h proof.Term) proof.Term {
			return tLam("t", infTrTy, func(t proof.Term) proof.Term {
				return tLam("n", natTy(), func(n proof.Term) proof.Term {
					return tApps(tC("Nat.rec", tL1), tLam("_", natTy(), func(proof.Term) proof.Term { return sysCfgTy() }),
						h,
						tLam("k", natTy(), func(k proof.Term) proof.Term {
							return tLam("_", sysCfgTy(), func(proof.Term) proof.Term { return tApp(t, k) })
						}), n)
				})
			})
		}))
	validCons := e.def("K.validCons",
		tPi("h", sysCfgTy(), func(h proof.Term) proof.Term {
			return tPi("t", infTrTy, func(t proof.Term) proof.Term {
				return tArr(tApps(tC("CoreGo.SysStep"), p, h, tApp(t, mkNat(0))),
					tArr(tApps(tC("CoreGo.ValidInfTrace"), p, t),
						tApps(tC("CoreGo.ValidInfTrace"), p, tApps(traceCons, h, t))))
			})
		}),
		tLam("h", sysCfgTy(), func(h proof.Term) proof.Term {
			return tLam("t", infTrTy, func(t proof.Term) proof.Term {
				return tLam("hs", tApps(tC("CoreGo.SysStep"), p, h, tApp(t, mkNat(0))), func(hs proof.Term) proof.Term {
					return tLam("hv", tApps(tC("CoreGo.ValidInfTrace"), p, t), func(hv proof.Term) proof.Term {
						tr := tApps(traceCons, h, t)
						mot := tLam("k", natTy(), func(k proof.Term) proof.Term {
							return tApps(tC("CoreGo.StepOrStutter"), p, tApp(tr, k), tApp(tr, tApp(tC("Nat.succ"), k)))
						})
						base := tOrInl(tApps(tC("CoreGo.SysStep"), p, h, tApp(t, mkNat(0))), tEq(sysCfgTy(), h, tApp(t, mkNat(0))), hs)
						step := tLam("k", natTy(), func(k proof.Term) proof.Term {
							return tLam("_", tApp(mot, k), func(proof.Term) proof.Term { return tApp(hv, k) })
						})
						return tLam("n", natTy(), func(n proof.Term) proof.Term {
							return tApps(tC("Nat.rec", tL0), mot, base, step, n)
						})
					})
				})
			})
		}))
	fMs := make([]proof.Term, L+1)
	vMs := make([]proof.Term, L+1)
	fMs[L] = e.def(fmt.Sprintf("K.fM_%d", L), infTrTy, tLam("_", natTy(), func(proof.Term) proof.Term { return cfgTerm }))
	vMs[L] = e.def(fmt.Sprintf("K.vM_%d", L), tApps(tC("CoreGo.ValidInfTrace"), p, fMs[L]),
		tLam("n", natTy(), func(proof.Term) proof.Term {
			return tOrInr(tApps(tC("CoreGo.SysStep"), p, cfgTerm, cfgTerm), tEq(sysCfgTy(), cfgTerm, cfgTerm), tRefl(sysCfgTy(), cfgTerm))
		}))
	for i := L - 1; i >= 0; i-- {
		fMs[i] = e.def(fmt.Sprintf("K.fM_%d", i), infTrTy, tApps(traceCons, mRecs[i].cfg, fMs[i+1]))
		vMs[i] = e.def(fmt.Sprintf("K.vM_%d", i), tApps(tC("CoreGo.ValidInfTrace"), p, fMs[i]),
			tApps(validCons, mRecs[i].cfg, fMs[i+1], mRecs[i].step, vMs[i+1]))
	}

	// =========================================================================
	// IMPL TRACE INVARIANT + FINAL REFINEMENT THEOREM
	// =========================================================================
	initImpl := tApps(tC("CoreGo.InitSysConfig"), p, mkNat(entryID))
	initModel := tApps(tC("CoreGo.InitSysConfig"), p, mkNat(modelEntryID))
	traceIn := e.def("T.trace_in_tail0",
		tPi("tr", infTrTy, func(tr proof.Term) proof.Term {
			return tArr(tApps(tC("CoreGo.ValidInfTrace"), p, tr),
				tArr(tEq(sysCfgTy(), tApp(tr, mkNat(0)), initImpl),
					tPi("n", natTy(), func(n proof.Term) proof.Term { return tApp(tails[0], tApp(tr, n)) })))
		}),
		tLam("tr", infTrTy, func(tr proof.Term) proof.Term {
			return tLam("hv", tApps(tC("CoreGo.ValidInfTrace"), p, tr), func(hv proof.Term) proof.Term {
				return tLam("h0", tEq(sysCfgTy(), tApp(tr, mkNat(0)), initImpl), func(h0 proof.Term) proof.Term {
					return tLam("n", natTy(), func(n proof.Term) proof.Term {
						pred := tLam("ps", listTy(accTy()), func(ps proof.Term) proof.Term {
							return tAnd(tApp(tC("T.AllTid0"), ps), tEq(sysCfgTy(), tApp(tr, mkNat(0)), tApp(recs[0].sFn, ps)))
						})
						base := tOrInl(inState(recs[0].sFn, tApp(tr, mkNat(0))), tApp(tails[1], tApp(tr, mkNat(0))),
							tExI(listTy(accTy()), pred, mkNil(accTy()), tAndI(tApp(tC("T.AllTid0"), mkNil(accTy())), tEq(sysCfgTy(), tApp(tr, mkNat(0)), tApp(recs[0].sFn, mkNil(accTy()))), tTrueIntro(), h0)))
						step := tLam("k", natTy(), func(k proof.Term) proof.Term {
							return tLam("ih", tApp(tails[0], tApp(tr, k)), func(ih proof.Term) proof.Term {
								return tApps(closeds[0], tApp(tr, k), tApp(tr, tApp(tC("Nat.succ"), k)), ih, tApp(hv, k))
							})
						})
						return tApps(tC("Nat.rec", tL0), tLam("k", natTy(), func(k proof.Term) proof.Term { return tApp(tails[0], tApp(tr, k)) }), base, step, n)
					})
				})
			})
		}))

	// K.finish_refines
	kOneSideAgree := func(tri, trs proof.Term) proof.Term {
		return tPi("n", natTy(), func(n proof.Term) proof.Term {
			c := tApp(tri, n)
			return tAnd(tNot(tEq(sysCfgTy(), c, tC("CoreGo.SysConfig.ub"))),
				tAnd(tPi("pv", valTy(), func(pv proof.Term) proof.Term {
					return tPi("g", gTy(), func(g proof.Term) proof.Term { return tNot(tEq(sysCfgTy(), c, tApps(tC("CoreGo.SysConfig.panicked"), pv, g))) })
				}),
					tAnd(tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term {
						return tEq(listTy(valTy()), tApp(obsOf, c), tApp(obsOf, tApp(trs, m)))
					})),
						tPi("gA", gTy(), func(gA proof.Term) proof.Term {
							return tArr(tEq(sysCfgTy(), c, tApp(tC("CoreGo.SysConfig.terminated"), gA)),
								tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term {
									return tEx(gTy(), tLam("gB", gTy(), func(gB proof.Term) proof.Term {
										return tAnd(tEq(sysCfgTy(), tApp(trs, m), tApp(tC("CoreGo.SysConfig.terminated"), gB)),
											tEq(listTy(valTy()), tGObs(gA), tGObs(gB)))
									}))
								})))
						}))))
		})
	}
	finishProp := tPi("tri", infTrTy, func(tri proof.Term) proof.Term {
		return tArr(tApps(tC("CoreGo.ValidInfTrace"), p, tri),
			tArr(tEq(sysCfgTy(), tApp(tri, mkNat(0)), initImpl),
				tEx(infTrTy, tLam("trs", infTrTy, func(trs proof.Term) proof.Term {
					return tAnd(tApps(tC("CoreGo.ValidInfTrace"), p, trs),
						tAnd(tEq(sysCfgTy(), tApp(trs, mkNat(0)), initModel),
							kOneSideAgree(tri, trs)))
				}))))
	})
	mTrs := e.defs["K.fM_0"]
	prfTerm := e.def("K.finish_refines", finishProp,
		tLam("tri", infTrTy, func(tri proof.Term) proof.Term {
			return tLam("hv", tApps(tC("CoreGo.ValidInfTrace"), p, tri), func(hv proof.Term) proof.Term {
				return tLam("h0", tEq(sysCfgTy(), tApp(tri, mkNat(0)), initImpl), func(h0 proof.Term) proof.Term {
					pred := tLam("trs", infTrTy, func(trs proof.Term) proof.Term {
						return tAnd(tApps(tC("CoreGo.ValidInfTrace"), p, trs),
							tAnd(tEq(sysCfgTy(), tApp(trs, mkNat(0)), initModel),
								kOneSideAgree(tri, trs)))
					})
					agree := tLam("n", natTy(), func(n proof.Term) proof.Term {
						c := tApp(tri, n)
						noUBTy := tNot(tEq(sysCfgTy(), c, tC("CoreGo.SysConfig.ub")))
						noPanTy := tPi("pv", valTy(), func(pv proof.Term) proof.Term {
							return tPi("g", gTy(), func(g proof.Term) proof.Term { return tNot(tEq(sysCfgTy(), c, tApps(tC("CoreGo.SysConfig.panicked"), pv, g))) })
						})
						obsOKTy := tOr(tEq(listTy(valTy()), tApp(obsOf, c), mkNil(valTy())), tEq(listTy(valTy()), tApp(obsOf, c), obsTarget))
						obsMatchTy := tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term {
							return tEq(listTy(valTy()), tApp(obsOf, c), tApp(obsOf, tApp(mTrs, m)))
						}))
						termOKTy := tPi("g", gTy(), func(g proof.Term) proof.Term {
							return tArr(tEq(sysCfgTy(), c, tApp(tC("CoreGo.SysConfig.terminated"), g)), tEq(listTy(valTy()), tGObs(g), obsTarget))
						})
						termMatchTy := tPi("gA", gTy(), func(gA proof.Term) proof.Term {
							return tArr(tEq(sysCfgTy(), c, tApp(tC("CoreGo.SysConfig.terminated"), gA)),
								tEx(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term {
									return tEx(gTy(), tLam("gB", gTy(), func(gB proof.Term) proof.Term {
										return tAnd(tEq(sysCfgTy(), tApp(mTrs, m), tApp(tC("CoreGo.SysConfig.terminated"), gB)),
											tEq(listTy(valTy()), tGObs(gA), tGObs(gB)))
									}))
								})))
						})
						hAll := tApps(goods[0], c, tApps(traceIn, tri, hv, h0, n))
						r1 := tAndR(noUBTy, tAnd(noPanTy, tAnd(obsOKTy, termOKTy)), hAll)
						r2 := tAndR(noPanTy, tAnd(obsOKTy, termOKTy), r1)
						hUB := tAndL(noUBTy, tAnd(noPanTy, tAnd(obsOKTy, termOKTy)), hAll)
						hPan := tAndL(noPanTy, tAnd(obsOKTy, termOKTy), r1)
						hObs := tAndL(obsOKTy, termOKTy, r2)
						hTerm := tAndR(obsOKTy, termOKTy, r2)
						obsMatch := tOrRec(tEq(listTy(valTy()), tApp(obsOf, c), mkNil(valTy())), tEq(listTy(valTy()), tApp(obsOf, c), obsTarget), obsMatchTy,
							tLam("hNil", tEq(listTy(valTy()), tApp(obsOf, c), mkNil(valTy())), func(hNil proof.Term) proof.Term {
								return tExI(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(listTy(valTy()), tApp(obsOf, c), tApp(obsOf, tApp(mTrs, m))) }), mkNat(0), hNil)
							}),
							tLam("hOne", tEq(listTy(valTy()), tApp(obsOf, c), obsTarget), func(hOne proof.Term) proof.Term {
								return tExI(natTy(), tLam("m", natTy(), func(m proof.Term) proof.Term { return tEq(listTy(valTy()), tApp(obsOf, c), tApp(obsOf, tApp(mTrs, m))) }), rewriteBVs(mkNat(L)), hOne)
							}), hObs)
						termMatch := tLam("gA", gTy(), func(gA proof.Term) proof.Term {
							return tLam("ht", tEq(sysCfgTy(), c, tApp(tC("CoreGo.SysConfig.terminated"), gA)), func(ht proof.Term) proof.Term {
								mPred := tLam("m", natTy(), func(m proof.Term) proof.Term {
									return tEx(gTy(), tLam("gB", gTy(), func(gB proof.Term) proof.Term {
										return tAnd(tEq(sysCfgTy(), tApp(mTrs, m), tApp(tC("CoreGo.SysConfig.terminated"), gB)),
											tEq(listTy(valTy()), tGObs(gA), tGObs(gB)))
									}))
								})
								gPred := tLam("gB", gTy(), func(gB proof.Term) proof.Term {
									return tAnd(tEq(sysCfgTy(), tApp(mTrs, rewriteBVs(mkNat(L))), tApp(tC("CoreGo.SysConfig.terminated"), gB)),
										tEq(listTy(valTy()), tGObs(gA), tGObs(gB)))
								})
								return tExI(natTy(), mPred, rewriteBVs(mkNat(L)),
									tExI(gTy(), gPred, gMF,
										tAndI(tEq(sysCfgTy(), tApp(mTrs, rewriteBVs(mkNat(L))), tApp(tC("CoreGo.SysConfig.terminated"), gMF)),
											tEq(listTy(valTy()), tGObs(gA), tGObs(gMF)),
											tRefl(sysCfgTy(), cfgTerm),
											tApps(hTerm, gA, ht))))
							})
						})
						return tAndI(noUBTy, tAnd(noPanTy, tAnd(obsMatchTy, termMatchTy)), hUB,
							tAndI(noPanTy, tAnd(obsMatchTy, termMatchTy), hPan,
								tAndI(obsMatchTy, termMatchTy, obsMatch, termMatch)))
					})
					return tExI(infTrTy, pred, mTrs,
						tAndI(tApps(tC("CoreGo.ValidInfTrace"), p, mTrs),
							tAnd(tEq(sysCfgTy(), tApp(mTrs, mkNat(0)), initModel), kOneSideAgree(tri, mTrs)),
							vMs[0],
							tAndI(tEq(sysCfgTy(), tApp(mTrs, mkNat(0)), initModel), kOneSideAgree(tri, mTrs),
								tRefl(sysCfgTy(), initModel), agree)))
				})
			})
		}))
	e.b.AddTheorem("VerifyKVRefinesModel", prop, prfTerm)
	return nil
}

// =========================================================================
// Single universal Step.rec inversion (T.StepInv) + proof size reducers
// =========================================================================

type tStepCtorSpec struct {
	idx      int
	binders  []tBnd
	build    func(v func(string) proof.Term) ([]proof.Term, proof.Term)
	recPrems []int
}

type tStepGroupSpec struct {
	name string
	idxs []int
}

var tTenantStepGroups = []tStepGroupSpec{
	{"skip", nil}, // False
	{"decl_none", []int{55}},
	{"assign_loc", []int{5, 6}},
	{"assign_sel", []int{5, 6, 73, 74, 75}},
	{"assign_idx", []int{5, 6, 80, 81, 82, 83}},
	{"write_sel", []int{76, 77, 78, 79}},
	{"write_idx", []int{84, 85, 86, 87, 88}},
	{"seq", []int{0, 1, 2, 3, 4, 89}},
	{"if", []int{12, 13, 14}},
	{"for_some", []int{15, 16}},
	{"return_cons", []int{42}},
	{"returnRun", []int{44, 45, 46, 47}},
	{"assert", []int{58, 59, 60}},
	{"observe", []int{61, 62}},
	{"call", []int{63, 64}},
	{"callRun", []int{65, 66, 67, 68, 69, 70, 71, 72}},
	{"forRun", []int{90, 91, 92, 93, 94, 95}},
	{"allocStruct", []int{99}},
	{"makeSlice", []int{101, 113, 114}},
	{"len", []int{102, 103, 115}},
	{"copy", []int{104, 116, 117, 118, 119, 120}},
	{"initMutex", []int{100, 112}},
	{"lock", []int{28}},
	{"unlock", []int{29, 30, 31}},
	{"atomicLoadPtr", []int{105, 106, 107}},
	{"atomicAddPtr", []int{108, 109, 110, 111}},
}

func tStepMotTy() proof.Term {
	return tArrs(progTy(), natTy(), cfgTy(), cfgTy(), tProp)
}

func tGroupByName(name string) tStepGroupSpec {
	for _, g := range tTenantStepGroups {
		if g.name == name {
			return g
		}
	}
	panic("unknown step group: " + name)
}

func tClassifyStepC1(c1 proof.Term) string {
	hd, args := tUnfold(c1)
	if nm, _ := tConstName(hd); nm != "CoreGo.Config.running" || len(args) != 3 {
		return ""
	}
	shd, sargs := tUnfold(args[0])
	snm, _ := tConstName(shd)
	switch snm {
	case "CoreGo.Stmt.skip":
		return "skip"
	case "CoreGo.Stmt.decl":
		if len(sargs) == 3 {
			ohd, _ := tUnfold(sargs[2])
			if onm, _ := tConstName(ohd); onm == "Option.none" {
				return "decl_none"
			}
		}
	case "CoreGo.Stmt.assign":
		lhd, _ := tUnfold(sargs[0])
		lnm, _ := tConstName(lhd)
		rhd, _ := tUnfold(sargs[1])
		rnm, _ := tConstName(rhd)
		switch lnm {
		case "CoreGo.Expr.ident":
			switch rnm {
			case "CoreGo.Expr.selector":
				return "assign_sel"
			case "CoreGo.Expr.global", "CoreGo.Expr.makeChan", "CoreGo.Expr.recv", "CoreGo.Expr.recover":
				return ""
			case "CoreGo.Expr.index":
				return "assign_idx"
			default:
				return "assign_loc"
			}
		case "CoreGo.Expr.selector":
			return "write_sel"
		case "CoreGo.Expr.index":
			return "write_idx"
		}
	case "CoreGo.Stmt.seq":
		return "seq"
	case "CoreGo.Stmt.if":
		return "if"
	case "CoreGo.Stmt.for":
		ohd, _ := tUnfold(sargs[0])
		if onm, _ := tConstName(ohd); onm == "Option.some" {
			return "for_some"
		}
	case "CoreGo.Stmt.return":
		lhd, _ := tUnfold(sargs[0])
		if lnm, _ := tConstName(lhd); lnm == "List.cons" {
			return "return_cons"
		}
	case "CoreGo.Stmt.returnRun":
		return "returnRun"
	case "CoreGo.Stmt.assert":
		return "assert"
	case "CoreGo.Stmt.observe":
		return "observe"
	case "CoreGo.Stmt.call":
		return "call"
	case "CoreGo.Stmt.callRun":
		return "callRun"
	case "CoreGo.Stmt.forRun":
		return "forRun"
	case "CoreGo.Stmt.allocStruct":
		return "allocStruct"
	case "CoreGo.Stmt.makeSlice":
		return "makeSlice"
	case "CoreGo.Stmt.len":
		return "len"
	case "CoreGo.Stmt.copy":
		return "copy"
	case "CoreGo.Stmt.initMutex":
		return "initMutex"
	case "CoreGo.Stmt.lock":
		return "lock"
	case "CoreGo.Stmt.unlock":
		return "unlock"
	case "CoreGo.Stmt.atomicLoadPtr":
		return "atomicLoadPtr"
	case "CoreGo.Stmt.atomicAddPtr":
		return "atomicAddPtr"
	}
	return ""
}

func tBuildStepRes(p, tid, c1, c2 proof.Term) proof.Term {
	gApp := func(name string) proof.Term {
		return tApps(tC("T.G_"+name), p, tid, c1, c2)
	}
	return tCfgMatchRunProp(tTrue(), func(s, _, _ proof.Term) proof.Term {
		return tStmtMatchProp(tTrue(), map[int]func([]proof.Term) proof.Term{
			0: func([]proof.Term) proof.Term { return tFalse() },
			1: func(sa []proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					gApp("decl_none"),
					tLam("_", exprTy(), func(proof.Term) proof.Term { return tTrue() }), sa[2])
			},
			2: func(sa []proof.Term) proof.Term {
				rhsIdent := tExprMatchProp(gApp("assign_loc"), map[int]func([]proof.Term, []proof.Term) proof.Term{
					2: func(_, _ []proof.Term) proof.Term { return tTrue() },
					11: func(_, _ []proof.Term) proof.Term { return tTrue() },
					13: func(_, _ []proof.Term) proof.Term { return tTrue() },
					14: func(_, _ []proof.Term) proof.Term { return tTrue() },
					8: func(_, _ []proof.Term) proof.Term { return gApp("assign_sel") },
					9: func(_, _ []proof.Term) proof.Term { return gApp("assign_idx") },
				}, sa[1])
				return tExprMatchProp(tTrue(), map[int]func([]proof.Term, []proof.Term) proof.Term{
					1: func(_, _ []proof.Term) proof.Term { return rhsIdent },
					8: func(_, _ []proof.Term) proof.Term { return gApp("write_sel") },
					9: func(_, _ []proof.Term) proof.Term { return gApp("write_idx") },
				}, sa[0])
			},
			4: func([]proof.Term) proof.Term { return gApp("seq") },
			5: func([]proof.Term) proof.Term { return gApp("if") },
			6: func(sa []proof.Term) proof.Term {
				return tApps(tC("Option.rec", tL1), exprTy(), tLam("_", optTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tTrue(),
					tLam("_", exprTy(), func(proof.Term) proof.Term { return gApp("for_some") }), sa[0])
			},
			8: func(sa []proof.Term) proof.Term {
				return tApps(tC("List.rec", tL1), exprTy(), tLam("_", listTy(exprTy()), func(proof.Term) proof.Term { return tProp }),
					tTrue(),
					tLam("_", exprTy(), func(proof.Term) proof.Term {
						return tLam("_", listTy(exprTy()), func(proof.Term) proof.Term {
							return tLam("_", tProp, func(proof.Term) proof.Term { return gApp("return_cons") })
						})
					}), sa[0])
			},
			9:  func([]proof.Term) proof.Term { return gApp("returnRun") },
			24: func([]proof.Term) proof.Term { return gApp("assert") },
			25: func([]proof.Term) proof.Term { return gApp("observe") },
			26: func([]proof.Term) proof.Term { return gApp("call") },
			27: func([]proof.Term) proof.Term { return gApp("callRun") },
			28: func([]proof.Term) proof.Term { return gApp("forRun") },
			30: func([]proof.Term) proof.Term { return gApp("allocStruct") },
			32: func([]proof.Term) proof.Term { return gApp("makeSlice") },
			33: func([]proof.Term) proof.Term { return gApp("len") },
			34: func([]proof.Term) proof.Term { return gApp("copy") },
			16: func([]proof.Term) proof.Term { return gApp("lock") },
			17: func([]proof.Term) proof.Term { return gApp("unlock") },
			31: func([]proof.Term) proof.Term { return gApp("initMutex") },
			35: func([]proof.Term) proof.Term { return gApp("atomicLoadPtr") },
			36: func([]proof.Term) proof.Term { return gApp("atomicAddPtr") },
		}, s)
	}, c1)
}

var tUseStepInv = false
var tCachedStepSpecs map[int]tStepCtorSpec

func tGetStepSpec(idx int) tStepCtorSpec {
	if tCachedStepSpecs == nil {
		specs := tStepSpecs()
		tCachedStepSpecs = make(map[int]tStepCtorSpec, len(specs))
		for _, sp := range specs {
			tCachedStepSpecs[sp.idx] = sp
		}
	}
	return tCachedStepSpecs[idx]
}

func (e *tEnv) buildStepInv() {
	motTy := tStepMotTy()
	// 1. Define T.Case_<idx> (R : Prog -> Nat -> Cfg -> Cfg -> Prop) : Prop
	seen := map[int]bool{}
	for _, g := range tTenantStepGroups {
		for _, idx := range g.idxs {
			if seen[idx] {
				continue
			}
			seen[idx] = true
			sp := tGetStepSpec(idx)
			ty := tArr(motTy, tProp)
			val := tLam("R", motTy, func(R proof.Term) proof.Term {
				return tPis(sp.binders, func(v func(string) proof.Term) proof.Term {
					prems, concl := sp.build(v)
					_, ca := tUnfold(concl)
					return tArrows(prems, tApps(R, ca[0], ca[1], ca[2], ca[3]))
				})
			})
			e.def(fmt.Sprintf("T.Case_%d", idx), ty, val)
		}
	}
	// 2. Define T.G_<name> p tid c1 c2 : Prop
	for _, g := range tTenantStepGroups {
		if len(g.idxs) == 0 {
			continue
		}
		idxs := g.idxs
		val := tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tPi("R", motTy, func(R proof.Term) proof.Term {
				var cs []proof.Term
				for _, idx := range idxs {
					cs = append(cs, tApp(tC(fmt.Sprintf("T.Case_%d", idx)), R))
				}
				return tArrows(cs, tApps(R, v("p"), v("tid"), v("c1"), v("c2")))
			})
		})
		e.def("T.G_"+g.name, motTy, val)
	}
	// 3. Define T.StepInv with a SINGLE CoreGo.Step.rec!
	mkPick := func(gname string, idxs []int, pickIdx int, vv func(string) proof.Term, ps []proof.Term) proof.Term {
		sp := tGetStepSpec(pickIdx)
		pos := -1
		for i, ix := range idxs {
			if ix == pickIdx {
				pos = i
				break
			}
		}
		if pos < 0 {
			panic("pickIdx not in group")
		}
		return tLam("R", motTy, func(R proof.Term) proof.Term {
			var cs []proof.Term
			for _, ix := range idxs {
				cs = append(cs, tApp(tC(fmt.Sprintf("T.Case_%d", ix)), R))
			}
			return tLamPrems(cs, func(hs []proof.Term) proof.Term {
				var callArgs []proof.Term
				for _, b := range sp.binders {
					callArgs = append(callArgs, vv(b.n))
				}
				callArgs = append(callArgs, ps...)
				return tApps(hs[pos], callArgs...)
			})
		})
	}
	hs := make(map[int]tStepMinorHandler, len(seen))
	for _, g := range tTenantStepGroups {
		gCopy := g
		for _, idx := range g.idxs {
			if idx == 5 || idx == 6 {
				continue
			}
			idxCopy := idx
			hs[idxCopy] = func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
				return mkPick(gCopy.name, gCopy.idxs, idxCopy, vv, ps)
			}
		}
	}
	// Special case: ctors 5 & 6 depend on rhs tag (8 selector, 9 index, else assign_loc)
	for _, aIdx := range []int{5, 6} {
		idxCopy := aIdx
		hs[idxCopy] = func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
			sp := tGetStepSpec(idxCopy)
			_, concl := sp.build(vv)
			_, ca := tUnfold(concl)
			return tExprCases(vv("rhs"),
				func(rx proof.Term) proof.Term {
					return tExprMatchProp(tApps(tC("T.G_assign_loc"), ca[0], ca[1], ca[2], ca[3]), map[int]func([]proof.Term, []proof.Term) proof.Term{
						8: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_sel"), ca[0], ca[1], ca[2], ca[3]) },
						9: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_idx"), ca[0], ca[1], ca[2], ca[3]) },
					}, rx)
				},
				func(eIdx int, _ proof.Term, _ []proof.Term) proof.Term {
					switch eIdx {
					case 8:
						return mkPick("assign_sel", []int{5, 6, 73, 74, 75}, idxCopy, vv, ps)
					case 9:
						return mkPick("assign_idx", []int{5, 6, 80, 81, 82, 83}, idxCopy, vv, ps)
					default:
						return mkPick("assign_loc", []int{5, 6}, idxCopy, vv, ps)
					}
				})
		}
	}
	// Wait: for ctors 5 & 6, `ca[2]` uses `vv("rhs")`, so build motive using `rx` directly!
	for _, aIdx := range []int{5, 6} {
		idxCopy := aIdx
		hs[idxCopy] = func(vv func(string) proof.Term, ps, _ []proof.Term) proof.Term {
			sp := tGetStepSpec(idxCopy)
			mkLHS := func(rx proof.Term) (proof.Term, proof.Term, proof.Term, proof.Term) {
				if idxCopy == 5 {
					c1 := mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), vv("id"), vv("ty")), rx),
						mkLoc(vv("lh"), vv("ds"), vv("pan"), vv("vc"), vv("fs")),
						mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps"), vv("na"), vv("obs")))
					c2 := mkRunCfg(tC("CoreGo.Stmt.skip"),
						mkLoc(vv("lh'"), vv("ds"), vv("pan"), vv("vc'"), vv("fs")),
						mkG(vv("gh"), vv("ms"), vv("cs"), vv("av"), vv("ps'"), vv("na"), vv("obs")))
					return vv("p"), vv("tid"), c1, c2
				}
				c1 := mkRunCfg(tApps(tC("CoreGo.Stmt.assign"), tApps(tC("CoreGo.Expr.ident"), vv("id"), vv("ty")), rx), vv("l"), vv("g"))
				return vv("p"), vv("tid"), c1, tC("CoreGo.Config.ub")
			}
			vvWith := func(rx proof.Term) func(string) proof.Term {
				return func(n string) proof.Term {
					if n == "rhs" {
						return rx
					}
					return vv(n)
				}
			}
			pickFor := func(gname string, idxs []int, rx proof.Term, psArr []proof.Term) proof.Term {
				pos := 0
				for i, ix := range idxs {
					if ix == idxCopy {
						pos = i
					}
				}
				return tLam("R", motTy, func(R proof.Term) proof.Term {
					var cs []proof.Term
					for _, ix := range idxs {
						cs = append(cs, tApp(tC(fmt.Sprintf("T.Case_%d", ix)), R))
					}
					return tLamPrems(cs, func(hsArr []proof.Term) proof.Term {
						var callArgs []proof.Term
						w := vvWith(rx)
						for _, b := range sp.binders {
							callArgs = append(callArgs, w(b.n))
						}
						callArgs = append(callArgs, psArr...)
						return tApps(hsArr[pos], callArgs...)
					})
				})
			}
			mkPrem0 := func(rx proof.Term) proof.Term {
				psL, _ := sp.build(vvWith(rx))
				return psL[0]
			}
			mkPrem1 := func(rx proof.Term) proof.Term {
				psL, _ := sp.build(vvWith(rx))
				return psL[1]
			}
			mkPrem2 := func(rx proof.Term) proof.Term {
				psL, _ := sp.build(vvWith(rx))
				return psL[2]
			}
			mkPrem3 := func(rx proof.Term) proof.Term {
				psL, _ := sp.build(vvWith(rx))
				return psL[3]
			}
			if idxCopy == 5 {
				return tApps(tExprCases(vv("rhs"),
					func(rx proof.Term) proof.Term {
						p0, t0, c1, c2 := mkLHS(rx)
						res := tExprMatchProp(tApps(tC("T.G_assign_loc"), p0, t0, c1, c2), map[int]func([]proof.Term, []proof.Term) proof.Term{
							2: func(_, _ []proof.Term) proof.Term { return tTrue() },
					11: func(_, _ []proof.Term) proof.Term { return tTrue() },
					13: func(_, _ []proof.Term) proof.Term { return tTrue() },
					14: func(_, _ []proof.Term) proof.Term { return tTrue() },
							8: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_sel"), p0, t0, c1, c2) },
							9: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_idx"), p0, t0, c1, c2) },
						}, rx)
						return tArrows([]proof.Term{mkPrem0(rx), mkPrem1(rx), mkPrem2(rx), mkPrem3(rx)}, res)
					},
					func(eIdx int, eExpr proof.Term, _ []proof.Term) proof.Term {
						return tLamPrems([]proof.Term{mkPrem0(eExpr), mkPrem1(eExpr), mkPrem2(eExpr), mkPrem3(eExpr)}, func(pa []proof.Term) proof.Term {
							switch eIdx {
							case 2, 11, 13, 14:
								return tTrueIntro()
							case 8:
								return pickFor("assign_sel", []int{5, 6, 73, 74, 75}, eExpr, pa)
							case 9:
								return pickFor("assign_idx", []int{5, 6, 80, 81, 82, 83}, eExpr, pa)
							default:
								return pickFor("assign_loc", []int{5, 6}, eExpr, pa)
							}
						})
					}), ps[0], ps[1], ps[2], ps[3])
			}
			return tApp(tExprCases(vv("rhs"),
				func(rx proof.Term) proof.Term {
					p0, t0, c1, c2 := mkLHS(rx)
					res := tExprMatchProp(tApps(tC("T.G_assign_loc"), p0, t0, c1, c2), map[int]func([]proof.Term, []proof.Term) proof.Term{
						2: func(_, _ []proof.Term) proof.Term { return tTrue() },
					11: func(_, _ []proof.Term) proof.Term { return tTrue() },
					13: func(_, _ []proof.Term) proof.Term { return tTrue() },
					14: func(_, _ []proof.Term) proof.Term { return tTrue() },
						8: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_sel"), p0, t0, c1, c2) },
						9: func(_, _ []proof.Term) proof.Term { return tApps(tC("T.G_assign_idx"), p0, t0, c1, c2) },
					}, rx)
					return tArr(mkPrem0(rx), res)
				},
				func(eIdx int, eExpr proof.Term, _ []proof.Term) proof.Term {
					return tLam("hp0", mkPrem0(eExpr), func(hp0 proof.Term) proof.Term {
						switch eIdx {
						case 2, 11, 13, 14:
							return tTrueIntro()
						case 8:
							return pickFor("assign_sel", []int{5, 6, 73, 74, 75}, eExpr, []proof.Term{hp0})
						case 9:
							return pickFor("assign_idx", []int{5, 6, 80, 81, 82, 83}, eExpr, []proof.Term{hp0})
						default:
							return pickFor("assign_loc", []int{5, 6}, eExpr, []proof.Term{hp0})
						}
					})
				}), ps[0])
		}
	}
	stepRes := e.def("T.StepRes", motTy,
		tLams([]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}}, func(v func(string) proof.Term) proof.Term {
			return tBuildStepRes(v("p"), v("tid"), v("c1"), v("c2"))
		}))
	mot := tLam("p", progTy(), func(p proof.Term) proof.Term {
		return tLam("tid", natTy(), func(tid proof.Term) proof.Term {
			return tLam("c1", cfgTy(), func(c1 proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2 proof.Term) proof.Term {
					return tLam("_", mkStep(p, tid, c1, c2), func(proof.Term) proof.Term {
						return tApps(stepRes, p, tid, c1, c2)
					})
				})
			})
		})
	})
	// Factor each non-trivial minor premise into its own DeclDef (independent 250k reduction budget!)
	// Note: we wrap hs[k] so tStepRecRaw emits `T.sm_<k>` directly!
	specs := tStepSpecs()
	minorDefs := make([]proof.Term, len(specs))
	for si, sp := range specs {
		idx := sp.idx
		binders := sp.binders
		build := sp.build
		recPrems := sp.recPrems
		// Build exact minor Pi type matching CoreGo.Step.rec
		minorTy := tPis(binders, func(v func(string) proof.Term) proof.Term {
			prems, concl := build(v)
			_, ca := tUnfold(concl)
			var ihTys []proof.Term
			for _, rp := range recPrems {
				_, pa := tUnfold(prems[rp])
				ihTys = append(ihTys, tApps(stepRes, pa[0], pa[1], pa[2], pa[3]))
			}
			return tArrows(append(prems, ihTys...), tApps(stepRes, ca[0], ca[1], ca[2], ca[3]))
		})
		minorVal := tLams(binders, func(v func(string) proof.Term) proof.Term {
			prems, _ := build(v)
			return tLamPrems(prems, func(pVars []proof.Term) proof.Term {
				var ihTys []proof.Term
				for _, rp := range recPrems {
					_, pa := tUnfold(prems[rp])
					ihTys = append(ihTys, tApps(stepRes, pa[0], pa[1], pa[2], pa[3]))
				}
				return tLamPrems(ihTys, func(ihVars []proof.Term) proof.Term {
					if h, ok := hs[idx]; ok {
						return h(v, pVars, ihVars)
					}
					return tTrueIntro()
				})
			})
		})
		if _, ok := hs[idx]; ok {
			minorDefs[si] = e.def(fmt.Sprintf("T.sm_%d", idx), minorTy, minorVal)
		} else {
			minorDefs[si] = minorVal
		}
	}
	e.defInv("T.StepInv",
		[]tBnd{{"p", progTy()}, {"tid", natTy()}, {"c1", cfgTy()}, {"c2", cfgTy()}},
		func(v func(string) proof.Term) []proof.Term { return []proof.Term{mkStep(v("p"), v("tid"), v("c1"), v("c2"))} },
		func(v func(string) proof.Term) proof.Term { return tApps(stepRes, v("p"), v("tid"), v("c1"), v("c2")) },
		func(v func(string) proof.Term, h []proof.Term) proof.Term {
			args := make([]proof.Term, 0, len(minorDefs)+6)
			args = append(args, mot)
			args = append(args, minorDefs...)
			args = append(args, v("p"), v("tid"), v("c1"), v("c2"), h[0])
			return tApps(tC("CoreGo.Step.rec"), args...)
		})
	tUseStepInv = true
}

func tStepInvDispatch(motive proof.Term, handlers map[int]tStepMinorHandler, p, tid, c1, c2, hStep proof.Term) proof.Term {
	// Convert 5-arg motive `fun p tid c1 c2 _ => ...` to 4-arg motive `R` for T.StepInv!
	mot4 := tLam("p", progTy(), func(pA proof.Term) proof.Term {
		return tLam("tid", natTy(), func(tidA proof.Term) proof.Term {
			return tLam("c1", cfgTy(), func(c1A proof.Term) proof.Term {
				return tLam("c2", cfgTy(), func(c2A proof.Term) proof.Term {
					return tApps(motive, pA, tidA, c1A, c2A, tTrueIntro())
				})
			})
		})
	})
	// Actually `tStepMotStmt` ignores its 5th arg, wait: its 5th arg has type `Step p tid c1 c2`, not `True`!
	// So peel the outer 5 lambdas cleanly when calling tStepInv!
	_ = mot4
	gname := tClassifyStepC1(c1)
	if gname == "" {
		return tStepRecRaw(motive, handlers, p, tid, c1, c2, hStep)
	}
	inv := tApps(tC("T.StepInv"), p, tid, c1, c2, hStep)
	if gname == "skip" {
		return tFalseRec(tApps(motive, p, tid, c1, c2, hStep), inv)
	}
	g := tGroupByName(gname)
	// Strip the 5th dummy binder from motive by replacing it with `p, tid, c1, c2 -> body`!
	motBody := func(pA, tidA, c1A, c2A proof.Term) proof.Term {
		return tCfgMatchRunProp(tTrue(), func(s, l, g0 proof.Term) proof.Term {
			return tTrue()
		}, c1A)
	}
	_ = motBody
	// Even cleaner: build exact 4-arg motive directly from the `motive` lambda AST (replacing `_ : Step ...` with nothing)!
	m4 := tStripStepArg(motive)
	args := []proof.Term{m4}
	for _, idx := range g.idxs {
		sp := tGetStepSpec(idx)
		minor := tLams(sp.binders, func(v func(string) proof.Term) proof.Term {
			prems, _ := sp.build(v)
			return tLamPrems(prems, func(ps []proof.Term) proof.Term {
				if h, ok := handlers[idx]; ok {
					return h(v, ps, nil)
				}
				return tTrueIntro()
			})
		})
		args = append(args, minor)
	}
	return tApps(inv, args...)
}

func tStripStepArg(mot proof.Term) proof.Term {
	// mot is fun p => fun tid => fun c1 => fun c2 => fun _ => body (body does not reference db 0!)
	b1 := mot.Body
	b2 := b1.Body
	b3 := b2.Body
	b4 := b3.Body
	body := tShiftDown(*b4.Body, 0)
	return proof.Term{Kind: "lam", Name: mot.Name, Type: mot.Type, Body: &proof.Term{
		Kind: "lam", Name: b1.Name, Type: b1.Type, Body: &proof.Term{
			Kind: "lam", Name: b2.Name, Type: b2.Type, Body: &proof.Term{
				Kind: "lam", Name: b3.Name, Type: b3.Type, Body: &body,
			},
		},
	}}
}

func tShiftDown(t proof.Term, cutoff int) proof.Term {
	switch t.Kind {
	case "var":
		idx := *t.Index
		if idx > cutoff {
			n := idx - 1
			return proof.Term{Kind: "var", Index: &n}
		}
		if idx == cutoff {
			panic("tStripStepArg: motive references Step proof variable!")
		}
		return t
	case "app":
		f := tShiftDown(*t.Fn, cutoff)
		a := tShiftDown(*t.Arg, cutoff)
		return proof.Term{Kind: "app", Fn: &f, Arg: &a}
	case "lam":
		ty := tShiftDown(*t.Type, cutoff)
		b := tShiftDown(*t.Body, cutoff+1)
		return proof.Term{Kind: "lam", Name: t.Name, Type: &ty, Body: &b}
	case "pi":
		ty := tShiftDown(*t.Type, cutoff)
		b := tShiftDown(*t.Body, cutoff+1)
		return proof.Term{Kind: "pi", Name: t.Name, Type: &ty, Body: &b}
	case "let":
		ty := tShiftDown(*t.Type, cutoff)
		v := tShiftDown(*t.Val, cutoff)
		b := tShiftDown(*t.Body, cutoff+1)
		return proof.Term{Kind: "let", Name: t.Name, Type: &ty, Val: &v, Body: &b}
	default:
		return t
	}
}
