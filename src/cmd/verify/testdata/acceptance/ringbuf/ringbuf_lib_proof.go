//go:build verify

package ringbuf

import (
	"encoding/json"
	"fmt"
	"slices"

	"github.com/mtaufen/go-verify/proof"
)

// =========================================================================
// DTT Term & Certificate Helpers
// =========================================================================

type tEnv struct {
	b    *proof.Builder
	defs map[string]proof.Term
}

func tStructKey(t proof.Term, b *[]byte) {
	*b = append(*b, t.Kind...)
	switch t.Kind {
	case "const":
		*b = append(*b, ':')
		*b = append(*b, t.Name...)
		for _, lv := range t.Levels {
			*b = append(*b, '#')
			*b = append(*b, fmt.Sprint(lv)...)
		}
	case "var":
		*b = append(*b, ':')
		*b = append(*b, fmt.Sprintf("%d", t.Index)...)
	case "app":
		*b = append(*b, '(')
		if t.Fn != nil { tStructKey(*t.Fn, b) }
		*b = append(*b, ' ')
		if t.Arg != nil { tStructKey(*t.Arg, b) }
		*b = append(*b, ')')
	case "lam", "pi":
		*b = append(*b, '[')
		if t.Type != nil { tStructKey(*t.Type, b) }
		*b = append(*b, ';')
		if t.Body != nil { tStructKey(*t.Body, b) }
		*b = append(*b, ']')
	case "let":
		*b = append(*b, '{')
		if t.Type != nil { tStructKey(*t.Type, b) }
		*b = append(*b, ';')
		if t.Val != nil { tStructKey(*t.Val, b) }
		*b = append(*b, ';')
		if t.Body != nil { tStructKey(*t.Body, b) }
		*b = append(*b, '}')
	case "sort":
		*b = append(*b, '@')
		*b = append(*b, fmt.Sprint(t.Level)...)
	}
}

var (
	tGroundCache = map[string]proof.Term{}
	tGroundCnt   = map[string]int{}
	tInGround    bool
)

func (e *tEnv) groundDef(prefix string, ty, val proof.Term) proof.Term {
	var kb []byte
	tStructKey(val, &kb)
	k := prefix + "|" + string(kb)
	if c, ok := tGroundCache[k]; ok {
		return c
	}
	tGroundCnt[prefix]++
	nm := fmt.Sprintf("G.%s_%d", prefix, tGroundCnt[prefix])
	prev := tInGround
	tInGround = true
	t, v := ty, val
	e.b.AddDecl(proof.Decl{Kind: proof.DeclDef, Name: nm, Type: &t, Val: &v})
	tInGround = prev
	c := proof.Const(nm)
	tGroundCache[k] = c
	return c
}

func (e *tEnv) internGround(t proof.Term) proof.Term {
	if tInGround {
		return t
	}
	var rec func(x proof.Term) (proof.Term, bool)
	rec = func(x proof.Term) (proof.Term, bool) {
		switch x.Kind {
		case "var":
			return x, false
		case "const", "sort":
			return x, true
		case "lam":
			nt, ct := rec(*x.Type)
			nb, cb := rec(*x.Body)
			return proof.Lam(x.Name, nt, nb), ct && cb
		case "pi":
			nt, ct := rec(*x.Type)
			nb, cb := rec(*x.Body)
			return proof.Pi(x.Name, nt, nb), ct && cb
		case "let":
			nt, ct := rec(*x.Type)
			nv, cv := rec(*x.Val)
			nb, cb := rec(*x.Body)
			return proof.Let(x.Name, nt, nv, nb), ct && cv && cb
		case "app":
			// Special fast check: raw Nat literal >= 2 -> G.n_<n>
			if n, ok := tDecodeNat(x); ok {
				if n >= 2 {
					return e.groundDef("n", proof.Const("Nat"), x), true
				}
				return x, true
			}
			// Check head constant BEFORE recursing into children for BitVec so we don't alias bits!
			hd, as := tUnfold(x)
			if hd.Kind == "const" && hd.Name == "CoreGo.BitVec.mk" && len(as) == 2 && tIsClosed(x) {
				return e.groundDef("bv", proof.Const("CoreGo.BitVec"), x), true
			}
			nf, cf := rec(*x.Fn)
			na, ca := rec(*x.Arg)
			nx := proof.App(nf, na)
			closed := cf && ca
			if closed && hd.Kind == "const" {
				switch hd.Name {
				case "CoreGo.Type.int", "CoreGo.Type.uint", "CoreGo.Type.ptr", "CoreGo.Type.slice", "CoreGo.Type.chan", "CoreGo.Type.named", "CoreGo.Type.func", "CoreGo.Type.array", "CoreGo.Type.struct", "CoreGo.Type.map":
					if len(as) >= 1 && (hd.Name == "CoreGo.Type.int" && len(as) == 2 || hd.Name == "CoreGo.Type.chan" && len(as) == 2 || hd.Name == "CoreGo.Type.ptr" && len(as) == 1 || hd.Name == "CoreGo.Type.slice" && len(as) == 1 || hd.Name == "CoreGo.Type.named" && len(as) == 1) {
						return e.groundDef("ty", proof.Const("CoreGo.Type"), nx), true
					}
				case "CoreGo.Expr.ident":
					if len(as) == 2 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Expr.lit":
					if len(as) == 1 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Expr.unary":
					if len(as) == 2 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Expr.binary":
					if len(as) == 3 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Expr.makeChan":
					if len(as) == 2 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Expr.recv":
					if len(as) == 1 { return e.groundDef("ex", proof.Const("CoreGo.Expr"), nx), true }
				case "CoreGo.Val.int":
					if len(as) == 2 { return e.groundDef("vl", proof.Const("CoreGo.Val"), nx), true }
				case "CoreGo.Val.bool":
					if len(as) == 1 { return e.groundDef("vl", proof.Const("CoreGo.Val"), nx), true }
				case "CoreGo.Stmt.decl":
					if len(as) == 3 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.assign":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.seq":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.if":
					if len(as) == 3 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.for":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.forRun":
					if len(as) == 3 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.call":
					if len(as) == 3 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.callRun":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.return":
					if len(as) == 1 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.returnRun":
					if len(as) == 1 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.assert":
					if len(as) == 1 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.go":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.send":
					if len(as) == 2 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.close":
					if len(as) == 1 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.Stmt.recvOk":
					if len(as) == 3 { return e.groundDef("st", proof.Const("CoreGo.Stmt"), nx), true }
				case "CoreGo.CallFrame.mk":
					if len(as) == 4 { return e.groundDef("fr", proof.Const("CoreGo.CallFrame"), nx), true }
				case "Prod.mk":
					if len(as) == 4 && as[0].Kind == "const" && as[0].Name == "Nat" && as[1].Kind == "const" && as[1].Name == "CoreGo.Val" {
						return e.groundDef("kv", proof.Apps(proof.Const("Prod"), proof.Const("Nat"), proof.Const("CoreGo.Val")), nx), true
					}
				case "List.cons":
					if len(as) == 3 {
						ahd, aas := tUnfold(as[0])
						if ahd.Kind == "const" && ahd.Name == "Prod" && len(aas) == 2 && aas[0].Kind == "const" && aas[0].Name == "Nat" && aas[1].Kind == "const" && aas[1].Name == "CoreGo.Val" {
							return e.groundDef("hp", proof.App(proof.Const("List", proof.LevelZero()), as[0]), nx), true
						}
					}
				}
			}
			if tFoldShortFn != nil {
				nx = tFoldShortFn(nx)
			}
			return nx, closed
		default:
			return x, true
		}
	}
	r, _ := rec(t)
	if tFoldShortFn != nil {
		r = tFoldShortFn(r)
	}
	return r
}

var tFoldShortFn func(proof.Term) proof.Term

func (e *tEnv) def(name string, ty, val proof.Term) proof.Term {
	if e.defs == nil {
		e.defs = make(map[string]proof.Term)
	}
	t, v := e.internGround(ty), e.internGround(val)
	if !tInGround && tFoldShortFn != nil {
		v = tShareLets(v)
	}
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
var tUseTinyLogic bool

func initTinyLogic(e *tEnv) {
	prev := tUseTinyLogic
	tUseTinyLogic = false
	e.def("L.andL",
		tPi("a", tProp, func(a proof.Term) proof.Term {
			return tPi("b", tProp, func(b proof.Term) proof.Term {
				return tArr(tAnd(a, b), a)
			})
		}),
		tLam("a", tProp, func(a proof.Term) proof.Term {
			return tLam("b", tProp, func(b proof.Term) proof.Term {
				return tLam("h", tAnd(a, b), func(h proof.Term) proof.Term { return tAndL(a, b, h) })
			})
		}))
	e.def("L.andR",
		tPi("a", tProp, func(a proof.Term) proof.Term {
			return tPi("b", tProp, func(b proof.Term) proof.Term {
				return tArr(tAnd(a, b), b)
			})
		}),
		tLam("a", tProp, func(a proof.Term) proof.Term {
			return tLam("b", tProp, func(b proof.Term) proof.Term {
				return tLam("h", tAnd(a, b), func(h proof.Term) proof.Term { return tAndR(a, b, h) })
			})
		}))
	e.def("L.orRec",
		tPi("a", tProp, func(a proof.Term) proof.Term {
			return tPi("b", tProp, func(b proof.Term) proof.Term {
				return tPi("c", tProp, func(c proof.Term) proof.Term {
					return tArr(tArr(a, c), tArr(tArr(b, c), tArr(tOr(a, b), c)))
				})
			})
		}),
		tLam("a", tProp, func(a proof.Term) proof.Term {
			return tLam("b", tProp, func(b proof.Term) proof.Term {
				return tLam("c", tProp, func(c proof.Term) proof.Term {
					return tLam("fl", tArr(a, c), func(fl proof.Term) proof.Term {
						return tLam("fr", tArr(b, c), func(fr proof.Term) proof.Term {
							return tLam("h", tOr(a, b), func(h proof.Term) proof.Term { return tOrRec(a, b, c, fl, fr, h) })
						})
					})
				})
			})
		}))
	e.def("L.falseRec",
		tPi("c", tProp, func(c proof.Term) proof.Term { return tArr(tFalse(), c) }),
		tLam("c", tProp, func(c proof.Term) proof.Term {
			return tLam("h", tFalse(), func(h proof.Term) proof.Term { return tFalseRec(c, h) })
		}))
	e.def("L.exRec",
		tPi("T", tType, func(T proof.Term) proof.Term {
			return tPi("P", tArr(T, tProp), func(P proof.Term) proof.Term {
				return tPi("c", tProp, func(c proof.Term) proof.Term {
					return tArr(tPi("x", T, func(x proof.Term) proof.Term { return tArr(tApp(P, x), c) }), tArr(tEx(T, P), c))
				})
			})
		}),
		tLam("T", tType, func(T proof.Term) proof.Term {
			return tLam("P", tArr(T, tProp), func(P proof.Term) proof.Term {
				return tLam("c", tProp, func(c proof.Term) proof.Term {
					return tLam("fn", tPi("x", T, func(x proof.Term) proof.Term { return tArr(tApp(P, x), c) }), func(fn proof.Term) proof.Term {
						return tLam("h", tEx(T, P), func(h proof.Term) proof.Term { return tExRec(T, P, c, fn, h) })
					})
				})
			})
		}))
	e.def("L.eqSymm",
		tPi("T", tType, func(T proof.Term) proof.Term {
			return tPi("a", T, func(a proof.Term) proof.Term {
				return tPi("b", T, func(b proof.Term) proof.Term { return tArr(tEq(T, a, b), tEq(T, b, a)) })
			})
		}),
		tLam("T", tType, func(T proof.Term) proof.Term {
			return tLam("a", T, func(a proof.Term) proof.Term {
				return tLam("b", T, func(b proof.Term) proof.Term {
					return tLam("h", tEq(T, a, b), func(h proof.Term) proof.Term { return tEqSymm(T, a, b, h) })
				})
			})
		}))
	e.def("L.eqTrans",
		tPi("T", tType, func(T proof.Term) proof.Term {
			return tPi("a", T, func(a proof.Term) proof.Term {
				return tPi("b", T, func(b proof.Term) proof.Term {
					return tPi("c", T, func(c proof.Term) proof.Term {
						return tArr(tEq(T, a, b), tArr(tEq(T, b, c), tEq(T, a, c)))
					})
				})
			})
		}),
		tLam("T", tType, func(T proof.Term) proof.Term {
			return tLam("a", T, func(a proof.Term) proof.Term {
				return tLam("b", T, func(b proof.Term) proof.Term {
					return tLam("c", T, func(c proof.Term) proof.Term {
						return tLam("h1", tEq(T, a, b), func(h1 proof.Term) proof.Term {
							return tLam("h2", tEq(T, b, c), func(h2 proof.Term) proof.Term { return tEqTrans(T, a, b, c, h1, h2) })
						})
					})
				})
			})
		}))
	e.def("L.cong",
		tPi("A", tType, func(A proof.Term) proof.Term {
			return tPi("B", tType, func(B proof.Term) proof.Term {
				return tPi("f", tArr(A, B), func(f proof.Term) proof.Term {
					return tPi("a", A, func(a proof.Term) proof.Term {
						return tPi("b", A, func(b proof.Term) proof.Term {
							return tArr(tEq(A, a, b), tEq(B, tApp(f, a), tApp(f, b)))
						})
					})
				})
			})
		}),
		tLam("A", tType, func(A proof.Term) proof.Term {
			return tLam("B", tType, func(B proof.Term) proof.Term {
				return tLam("f", tArr(A, B), func(f proof.Term) proof.Term {
					return tLam("a", A, func(a proof.Term) proof.Term {
						return tLam("b", A, func(b proof.Term) proof.Term {
							return tLam("h", tEq(A, a, b), func(h proof.Term) proof.Term { return tCong(A, B, f, a, b, h) })
						})
					})
				})
			})
		}))
	e.def("L.eqSubst",
		tPi("T", tType, func(T proof.Term) proof.Term {
			return tPi("a", T, func(a proof.Term) proof.Term {
				return tPi("b", T, func(b proof.Term) proof.Term {
					return tPi("P", tArr(T, tProp), func(P proof.Term) proof.Term {
						return tArr(tApp(P, a), tArr(tEq(T, a, b), tApp(P, b)))
					})
				})
			})
		}),
		tLam("T", tType, func(T proof.Term) proof.Term {
			return tLam("a", T, func(a proof.Term) proof.Term {
				return tLam("b", T, func(b proof.Term) proof.Term {
					return tLam("P", tArr(T, tProp), func(P proof.Term) proof.Term {
						return tLam("pa", tApp(P, a), func(pa proof.Term) proof.Term {
							return tLam("h", tEq(T, a, b), func(h proof.Term) proof.Term {
								return tEqSubst(T, a, b, func(x proof.Term) proof.Term { return tApp(P, x) }, pa, h)
							})
						})
					})
				})
			})
		}))
	_ = prev
	tUseTinyLogic = true
}

func tAndL(a, b, h proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.andL"), a, b, h)
	}
	return tApps(tC("And.rec", tL0), a, b,
		tLam("_", tAnd(a, b), func(proof.Term) proof.Term { return a }),
		tLam("x", a, func(x proof.Term) proof.Term {
			return tLam("_", b, func(proof.Term) proof.Term { return x })
		}), h)
}
func tAndR(a, b, h proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.andR"), a, b, h)
	}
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
	if tUseTinyLogic {
		return tApps(tC("L.orRec"), a, b, c, fl, fr, h)
	}
	return tApps(tC("Or.rec"), a, b, tLam("_", tOr(a, b), func(proof.Term) proof.Term { return c }), fl, fr, h)
}
func tFalseRec(c, h proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.falseRec"), c, h)
	}
	return tApps(tC("False.rec", tL0), tLam("_", tFalse(), func(proof.Term) proof.Term { return c }), h)
}
func tEx(ty, pred proof.Term) proof.Term { return tApps(tC("Exists", tL1), ty, pred) }
func tExI(ty, pred, w, hw proof.Term) proof.Term {
	return tApps(tC("Exists.intro", tL1), ty, pred, w, hw)
}
func tExRec(ty, pred, c, fn, h proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.exRec"), ty, pred, c, fn, h)
	}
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
	if tUseTinyLogic {
		return tApps(tC("L.eqSymm"), ty, a, b, h)
	}
	return tEqRec(ty, a, tLam("x", ty, func(x proof.Term) proof.Term {
		return tLam("_", tEq(ty, a, x), func(proof.Term) proof.Term { return tEq(ty, x, a) })
	}), tRefl(ty, a), b, h)
}
func tEqTrans(ty, a, b, c, hab, hbc proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.eqTrans"), ty, a, b, c, hab, hbc)
	}
	return tEqRec(ty, b, tLam("x", ty, func(x proof.Term) proof.Term {
		return tLam("_", tEq(ty, b, x), func(proof.Term) proof.Term { return tEq(ty, a, x) })
	}), hab, c, hbc)
}
func tCong(tyA, tyB, f, a, b, h proof.Term) proof.Term {
	if tUseTinyLogic {
		return tApps(tC("L.cong"), tyA, tyB, f, a, b, h)
	}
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
var tNatAliasVal = map[string]int{}
var tBVAliasVal = map[string]uint64{}

func tDecodeNat(t proof.Term) (int, bool) {
	n := 0
	cur := t
	for {
		if c, ok := tConstName(cur); ok {
			if c == "Nat.zero" {
				return n, true
			}
			if v, ok2 := tNatAliasVal[c]; ok2 {
				return n + v, true
			}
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
	if c, ok := tConstName(t); ok {
		if v, ok2 := tBVAliasVal[c]; ok2 {
			return v, true
		}
	}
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
	if tUseTinyLogic {
		return tApps(tC("L.eqSubst"), ty, a, b, tLam("x", ty, pred), pa, hab)
	}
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

func tStmtCasesLevel(lvl proof.Level, s proof.Term, motFn func(x proof.Term) proof.Term, brFn func(idx int, sExpr proof.Term, args []proof.Term) proof.Term, args ...proof.Term) proof.Term {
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
	return tApps(tC("CoreGo.Stmt.rec", lvl), recArgs...)
}

func tStmtCases(s proof.Term, motFn func(x proof.Term) proof.Term, brFn func(idx int, sExpr proof.Term, args []proof.Term) proof.Term, args ...proof.Term) proof.Term {
	return tStmtCasesLevel(tL0, s, motFn, brFn, args...)
}

func tStmtCasesType(s proof.Term, motFn func(x proof.Term) proof.Term, brFn func(idx int, sExpr proof.Term, args []proof.Term) proof.Term, args ...proof.Term) proof.Term {
	return tStmtCasesLevel(tL1, s, motFn, brFn, args...)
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
	{"makeChan", nil},
	{"for_none", []int{17}},
	{"send", []int{32, 33}},
	{"recvOk", []int{97, 98}},
	{"recv", nil},
	{"close", []int{36, 37}},
	{"branch", nil},
	{"go", nil},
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
		} else if onm == "Option.none" {
			return "for_none"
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
	case "CoreGo.Stmt.send":
		return "send"
	case "CoreGo.Stmt.recvOk":
		return "recvOk"
	case "CoreGo.Stmt.close":
		return "close"
	case "CoreGo.Stmt.branch":
		return "branch"
	case "CoreGo.Stmt.go":
		return "go"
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
					gApp("for_none"),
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
			10: func([]proof.Term) proof.Term { return gApp("send") },
			11: func([]proof.Term) proof.Term { return gApp("close") },
			12: func([]proof.Term) proof.Term { return tFalse() },
			23: func([]proof.Term) proof.Term { return tFalse() },
			29: func([]proof.Term) proof.Term { return gApp("recvOk") },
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
	g := tGroupByName(gname)
	if len(g.idxs) == 0 {
		return tFalseRec(tApps(motive, p, tid, c1, c2, hStep), inv)
	}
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
