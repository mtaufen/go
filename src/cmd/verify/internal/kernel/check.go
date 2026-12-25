// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernel

import (
	"fmt"
	"runtime"
	"strconv"
	"strings"
	"sync"
)

// maxReductionSteps bounds total inference/reduction ticks per typeChecker to
// guard against non-terminating terms while leaving ample headroom for
// multi-step opsem reductions (especially with per-checker WHNF memoization).
// Raised from 100000 to 250000 for the 80-constructor CoreGo.Step inductive
// whose CSL.StepSoundShape elimination takes ~130k ticks linearly.
const maxReductionSteps = 250000

const (
	maxWHNFCacheEntries = 16384
	maxWHNFKeyBytes     = 4096
)

type ctxEntry struct {
	name string
	ty   Term
	val  Term // non-nil for let-bindings
}

type localCtx []ctxEntry

func (c localCtx) push(name string, ty, val Term) localCtx {
	return append(c, ctxEntry{name: name, ty: ty, val: val})
}

func (c localCtx) lookup(idx int) (ctxEntry, error) {
	if idx < 0 || idx >= len(c) {
		return ctxEntry{}, fmt.Errorf("unbound de Bruijn variable #%d (context depth %d)", idx, len(c))
	}
	return c[len(c)-1-idx], nil
}

type typeChecker struct {
	decls         map[string]*declEntry
	allowedLevels map[string]bool
	steps         int
	irrelDepth    int
	whnfCache     map[string]Term
}

func newTypeChecker(decls map[string]*declEntry, allowedLevels map[string]bool) *typeChecker {
	return &typeChecker{
		decls:         decls,
		allowedLevels: allowedLevels,
	}
}

func (tc *typeChecker) tick() error {
	tc.steps++
	if tc.steps > maxReductionSteps {
		return fmt.Errorf("reduction step limit (%d) exceeded", maxReductionSteps)
	}
	return nil
}

func (tc *typeChecker) lookupConst(name string, levels []Level) (*declEntry, Term, error) {
	d, ok := tc.decls[name]
	if !ok {
		return nil, nil, fmt.Errorf("unknown constant %q", name)
	}
	if len(levels) != len(d.levelParams) {
		return nil, nil, fmt.Errorf("constant %s expects %d universe levels, got %d", name, len(d.levelParams), len(levels))
	}
	for _, l := range levels {
		if err := validateLevel(l, tc.allowedLevels); err != nil {
			return nil, nil, fmt.Errorf("constant %s level: %w", name, err)
		}
	}
	return d, substTermLevels(d.ty, d.levelParams, levels), nil
}

// inferType strictly typechecks t under ctx and returns its inferred type.
func (tc *typeChecker) inferType(ctx localCtx, t Term) (Term, error) {
	return tc.inferTypeMode(ctx, t, true)
}

// inferTypeFast infers the type of an already well-typed term without redundant
// definitional equality checks (used inside proof-irrelevance and eta checks).
func (tc *typeChecker) inferTypeFast(ctx localCtx, t Term) (Term, error) {
	return tc.inferTypeMode(ctx, t, false)
}

func (tc *typeChecker) inferTypeMode(ctx localCtx, t Term, check bool) (Term, error) {
	if err := tc.tick(); err != nil {
		return nil, err
	}
	switch t := t.(type) {
	case nil:
		return nil, fmt.Errorf("nil term")
	case SortTerm:
		if err := validateLevel(t.Level, tc.allowedLevels); err != nil {
			return nil, err
		}
		return SortTerm{Level: LevelSucc{Inner: cloneLevel(t.Level)}}, nil
	case VarTerm:
		e, err := ctx.lookup(t.Index)
		if err != nil {
			return nil, err
		}
		return shift(e.ty, t.Index+1, 0), nil
	case ConstTerm:
		_, ty, err := tc.lookupConst(t.Name, t.Levels)
		return ty, err
	case AppTerm:
		fnTy, err := tc.inferTypeMode(ctx, t.Fn, check)
		if err != nil {
			return nil, err
		}
		fnTyW, err := tc.whnf(ctx, fnTy)
		if err != nil {
			return nil, err
		}
		pi, ok := fnTyW.(PiTerm)
		if !ok {
			return nil, fmt.Errorf("application head %s has non-function type %s", t.Fn, fnTyW)
		}
		if check {
			argTy, err := tc.inferTypeMode(ctx, t.Arg, true)
			if err != nil {
				return nil, err
			}
			eq, err := tc.isDefEq(ctx, argTy, pi.Type)
			if err != nil {
				return nil, err
			}
			if !eq {
				return nil, fmt.Errorf("application argument %s has type %s, expected %s", t.Arg, argTy, pi.Type)
			}
		}
		return instantiate(pi.Body, t.Arg), nil
	case LamTerm:
		if check {
			if _, err := tc.ensureSort(ctx, t.Type); err != nil {
				return nil, fmt.Errorf("lambda binder %s type: %w", t.Name, err)
			}
		}
		bodyTy, err := tc.inferTypeMode(ctx.push(t.Name, t.Type, nil), t.Body, check)
		if err != nil {
			return nil, err
		}
		return PiTerm{Name: t.Name, Type: t.Type, Body: bodyTy}, nil
	case PiTerm:
		domLvl, err := tc.ensureSortMode(ctx, t.Type, check)
		if err != nil {
			return nil, fmt.Errorf("pi binder %s domain: %w", t.Name, err)
		}
		codLvl, err := tc.ensureSortMode(ctx.push(t.Name, t.Type, nil), t.Body, check)
		if err != nil {
			return nil, fmt.Errorf("pi binder %s codomain: %w", t.Name, err)
		}
		return SortTerm{Level: normalizeLevel(LevelIMax{Left: domLvl, Right: codLvl})}, nil
	case LetTerm:
		if check {
			if _, err := tc.ensureSort(ctx, t.Type); err != nil {
				return nil, fmt.Errorf("let binder %s type: %w", t.Name, err)
			}
			valTy, err := tc.inferTypeMode(ctx, t.Val, true)
			if err != nil {
				return nil, fmt.Errorf("let binder %s value: %w", t.Name, err)
			}
			eq, err := tc.isDefEq(ctx, valTy, t.Type)
			if err != nil {
				return nil, err
			}
			if !eq {
				return nil, fmt.Errorf("let binder %s value has type %s, expected %s", t.Name, valTy, t.Type)
			}
		}
		bodyTy, err := tc.inferTypeMode(ctx.push(t.Name, t.Type, t.Val), t.Body, check)
		if err != nil {
			return nil, err
		}
		return instantiate(bodyTy, t.Val), nil
	default:
		return nil, fmt.Errorf("unknown term type %T", t)
	}
}

func (tc *typeChecker) ensureSort(ctx localCtx, t Term) (Level, error) {
	return tc.ensureSortMode(ctx, t, true)
}

func (tc *typeChecker) ensureSortMode(ctx localCtx, t Term, check bool) (Level, error) {
	ty, err := tc.inferTypeMode(ctx, t, check)
	if err != nil {
		return nil, err
	}
	w, err := tc.whnf(ctx, ty)
	if err != nil {
		return nil, err
	}
	s, ok := w.(SortTerm)
	if !ok {
		return nil, fmt.Errorf("expected a sort, got %s (type of %s)", w, t)
	}
	return normalizeLevel(s.Level), nil
}

// isPropType reports whether t is a proposition (i.e. has type Sort(0) = Prop).
func (tc *typeChecker) isPropType(ctx localCtx, t Term) (bool, error) {
	lvl, err := tc.ensureSortMode(ctx, t, false)
	if err != nil {
		return false, nil
	}
	return levelIsZero(lvl), nil
}

func writeLenString(b *strings.Builder, s string) bool {
	if b.Len()+len(s)+16 > maxWHNFKeyBytes {
		return false
	}
	b.WriteString(strconv.Itoa(len(s)))
	b.WriteByte(':')
	b.WriteString(s)
	return true
}

func writeLevelKey(b *strings.Builder, l Level) bool {
	if b.Len() > maxWHNFKeyBytes {
		return false
	}
	switch l := l.(type) {
	case nil:
		b.WriteByte('n')
		return true
	case LevelZero:
		b.WriteByte('0')
		return true
	case LevelSucc:
		b.WriteByte('+')
		return writeLevelKey(b, l.Inner)
	case LevelMax:
		b.WriteByte('M')
		return writeLevelKey(b, l.Left) && writeLevelKey(b, l.Right)
	case LevelIMax:
		b.WriteByte('I')
		return writeLevelKey(b, l.Left) && writeLevelKey(b, l.Right)
	case LevelParam:
		b.WriteByte('p')
		return writeLenString(b, l.Name)
	default:
		return false
	}
}

func writeTermKey(b *strings.Builder, t Term, depth int, hasFree *bool) bool {
	if b.Len() > maxWHNFKeyBytes {
		return false
	}
	switch t := t.(type) {
	case nil:
		b.WriteByte('N')
		return true
	case SortTerm:
		b.WriteByte('S')
		return writeLevelKey(b, t.Level)
	case VarTerm:
		if t.Index >= depth {
			*hasFree = true
		}
		b.WriteByte('V')
		b.WriteString(strconv.Itoa(t.Index))
		b.WriteByte(';')
		return true
	case ConstTerm:
		b.WriteByte('C')
		if !writeLenString(b, t.Name) {
			return false
		}
		b.WriteByte('#')
		b.WriteString(strconv.Itoa(len(t.Levels)))
		b.WriteByte(';')
		for _, lv := range t.Levels {
			if !writeLevelKey(b, lv) {
				return false
			}
		}
		return true
	case AppTerm:
		b.WriteByte('A')
		return writeTermKey(b, t.Fn, depth, hasFree) && writeTermKey(b, t.Arg, depth, hasFree)
	case LamTerm:
		b.WriteByte('L')
		return writeLenString(b, t.Name) &&
			writeTermKey(b, t.Type, depth, hasFree) &&
			writeTermKey(b, t.Body, depth+1, hasFree)
	case PiTerm:
		b.WriteByte('P')
		return writeLenString(b, t.Name) &&
			writeTermKey(b, t.Type, depth, hasFree) &&
			writeTermKey(b, t.Body, depth+1, hasFree)
	case LetTerm:
		b.WriteByte('E')
		return writeLenString(b, t.Name) &&
			writeTermKey(b, t.Type, depth, hasFree) &&
			writeTermKey(b, t.Val, depth, hasFree) &&
			writeTermKey(b, t.Body, depth+1, hasFree)
	default:
		return false
	}
}

// whnfCacheKey returns a collision-free cache key for (ctx, t).
// Closed terms receive a context-independent "C:..." key so they can be reused
// across any localCtx. Open terms include the exact let-value bindings from ctx
// under an "O:..." key so distinct let-bindings never collide.
func whnfCacheKey(ctx localCtx, t Term) (string, bool) {
	var termBuf strings.Builder
	var hasFree bool
	if !writeTermKey(&termBuf, t, 0, &hasFree) {
		return "", false
	}
	if !hasFree {
		return "C:" + termBuf.String(), true
	}
	var ctxBuf strings.Builder
	ctxBuf.WriteString("O:")
	ctxBuf.WriteString(strconv.Itoa(len(ctx)))
	ctxBuf.WriteByte('[')
	for _, e := range ctx {
		if ctxBuf.Len()+termBuf.Len() > maxWHNFKeyBytes {
			return "", false
		}
		if e.val == nil {
			ctxBuf.WriteByte('_')
			continue
		}
		ctxBuf.WriteByte('=')
		var dummy bool
		if !writeTermKey(&ctxBuf, e.val, 0, &dummy) {
			return "", false
		}
	}
	ctxBuf.WriteByte(']')
	ctxBuf.WriteString(termBuf.String())
	return ctxBuf.String(), true
}

// whnf reduces t to weak head normal form using β, ι, δ, ζ, and Quot.lift rules.
// Results are memoized strictly on the calling typeChecker instance so
// CheckBatch remains lock-free, deterministic, and race-free.
func (tc *typeChecker) whnf(ctx localCtx, t Term) (Term, error) {
	// Fast exits for immediately normal terms without touching the cache.
	switch c := t.(type) {
	case SortTerm, LamTerm, PiTerm:
		if err := tc.tick(); err != nil {
			return nil, err
		}
		return t, nil
	case VarTerm:
		e, err := ctx.lookup(c.Index)
		if err != nil || e.val == nil {
			if err := tc.tick(); err != nil {
				return nil, err
			}
			return t, nil
		}
	case ConstTerm:
		d, ok := tc.decls[c.Name]
		if !ok || d.kind != entryDef || len(c.Levels) != len(d.levelParams) {
			if err := tc.tick(); err != nil {
				return nil, err
			}
			return t, nil
		}
	}

	key, cacheable := whnfCacheKey(ctx, t)
	if cacheable && tc.whnfCache != nil {
		if cached, ok := tc.whnfCache[key]; ok {
			if err := tc.tick(); err != nil {
				return nil, err
			}
			return cached, nil
		}
	}

	res, err := tc.whnfUncached(ctx, t)
	if err != nil {
		return nil, err
	}
	if cacheable && len(tc.whnfCache) < maxWHNFCacheEntries {
		if tc.whnfCache == nil {
			tc.whnfCache = make(map[string]Term)
		}
		tc.whnfCache[key] = res
	}
	return res, nil
}

func (tc *typeChecker) whnfUncached(ctx localCtx, t Term) (Term, error) {
	cur := t
	for {
		if err := tc.tick(); err != nil {
			return nil, err
		}
		switch c := cur.(type) {
		case SortTerm, LamTerm, PiTerm:
			return cur, nil
		case LetTerm:
			// ζ-reduction.
			cur = instantiate(c.Body, c.Val)
			continue
		case VarTerm:
			e, err := ctx.lookup(c.Index)
			if err != nil || e.val == nil {
				return cur, nil
			}
			// ζ-reduction of let-bound variable.
			cur = shift(e.val, c.Index+1, 0)
			continue
		case ConstTerm:
			d, ok := tc.decls[c.Name]
			if !ok || d.kind != entryDef || len(c.Levels) != len(d.levelParams) {
				return cur, nil
			}
			// δ-reduction.
			cur = substTermLevels(d.val, d.levelParams, c.Levels)
			continue
		case AppTerm:
			head, args := appSpine(cur)
			switch h := head.(type) {
			case LamTerm:
				// β-reduction.
				cur = mkApps(instantiate(h.Body, args[0]), args[1:])
				continue
			case LetTerm:
				// ζ-reduction in head position.
				cur = mkApps(instantiate(h.Body, h.Val), args)
				continue
			case VarTerm:
				e, err := ctx.lookup(h.Index)
				if err != nil || e.val == nil {
					return cur, nil
				}
				cur = mkApps(shift(e.val, h.Index+1, 0), args)
				continue
			case ConstTerm:
				d, ok := tc.decls[h.Name]
				if !ok || len(h.Levels) != len(d.levelParams) {
					return cur, nil
				}
				switch d.kind {
				case entryDef:
					// δ-reduction in head position.
					cur = mkApps(substTermLevels(d.val, d.levelParams, h.Levels), args)
					continue
				case entryQuotPrim:
					// Quot.lift α r β f h (Quot.mk α' r' a) ~> f a
					if h.Name == "Quot.lift" && len(args) >= 6 {
						q, err := tc.whnf(ctx, args[5])
						if err != nil {
							return nil, err
						}
						qHead, qArgs := appSpine(q)
						if qc, ok := qHead.(ConstTerm); ok && qc.Name == "Quot.mk" && len(qArgs) == 3 {
							cur = mkApps(AppTerm{Fn: args[3], Arg: qArgs[2]}, args[6:])
							continue
						}
					}
					return cur, nil
				case entryRec:
					next, reduced, err := tc.reduceRec(ctx, d, h.Levels, args)
					if err != nil {
						return nil, err
					}
					if reduced {
						cur = next
						continue
					}
					return cur, nil
				default:
					return cur, nil
				}
			default:
				headW, err := tc.whnf(ctx, head)
				if err != nil {
					return nil, err
				}
				if alphaEq(headW, head) {
					return cur, nil
				}
				cur = mkApps(headW, args)
				continue
			}
		default:
			return cur, nil
		}
	}
}

func (tc *typeChecker) reduceRec(ctx localCtx, d *declEntry, recLevels []Level, args []Term) (Term, bool, error) {
	ri := d.rec
	if ri == nil {
		return nil, false, nil
	}
	majorIdx := ri.numParams + 1 + ri.numCtors + ri.numIndices
	if len(args) <= majorIdx {
		return nil, false, nil
	}
	major, err := tc.whnf(ctx, args[majorIdx])
	if err != nil {
		return nil, false, err
	}
	mHead, mArgs := appSpine(major)
	mc, ok := mHead.(ConstTerm)
	if !ok {
		return nil, false, nil
	}
	ruleIdx := -1
	for i := range ri.ctorRules {
		if ri.ctorRules[i].name == mc.Name {
			ruleIdx = i
			break
		}
	}
	if ruleIdx < 0 {
		return nil, false, nil
	}
	rule := ri.ctorRules[ruleIdx]
	if len(mArgs) != ri.numParams+rule.numFields {
		return nil, false, nil
	}

	params := args[:ri.numParams]
	motive := args[ri.numParams]
	minors := args[ri.numParams+1 : ri.numParams+1+ri.numCtors]
	ctorFields := mArgs[ri.numParams:]
	extra := args[majorIdx+1:]

	res := minors[ruleIdx]
	for _, f := range ctorFields {
		res = AppTerm{Fn: res, Arg: f}
	}

	// Build induction hypotheses for each recursive field.
	indLevelArgs := recLevels[:len(ri.indLevelParams)]
	ctorEnv := make([]Term, 0, ri.numParams+rule.numFields)
	ctorEnv = append(ctorEnv, params...)
	ctorEnv = append(ctorEnv, ctorFields...)
	recConst := ConstTerm{Name: d.name, Levels: cloneLevels(recLevels)}

	for _, rf := range rule.recFields {
		m := len(rf.piTypes)
		yTypes := make([]Term, m)
		for k := 0; k < m; k++ {
			ty := substTermLevels(rf.piTypes[k], ri.indLevelParams, indLevelArgs)
			yTypes[k] = substMultiAt(ty, k, ctorEnv)
		}
		// Build recursive call under m lambdas.
		callArgs := make([]Term, 0, ri.numParams+1+ri.numCtors+ri.numIndices+1)
		for _, p := range params {
			callArgs = append(callArgs, shift(p, m, 0))
		}
		callArgs = append(callArgs, shift(motive, m, 0))
		for _, mn := range minors {
			callArgs = append(callArgs, shift(mn, m, 0))
		}
		for _, idxTerm := range rf.indices {
			it := substTermLevels(idxTerm, ri.indLevelParams, indLevelArgs)
			callArgs = append(callArgs, substMultiAt(it, m, ctorEnv))
		}
		recTarget := shift(ctorFields[rf.fieldIdx], m, 0)
		for k := 0; k < m; k++ {
			recTarget = AppTerm{Fn: recTarget, Arg: VarTerm{Index: m - 1 - k}}
		}
		callArgs = append(callArgs, recTarget)

		ih := mkApps(recConst, callArgs)
		for k := m - 1; k >= 0; k-- {
			ih = LamTerm{Name: fmt.Sprintf("y%d", k), Type: yTypes[k], Body: ih}
		}
		res = AppTerm{Fn: res, Arg: ih}
	}

	res = mkApps(res, extra)
	return res, true, nil
}

// substMultiAt substitutes outer-to-inner telescope values vals[0..n-1]
// for de Bruijn variables extraDepth+n-1 .. extraDepth, leaving inner
// variables 0..extraDepth-1 untouched.
func substMultiAt(t Term, extraDepth int, vals []Term) Term {
	if t == nil || len(vals) == 0 {
		return t
	}
	switch t := t.(type) {
	case SortTerm, ConstTerm:
		return t
	case VarTerm:
		if t.Index < extraDepth {
			return t
		}
		rel := t.Index - extraDepth
		if rel < len(vals) {
			pos := len(vals) - 1 - rel
			return shift(vals[pos], extraDepth, 0)
		}
		return VarTerm{Index: t.Index - len(vals)}
	case AppTerm:
		return AppTerm{
			Fn:  substMultiAt(t.Fn, extraDepth, vals),
			Arg: substMultiAt(t.Arg, extraDepth, vals),
		}
	case LamTerm:
		return LamTerm{
			Name: t.Name,
			Type: substMultiAt(t.Type, extraDepth, vals),
			Body: substMultiAt(t.Body, extraDepth+1, vals),
		}
	case PiTerm:
		return PiTerm{
			Name: t.Name,
			Type: substMultiAt(t.Type, extraDepth, vals),
			Body: substMultiAt(t.Body, extraDepth+1, vals),
		}
	case LetTerm:
		return LetTerm{
			Name: t.Name,
			Type: substMultiAt(t.Type, extraDepth, vals),
			Val:  substMultiAt(t.Val, extraDepth, vals),
			Body: substMultiAt(t.Body, extraDepth+1, vals),
		}
	default:
		return t
	}
}

// fastAlphaEq checks alpha-equivalence with O(1) fast paths for shared
// ConstTerm.Levels backing arrays and syntactic level equality before falling
// back to full semantic levelEq.
func fastAlphaEq(a, b Term) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	switch a := a.(type) {
	case SortTerm:
		bs, ok := b.(SortTerm)
		return ok && (levelSyntacticEq(a.Level, bs.Level) || levelEq(a.Level, bs.Level))
	case VarTerm:
		bv, ok := b.(VarTerm)
		return ok && a.Index == bv.Index
	case ConstTerm:
		bc, ok := b.(ConstTerm)
		if !ok || a.Name != bc.Name || len(a.Levels) != len(bc.Levels) {
			return false
		}
		if len(a.Levels) == 0 || &a.Levels[0] == &bc.Levels[0] {
			return true
		}
		for i := range a.Levels {
			if !levelSyntacticEq(a.Levels[i], bc.Levels[i]) && !levelEq(a.Levels[i], bc.Levels[i]) {
				return false
			}
		}
		return true
	case AppTerm:
		ba, ok := b.(AppTerm)
		return ok && fastAlphaEq(a.Fn, ba.Fn) && fastAlphaEq(a.Arg, ba.Arg)
	case LamTerm:
		bl, ok := b.(LamTerm)
		return ok && fastAlphaEq(a.Type, bl.Type) && fastAlphaEq(a.Body, bl.Body)
	case PiTerm:
		bp, ok := b.(PiTerm)
		return ok && fastAlphaEq(a.Type, bp.Type) && fastAlphaEq(a.Body, bp.Body)
	case LetTerm:
		bl, ok := b.(LetTerm)
		return ok && fastAlphaEq(a.Type, bl.Type) && fastAlphaEq(a.Val, bl.Val) && fastAlphaEq(a.Body, bl.Body)
	default:
		return false
	}
}

// isDefEq reports whether a and b are definitionally equal under ctx,
// including β/ι/δ/ζ/Quot.lift reduction, universe level equivalence,
// η-equivalence for functions, and proof irrelevance in Prop.
func (tc *typeChecker) isDefEq(ctx localCtx, a, b Term) (bool, error) {
	if err := tc.tick(); err != nil {
		return false, err
	}
	if fastAlphaEq(a, b) {
		return true, nil
	}

	// Proof irrelevance: two proofs of the same proposition P : Prop are
	// definitionally equal. Note this compares proofs (whose type has sort Prop),
	// NEVER propositions themselves (whose type is Prop, which has sort Type 0).
	if tc.irrelDepth < 4 {
		if eq, ok := tc.checkProofIrrel(ctx, a, b); ok {
			return eq, nil
		}
	}

	wa, err := tc.whnf(ctx, a)
	if err != nil {
		return false, err
	}
	wb, err := tc.whnf(ctx, b)
	if err != nil {
		return false, err
	}
	if fastAlphaEq(wa, wb) {
		return true, nil
	}

	if _, isLamA := wa.(LamTerm); !isLamA {
		if xb, isLamB := wb.(LamTerm); isLamB {
			return tc.isEtaEq(ctx, xb, wa)
		}
	}

	switch xa := wa.(type) {
	case SortTerm:
		xb, ok := wb.(SortTerm)
		return ok && levelEq(xa.Level, xb.Level), nil
	case VarTerm:
		xb, ok := wb.(VarTerm)
		return ok && xa.Index == xb.Index, nil
	case ConstTerm:
		xb, ok := wb.(ConstTerm)
		if !ok || xa.Name != xb.Name || len(xa.Levels) != len(xb.Levels) {
			return false, nil
		}
		for i := range xa.Levels {
			if !levelEq(xa.Levels[i], xb.Levels[i]) {
				return false, nil
			}
		}
		return true, nil
	case PiTerm:
		xb, ok := wb.(PiTerm)
		if !ok {
			return false, nil
		}
		okDom, err := tc.isDefEq(ctx, xa.Type, xb.Type)
		if err != nil || !okDom {
			return false, err
		}
		return tc.isDefEq(ctx.push(xa.Name, xa.Type, nil), xa.Body, xb.Body)
	case LamTerm:
		if xb, ok := wb.(LamTerm); ok {
			okDom, err := tc.isDefEq(ctx, xa.Type, xb.Type)
			if err != nil || !okDom {
				return false, err
			}
			return tc.isDefEq(ctx.push(xa.Name, xa.Type, nil), xa.Body, xb.Body)
		}
		// η-equivalence: (λ x : A => body) == f  iff  body == f x (and A == dom(f)).
		return tc.isEtaEq(ctx, xa, wb)
	case AppTerm:
		xb, ok := wb.(AppTerm)
		if !ok {
			return false, nil
		}
		okFn, err := tc.isDefEq(ctx, xa.Fn, xb.Fn)
		if err != nil || !okFn {
			return false, err
		}
		return tc.isDefEq(ctx, xa.Arg, xb.Arg)
	default:
		return false, nil
	}
}

func (tc *typeChecker) checkProofIrrel(ctx localCtx, a, b Term) (eq bool, decided bool) {
	if _, isSortA := a.(SortTerm); isSortA {
		return false, false
	}
	if _, isSortB := b.(SortTerm); isSortB {
		return false, false
	}
	tc.irrelDepth++
	defer func() { tc.irrelDepth-- }()

	ta, err := tc.inferTypeFast(ctx, a)
	if err != nil {
		return false, false
	}
	isPA, err := tc.isPropType(ctx, ta)
	if err != nil || !isPA {
		return false, false
	}
	tb, err := tc.inferTypeFast(ctx, b)
	if err != nil {
		return false, false
	}
	isPB, err := tc.isPropType(ctx, tb)
	if err != nil || !isPB {
		return false, false
	}
	same, err := tc.isDefEq(ctx, ta, tb)
	if err != nil || !same {
		return false, false
	}
	return true, true
}

func (tc *typeChecker) isEtaEq(ctx localCtx, lam LamTerm, other Term) (bool, error) {
	otherTy, err := tc.inferTypeFast(ctx, other)
	if err != nil {
		return false, nil
	}
	otherTyW, err := tc.whnf(ctx, otherTy)
	if err != nil {
		return false, err
	}
	pi, ok := otherTyW.(PiTerm)
	if !ok {
		return false, nil
	}
	okDom, err := tc.isDefEq(ctx, lam.Type, pi.Type)
	if err != nil || !okDom {
		return false, err
	}
	return tc.isDefEq(ctx.push(lam.Name, lam.Type, nil), lam.Body, AppTerm{Fn: shift(other, 1, 0), Arg: VarTerm{Index: 0}})
}

// ProofItem describes a single theorem proof obligation for CheckBatch.
type ProofItem struct {
	Name        string
	Prop        Term
	Proof       Term
	LevelParams []string
}

// CheckBatch verifies all items concurrently against an immutable snapshot of env
// using workers goroutines. Results and errors are returned deterministically in
// input index order regardless of workers.
func CheckBatch(env *Env, items []ProofItem, workers int) ([]Theorem, error) {
	if env == nil {
		return nil, fmt.Errorf("nil environment")
	}
	if len(items) == 0 {
		return nil, nil
	}
	if workers <= 0 {
		workers = runtime.GOMAXPROCS(0)
	}
	if workers < 1 {
		workers = 1
	}
	if workers > len(items) {
		workers = len(items)
	}

	// Clone all inputs and snapshot env before spawning workers so CheckBatch
	// is race-free even if the caller mutates input slices or env concurrently.
	env.mu.RLock()
	decls := env.cloneLocked().decls
	env.mu.RUnlock()

	snapshot := make([]ProofItem, len(items))
	for i, it := range items {
		snapshot[i] = ProofItem{
			Name:        it.Name,
			Prop:        cloneTerm(it.Prop),
			Proof:       cloneTerm(it.Proof),
			LevelParams: cloneStringSlice(it.LevelParams),
		}
	}

	results := make([]Theorem, len(snapshot))
	errs := make([]error, len(snapshot))

	jobs := make(chan int, len(snapshot))
	for i := range snapshot {
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				it := snapshot[idx]
				th, err := proveInDecls(decls, it.Name, it.Prop, it.Proof, it.LevelParams)
				if err != nil {
					errs[idx] = fmt.Errorf("batch item %d (%s): %w", idx, it.Name, err)
					continue
				}
				results[idx] = th
			}
		}()
	}
	wg.Wait()

	for _, err := range errs {
		if err != nil {
			return nil, err
		}
	}
	return results, nil
}

func cloneStringSlice(s []string) []string {
	if len(s) == 0 {
		return nil
	}
	out := make([]string, len(s))
	copy(out, s)
	return out
}
