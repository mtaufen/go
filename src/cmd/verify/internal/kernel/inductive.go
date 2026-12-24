// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernel

import (
	"fmt"
	"slices"
)

// CtorDecl describes a constructor of an InductiveDecl.
type CtorDecl struct {
	Name string
	Type Term
}

// InductiveDecl describes a CIC-lite inductive type family declaration.
type InductiveDecl struct {
	Name        string
	LevelParams []string
	NumParams   int
	Type        Term
	Ctors       []CtorDecl
}

type inductiveInfo struct {
	numParams   int
	numIndices  int
	resultLevel Level
	largeElim   bool
	ctors       []string
}

type ctorInfo struct {
	indName   string
	numParams int
	numFields int
}

type recFieldInfo struct {
	fieldIdx int
	piTypes  []Term // length m, stored in [params..., fields..., y_0..y_{k-1}] scope
	indices  []Term // length numIndices, stored in [params..., fields..., y_0..y_{m-1}] scope
}

type ctorRecRule struct {
	name      string
	numFields int
	recFields []recFieldInfo
}

type recInfo struct {
	indName        string
	indLevelParams []string
	numParams      int
	numIndices     int
	numCtors       int
	largeElim      bool
	ctorRules      []ctorRecRule
}

type binderSpec struct {
	name string
	ty   Term
}

func unpackPis(t Term) ([]binderSpec, Term) {
	var binders []binderSpec
	cur := t
	for {
		pi, ok := cur.(PiTerm)
		if !ok {
			return binders, cur
		}
		binders = append(binders, binderSpec{name: pi.Name, ty: pi.Type})
		cur = pi.Body
	}
}

func wrapPis(binders []binderSpec, body Term) Term {
	out := body
	for i := len(binders) - 1; i >= 0; i-- {
		out = PiTerm{Name: binders[i].name, Type: binders[i].ty, Body: out}
	}
	return out
}

// AddInductive validates and registers an inductive type family, its
// constructors, and its recursor (<Name>.rec). On any error, e is unchanged.
//
// Checks enforced:
//   - Unique names and valid universe parameters.
//   - Uniform parameter matching across constructors.
//   - Structural strict positivity (rejecting negative, higher-order negative,
//     def-hidden negative, and non-positive nested container occurrences).
//   - Impredicative Prop universe constraints (Type u cannot store fields from
//     higher universes).
//   - Large-elimination restriction in Prop (only empty inductives and single-
//     constructor subsingleton inductives whose non-parameter fields are Prop or
//     fixed by result indices may eliminate into Type u).
func (e *Env) AddInductive(decl InductiveDecl) error {
	if e == nil {
		return fmt.Errorf("nil environment")
	}
	if decl.Name == "" {
		return fmt.Errorf("empty inductive name")
	}
	if decl.NumParams < 0 {
		return fmt.Errorf("inductive %s: negative NumParams %d", decl.Name, decl.NumParams)
	}
	allowed, err := levelParamSet(decl.LevelParams)
	if err != nil {
		return fmt.Errorf("inductive %s: %w", decl.Name, err)
	}
	indType := cloneTerm(decl.Type)
	if err := validateTerm(indType, allowed); err != nil {
		return fmt.Errorf("inductive %s type: %w", decl.Name, err)
	}
	if occursConst(decl.Name, indType) {
		return fmt.Errorf("inductive %s: type cannot reference itself", decl.Name)
	}

	e.mu.Lock()
	defer e.mu.Unlock()

	if _, exists := e.decls[decl.Name]; exists {
		return fmt.Errorf("duplicate declaration %q", decl.Name)
	}
	recName := decl.Name + ".rec"
	if _, exists := e.decls[recName]; exists {
		return fmt.Errorf("duplicate declaration %q", recName)
	}

	seenNames := map[string]bool{decl.Name: true, recName: true}
	ctors := make([]CtorDecl, len(decl.Ctors))
	for i, c := range decl.Ctors {
		if c.Name == "" {
			return fmt.Errorf("inductive %s: empty constructor name at index %d", decl.Name, i)
		}
		if seenNames[c.Name] {
			return fmt.Errorf("inductive %s: duplicate constructor name %q", decl.Name, c.Name)
		}
		if _, exists := e.decls[c.Name]; exists {
			return fmt.Errorf("duplicate declaration %q", c.Name)
		}
		seenNames[c.Name] = true
		cty := cloneTerm(c.Type)
		if err := validateTerm(cty, allowed); err != nil {
			return fmt.Errorf("inductive %s ctor %s: %w", decl.Name, c.Name, err)
		}
		ctors[i] = CtorDecl{Name: c.Name, Type: cty}
	}

	// Verify inductive type is a valid arity ending in Sort(resultLevel).
	tc := newTypeChecker(e.decls, allowed)
	if _, err := tc.ensureSort(nil, indType); err != nil {
		return fmt.Errorf("inductive %s type is not a sort: %w", decl.Name, err)
	}
	indBinders, indResult := unpackPis(indType)
	if decl.NumParams > len(indBinders) {
		return fmt.Errorf("inductive %s: NumParams %d exceeds arity %d", decl.Name, decl.NumParams, len(indBinders))
	}
	resSort, ok := indResult.(SortTerm)
	if !ok {
		return fmt.Errorf("inductive %s: type must end in Sort, got %s", decl.Name, indResult)
	}
	resultLevel := normalizeLevel(resSort.Level)
	isProp := levelIsZero(resultLevel)
	alwaysNonZero := levelIsNonZero(resultLevel)
	params := indBinders[:decl.NumParams]
	indices := indBinders[decl.NumParams:]
	np := len(params)
	ni := len(indices)
	indLevels := levelSliceToParams(decl.LevelParams)

	// Build a staging declarations map containing I so constructor types can reference I.
	stage := make(map[string]*declEntry, len(e.decls)+len(ctors)+2)
	for k, v := range e.decls {
		stage[k] = v
	}
	indAxioms := collectTransitiveAxioms(e.decls, indType)
	for _, c := range ctors {
		for ax := range collectTransitiveAxioms(e.decls, c.Type) {
			indAxioms[ax] = struct{}{}
		}
	}
	stage[decl.Name] = &declEntry{
		kind:        entryInductive,
		name:        decl.Name,
		levelParams: slices.Clone(decl.LevelParams),
		ty:          indType,
		ind: &inductiveInfo{
			numParams:   np,
			numIndices:  ni,
			resultLevel: resultLevel,
		},
		axioms: indAxioms,
	}

	stc := newTypeChecker(stage, allowed)

	type parsedCtor struct {
		decl      CtorDecl
		fields    []binderSpec
		resIdxs   []Term
		recFields []recFieldInfo
	}
	parsedCtors := make([]parsedCtor, len(ctors))
	subsingleton := len(ctors) == 0 || len(ctors) == 1

	for ci, c := range ctors {
		if _, err := stc.ensureSort(nil, c.Type); err != nil {
			return fmt.Errorf("inductive %s ctor %s: %w", decl.Name, c.Name, err)
		}
		cBinders, cRes := unpackPis(c.Type)
		if len(cBinders) < np {
			return fmt.Errorf("inductive %s ctor %s: fewer binders (%d) than NumParams (%d)", decl.Name, c.Name, len(cBinders), np)
		}

		// Verify uniform parameter binders match the inductive declaration.
		var pCtx localCtx
		for i := 0; i < np; i++ {
			eq, err := stc.isDefEq(pCtx, cBinders[i].ty, params[i].ty)
			if err != nil {
				return fmt.Errorf("inductive %s ctor %s param %d: %w", decl.Name, c.Name, i, err)
			}
			if !eq {
				return fmt.Errorf("inductive %s ctor %s param %d type %s does not match inductive param %s", decl.Name, c.Name, i, cBinders[i].ty, params[i].ty)
			}
			pCtx = pCtx.push(cBinders[i].name, cBinders[i].ty, nil)
		}

		fields := cBinders[np:]
		nf := len(fields)

		// Validate return type: Const(I, indLevels) applied to [params..., resIdxs...].
		rHead, rArgs := appSpine(cRes)
		rc, ok := rHead.(ConstTerm)
		if !ok || rc.Name != decl.Name {
			return fmt.Errorf("inductive %s ctor %s: return type %s must target %s", decl.Name, c.Name, cRes, decl.Name)
		}
		if !levelParamsMatch(rc.Levels, decl.LevelParams) {
			return fmt.Errorf("inductive %s ctor %s: return type has polymorphic/mismatched universe arguments %v", decl.Name, c.Name, rc.Levels)
		}
		if len(rArgs) != np+ni {
			return fmt.Errorf("inductive %s ctor %s: return type has %d args, expected %d", decl.Name, c.Name, len(rArgs), np+ni)
		}
		for q := 0; q < np; q++ {
			wantVar := nf + np - 1 - q
			if v, ok := rArgs[q].(VarTerm); !ok || v.Index != wantVar {
				return fmt.Errorf("inductive %s ctor %s: return param %d must be parameter variable #%d, got %s", decl.Name, c.Name, q, wantVar, rArgs[q])
			}
		}
		resIdxs := rArgs[np:]

		// Build full constructor context for index checking.
		fullCtx := pCtx
		fieldSorts := make([]Level, nf)
		var recFields []recFieldInfo

		for r, f := range fields {
			fSort, err := stc.ensureSort(fullCtx, f.ty)
			if err != nil {
				return fmt.Errorf("inductive %s ctor %s field %d: %w", decl.Name, c.Name, r, err)
			}
			fieldSorts[r] = fSort

			// Universe constraint: non-Prop inductive cannot contain fields from strictly higher universes.
			if !isProp && !levelLeq(fSort, resultLevel) {
				return fmt.Errorf("inductive %s ctor %s field %d has universe %s > inductive universe %s", decl.Name, c.Name, r, fSort, resultLevel)
			}

			// Strict positivity check (unfolding definitions and inspecting nested inductives).
			if err := checkStrictlyPositive(stc, fullCtx, decl.Name, decl.LevelParams, np, ni, f.ty, nil, 0); err != nil {
				return fmt.Errorf("inductive %s ctor %s field %d fails strict positivity: %w", decl.Name, c.Name, r, err)
			}

			// Detect direct/higher-order recursive fields for recursor IH generation.
			if rf, isRec := detectRecField(stc, fullCtx, decl.Name, decl.LevelParams, np, ni, r, nf, f.ty); isRec {
				recFields = append(recFields, rf)
			}

			fullCtx = fullCtx.push(f.name, f.ty, nil)
		}

		// Ensure inductive does not occur in any index of the constructor return type.
		for si, idxTerm := range resIdxs {
			if err := checkNoOccurrence(stc, fullCtx, decl.Name, idxTerm, 0); err != nil {
				return fmt.Errorf("inductive %s ctor %s result index %d: %w", decl.Name, c.Name, si, err)
			}
		}

		// Subsingleton elimination check for single-constructor inductives whose
		// universe can instantiate to Prop (0): every non-parameter field must
		// either be in Prop or be directly fixed by a constructor return index.
		if !alwaysNonZero && len(ctors) == 1 {
			for r := 0; r < nf; r++ {
				if levelIsZero(fieldSorts[r]) {
					continue
				}
				fieldVar := nf - 1 - r
				fixedByIdx := false
				for _, idxTerm := range resIdxs {
					if v, ok := idxTerm.(VarTerm); ok && v.Index == fieldVar {
						fixedByIdx = true
						break
					}
				}
				if !fixedByIdx {
					subsingleton = false
					break
				}
			}
		}

		parsedCtors[ci] = parsedCtor{
			decl:      c,
			fields:    fields,
			resIdxs:   resIdxs,
			recFields: recFields,
		}
	}

	largeElim := alwaysNonZero || subsingleton
	var recLevelParams []string
	var motiveLevel Level
	if largeElim {
		motiveParam := freshLevelParam(decl.LevelParams, "v")
		recLevelParams = append(slices.Clone(decl.LevelParams), motiveParam)
		motiveLevel = Param(motiveParam)
	} else {
		recLevelParams = slices.Clone(decl.LevelParams)
		motiveLevel = Zero()
	}

	// Build I.rec type and verify it with the type checker itself!
	var recBinders []binderSpec
	// 1. Parameters: p_0 .. p_{np-1}
	for _, p := range params {
		recBinders = append(recBinders, binderSpec{name: p.name, ty: p.ty})
	}
	// 2. Motive: (i_0..i_{ni-1}) -> (x : I params indices) -> Sort(motiveLevel)
	motiveBinders := make([]binderSpec, 0, ni+1)
	for _, idx := range indices {
		motiveBinders = append(motiveBinders, binderSpec{name: idx.name, ty: idx.ty})
	}
	motiveIndArgs := make([]Term, 0, np+ni)
	for q := 0; q < np; q++ {
		motiveIndArgs = append(motiveIndArgs, Var(ni+np-1-q))
	}
	for j := 0; j < ni; j++ {
		motiveIndArgs = append(motiveIndArgs, Var(ni-1-j))
	}
	motiveBinders = append(motiveBinders, binderSpec{
		name: "t",
		ty:   mkApps(Const(decl.Name, indLevels...), motiveIndArgs),
	})
	motiveTy := wrapPis(motiveBinders, Sort(motiveLevel))
	recBinders = append(recBinders, binderSpec{name: "motive", ty: motiveTy})

	// 3. Minor premises: one per constructor.
	nc := len(parsedCtors)
	for ci, pc := range parsedCtors {
		nf := len(pc.fields)
		var mBinders []binderSpec
		for r, f := range pc.fields {
			// Insert (ci + 1) binders (motive + prior minors) between params and fields.
			mBinders = append(mBinders, binderSpec{name: f.name, ty: shift(f.ty, ci+1, r)})
		}
		// Induction hypotheses for recursive fields.
		for ihIdx, rf := range pc.recFields {
			m := len(rf.piTypes)
			ihBinders := make([]binderSpec, m)
			for k := 0; k < m; k++ {
				t1 := shift(rf.piTypes[k], ci+1, nf+k)
				t2 := shift(t1, ihIdx, k)
				ihBinders[k] = binderSpec{name: fmt.Sprintf("y%d", k), ty: t2}
			}
			motiveVar := Var(m + ihIdx + nf + ci)
			ihArgs := make([]Term, 0, ni+1)
			for _, idxTerm := range rf.indices {
				t1 := shift(idxTerm, ci+1, nf+m)
				t2 := shift(t1, ihIdx, m)
				ihArgs = append(ihArgs, t2)
			}
			fieldVar := Var(m + ihIdx + nf - 1 - rf.fieldIdx)
			recTarget := fieldVar
			for k := 0; k < m; k++ {
				recTarget = App(recTarget, Var(m-1-k))
			}
			ihArgs = append(ihArgs, recTarget)
			ihTy := wrapPis(ihBinders, mkApps(motiveVar, ihArgs))
			mBinders = append(mBinders, binderSpec{name: fmt.Sprintf("ih%d", ihIdx), ty: ihTy})
		}
		numIH := len(pc.recFields)
		motiveVar := Var(numIH + nf + ci)
		resArgs := make([]Term, 0, ni+1)
		for _, idxTerm := range pc.resIdxs {
			t1 := shift(idxTerm, ci+1, nf)
			t2 := shift(t1, numIH, 0)
			resArgs = append(resArgs, t2)
		}
		ctorArgs := make([]Term, 0, np+nf)
		for q := 0; q < np; q++ {
			ctorArgs = append(ctorArgs, Var(numIH+nf+ci+1+np-1-q))
		}
		for r := 0; r < nf; r++ {
			ctorArgs = append(ctorArgs, Var(numIH+nf-1-r))
		}
		resArgs = append(resArgs, mkApps(Const(pc.decl.Name, indLevels...), ctorArgs))
		minorTy := wrapPis(mBinders, mkApps(motiveVar, resArgs))
		recBinders = append(recBinders, binderSpec{name: fmt.Sprintf("minor%d", ci), ty: minorTy})
	}

	// 4. Indices: i_0 .. i_{ni-1}
	for j, idx := range indices {
		recBinders = append(recBinders, binderSpec{name: idx.name, ty: shift(idx.ty, 1+nc, j)})
	}
	// 5. Major premise: t : I params indices
	majorIndArgs := make([]Term, 0, np+ni)
	for q := 0; q < np; q++ {
		majorIndArgs = append(majorIndArgs, Var(ni+nc+1+np-1-q))
	}
	for j := 0; j < ni; j++ {
		majorIndArgs = append(majorIndArgs, Var(ni-1-j))
	}
	recBinders = append(recBinders, binderSpec{
		name: "t",
		ty:   mkApps(Const(decl.Name, indLevels...), majorIndArgs),
	})
	// 6. Final result: motive indices t
	finalArgs := make([]Term, 0, ni+1)
	for j := 0; j < ni; j++ {
		finalArgs = append(finalArgs, Var(1+ni-1-j))
	}
	finalArgs = append(finalArgs, Var(0))
	recTy := wrapPis(recBinders, mkApps(Var(1+ni+nc), finalArgs))

	// Register constructors into staging map before checking recTy.
	ctorNames := make([]string, len(parsedCtors))
	ctorRules := make([]ctorRecRule, len(parsedCtors))
	for ci, pc := range parsedCtors {
		ctorNames[ci] = pc.decl.Name
		ctorRules[ci] = ctorRecRule{
			name:      pc.decl.Name,
			numFields: len(pc.fields),
			recFields: pc.recFields,
		}
		stage[pc.decl.Name] = &declEntry{
			kind:        entryCtor,
			name:        pc.decl.Name,
			levelParams: slices.Clone(decl.LevelParams),
			ty:          pc.decl.Type,
			ctor: &ctorInfo{
				indName:   decl.Name,
				numParams: np,
				numFields: len(pc.fields),
			},
			axioms: indAxioms,
		}
	}

	recAllowed, err := levelParamSet(recLevelParams)
	if err != nil {
		return fmt.Errorf("inductive %s recursor: %w", decl.Name, err)
	}
	recTC := newTypeChecker(stage, recAllowed)
	if _, err := recTC.ensureSort(nil, recTy); err != nil {
		return fmt.Errorf("inductive %s recursor type check failed: %w", decl.Name, err)
	}

	// Atomically commit inductive, constructors, and recursor to e.decls.
	indEntry := stage[decl.Name]
	indEntry.ind.largeElim = largeElim
	indEntry.ind.ctors = ctorNames
	e.decls[decl.Name] = indEntry
	for _, cname := range ctorNames {
		e.decls[cname] = stage[cname]
	}
	e.decls[recName] = &declEntry{
		kind:        entryRec,
		name:        recName,
		levelParams: recLevelParams,
		ty:          recTy,
		rec: &recInfo{
			indName:        decl.Name,
			indLevelParams: slices.Clone(decl.LevelParams),
			numParams:      np,
			numIndices:     ni,
			numCtors:       nc,
			largeElim:      largeElim,
			ctorRules:      ctorRules,
		},
		axioms: indAxioms,
	}
	return nil
}

func levelParamsMatch(levels []Level, params []string) bool {
	if len(levels) != len(params) {
		return false
	}
	for i, p := range params {
		lp, ok := levels[i].(LevelParam)
		if !ok || lp.Name != p {
			return false
		}
	}
	return true
}

const maxPositivityDepth = 16

// checkNoOccurrence ensures indName does not occur anywhere in t, including
// after unfolding transparent definitions (δ), β, ζ, and ι reductions.
func checkNoOccurrence(tc *typeChecker, ctx localCtx, indName string, t Term, depth int) error {
	if depth > maxPositivityDepth*2 {
		return fmt.Errorf("occurrence check depth exceeded while inspecting %s", t)
	}
	w, err := tc.whnf(ctx, t)
	if err != nil {
		return err
	}
	switch x := w.(type) {
	case SortTerm, VarTerm:
		return nil
	case ConstTerm:
		if x.Name == indName {
			return fmt.Errorf("forbidden occurrence of %s", indName)
		}
		return nil
	case AppTerm:
		if err := checkNoOccurrence(tc, ctx, indName, x.Fn, depth+1); err != nil {
			return err
		}
		return checkNoOccurrence(tc, ctx, indName, x.Arg, depth+1)
	case LamTerm:
		if err := checkNoOccurrence(tc, ctx, indName, x.Type, depth+1); err != nil {
			return err
		}
		return checkNoOccurrence(tc, ctx.push(x.Name, x.Type, nil), indName, x.Body, depth+1)
	case PiTerm:
		if err := checkNoOccurrence(tc, ctx, indName, x.Type, depth+1); err != nil {
			return err
		}
		return checkNoOccurrence(tc, ctx.push(x.Name, x.Type, nil), indName, x.Body, depth+1)
	case LetTerm:
		if err := checkNoOccurrence(tc, ctx, indName, x.Type, depth+1); err != nil {
			return err
		}
		if err := checkNoOccurrence(tc, ctx, indName, x.Val, depth+1); err != nil {
			return err
		}
		return checkNoOccurrence(tc, ctx.push(x.Name, x.Type, x.Val), indName, x.Body, depth+1)
	default:
		return fmt.Errorf("unexpected term %T during occurrence check", w)
	}
}

type positivityVisit struct {
	depth int
	term  Term
}

// checkStrictlyPositive verifies that indName occurs only in strictly positive
// positions in t (rejecting arrow domains, indices, unknown heads, unfolded
// negative definitions, and nested inductives with non-positive parameters).
func checkStrictlyPositive(tc *typeChecker, ctx localCtx, indName string, indLevelParams []string, np, ni int, t Term, visited []positivityVisit, depth int) error {
	if depth > maxPositivityDepth {
		return fmt.Errorf("strict positivity nesting depth exceeded for %s", t)
	}
	w, err := tc.whnf(ctx, t)
	if err != nil {
		return err
	}

	switch x := w.(type) {
	case SortTerm, VarTerm:
		return nil
	case PiTerm:
		// Domain MUST NOT mention indName at all (even after unfolding).
		if err := checkNoOccurrence(tc, ctx, indName, x.Type, depth+1); err != nil {
			return fmt.Errorf("non-positive occurrence in domain %s: %w", x.Type, err)
		}
		return checkStrictlyPositive(tc, ctx.push(x.Name, x.Type, nil), indName, indLevelParams, np, ni, x.Body, visited, depth+1)
	default:
		head, args := appSpine(w)
		if c, ok := head.(ConstTerm); ok && c.Name == indName {
			if !levelParamsMatch(c.Levels, indLevelParams) {
				return fmt.Errorf("non-uniform universe instantiation %s of %s", c, indName)
			}
			if len(args) != np+ni {
				return fmt.Errorf("recursive occurrence of %s expects %d args, got %d", indName, np+ni, len(args))
			}
			for i, a := range args {
				if err := checkNoOccurrence(tc, ctx, indName, a, depth+1); err != nil {
					return fmt.Errorf("recursive argument %d (%s): %w", i, a, err)
				}
			}
			return nil
		}

		// If head is another declared inductive J, check nested positivity.
		if c, ok := head.(ConstTerm); ok {
			if d, exists := tc.decls[c.Name]; exists && d.kind == entryInductive && d.ind != nil {
				jnp := d.ind.numParams
				jni := d.ind.numIndices
				if len(args) == jnp+jni {
					// Index arguments must not mention indName.
					for i := jnp; i < len(args); i++ {
						if err := checkNoOccurrence(tc, ctx, indName, args[i], depth+1); err != nil {
							return fmt.Errorf("occurrence in index %d of nested inductive %s: %w", i-jnp, c.Name, err)
						}
					}
					// If indName does not occur in any parameter argument either, we are done.
					hasOcc := false
					for i := 0; i < jnp; i++ {
						if err := checkNoOccurrence(tc, ctx, indName, args[i], depth+1); err != nil {
							hasOcc = true
							break
						}
					}
					if !hasOcc {
						return nil
					}
					// Cycle guard for recursive nested containers (e.g. List.cons tail : List A),
					// normalized to the current context depth to avoid de Bruijn aliasing.
					key := mkApps(c, args[:jnp])
					for _, prev := range visited {
						if prev.depth <= len(ctx) && alphaEq(shift(prev.term, len(ctx)-prev.depth, 0), key) {
							return nil
						}
					}
					nextVisited := make([]positivityVisit, len(visited)+1)
					copy(nextVisited, visited)
					nextVisited[len(visited)] = positivityVisit{depth: len(ctx), term: key}
					pArgs := args[:jnp]
					for _, cname := range d.ind.ctors {
						cd, ok := tc.decls[cname]
						if !ok {
							continue
						}
						cTy := substTermLevels(cd.ty, cd.levelParams, c.Levels)
						cBinders, _ := unpackPis(cTy)
						if len(cBinders) < jnp {
							return fmt.Errorf("malformed nested inductive constructor %s", cname)
						}
						ctorCtx := ctx
						for r := jnp; r < len(cBinders); r++ {
							// Substitute J's params into constructor field type while preserving earlier field bindings.
							fieldTy := substMultiAt(cBinders[r].ty, r-jnp, pArgs)
							if err := checkStrictlyPositive(tc, ctorCtx, indName, indLevelParams, np, ni, fieldTy, nextVisited, depth+1); err != nil {
								return fmt.Errorf("nested inductive %s ctor %s: %w", c.Name, cname, err)
							}
							ctorCtx = ctorCtx.push(cBinders[r].name, fieldTy, nil)
						}
					}
					return nil
				}
			}
		}

		// Any other head (variable, axiom, partially applied inductive, etc.):
		// forbid indName completely in head and all arguments.
		if err := checkNoOccurrence(tc, ctx, indName, head, depth+1); err != nil {
			return err
		}
		for _, a := range args {
			if err := checkNoOccurrence(tc, ctx, indName, a, depth+1); err != nil {
				return fmt.Errorf("non-positive occurrence in argument %s: %w", a, err)
			}
		}
		return nil
	}
}

// detectRecField checks whether a constructor field type is a direct or
// higher-order recursive occurrence (y_0 : Y_0) -> ... -> I params ridx_0..ridx_{ni-1}.
func detectRecField(tc *typeChecker, ctx localCtx, indName string, indLevelParams []string, np, ni, fieldIdx, totalFields int, fieldTy Term) (recFieldInfo, bool) {
	var piTypes []Term
	cur := fieldTy
	curCtx := ctx
	for {
		w, err := tc.whnf(curCtx, cur)
		if err != nil {
			return recFieldInfo{}, false
		}
		pi, ok := w.(PiTerm)
		if !ok {
			head, args := appSpine(w)
			c, ok := head.(ConstTerm)
			if !ok || c.Name != indName || !levelParamsMatch(c.Levels, indLevelParams) || len(args) != np+ni {
				return recFieldInfo{}, false
			}
			m := len(piTypes)
			for q := 0; q < np; q++ {
				wantVar := m + fieldIdx + np - 1 - q
				if v, ok := args[q].(VarTerm); !ok || v.Index != wantVar {
					return recFieldInfo{}, false
				}
			}
			// Shift piTypes and indices from [params, fields[0..fieldIdx-1], y...]
			// to [params, fields[0..totalFields-1], y...].
			delta := totalFields - fieldIdx
			shiftedPis := make([]Term, m)
			for k, pt := range piTypes {
				shiftedPis[k] = shift(pt, delta, k)
			}
			shiftedIdxs := make([]Term, ni)
			for i := 0; i < ni; i++ {
				shiftedIdxs[i] = shift(args[np+i], delta, m)
			}
			return recFieldInfo{
				fieldIdx: fieldIdx,
				piTypes:  shiftedPis,
				indices:  shiftedIdxs,
			}, true
		}
		piTypes = append(piTypes, pi.Type)
		curCtx = curCtx.push(pi.Name, pi.Type, nil)
		cur = pi.Body
	}
}
