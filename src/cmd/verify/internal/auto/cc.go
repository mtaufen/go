// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"strconv"
	"strings"

	"cmd/verify/internal/kernel"
)

// EqPremise represents a known equality hypothesis Proof : Eq.{Level} Type LHS RHS.
type EqPremise struct {
	Name  string
	Type  kernel.Term
	Level kernel.Level // universe level of Type; defaults to LevelOne (Type 0) if nil
	LHS   kernel.Term
	RHS   kernel.Term
	Proof kernel.Term
}

// TermType pairs a DTT type term with its universe level (Sort Level).
type TermType struct {
	Type  kernel.Term
	Level kernel.Level // defaults to LevelOne (Type 0) if nil
}

// CCGoal describes an EUF congruence-closure proof obligation:
// prove Eq.{Level} Type LHS RHS from Premises.
type CCGoal struct {
	Type      kernel.Term
	Level     kernel.Level // universe level of Type; defaults to LevelOne (Type 0) if nil
	Premises  []EqPremise
	LHS       kernel.Term
	RHS       kernel.Term
	TermTypes map[string]TermType // optional explicit types keyed by TermKey(t) or t.String()
}

// TermKey returns a collision-free canonical structural key for a kernel.Term.
func TermKey(t kernel.Term) string {
	var b strings.Builder
	writeTermCanon(&b, t)
	return b.String()
}

func writeLevelCanon(b *strings.Builder, l kernel.Level) {
	switch l := l.(type) {
	case nil:
		b.WriteByte('n')
	case kernel.LevelZero:
		b.WriteByte('0')
	case kernel.LevelSucc:
		b.WriteByte('+')
		writeLevelCanon(b, l.Inner)
	case kernel.LevelMax:
		b.WriteByte('M')
		writeLevelCanon(b, l.Left)
		writeLevelCanon(b, l.Right)
	case kernel.LevelIMax:
		b.WriteByte('I')
		writeLevelCanon(b, l.Left)
		writeLevelCanon(b, l.Right)
	case kernel.LevelParam:
		b.WriteByte('p')
		b.WriteString(strconv.Itoa(len(l.Name)))
		b.WriteByte(':')
		b.WriteString(l.Name)
	}
}

func writeTermCanon(b *strings.Builder, t kernel.Term) {
	switch t := t.(type) {
	case nil:
		b.WriteByte('N')
	case kernel.SortTerm:
		b.WriteByte('S')
		writeLevelCanon(b, t.Level)
	case kernel.VarTerm:
		b.WriteByte('V')
		b.WriteString(strconv.Itoa(t.Index))
		b.WriteByte(';')
	case kernel.ConstTerm:
		b.WriteByte('C')
		b.WriteString(strconv.Itoa(len(t.Name)))
		b.WriteByte(':')
		b.WriteString(t.Name)
		b.WriteByte('#')
		b.WriteString(strconv.Itoa(len(t.Levels)))
		b.WriteByte(';')
		for _, lv := range t.Levels {
			writeLevelCanon(b, lv)
		}
	case kernel.AppTerm:
		b.WriteByte('A')
		writeTermCanon(b, t.Fn)
		writeTermCanon(b, t.Arg)
	case kernel.LamTerm:
		b.WriteByte('L')
		writeTermCanon(b, t.Type)
		writeTermCanon(b, t.Body)
	case kernel.PiTerm:
		b.WriteByte('P')
		writeTermCanon(b, t.Type)
		writeTermCanon(b, t.Body)
	case kernel.LetTerm:
		b.WriteByte('E')
		writeTermCanon(b, t.Type)
		writeTermCanon(b, t.Val)
		writeTermCanon(b, t.Body)
	}
}

type ccNode struct {
	id    int
	term  kernel.Term
	ty    kernel.Term
	lvl   kernel.Level
	isApp bool
	fnID  int
	argID int
}

type sigKey struct {
	fnRep  int
	argRep int
}

type ccEdgeKind uint8

const (
	edgeNone ccEdgeKind = iota
	edgePremise
	edgeCongr
)

// ccEdge represents a justified equality edge oriented from src -> dst.
type ccEdge struct {
	kind       ccEdgeKind
	reversed   bool
	premiseIdx int
	lhsID      int // original LHS node of the premise/congruence
	rhsID      int // original RHS node of the premise/congruence
}

func (e ccEdge) flip() ccEdge {
	out := e
	out.reversed = !out.reversed
	return out
}

type pendingMerge struct {
	u    int
	v    int
	edge ccEdge
}

// CCState is an incremental, proof-producing Congruence Closure (EUF) engine
// implementing Nieuwenhuis-Oliveras proof forests.
type CCState struct {
	defaultType  kernel.Term
	defaultLevel kernel.Level

	nodes     []ccNode
	internMap map[string]int
	premises  []EqPremise

	// Union-Find with explicit class lists and use lists on representatives.
	rep       []int
	classList [][]int
	useList   [][]int
	sigTable  map[sigKey]int

	// Uncompressed proof forest (parent pointers + justification edges).
	proofParent []int
	proofEdge   []ccEdge
}

// NewCCState creates an incremental congruence closure state.
// defaultType and defaultLevel are used as fallback types for untyped subterms
// in single-sorted EUF problems (defaultLevel defaults to LevelOne if nil).
func NewCCState(defaultType kernel.Term, defaultLevel kernel.Level) *CCState {
	if defaultLevel == nil {
		defaultLevel = LevelOne
	}
	return &CCState{
		defaultType:  defaultType,
		defaultLevel: defaultLevel,
		internMap:    make(map[string]int),
		sigTable:     make(map[sigKey]int),
	}
}

// SetTermType registers the exact DTT type and universe level of term t.
func (cc *CCState) SetTermType(t, ty kernel.Term, lvl kernel.Level) {
	if t == nil || ty == nil {
		return
	}
	if lvl == nil {
		lvl = cc.defaultLevel
	}
	id := cc.Intern(t)
	cc.nodes[id].ty = ty
	cc.nodes[id].lvl = lvl
}

// Intern structurally interns t (and all nested App subterms) and returns its node ID.
func (cc *CCState) Intern(t kernel.Term) int {
	key := TermKey(t)
	if id, ok := cc.internMap[key]; ok {
		return id
	}

	var isApp bool
	fnID, argID := -1, -1
	if app, ok := t.(kernel.AppTerm); ok {
		isApp = true
		fnID = cc.Intern(app.Fn)
		argID = cc.Intern(app.Arg)
	}

	id := len(cc.nodes)
	cc.nodes = append(cc.nodes, ccNode{
		id:    id,
		term:  t,
		isApp: isApp,
		fnID:  fnID,
		argID: argID,
	})
	cc.internMap[key] = id
	cc.rep = append(cc.rep, id)
	cc.classList = append(cc.classList, []int{id})
	cc.useList = append(cc.useList, nil)
	cc.proofParent = append(cc.proofParent, -1)
	cc.proofEdge = append(cc.proofEdge, ccEdge{})

	if isApp {
		fnRep := cc.rep[fnID]
		argRep := cc.rep[argID]
		cc.useList[fnRep] = append(cc.useList[fnRep], id)
		if argRep != fnRep {
			cc.useList[argRep] = append(cc.useList[argRep], id)
		}
		sig := sigKey{fnRep: fnRep, argRep: argRep}
		if existing, ok := cc.sigTable[sig]; ok {
			cc.mergeWorklist([]pendingMerge{{
				u: id,
				v: existing,
				edge: ccEdge{
					kind:  edgeCongr,
					lhsID: id,
					rhsID: existing,
				},
			}})
		} else {
			cc.sigTable[sig] = id
		}
	}
	return id
}

// AddPremise records an equality premise LHS = RHS and closes under congruence.
func (cc *CCState) AddPremise(p EqPremise) {
	if p.Level == nil {
		p.Level = cc.defaultLevel
	}
	idx := len(cc.premises)
	cc.premises = append(cc.premises, p)

	lhsID := cc.Intern(p.LHS)
	rhsID := cc.Intern(p.RHS)
	if p.Type != nil {
		if cc.nodes[lhsID].ty == nil {
			cc.nodes[lhsID].ty = p.Type
			cc.nodes[lhsID].lvl = p.Level
		}
		if cc.nodes[rhsID].ty == nil {
			cc.nodes[rhsID].ty = p.Type
			cc.nodes[rhsID].lvl = p.Level
		}
	}

	cc.mergeWorklist([]pendingMerge{{
		u: lhsID,
		v: rhsID,
		edge: ccEdge{
			kind:       edgePremise,
			premiseIdx: idx,
			lhsID:      lhsID,
			rhsID:      rhsID,
		},
	}})
}

// AreEqual reports whether lhs and rhs are in the same equivalence class.
func (cc *CCState) AreEqual(lhs, rhs kernel.Term) bool {
	a := cc.Intern(lhs)
	b := cc.Intern(rhs)
	return cc.rep[a] == cc.rep[b]
}

func (cc *CCState) reroot(u int) {
	var path []int
	for cur := u; cur != -1; cur = cc.proofParent[cur] {
		path = append(path, cur)
	}
	for i := len(path) - 2; i >= 0; i-- {
		child := path[i]
		parent := path[i+1]
		cc.proofParent[parent] = child
		cc.proofEdge[parent] = cc.proofEdge[child].flip()
	}
	cc.proofParent[u] = -1
	cc.proofEdge[u] = ccEdge{}
}

func (cc *CCState) mergeWorklist(worklist []pendingMerge) {
	for len(worklist) > 0 {
		m := worklist[0]
		worklist = worklist[1:]

		ru := cc.rep[m.u]
		rv := cc.rep[m.v]
		if ru == rv {
			continue
		}

		// Connect u and v in the uncompressed proof forest.
		cc.reroot(m.u)
		cc.proofParent[m.u] = m.v
		cc.proofEdge[m.u] = m.edge

		// Absorb the smaller equivalence class into the larger one.
		if len(cc.classList[ru]) > len(cc.classList[rv]) {
			ru, rv = rv, ru
		}

		uses := cc.useList[ru]
		cc.useList[ru] = nil

		for _, nodeID := range cc.classList[ru] {
			cc.rep[nodeID] = rv
			cc.classList[rv] = append(cc.classList[rv], nodeID)
		}
		cc.classList[ru] = nil

		for _, p := range uses {
			n := cc.nodes[p]
			sig := sigKey{fnRep: cc.rep[n.fnID], argRep: cc.rep[n.argID]}
			if q, ok := cc.sigTable[sig]; ok {
				if cc.rep[p] != cc.rep[q] {
					worklist = append(worklist, pendingMerge{
						u: p,
						v: q,
						edge: ccEdge{
							kind:  edgeCongr,
							lhsID: p,
							rhsID: q,
						},
					})
				}
			} else {
				cc.sigTable[sig] = p
				cc.useList[rv] = append(cc.useList[rv], p)
			}
		}
	}
}

// propagateTypes infers missing subterm types top-down from Pi types and
// bottom-up from App(fn, arg) nodes, falling back to defaultType for
// single-sorted EUF subterms.
func (cc *CCState) propagateTypes() {
	// Pass 1: propagate known types across equivalence classes and App nodes.
	for changed := true; changed; {
		changed = false
		// Propagate across equivalence classes.
		for _, cl := range cc.classList {
			if len(cl) <= 1 {
				continue
			}
			var knownTy kernel.Term
			var knownLvl kernel.Level
			for _, id := range cl {
				if cc.nodes[id].ty != nil {
					knownTy = cc.nodes[id].ty
					knownLvl = cc.nodes[id].lvl
					break
				}
			}
			if knownTy != nil {
				for _, id := range cl {
					if cc.nodes[id].ty == nil {
						cc.nodes[id].ty = knownTy
						cc.nodes[id].lvl = knownLvl
						changed = true
					}
				}
			}
		}
		// Top-down from fn : Pi(_, dom, cod) to arg and App(fn, arg).
		for i := range cc.nodes {
			n := &cc.nodes[i]
			if !n.isApp {
				continue
			}
			fn := &cc.nodes[n.fnID]
			arg := &cc.nodes[n.argID]
			if pi, ok := fn.ty.(kernel.PiTerm); ok {
				domLvl := cc.defaultLevel
				codLvl := cc.defaultLevel
				if im, ok := fn.lvl.(kernel.LevelIMax); ok {
					domLvl = im.Left
					codLvl = im.Right
				}
				if arg.ty == nil {
					arg.ty = pi.Type
					arg.lvl = domLvl
					changed = true
				}
				if n.ty == nil {
					n.ty = Instantiate(pi.Body, arg.term)
					n.lvl = codLvl
					changed = true
				}
			}
			// Bottom-up: if arg : alpha and App(fn, arg) : beta, then fn : alpha -> beta.
			if fn.ty == nil && arg.ty != nil && n.ty != nil {
				fn.ty = kernel.Arrow(arg.ty, n.ty)
				fn.lvl = kernel.IMax(arg.lvl, n.lvl)
				changed = true
			}
		}
	}

	// Pass 2: assign defaultType to any remaining untyped value nodes (non-head terms)
	// and re-run bottom-up arrow propagation for function nodes.
	if cc.defaultType != nil {
		// Mark which nodes appear in fn position of an App.
		isFn := make([]bool, len(cc.nodes))
		for i := range cc.nodes {
			if cc.nodes[i].isApp {
				isFn[cc.nodes[i].fnID] = true
			}
		}
		for i := range cc.nodes {
			if cc.nodes[i].ty == nil && !isFn[i] {
				cc.nodes[i].ty = cc.defaultType
				cc.nodes[i].lvl = cc.defaultLevel
			}
		}
		for changed := true; changed; {
			changed = false
			for i := range cc.nodes {
				n := &cc.nodes[i]
				if !n.isApp {
					continue
				}
				fn := &cc.nodes[n.fnID]
				arg := &cc.nodes[n.argID]
				if fn.ty == nil && arg.ty != nil && n.ty != nil {
					fn.ty = kernel.Arrow(arg.ty, n.ty)
					fn.lvl = kernel.IMax(arg.lvl, n.lvl)
					changed = true
				}
			}
		}
		// Final fallback for any still-untyped node.
		for i := range cc.nodes {
			if cc.nodes[i].ty == nil {
				cc.nodes[i].ty = cc.defaultType
				cc.nodes[i].lvl = cc.defaultLevel
			}
		}
	}
}

type pathStep struct {
	from int
	to   int
	edge ccEdge
}

// Explain emits a minimal, well-typed DTT proof term of Eq.{lvl} ty lhs rhs
// by walking the Nieuwenhuis-Oliveras proof forest.
func (cc *CCState) Explain(lhs, rhs kernel.Term) (kernel.Term, error) {
	a := cc.Intern(lhs)
	b := cc.Intern(rhs)
	if cc.rep[a] != cc.rep[b] {
		return nil, fmt.Errorf("cc: terms %s and %s are not provably equal", lhs, rhs)
	}
	cc.propagateTypes()
	return cc.explainIDs(a, b)
}

func (cc *CCState) explainIDs(a, b int) (kernel.Term, error) {
	na := cc.nodes[a]
	if na.ty == nil {
		return nil, fmt.Errorf("cc: unknown type for term %s", na.term)
	}
	if a == b {
		return MkEqRefl(na.lvl, na.ty, na.term), nil
	}
	if cc.rep[a] != cc.rep[b] {
		return nil, fmt.Errorf("cc: terms %s and %s are not in the same equivalence class", na.term, cc.nodes[b].term)
	}

	// Find LCA of a and b in the proof forest.
	anc := make(map[int]bool)
	for cur := a; cur != -1; cur = cc.proofParent[cur] {
		anc[cur] = true
	}
	lca := -1
	for cur := b; cur != -1; cur = cc.proofParent[cur] {
		if anc[cur] {
			lca = cur
			break
		}
	}
	if lca < 0 {
		return nil, fmt.Errorf("cc: internal error: no proof path between %s and %s", na.term, cc.nodes[b].term)
	}

	var steps []pathStep
	for cur := a; cur != lca; cur = cc.proofParent[cur] {
		steps = append(steps, pathStep{
			from: cur,
			to:   cc.proofParent[cur],
			edge: cc.proofEdge[cur],
		})
	}
	var revSteps []pathStep
	for cur := b; cur != lca; cur = cc.proofParent[cur] {
		revSteps = append(revSteps, pathStep{
			from: cc.proofParent[cur],
			to:   cur,
			edge: cc.proofEdge[cur].flip(),
		})
	}
	for i := len(revSteps) - 1; i >= 0; i-- {
		steps = append(steps, revSteps[i])
	}

	var acc kernel.Term
	accStart := a
	for _, st := range steps {
		stepProof, err := cc.explainStep(st)
		if err != nil {
			return nil, err
		}
		if acc == nil {
			acc = stepProof
			accStart = st.from
		} else {
			acc = MkEqTrans(na.lvl, na.ty, cc.nodes[accStart].term, cc.nodes[st.from].term, cc.nodes[st.to].term, acc, stepProof)
		}
	}
	return acc, nil
}

func (cc *CCState) explainStep(st pathStep) (kernel.Term, error) {
	switch st.edge.kind {
	case edgePremise:
		p := cc.premises[st.edge.premiseIdx]
		if !st.edge.reversed {
			return p.Proof, nil
		}
		return MkEqSymm(p.Level, p.Type, p.LHS, p.RHS, p.Proof), nil

	case edgeCongr:
		nFrom := cc.nodes[st.from]
		nTo := cc.nodes[st.to]
		if !nFrom.isApp || !nTo.isApp {
			return nil, fmt.Errorf("cc: internal error: congruence edge on non-app nodes %s, %s", nFrom.term, nTo.term)
		}
		argFrom := cc.nodes[nFrom.argID]
		argTo := cc.nodes[nTo.argID]
		fnFrom := cc.nodes[nFrom.fnID]
		fnTo := cc.nodes[nTo.fnID]
		if argFrom.ty == nil || argTo.ty == nil || nFrom.ty == nil || nTo.ty == nil {
			return nil, fmt.Errorf("cc: missing type information for congruence between %s and %s", nFrom.term, nTo.term)
		}
		if TermKey(nFrom.ty) != TermKey(nTo.ty) || TermKey(argFrom.ty) != TermKey(argTo.ty) {
			return nil, fmt.Errorf("cc: incompatible types for congruence between %s and %s", nFrom.term, nTo.term)
		}
		if isDependentPi(fnFrom.ty) || isDependentPi(fnTo.ty) {
			return nil, fmt.Errorf("cc: dependent function congruence not supported between %s and %s", nFrom.term, nTo.term)
		}
		u := argFrom.lvl
		v := nFrom.lvl
		alpha := argFrom.ty
		beta := nFrom.ty

		if nFrom.fnID == nTo.fnID && nFrom.argID == nTo.argID {
			return MkEqRefl(v, beta, nFrom.term), nil
		}
		if nFrom.fnID == nTo.fnID {
			hArg, err := cc.explainIDs(nFrom.argID, nTo.argID)
			if err != nil {
				return nil, err
			}
			return MkCongrArg(u, v, alpha, beta, cc.nodes[nFrom.fnID].term, cc.nodes[nFrom.argID].term, cc.nodes[nTo.argID].term, hArg), nil
		}
		if nFrom.argID == nTo.argID {
			hFun, err := cc.explainIDs(nFrom.fnID, nTo.fnID)
			if err != nil {
				return nil, err
			}
			return MkCongrFun(u, v, alpha, beta, cc.nodes[nFrom.fnID].term, cc.nodes[nTo.fnID].term, cc.nodes[nFrom.argID].term, hFun), nil
		}
		hFun, err := cc.explainIDs(nFrom.fnID, nTo.fnID)
		if err != nil {
			return nil, err
		}
		hArg, err := cc.explainIDs(nFrom.argID, nTo.argID)
		if err != nil {
			return nil, err
		}
		return MkCongr(u, v, alpha, beta,
			cc.nodes[nFrom.fnID].term, cc.nodes[nTo.fnID].term,
			cc.nodes[nFrom.argID].term, cc.nodes[nTo.argID].term,
			hFun, hArg), nil

	default:
		return nil, fmt.Errorf("cc: internal error: empty proof edge between %s and %s", cc.nodes[st.from].term, cc.nodes[st.to].term)
	}
}

// ProveCC solves the congruence-closure obligation g and returns a kernel-checkable
// DTT proof term of Eq.{g.Level} g.Type g.LHS g.RHS.
func ProveCC(env *kernel.Env, g CCGoal) (kernel.Term, error) {
	if g.Type == nil {
		return nil, fmt.Errorf("cc: goal Type is nil")
	}
	if g.LHS == nil || g.RHS == nil {
		return nil, fmt.Errorf("cc: goal LHS and RHS must be non-nil")
	}
	lvl := g.Level
	if lvl == nil {
		lvl = LevelOne
	}
	cc := NewCCState(g.Type, lvl)

	// Intern goal endpoints first and assign their types.
	lhsID := cc.Intern(g.LHS)
	rhsID := cc.Intern(g.RHS)
	cc.nodes[lhsID].ty = g.Type
	cc.nodes[lhsID].lvl = lvl
	cc.nodes[rhsID].ty = g.Type
	cc.nodes[rhsID].lvl = lvl

	// Add all equality premises.
	for _, p := range g.Premises {
		cc.AddPremise(p)
	}

	// Apply any explicit term type hints.
	if len(g.TermTypes) > 0 {
		for i := range cc.nodes {
			n := &cc.nodes[i]
			if tt, ok := g.TermTypes[TermKey(n.term)]; ok {
				n.ty = tt.Type
				if tt.Level != nil {
					n.lvl = tt.Level
				} else {
					n.lvl = lvl
				}
			} else if tt, ok := g.TermTypes[n.term.String()]; ok {
				n.ty = tt.Type
				if tt.Level != nil {
					n.lvl = tt.Level
				} else {
					n.lvl = lvl
				}
			}
		}
	}

	return cc.Explain(g.LHS, g.RHS)
}

func isDependentPi(ty kernel.Term) bool {
	pi, ok := ty.(kernel.PiTerm)
	if !ok {
		return false
	}
	return hasFreeVar(pi.Body, 0)
}

func hasFreeVar(t kernel.Term, idx int) bool {
	switch t := t.(type) {
	case kernel.VarTerm:
		return t.Index == idx
	case kernel.AppTerm:
		return hasFreeVar(t.Fn, idx) || hasFreeVar(t.Arg, idx)
	case kernel.LamTerm:
		return hasFreeVar(t.Type, idx) || hasFreeVar(t.Body, idx+1)
	case kernel.PiTerm:
		return hasFreeVar(t.Type, idx) || hasFreeVar(t.Body, idx+1)
	case kernel.LetTerm:
		return hasFreeVar(t.Type, idx) || hasFreeVar(t.Val, idx) || hasFreeVar(t.Body, idx+1)
	default:
		return false
	}
}

