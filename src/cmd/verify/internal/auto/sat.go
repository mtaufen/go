// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package auto

import (
	"fmt"
	"slices"
	"sort"

	"cmd/verify/internal/kernel"
)

// CNFGoal represents a propositional CNF problem over DTT propositions.
// Clauses use 1-indexed signed literals:
//   - +i (1 <= i <= len(Atoms)) represents Atoms[i-1]
//   - -i (1 <= i <= len(Atoms)) represents Not Atoms[i-1]
type CNFGoal struct {
	Atoms   []kernel.Term
	Clauses [][]int
}

// ResolutionStep records a single binary resolution step in an UNSAT proof DAG:
// ClauseID is derived by resolving Left and Right on positive variable Pivot.
type ResolutionStep struct {
	ClauseID int
	Left     int
	Right    int
	Pivot    int
	Lits     []int // sorted, deduplicated literals of the resolvent (empty for False)
}

// ResolutionTrace is a complete binary resolution proof DAG deriving the empty
// clause (EmptyClauseID) from InputClauses.
type ResolutionTrace struct {
	NumVars       int
	InputClauses  [][]int
	Steps         []ResolutionStep
	EmptyClauseID int
}

// LiteralProp returns the DTT proposition for signed literal lit:
// Atoms[lit-1] for lit > 0, and Not (Atoms[-lit-1]) for lit < 0.
func LiteralProp(atoms []kernel.Term, lit int) kernel.Term {
	if lit > 0 {
		return atoms[lit-1]
	}
	return MkNot(atoms[-lit-1])
}

// ClauseProp returns the right-associated disjunction Or of literals in lits,
// or False if lits is empty.
func ClauseProp(atoms []kernel.Term, lits []int) kernel.Term {
	if len(lits) == 0 {
		return MkFalse()
	}
	out := LiteralProp(atoms, lits[len(lits)-1])
	for i := len(lits) - 2; i >= 0; i-- {
		out = MkOr(LiteralProp(atoms, lits[i]), out)
	}
	return out
}

// CNFGoalProp returns the DTT proposition:
// ClauseProp(C_0) -> ClauseProp(C_1) -> ... -> ClauseProp(C_{m-1}) -> False.
func CNFGoalProp(g CNFGoal) kernel.Term {
	terms := make([]kernel.Term, len(g.Clauses)+1)
	for i, cl := range g.Clauses {
		terms[i] = ClauseProp(g.Atoms, cl)
	}
	terms[len(g.Clauses)] = MkFalse()
	return Arrows(terms...)
}

// -----------------------------------------------------------------------------
// Pure-Go CDCL SAT Solver with 2-Watched Literals, 1-UIP Learning, and
// Explicit Binary Resolution Proof DAG Recording
// -----------------------------------------------------------------------------

type satClause struct {
	id      int
	lits    []int // watched literals at [0] and [1] when len >= 2
	learned bool
}

type cdclSolver struct {
	numVars      int
	inputClauses [][]int
	clauses      []satClause
	steps        []ResolutionStep

	// Assignment state: val[v] is 0 (unassigned), +1 (true), -1 (false) for 1 <= v <= numVars.
	val      []int8
	level    []int
	reason   []int // clause ID that propagated v, or -1 if decision
	trail    []int // assigned true literals in chronological order
	trailLim []int // trail index where each decision level > 0 starts
	qHead    int   // next trail index to propagate

	// 2-watched literal lists indexed by litIdx(lit).
	watches [][]int

	// VSIDS-like variable activity scores.
	activity []float64
	varInc   float64
}

func absInt(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func litIdx(lit int) int {
	if lit > 0 {
		return 2 * (lit - 1)
	}
	return 2*(-lit-1) + 1
}

func normalizeClauseLits(lits []int) (norm []int, taut bool) {
	if len(lits) == 0 {
		return nil, false
	}
	cp := slices.Clone(lits)
	sort.Slice(cp, func(i, j int) bool {
		ai, aj := absInt(cp[i]), absInt(cp[j])
		if ai != aj {
			return ai < aj
		}
		return cp[i] < cp[j]
	})
	out := cp[:0]
	for _, l := range cp {
		if len(out) > 0 {
			prev := out[len(out)-1]
			if prev == l {
				continue
			}
			if prev == -l {
				return nil, true
			}
		}
		out = append(out, l)
	}
	return slices.Clone(out), false
}

func resolveSortedLits(a, b []int, pivot int) []int {
	seen := make(map[int]bool, len(a)+len(b))
	var out []int
	for _, l := range a {
		if absInt(l) == pivot {
			continue
		}
		if !seen[l] {
			seen[l] = true
			out = append(out, l)
		}
	}
	for _, l := range b {
		if absInt(l) == pivot {
			continue
		}
		if !seen[l] {
			seen[l] = true
			out = append(out, l)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		ai, aj := absInt(out[i]), absInt(out[j])
		if ai != aj {
			return ai < aj
		}
		return out[i] < out[j]
	})
	return out
}

func newCDCLSolver(numVars int, inputClauses [][]int) *cdclSolver {
	s := &cdclSolver{
		numVars:      numVars,
		inputClauses: make([][]int, len(inputClauses)),
		clauses:      make([]satClause, len(inputClauses)),
		val:          make([]int8, numVars+1),
		level:        make([]int, numVars+1),
		reason:       make([]int, numVars+1),
		watches:      make([][]int, 2*numVars),
		activity:     make([]float64, numVars+1),
		varInc:       1.0,
	}
	for i := range s.reason {
		s.reason[i] = -1
	}
	for i, cl := range inputClauses {
		s.inputClauses[i] = slices.Clone(cl)
	}
	return s
}

func (s *cdclSolver) litValue(lit int) int8 {
	v := s.val[absInt(lit)]
	if lit < 0 {
		return -v
	}
	return v
}

func (s *cdclSolver) decisionLevel() int {
	return len(s.trailLim)
}

func (s *cdclSolver) enqueue(lit int, reasonID int) {
	v := absInt(lit)
	if lit > 0 {
		s.val[v] = 1
	} else {
		s.val[v] = -1
	}
	s.level[v] = s.decisionLevel()
	s.reason[v] = reasonID
	s.trail = append(s.trail, lit)
}

func (s *cdclSolver) backtrack(targetLevel int) {
	if s.decisionLevel() <= targetLevel {
		return
	}
	lim := s.trailLim[targetLevel]
	for i := len(s.trail) - 1; i >= lim; i-- {
		v := absInt(s.trail[i])
		s.val[v] = 0
		s.level[v] = 0
		s.reason[v] = -1
	}
	s.trail = s.trail[:lim]
	s.trailLim = s.trailLim[:targetLevel]
	s.qHead = lim
}

func (s *cdclSolver) attachWatch(clauseID int) {
	lits := s.clauses[clauseID].lits
	if len(lits) >= 2 {
		s.watches[litIdx(lits[0])] = append(s.watches[litIdx(lits[0])], clauseID)
		s.watches[litIdx(lits[1])] = append(s.watches[litIdx(lits[1])], clauseID)
	}
}

func (s *cdclSolver) bumpActivity(v int) {
	s.activity[v] += s.varInc
	if s.activity[v] > 1e100 {
		for i := 1; i <= s.numVars; i++ {
			s.activity[i] *= 1e-100
		}
		s.varInc *= 1e-100
	}
}

func (s *cdclSolver) decayActivity() {
	s.varInc /= 0.95
}

func (s *cdclSolver) addResolutionStep(leftID, rightID, pivot int, resLits []int) int {
	id := len(s.clauses)
	s.clauses = append(s.clauses, satClause{
		id:      id,
		lits:    slices.Clone(resLits),
		learned: true,
	})
	s.steps = append(s.steps, ResolutionStep{
		ClauseID: id,
		Left:     leftID,
		Right:    rightID,
		Pivot:    pivot,
		Lits:     slices.Clone(resLits),
	})
	return id
}

// propagate performs unit propagation using 2-watched literals.
// Returns the conflicting clause ID, or -1 if no conflict occurred.
func (s *cdclSolver) propagate() int {
	for s.qHead < len(s.trail) {
		p := s.trail[s.qHead]
		s.qHead++

		falseLit := -p
		wIdx := litIdx(falseLit)
		ws := s.watches[wIdx]
		keep := 0
		conflict := -1

		for i := 0; i < len(ws); i++ {
			cID := ws[i]
			lits := s.clauses[cID].lits
			// Make sure falseLit is at lits[1].
			if lits[0] == falseLit {
				lits[0], lits[1] = lits[1], lits[0]
			}
			// If the other watched literal is already true, clause is satisfied.
			if s.litValue(lits[0]) == 1 {
				ws[keep] = cID
				keep++
				continue
			}
			// Search for a non-false replacement literal.
			found := false
			for k := 2; k < len(lits); k++ {
				if s.litValue(lits[k]) != -1 {
					lits[1], lits[k] = lits[k], lits[1]
					newIdx := litIdx(lits[1])
					s.watches[newIdx] = append(s.watches[newIdx], cID)
					found = true
					break
				}
			}
			if found {
				continue
			}
			// No replacement found: keep watching falseLit.
			ws[keep] = cID
			keep++
			if s.litValue(lits[0]) == -1 {
				conflict = cID
				// Preserve remaining watches before returning conflict.
				for j := i + 1; j < len(ws); j++ {
					ws[keep] = ws[j]
					keep++
				}
				break
			}
			// Unit propagate lits[0].
			s.enqueue(lits[0], cID)
		}
		s.watches[wIdx] = ws[:keep]
		if conflict != -1 {
			return conflict
		}
	}
	return -1
}

// analyzeConflict performs 1-UIP conflict analysis (or full level-0 resolution
// to the empty clause), emitting binary ResolutionSteps along the way.
// Returns (learnedClauseID, backtrackLevel, derivedEmpty).
func (s *cdclSolver) analyzeConflict(conflictID int) (int, int, bool) {
	dl := s.decisionLevel()
	curID := conflictID
	curLits := slices.Clone(s.clauses[conflictID].lits)

	inCur := make(map[int]bool, len(curLits))
	numAtDL := 0
	for _, l := range curLits {
		inCur[l] = true
		v := absInt(l)
		s.bumpActivity(v)
		if s.level[v] == dl {
			numAtDL++
		}
	}

	for idx := len(s.trail) - 1; idx >= 0; idx-- {
		if dl == 0 && len(curLits) == 0 {
			return curID, -1, true
		}
		if dl > 0 && numAtDL <= 1 {
			break
		}
		pLit := s.trail[idx]
		if !inCur[-pLit] {
			continue
		}
		v := absInt(pLit)
		rID := s.reason[v]
		if rID < 0 {
			// Decision literal; cannot resolve further.
			break
		}
		resLits := resolveSortedLits(curLits, s.clauses[rID].lits, v)
		curID = s.addResolutionStep(curID, rID, v, resLits)
		curLits = resLits

		clear(inCur)
		numAtDL = 0
		for _, l := range curLits {
			inCur[l] = true
			lv := absInt(l)
			s.bumpActivity(lv)
			if s.level[lv] == dl {
				numAtDL++
			}
		}
	}

	s.decayActivity()

	if len(curLits) == 0 {
		return curID, -1, true
	}

	// Place the 1-UIP literal (at level dl) at index 0, and a literal with the
	// highest level < dl at index 1 (for 2-watched literals).
	uipIdx := 0
	for i, l := range curLits {
		if s.level[absInt(l)] == dl {
			uipIdx = i
			break
		}
	}
	curLits[0], curLits[uipIdx] = curLits[uipIdx], curLits[0]

	btLevel := 0
	if len(curLits) > 1 {
		maxIdx := 1
		btLevel = s.level[absInt(curLits[1])]
		for i := 2; i < len(curLits); i++ {
			if lv := s.level[absInt(curLits[i])]; lv > btLevel {
				btLevel = lv
				maxIdx = i
			}
		}
		curLits[1], curLits[maxIdx] = curLits[maxIdx], curLits[1]
	}

	// Update watched ordering in the stored clause (steps retains sorted Lits).
	s.clauses[curID].lits = curLits
	return curID, btLevel, false
}

func (s *cdclSolver) pickBranchVar() int {
	best := 0
	bestAct := -1.0
	for v := 1; v <= s.numVars; v++ {
		if s.val[v] == 0 && s.activity[v] > bestAct {
			best = v
			bestAct = s.activity[v]
		}
	}
	return best
}

// SolveCNF runs the pure-Go CDCL SAT solver on numVars variables (1..numVars)
// and clauses. If satisfiable, sat=true and model[v-1] gives the truth value
// of variable v. If unsatisfiable, sat=false and trace contains a complete
// binary resolution proof DAG deriving the empty clause.
func SolveCNF(numVars int, clauses [][]int) (sat bool, model []bool, trace *ResolutionTrace) {
	s := newCDCLSolver(numVars, clauses)

	// Initialize input clauses.
	for i, raw := range clauses {
		norm, taut := normalizeClauseLits(raw)
		if taut {
			// Tautological clause is always satisfied; store empty placeholder not watched.
			s.clauses[i] = satClause{id: i, lits: nil}
			continue
		}
		s.clauses[i] = satClause{id: i, lits: norm}
		if len(norm) == 0 {
			return false, nil, &ResolutionTrace{
				NumVars:       numVars,
				InputClauses:  s.inputClauses,
				Steps:         nil,
				EmptyClauseID: i,
			}
		}
		if len(norm) == 1 {
			lit := norm[0]
			lv := s.litValue(lit)
			if lv == -1 {
				// Direct level-0 unit contradiction: resolve with the trail reasons!
				emptyID, _, _ := s.analyzeConflict(i)
				return false, nil, &ResolutionTrace{
					NumVars:       numVars,
					InputClauses:  s.inputClauses,
					Steps:         s.steps,
					EmptyClauseID: emptyID,
				}
			}
			if lv == 0 {
				s.enqueue(lit, i)
			}
			continue
		}
		s.attachWatch(i)
	}

	// Main CDCL loop.
	for {
		conflict := s.propagate()
		if conflict != -1 {
			learnedID, btLevel, empty := s.analyzeConflict(conflict)
			if empty {
				return false, nil, &ResolutionTrace{
					NumVars:       numVars,
					InputClauses:  s.inputClauses,
					Steps:         s.steps,
					EmptyClauseID: learnedID,
				}
			}
			s.attachWatch(learnedID)
			s.backtrack(btLevel)
			s.enqueue(s.clauses[learnedID].lits[0], learnedID)
			continue
		}

		v := s.pickBranchVar()
		if v == 0 {
			// All variables assigned with no conflict -> SAT!
			model = make([]bool, numVars)
			for i := 1; i <= numVars; i++ {
				model[i-1] = s.val[i] == 1
			}
			return true, model, nil
		}
		s.trailLim = append(s.trailLim, len(s.trail))
		s.enqueue(v, -1)
	}
}

// -----------------------------------------------------------------------------
// Resolution DAG -> DTT Proof Term Compiler (linear-size via kernel.Let)
// -----------------------------------------------------------------------------

// CompileResolutionProof compiles a binary resolution UNSAT trace into a
// closed, kernel-checkable DTT proof term of CNFGoalProp(g):
//
//	ClauseProp(C_0) -> ... -> ClauseProp(C_{m-1}) -> False
//
// Uses pure intuitionistic Or.rec + False.rec with Let-sharing of derived
// clauses so the proof term size and kernel checking time are linear in the
// number of reachable resolution steps.
func CompileResolutionProof(g CNFGoal, trace *ResolutionTrace) (kernel.Term, error) {
	if trace == nil {
		return nil, fmt.Errorf("sat: nil resolution trace")
	}
	numInputs := len(g.Clauses)

	// Map clauseID -> step index for derived clauses.
	stepByID := make(map[int]ResolutionStep, len(trace.Steps))
	for _, st := range trace.Steps {
		stepByID[st.ClauseID] = st
	}

	// Collect only reachable derived clauses from EmptyClauseID.
	reachable := make(map[int]bool)
	var visit func(cid int) error
	visit = func(cid int) error {
		if cid < numInputs {
			if cid < 0 {
				return fmt.Errorf("sat: invalid negative clause ID %d", cid)
			}
			return nil
		}
		if reachable[cid] {
			return nil
		}
		st, ok := stepByID[cid]
		if !ok {
			return fmt.Errorf("sat: missing resolution step for clause ID %d", cid)
		}
		reachable[cid] = true
		if err := visit(st.Left); err != nil {
			return err
		}
		return visit(st.Right)
	}
	if err := visit(trace.EmptyClauseID); err != nil {
		return nil, err
	}

	// Filter steps to reachable ones in topological order.
	usedSteps := make([]ResolutionStep, 0, len(reachable))
	for _, st := range trace.Steps {
		if reachable[st.ClauseID] {
			usedSteps = append(usedSteps, st)
		}
	}

	// clauseLits returns the exact literal list matching the DTT type of cid.
	clauseLits := func(cid int) []int {
		if cid < numInputs {
			return g.Clauses[cid]
		}
		return stepByID[cid].Lits
	}

	// Assign outer-to-inner binder positions:
	// input clauses occupy 0 .. numInputs-1;
	// usedSteps[k] occupies numInputs + k.
	bindPos := make(map[int]int, numInputs+len(usedSteps))
	for i := 0; i < numInputs; i++ {
		bindPos[i] = i
	}
	for k, st := range usedSteps {
		bindPos[st.ClauseID] = numInputs + k
	}

	// Innermost body at depth totalDepth = numInputs + len(usedSteps):
	// returns the bound proof of False (EmptyClauseID).
	totalDepth := numInputs + len(usedSteps)
	emptyPos, ok := bindPos[trace.EmptyClauseID]
	if !ok {
		return nil, fmt.Errorf("sat: empty clause ID %d not bound", trace.EmptyClauseID)
	}
	body := kernel.Term(kernel.Var(totalDepth - 1 - emptyPos))

	// Wrap let-bindings from innermost to outermost.
	for k := len(usedSteps) - 1; k >= 0; k-- {
		st := usedSteps[k]
		depth := numInputs + k

		shiftedAtoms := make([]kernel.Term, len(g.Atoms))
		for i, a := range g.Atoms {
			shiftedAtoms[i] = Shift(a, depth, 0)
		}

		leftVar := kernel.Var(depth - 1 - bindPos[st.Left])
		rightVar := kernel.Var(depth - 1 - bindPos[st.Right])
		leftLits := clauseLits(st.Left)
		rightLits := clauseLits(st.Right)

		stepProof, err := compileBinaryResolution(shiftedAtoms, leftLits, rightLits, leftVar, rightVar, st.Pivot, st.Lits)
		if err != nil {
			return nil, fmt.Errorf("sat: compile step %d: %w", st.ClauseID, err)
		}
		stepTy := ClauseProp(shiftedAtoms, st.Lits)
		body = kernel.Let(fmt.Sprintf("r%d", st.ClauseID), stepTy, stepProof, body)
	}

	// Wrap outer lambdas for the input clauses.
	for i := numInputs - 1; i >= 0; i-- {
		shiftedAtoms := make([]kernel.Term, len(g.Atoms))
		for j, a := range g.Atoms {
			shiftedAtoms[j] = Shift(a, i, 0)
		}
		body = kernel.Lam(fmt.Sprintf("c%d", i), ClauseProp(shiftedAtoms, g.Clauses[i]), body)
	}
	return body, nil
}

// compileBinaryResolution builds a DTT proof of ClauseProp(atoms, resLits)
// from hLeft : ClauseProp(atoms, leftLits) and hRight : ClauseProp(atoms, rightLits)
// by eliminating the clauses via Or.rec and canceling +pivot against -pivot.
func compileBinaryResolution(atoms []kernel.Term, leftLits, rightLits []int, hLeft, hRight kernel.Term, pivot int, resLits []int) (kernel.Term, error) {
	posLit := pivot
	negLit := -pivot

	// Orient so posLits contains +pivot and negLits contains -pivot.
	posLits, negLits := leftLits, rightLits
	hPos, hNeg := hLeft, hRight
	if !slices.Contains(posLits, posLit) {
		posLits, negLits = rightLits, leftLits
		hPos, hNeg = hRight, hLeft
	}
	if !slices.Contains(posLits, posLit) || !slices.Contains(negLits, negLit) {
		return nil, fmt.Errorf("pivot %d does not appear with opposite signs in %v and %v", pivot, leftLits, rightLits)
	}

	target := ClauseProp(atoms, resLits)

	// Eliminate hPos: on any literal != +pivot, inject into resLits;
	// on +pivot (hP : P), eliminate hNeg to either inject or derive False.
	return elimClause(atoms, posLits, hPos, target, func(lit int, hLit kernel.Term, d1 int) (kernel.Term, error) {
		atoms1 := shiftAtoms(atoms, d1)
		if lit != posLit {
			return injectLit(atoms1, resLits, lit, hLit)
		}
		// lit == +pivot: hLit has type atoms1[pivot-1].
		hNeg1 := Shift(hNeg, d1, 0)
		target1 := Shift(target, d1, 0)
		return elimClause(atoms1, negLits, hNeg1, target1, func(lit2 int, hLit2 kernel.Term, d2 int) (kernel.Term, error) {
			atoms2 := shiftAtoms(atoms1, d2)
			if lit2 != negLit {
				return injectLit(atoms2, resLits, lit2, hLit2)
			}
			// lit2 == -pivot: hLit2 has type Not (atoms2[pivot-1]),
			// Shift(hLit, d2, 0) has type atoms2[pivot-1].
			hFalse := kernel.App(hLit2, Shift(hLit, d2, 0))
			if len(resLits) == 0 {
				return hFalse, nil
			}
			return MkFalseRec(LevelZero, Shift(target1, d2, 0), hFalse), nil
		})
	})
}

func shiftAtoms(atoms []kernel.Term, delta int) []kernel.Term {
	if delta == 0 {
		return atoms
	}
	out := make([]kernel.Term, len(atoms))
	for i, a := range atoms {
		out[i] = Shift(a, delta, 0)
	}
	return out
}

// elimClause eliminates hClause : ClauseProp(atoms, lits) into target by
// invoking onLit(lit, hLit, addedDepth) for each disjunct literal in lits.
func elimClause(
	atoms []kernel.Term,
	lits []int,
	hClause kernel.Term,
	target kernel.Term,
	onLit func(lit int, hLit kernel.Term, addedDepth int) (kernel.Term, error),
) (kernel.Term, error) {
	if len(lits) == 0 {
		return MkFalseRec(LevelZero, target, hClause), nil
	}
	if len(lits) == 1 {
		return onLit(lits[0], hClause, 0)
	}
	headProp := LiteralProp(atoms, lits[0])
	tailProp := ClauseProp(atoms, lits[1:])

	leftBody, err := onLit(lits[0], kernel.Var(0), 1)
	if err != nil {
		return nil, err
	}
	rightBody, err := elimClause(
		shiftAtoms(atoms, 1),
		lits[1:],
		kernel.Var(0),
		Shift(target, 1, 0),
		func(lit int, hLit kernel.Term, d int) (kernel.Term, error) {
			return onLit(lit, hLit, d+1)
		},
	)
	if err != nil {
		return nil, err
	}
	return MkOrRec(headProp, tailProp, target,
		kernel.Lam("hl", headProp, leftBody),
		kernel.Lam("hr", tailProp, rightBody),
		hClause,
	), nil
}

// injectLit injects hLit : LiteralProp(atoms, lit) into ClauseProp(atoms, resLits).
func injectLit(atoms []kernel.Term, resLits []int, lit int, hLit kernel.Term) (kernel.Term, error) {
	idx := slices.Index(resLits, lit)
	if idx < 0 {
		return nil, fmt.Errorf("literal %d not found in resolvent %v", lit, resLits)
	}
	if len(resLits) == 1 {
		return hLit, nil
	}
	var cur kernel.Term
	if idx == len(resLits)-1 {
		cur = hLit
	} else {
		cur = MkOrInl(LiteralProp(atoms, resLits[idx]), ClauseProp(atoms, resLits[idx+1:]), hLit)
	}
	for i := idx - 1; i >= 0; i-- {
		cur = MkOrInr(LiteralProp(atoms, resLits[i]), ClauseProp(atoms, resLits[i+1:]), cur)
	}
	return cur, nil
}

// SolveAndProveUNSAT solves the CNF goal g using the pure-Go CDCL SAT solver.
// If satisfiable, returns (true, model, nil, nil).
// If unsatisfiable, compiles the binary resolution proof DAG into a kernel-checkable
// DTT proof term of CNFGoalProp(g) and returns (false, nil, proof, nil).
func SolveAndProveUNSAT(env *kernel.Env, g CNFGoal) (sat bool, model []bool, proof kernel.Term, err error) {
	numVars := len(g.Atoms)
	for ci, cl := range g.Clauses {
		for _, lit := range cl {
			v := absInt(lit)
			if v < 1 || v > numVars {
				return false, nil, nil, fmt.Errorf("sat: clause %d has out-of-range literal %d (numVars=%d)", ci, lit, numVars)
			}
		}
	}
	sat, model, trace := SolveCNF(numVars, g.Clauses)
	if sat {
		return true, model, nil, nil
	}
	proof, err = CompileResolutionProof(g, trace)
	if err != nil {
		return false, nil, nil, err
	}
	return false, nil, proof, nil
}
