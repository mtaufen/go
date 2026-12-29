// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package smtverify

import (
	"fmt"
	"sort"

	"cmd/compile/internal/ssaexport"
)

const (
	maxUnrollRounds = 64
	maxUnrolledBlks = 10000
)

// unrollLoops transforms a cyclic FuncExport into an acyclic DAG by unrolling
// natural loops up to maxUnroll iterations. Back-edges leaving the final
// iteration are redirected to a synthetic block with Kind == "UnrollExceeded"
// so that bounded unrolling is never silent.
//
// If fn is already acyclic, fn is returned unchanged.
// If fn has cycles and maxUnroll <= 0, an error containing "cyclic CFG" is returned.
func unrollLoops(fn *ssaexport.FuncExport, maxUnroll int) (*ssaexport.FuncExport, error) {
	if len(fn.Blocks) == 0 {
		return fn, nil
	}
	blocksByID := make(map[int]*ssaexport.BlockDesc, len(fn.Blocks))
	for i := range fn.Blocks {
		b := &fn.Blocks[i]
		blocksByID[b.ID] = b
	}
	if !hasCycle(fn.EntryBlock, blocksByID) {
		return fn, nil
	}
	if maxUnroll <= 0 {
		return nil, fmt.Errorf("%s: cyclic CFG not supported (set MaxLoopUnroll > 0)", fn.Name)
	}

	work := cloneFuncExport(fn)
	for round := 0; round < maxUnrollRounds; round++ {
		if len(work.Blocks) > maxUnrolledBlks {
			return nil, fmt.Errorf("%s: loop unrolling exceeded %d blocks", fn.Name, maxUnrolledBlks)
		}
		bMap := make(map[int]*ssaexport.BlockDesc, len(work.Blocks))
		for i := range work.Blocks {
			b := &work.Blocks[i]
			bMap[b.ID] = b
		}
		if !hasCycle(work.EntryBlock, bMap) {
			return work, nil
		}

		reachable, dom := computeDominators(work.EntryBlock, bMap)
		reachSet := make(map[int]bool, len(reachable))
		for _, id := range reachable {
			reachSet[id] = true
		}

		// Identify back-edges u -> h where h dominates u.
		backEdges := make(map[int][]int)
		for _, u := range reachable {
			ub := bMap[u]
			for _, s := range ub.Succs {
				if dom[u][s.BlockID] {
					backEdges[s.BlockID] = append(backEdges[s.BlockID], u)
				}
			}
		}
		if len(backEdges) == 0 {
			return nil, fmt.Errorf("%s: irreducible cyclic CFG not supported", fn.Name)
		}

		// Compute natural loop bodies grouped by header h, and pick an innermost loop
		// (minimal body size, tie-broken by header ID for determinism).
		var bestHeader int
		var bestBody map[int]bool
		headers := make([]int, 0, len(backEdges))
		for h := range backEdges {
			headers = append(headers, h)
		}
		sort.Ints(headers)
		for _, h := range headers {
			body := computeNaturalLoop(h, backEdges[h], bMap, reachSet)
			if bestBody == nil || len(body) < len(bestBody) {
				bestHeader = h
				bestBody = body
			}
		}

		unrollSingleLoop(work, bestHeader, bestBody, reachSet, dom, maxUnroll)
	}

	return nil, fmt.Errorf("%s: loop unrolling did not terminate within %d rounds", fn.Name, maxUnrollRounds)
}

func cloneFuncExport(fn *ssaexport.FuncExport) *ssaexport.FuncExport {
	cp := *fn
	cp.Blocks = make([]ssaexport.BlockDesc, len(fn.Blocks))
	for i, b := range fn.Blocks {
		bc := b
		if len(b.Preds) > 0 {
			bc.Preds = append([]ssaexport.EdgeDesc(nil), b.Preds...)
		}
		if len(b.Succs) > 0 {
			bc.Succs = append([]ssaexport.EdgeDesc(nil), b.Succs...)
		}
		if len(b.Controls) > 0 {
			bc.Controls = append([]int(nil), b.Controls...)
		}
		if len(b.Values) > 0 {
			bc.Values = make([]ssaexport.ValueDesc, len(b.Values))
			for j, v := range b.Values {
				vc := v
				if len(v.Args) > 0 {
					vc.Args = append([]int(nil), v.Args...)
				}
				bc.Values[j] = vc
			}
		}
		cp.Blocks[i] = bc
	}
	return &cp
}

func hasCycle(entryID int, blocksByID map[int]*ssaexport.BlockDesc) bool {
	const (
		unvisited = 0
		visiting  = 1
		visited   = 2
	)
	state := make(map[int]int, len(blocksByID))
	var dfs func(int) bool
	dfs = func(id int) bool {
		state[id] = visiting
		b := blocksByID[id]
		if b != nil {
			for _, s := range b.Succs {
				switch state[s.BlockID] {
				case visiting:
					return true
				case unvisited:
					if dfs(s.BlockID) {
						return true
					}
				}
			}
		}
		state[id] = visited
		return false
	}
	return dfs(entryID)
}

// computeDominators returns reachable blocks in reverse postorder and dom[b][d] == true iff d dominates b.
func computeDominators(entryID int, blocksByID map[int]*ssaexport.BlockDesc) ([]int, map[int]map[int]bool) {
	seen := make(map[int]bool, len(blocksByID))
	var post []int
	var dfs func(int)
	dfs = func(id int) {
		seen[id] = true
		if b := blocksByID[id]; b != nil {
			for _, s := range b.Succs {
				if !seen[s.BlockID] {
					dfs(s.BlockID)
				}
			}
		}
		post = append(post, id)
	}
	dfs(entryID)

	rpo := make([]int, len(post))
	for i := range post {
		rpo[i] = post[len(post)-1-i]
	}

	dom := make(map[int]map[int]bool, len(rpo))
	dom[entryID] = map[int]bool{entryID: true}
	for _, b := range rpo {
		if b == entryID {
			continue
		}
		all := make(map[int]bool, len(rpo))
		for _, id := range rpo {
			all[id] = true
		}
		dom[b] = all
	}

	changed := true
	for changed {
		changed = false
		for _, bid := range rpo {
			if bid == entryID {
				continue
			}
			b := blocksByID[bid]
			var inter map[int]bool
			for _, p := range b.Preds {
				if !seen[p.BlockID] {
					continue
				}
				pdom := dom[p.BlockID]
				if inter == nil {
					inter = make(map[int]bool, len(pdom))
					for d := range pdom {
						inter[d] = true
					}
				} else {
					for d := range inter {
						if !pdom[d] {
							delete(inter, d)
						}
					}
				}
			}
			if inter == nil {
				inter = make(map[int]bool)
			}
			inter[bid] = true
			if len(inter) != len(dom[bid]) {
				dom[bid] = inter
				changed = true
			} else {
				for d := range dom[bid] {
					if !inter[d] {
						dom[bid] = inter
						changed = true
						break
					}
				}
			}
		}
	}
	return rpo, dom
}

func computeNaturalLoop(header int, sources []int, blocksByID map[int]*ssaexport.BlockDesc, reachSet map[int]bool) map[int]bool {
	body := map[int]bool{header: true}
	stack := make([]int, 0, len(sources))
	for _, u := range sources {
		if !body[u] {
			body[u] = true
			stack = append(stack, u)
		}
	}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		b := blocksByID[cur]
		if b == nil {
			continue
		}
		for _, p := range b.Preds {
			if reachSet[p.BlockID] && !body[p.BlockID] {
				body[p.BlockID] = true
				stack = append(stack, p.BlockID)
			}
		}
	}
	return body
}

func unrollSingleLoop(
	work *ssaexport.FuncExport,
	header int,
	bodySet map[int]bool,
	reachSet map[int]bool,
	dom map[int]map[int]bool,
	k int,
) {
	maxBlockID := 0
	maxValID := 0
	valDefBlock := make(map[int]int)
	valTypeID := make(map[int]int)
	origBlocksByID := make(map[int]*ssaexport.BlockDesc, len(work.Blocks))
	for i := range work.Blocks {
		b := &work.Blocks[i]
		origBlocksByID[b.ID] = b
		if b.ID > maxBlockID {
			maxBlockID = b.ID
		}
		for _, v := range b.Values {
			if v.ID > maxValID {
				maxValID = v.ID
			}
			valDefBlock[v.ID] = b.ID
			valTypeID[v.ID] = v.TypeID
		}
	}
	allocBlockID := func() int {
		maxBlockID++
		return maxBlockID
	}
	allocValID := func() int {
		maxValID++
		return maxValID
	}

	// Deterministic list of body block IDs.
	bodyIDs := make([]int, 0, len(bodySet))
	for id := range bodySet {
		bodyIDs = append(bodyIDs, id)
	}
	sort.Ints(bodyIDs)

	// Allocate block and value ID maps for each iteration 0..k-1.
	blockMap := make([]map[int]int, k)
	valMap := make([]map[int]int, k)
	blockIter := make(map[int]int, k*len(bodyIDs))
	for iter := 0; iter < k; iter++ {
		blockMap[iter] = make(map[int]int, len(bodyIDs))
		valMap[iter] = make(map[int]int)
		for _, bid := range bodyIDs {
			nbid := allocBlockID()
			blockMap[iter][bid] = nbid
			blockIter[nbid] = iter
			ob := origBlocksByID[bid]
			for _, v := range ob.Values {
				valMap[iter][v.ID] = allocValID()
			}
		}
	}
	mapVal := func(vid, iter int) int {
		if bodySet[valDefBlock[vid]] {
			return valMap[iter][vid]
		}
		return vid
	}

	origH := origBlocksByID[header]
	var preHeaderPreds []int
	var backEdgePreds []int
	for j, p := range origH.Preds {
		if !reachSet[p.BlockID] {
			continue
		}
		if bodySet[p.BlockID] {
			backEdgePreds = append(backEdgePreds, j)
		} else {
			preHeaderPreds = append(preHeaderPreds, j)
		}
	}

	// Build cloned blocks in a map by new ID so we can wire Succs/Preds cleanly.
	clonedBlocks := make([]ssaexport.BlockDesc, 0, k*len(bodyIDs)+1)
	clonedIdx := make(map[int]int, k*len(bodyIDs)+1)
	for iter := 0; iter < k; iter++ {
		for _, bid := range bodyIDs {
			ob := origBlocksByID[bid]
			nb := ssaexport.BlockDesc{
				ID:     blockMap[iter][bid],
				Kind:   ob.Kind,
				Likely: ob.Likely,
				Succs:  make([]ssaexport.EdgeDesc, len(ob.Succs)),
				AuxInt: ob.AuxInt,
				Aux:    ob.Aux,
				Pos:    ob.Pos,
			}
			if len(ob.Controls) > 0 {
				nb.Controls = make([]int, len(ob.Controls))
				for ci, cid := range ob.Controls {
					nb.Controls[ci] = mapVal(cid, iter)
				}
			}
			clonedIdx[nb.ID] = len(clonedBlocks)
			clonedBlocks = append(clonedBlocks, nb)
		}
	}
	exceedID := allocBlockID()
	clonedIdx[exceedID] = len(clonedBlocks)
	clonedBlocks = append(clonedBlocks, ssaexport.BlockDesc{
		ID:   exceedID,
		Kind: "UnrollExceeded",
	})

	getCloned := func(id int) *ssaexport.BlockDesc {
		return &clonedBlocks[clonedIdx[id]]
	}

	// Wire Preds, internal Succs, and Values for every cloned body block.
	for iter := 0; iter < k; iter++ {
		for _, bid := range bodyIDs {
			ob := origBlocksByID[bid]
			nb := getCloned(blockMap[iter][bid])

			if bid == header {
				if iter == 0 {
					for _, j := range preHeaderPreds {
						op := origH.Preds[j]
						newPredIdx := len(nb.Preds)
						nb.Preds = append(nb.Preds, ssaexport.EdgeDesc{BlockID: op.BlockID, Index: op.Index})
						if pb := origBlocksByID[op.BlockID]; pb != nil && op.Index < len(pb.Succs) {
							pb.Succs[op.Index] = ssaexport.EdgeDesc{BlockID: nb.ID, Index: newPredIdx}
						}
					}
				} else {
					for _, j := range backEdgePreds {
						op := origH.Preds[j]
						srcID := blockMap[iter-1][op.BlockID]
						newPredIdx := len(nb.Preds)
						nb.Preds = append(nb.Preds, ssaexport.EdgeDesc{BlockID: srcID, Index: op.Index})
						srcB := getCloned(srcID)
						srcB.Succs[op.Index] = ssaexport.EdgeDesc{BlockID: nb.ID, Index: newPredIdx}
					}
				}
			} else {
				for _, op := range ob.Preds {
					if !bodySet[op.BlockID] {
						continue
					}
					srcID := blockMap[iter][op.BlockID]
					newPredIdx := len(nb.Preds)
					nb.Preds = append(nb.Preds, ssaexport.EdgeDesc{BlockID: srcID, Index: op.Index})
					srcB := getCloned(srcID)
					srcB.Succs[op.Index] = ssaexport.EdgeDesc{BlockID: nb.ID, Index: newPredIdx}
				}
			}

			// Clone and remap values.
			nb.Values = make([]ssaexport.ValueDesc, 0, len(ob.Values))
			for _, ov := range ob.Values {
				nv := ov
				nv.ID = valMap[iter][ov.ID]
				if ov.Op == "Phi" {
					if bid == header {
						if iter == 0 {
							nv.Args = make([]int, 0, len(preHeaderPreds))
							for _, j := range preHeaderPreds {
								nv.Args = append(nv.Args, ov.Args[j])
							}
						} else {
							nv.Args = make([]int, 0, len(backEdgePreds))
							for _, j := range backEdgePreds {
								nv.Args = append(nv.Args, mapVal(ov.Args[j], iter-1))
							}
						}
					} else {
						nv.Args = make([]int, 0, len(ob.Preds))
						for j, op := range ob.Preds {
							if !bodySet[op.BlockID] {
								continue
							}
							nv.Args = append(nv.Args, mapVal(ov.Args[j], iter))
						}
					}
					if len(nv.Args) == 1 {
						nv.Op = "Copy"
					}
				} else if len(ov.Args) > 0 {
					nv.Args = make([]int, len(ov.Args))
					for ai, aid := range ov.Args {
						nv.Args[ai] = mapVal(aid, iter)
					}
				}
				nb.Values = append(nb.Values, nv)
			}
		}
	}

	// Wire final iteration's back-edges to the UnrollExceeded block.
	exceedB := getCloned(exceedID)
	for _, j := range backEdgePreds {
		op := origH.Preds[j]
		srcID := blockMap[k-1][op.BlockID]
		newPredIdx := len(exceedB.Preds)
		exceedB.Preds = append(exceedB.Preds, ssaexport.EdgeDesc{BlockID: srcID, Index: op.Index})
		srcB := getCloned(srcID)
		srcB.Succs[op.Index] = ssaexport.EdgeDesc{BlockID: exceedID, Index: newPredIdx}
	}

	// Rewire exit blocks (blocks outside bodySet that have at least one pred in bodySet).
	for i := range work.Blocks {
		eb := &work.Blocks[i]
		if bodySet[eb.ID] {
			continue
		}
		hasBodyPred := false
		for _, p := range eb.Preds {
			if bodySet[p.BlockID] {
				hasBodyPred = true
				break
			}
		}
		if !hasBodyPred {
			continue
		}

		oldPreds := eb.Preds
		newPreds := make([]ssaexport.EdgeDesc, 0, len(oldPreds)*k)
		for _, op := range oldPreds {
			if !bodySet[op.BlockID] {
				newIdx := len(newPreds)
				newPreds = append(newPreds, op)
				if pb := origBlocksByID[op.BlockID]; pb != nil && op.Index < len(pb.Succs) {
					pb.Succs[op.Index].Index = newIdx
				}
			} else {
				for iter := 0; iter < k; iter++ {
					srcID := blockMap[iter][op.BlockID]
					newIdx := len(newPreds)
					newPreds = append(newPreds, ssaexport.EdgeDesc{BlockID: srcID, Index: op.Index})
					srcB := getCloned(srcID)
					srcB.Succs[op.Index] = ssaexport.EdgeDesc{BlockID: eb.ID, Index: newIdx}
				}
			}
		}
		for vi := range eb.Values {
			v := &eb.Values[vi]
			if v.Op != "Phi" {
				continue
			}
			newArgs := make([]int, 0, len(newPreds))
			for j, op := range oldPreds {
				if !bodySet[op.BlockID] {
					newArgs = append(newArgs, v.Args[j])
				} else {
					for iter := 0; iter < k; iter++ {
						newArgs = append(newArgs, mapVal(v.Args[j], iter))
					}
				}
			}
			v.Args = newArgs
		}
		eb.Preds = newPreds
	}

	// Find any values defined inside bodySet that are still referenced outside bodySet
	// (non-LCSSA uses: controls, non-Phi args, or Phi args from non-body preds).
	escapedSet := make(map[int]bool)
	var escapedVals []int
	recordEscaped := func(vid int) {
		if bodySet[valDefBlock[vid]] && !escapedSet[vid] {
			escapedSet[vid] = true
			escapedVals = append(escapedVals, vid)
		}
	}
	for i := range work.Blocks {
		b := &work.Blocks[i]
		if bodySet[b.ID] || !reachSet[b.ID] {
			continue
		}
		for _, cid := range b.Controls {
			recordEscaped(cid)
		}
		for _, v := range b.Values {
			for _, aid := range v.Args {
				recordEscaped(aid)
			}
		}
	}

	// Reconstruct SSA for each escaped loop value by inserting Phis at multi-pred
	// blocks dominated by defBlock(vid) outside bodySet.
	for _, vid := range escapedVals {
		defB := valDefBlock[vid]
		region := make([]*ssaexport.BlockDesc, 0)
		inRegion := make(map[int]bool)
		for i := range work.Blocks {
			b := &work.Blocks[i]
			if bodySet[b.ID] || !reachSet[b.ID] {
				continue
			}
			if dom[b.ID][defB] {
				region = append(region, b)
				inRegion[b.ID] = true
			}
		}

		phiID := make(map[int]int)
		for _, b := range region {
			if len(b.Preds) > 1 {
				phiID[b.ID] = allocValID()
			}
		}

		memo := make(map[int]int)
		visiting := make(map[int]bool)
		var valAt func(bid int) int
		valAt = func(bid int) int {
			if res, ok := memo[bid]; ok {
				return res
			}
			if iter, ok := blockIter[bid]; ok {
				res := valMap[iter][vid]
				memo[bid] = res
				return res
			}
			if !reachSet[bid] || visiting[bid] {
				return vid
			}
			if pid, ok := phiID[bid]; ok {
				memo[bid] = pid
				return pid
			}
			visiting[bid] = true
			defer delete(visiting, bid)
			b := origBlocksByID[bid]
			if b != nil && len(b.Preds) == 1 {
				res := valAt(b.Preds[0].BlockID)
				memo[bid] = res
				return res
			}
			return vid
		}

		// Prepend newly synthesized Phis to multi-pred blocks in region.
		for _, b := range region {
			pid, ok := phiID[b.ID]
			if !ok {
				continue
			}
			args := make([]int, len(b.Preds))
			for j, p := range b.Preds {
				args[j] = valAt(p.BlockID)
			}
			phi := ssaexport.ValueDesc{
				ID:     pid,
				Op:     "Phi",
				TypeID: valTypeID[vid],
				Args:   args,
			}
			b.Values = append([]ssaexport.ValueDesc{phi}, b.Values...)
		}

		// Rewrite uses of vid outside bodySet.
		for i := range work.Blocks {
			b := &work.Blocks[i]
			if bodySet[b.ID] || !reachSet[b.ID] {
				continue
			}
			if inRegion[b.ID] {
				for ci, cid := range b.Controls {
					if cid == vid {
						b.Controls[ci] = valAt(b.ID)
					}
				}
			}
			for vi := range b.Values {
				v := &b.Values[vi]
				if v.Op == "Phi" {
					for j, aid := range v.Args {
						if aid == vid && j < len(b.Preds) {
							v.Args[j] = valAt(b.Preds[j].BlockID)
						}
					}
				} else if inRegion[b.ID] {
					for j, aid := range v.Args {
						if aid == vid {
							v.Args[j] = valAt(b.ID)
						}
					}
				}
			}
		}
	}

	// Replace original bodySet blocks with the unrolled clones + exceedBlock.
	if work.EntryBlock == header {
		work.EntryBlock = blockMap[0][header]
	}
	kept := make([]ssaexport.BlockDesc, 0, len(work.Blocks)-len(bodySet)+len(clonedBlocks))
	for _, b := range work.Blocks {
		if !bodySet[b.ID] {
			kept = append(kept, b)
		}
	}
	kept = append(kept, clonedBlocks...)
	work.Blocks = kept
}
