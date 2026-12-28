// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package verifycheck

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
)

// SchedChoice records a single nondeterministic decision made by the scheduler.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.SchedChoice verbatim.
type SchedChoice struct {
	Step       int    `json:"step"`
	Kind       string `json:"kind"` // "goroutine", "select", "fault"
	Site       uint32 `json:"site,omitempty"`
	ChosenGID  uint64 `json:"chosen_gid,omitempty"`
	ChosenCase int    `json:"chosen_case,omitempty"`
	NumReady   int    `json:"num_ready,omitempty"`
}

// FaultEvent records a virtual fault injection event during a scheduled run.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.FaultEvent verbatim.
type FaultEvent struct {
	Step   int    `json:"step"`
	Kind   string `json:"kind"` // "crash", "drop", "reorder", "duplicate", "partition", "heal"
	Target string `json:"target,omitempty"`
	Detail string `json:"detail,omitempty"`
}

// TraceEvent records a human-readable execution event for counterexample reporting.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.TraceEvent verbatim.
type TraceEvent struct {
	Step   int    `json:"step"`
	GID    uint64 `json:"gid"`
	Kind   string `json:"kind"`
	Detail string `json:"detail,omitempty"`
	Site   uint32 `json:"site,omitempty"`
	ObjID  uint64 `json:"obj_id,omitempty"`
	Offset uint64 `json:"offset,omitempty"`
	Size   uint64 `json:"size,omitempty"`
}

// Schedule is a deterministic replayable execution schedule.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.Schedule verbatim.
type Schedule struct {
	Seed        uint64        `json:"seed"`
	InputSeed   uint64        `json:"input_seed"`
	Choices     []SchedChoice `json:"choices"`
	MapSeeds    []uint64      `json:"map_seeds,omitempty"`
	FaultEvents []FaultEvent  `json:"fault_events,omitempty"`
}

// RunSummary captures one execution in a 2-safety / refinement counterexample.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.RunSummary verbatim.
type RunSummary struct {
	Seed         uint64       `json:"seed"`
	InputSeed    uint64       `json:"input_seed"`
	Steps        int          `json:"steps"`
	Observations []string     `json:"observations,omitempty"`
	Trace        []TraceEvent `json:"trace,omitempty"`
}

// Counterexample captures a reproducible property violation.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.Counterexample verbatim.
type Counterexample struct {
	Kind       string       `json:"kind"` // "assertion_failed", "data_race", "deadlock", "panic", "liveness_failed", "non_interference", "refinement_failed", "step_limit"
	Message    string       `json:"message"`
	Property   string       `json:"property,omitempty"`
	Schedule   Schedule     `json:"schedule"`
	Trace      []TraceEvent `json:"trace,omitempty"`
	SecondRun  *RunSummary  `json:"second_run,omitempty"`
	ReplayHint string       `json:"replay_hint,omitempty"`
}

// PropertyResult summarizes the Rung 1 checking outcome for one property.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.PropertyResult verbatim.
type PropertyResult struct {
	Name           string          `json:"name"`
	PropKind       string          `json:"prop_kind"`
	Status         string          `json:"status"` // "checked", "bounded_check", "skipped", "failed"
	Schedules      int             `json:"schedules"`
	Bounded        bool            `json:"bounded,omitempty"`
	Note           string          `json:"note,omitempty"`
	DirtyGlobals   bool            `json:"dirty_globals,omitempty"`
	Counterexample *Counterexample `json:"counterexample,omitempty"`
}

// AuditResult summarizes a Rung 1 runtime audit of AssumeContract,
// AssumeRelContract, or RefModel.
// Its JSON schema matches github.com/mtaufen/go-verify/checkrt.AuditResult verbatim.
type AuditResult struct {
	Kind           string          `json:"kind"` // "assume_contract", "assume_rel_contract", "ref_model"
	Target         string          `json:"target"`
	Status         string          `json:"status"` // "passed", "failed", "inconclusive", "audit_skipped"
	Trials         int             `json:"trials"`
	PassedTrials   int             `json:"passed_trials"`
	Note           string          `json:"note,omitempty"`
	Counterexample *Counterexample `json:"counterexample,omitempty"`
}

// CheckReport is the JSON wire report produced by the Rung 1 check driver and
// ingested by cmd/verify in -mode=check and -mode=all.
type CheckReport struct {
	PkgPath    string           `json:"pkg_path"`
	Seed       uint64           `json:"seed"`
	Schedules  int              `json:"schedules"`
	Replay     string           `json:"replay,omitempty"`
	Isolate    bool             `json:"isolate,omitempty"`
	Properties []PropertyResult `json:"properties,omitempty"`
	Audits     []AuditResult    `json:"audits,omitempty"`
}

// ReadReport decodes a CheckReport JSON file from path.
func ReadReport(path string) (*CheckReport, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read check report %s: %w", path, err)
	}
	var r CheckReport
	if err := json.Unmarshal(data, &r); err != nil {
		return nil, fmt.Errorf("decode check report %s: %w", path, err)
	}
	return &r, nil
}

// WriteReport encodes r as indented JSON and writes it to path.
func WriteReport(path string, r *CheckReport) error {
	if r == nil {
		return fmt.Errorf("write check report %s: nil report", path)
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return fmt.Errorf("mkdir for check report %s: %w", path, err)
	}
	data, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return fmt.Errorf("encode check report: %w", err)
	}
	data = append(data, '\n')
	if err := os.WriteFile(path, data, 0o600); err != nil {
		return fmt.Errorf("write check report %s: %w", path, err)
	}
	return nil
}

// LoadReplaySchedule loads a deterministic replay Schedule from path.
// It accepts:
//  1. A Counterexample JSON file (with a top-level "schedule" object),
//  2. A go verify -json output file (with a non-empty "counterexamples" array),
//  3. A CheckReport JSON file (with a property containing a counterexample), or
//  4. A raw Schedule JSON file.
func LoadReplaySchedule(path string) (*Schedule, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read replay file %s: %w", path, err)
	}

	var envelope struct {
		Schedule        *Schedule        `json:"schedule"`
		Counterexamples []Counterexample `json:"counterexamples"`
		Properties      []PropertyResult `json:"properties"`
		Audits          []AuditResult    `json:"audits"`
	}
	if err := json.Unmarshal(data, &envelope); err != nil {
		return nil, fmt.Errorf("decode replay file %s: %w", path, err)
	}
	if envelope.Schedule != nil {
		return envelope.Schedule, nil
	}
	if len(envelope.Counterexamples) > 0 {
		s := envelope.Counterexamples[0].Schedule
		return &s, nil
	}
	for _, p := range envelope.Properties {
		if p.Counterexample != nil {
			s := p.Counterexample.Schedule
			return &s, nil
		}
	}
	for _, a := range envelope.Audits {
		if a.Counterexample != nil {
			s := a.Counterexample.Schedule
			return &s, nil
		}
	}

	var raw map[string]json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil || raw == nil {
		return nil, fmt.Errorf("decode replay schedule %s: expected JSON object", path)
	}
	_, hasChoices := raw["choices"]
	_, hasSeed := raw["seed"]
	_, hasInputSeed := raw["input_seed"]
	if !hasChoices && !hasSeed && !hasInputSeed {
		return nil, fmt.Errorf("replay file %s does not contain a schedule or counterexample", path)
	}

	var sched Schedule
	if err := json.Unmarshal(data, &sched); err != nil {
		return nil, fmt.Errorf("decode replay schedule %s: %w", path, err)
	}
	return &sched, nil
}
