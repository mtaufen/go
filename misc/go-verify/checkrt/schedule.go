package checkrt

import (
	"encoding/json"
	"slices"
)

// SchedChoice records a single deterministic scheduling decision.
type SchedChoice struct {
	Step       int    `json:"step"`
	Kind       string `json:"kind"` // "goroutine", "select", "fault"
	Site       uint32 `json:"site,omitempty"`
	ChosenGID  uint64 `json:"chosen_gid,omitempty"`
	ChosenCase int    `json:"chosen_case,omitempty"`
	NumReady   int    `json:"num_ready,omitempty"`
}

// FaultEvent records a virtual disk or network fault injected during a run.
type FaultEvent struct {
	Step   int    `json:"step"`
	Kind   string `json:"kind"` // "crash", "drop", "reorder", "duplicate", "partition", "heal"
	Target string `json:"target,omitempty"`
	Detail string `json:"detail,omitempty"`
}

// TraceEvent records a single observable event in a counterexample trace.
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

// Schedule is a complete, JSON-serializable, deterministically replayable
// schedule for a single execution.
type Schedule struct {
	Seed        uint64        `json:"seed"`
	InputSeed   uint64        `json:"input_seed"`
	Choices     []SchedChoice `json:"choices"`
	MapSeeds    []uint64      `json:"map_seeds,omitempty"`
	FaultEvents []FaultEvent  `json:"fault_events,omitempty"`
}

// Clone returns a deep copy of s.
func (s Schedule) Clone() Schedule {
	return Schedule{
		Seed:        s.Seed,
		InputSeed:   s.InputSeed,
		Choices:     slices.Clone(s.Choices),
		MapSeeds:    slices.Clone(s.MapSeeds),
		FaultEvents: slices.Clone(s.FaultEvents),
	}
}

// RunSummary summarizes a secondary execution (e.g., the second trace of a
// NonInterference or Refines counterexample).
type RunSummary struct {
	Seed         uint64       `json:"seed"`
	InputSeed    uint64       `json:"input_seed"`
	Steps        int          `json:"steps"`
	Observations []string     `json:"observations,omitempty"`
	Trace        []TraceEvent `json:"trace,omitempty"`
}

// Counterexample describes a concrete property violation with its replayable
// schedule and trace.
type Counterexample struct {
	Kind       string       `json:"kind"` // "assertion_failed", "data_race", "deadlock", "panic", "liveness_failed", "non_interference", "refinement_failed", "step_limit"
	Message    string       `json:"message"`
	Property   string       `json:"property,omitempty"`
	Schedule   Schedule     `json:"schedule"`
	Trace      []TraceEvent `json:"trace,omitempty"`
	SecondRun  *RunSummary  `json:"second_run,omitempty"`
	ReplayHint string       `json:"replay_hint,omitempty"`
}

// PropertyResult summarizes the verification outcome of a single property.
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

// EncodeScheduleJSON deterministically encodes s as indented JSON.
func EncodeScheduleJSON(s Schedule) ([]byte, error) {
	return json.MarshalIndent(s, "", "  ")
}

// DecodeScheduleJSON decodes a Schedule from JSON.
func DecodeScheduleJSON(data []byte) (Schedule, error) {
	var s Schedule
	err := json.Unmarshal(data, &s)
	return s, err
}

// EncodeCounterexampleJSON deterministically encodes ce as indented JSON.
func EncodeCounterexampleJSON(ce Counterexample) ([]byte, error) {
	return json.MarshalIndent(ce, "", "  ")
}

// DecodeCounterexampleJSON decodes a Counterexample from JSON.
func DecodeCounterexampleJSON(data []byte) (Counterexample, error) {
	var ce Counterexample
	err := json.Unmarshal(data, &ce)
	return ce, err
}

// ShrinkSchedule performs simple delta-debugging on sched.Choices to find a
// shorter schedule prefix/subset that still satisfies reproduces.
func ShrinkSchedule(sched Schedule, reproduces func(Schedule) bool) Schedule {
	best := sched.Clone()
	if len(best.Choices) <= 1 || reproduces == nil {
		return best
	}

	// First try binary-searching for the shortest failing prefix.
	lo, hi := 1, len(best.Choices)
	for lo < hi {
		mid := lo + (hi-lo)/2
		cand := best.Clone()
		cand.Choices = cand.Choices[:mid]
		if reproduces(cand) {
			best = cand
			hi = mid
		} else {
			lo = mid + 1
		}
	}

	// Next try removing individual non-essential choices.
	for i := len(best.Choices) - 1; i >= 0 && len(best.Choices) > 1; i-- {
		cand := best.Clone()
		cand.Choices = append(cand.Choices[:i], cand.Choices[i+1:]...)
		if reproduces(cand) {
			best = cand
		}
	}
	return best
}
