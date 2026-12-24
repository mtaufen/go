package verify

// Fairness configures scheduler fairness assumptions for concurrent execution
// environments.
type Fairness int

const (
	// NoFairness permits arbitrary starvation of runnable goroutines.
	NoFairness Fairness = iota
	// WeakFair requires continuously enabled goroutines to eventually step.
	WeakFair
	// StrongFair requires infinitely often enabled goroutines to eventually step.
	StrongFair
)

// EnvOpt configures an Env value.
type EnvOpt func(*Env)

// Metric identifies an execution cost or trace metric observed in CostTracked
// environments.
type Metric int

const (
	// ObserveSteps tracks abstract execution step counts.
	ObserveSteps Metric = iota
	// ObserveAllocs tracks heap allocation counts.
	ObserveAllocs
	// ObserveMemAddrs tracks accessed memory address traces.
	ObserveMemAddrs
)

// DiskModel configures crash-consistency storage semantics.
type DiskModel struct{}

// NetModel configures adversarial network delivery semantics.
type NetModel struct{}

// Env describes the execution model under which a verification property is
// checked. Env values compose via With.
type Env struct {
	concurrent     bool
	fairness       Fairness
	atomic         bool
	crashable      bool
	disk           DiskModel
	adversarialNet bool
	net            NetModel
	costTracked    bool
	metrics        uint64
}

// Sequential returns a single-goroutine sequential execution environment.
func Sequential() Env {
	return Env{}
}

// Concurrent returns a concurrent execution environment with fairness f.
func Concurrent(f Fairness) Env {
	return Env{
		concurrent: true,
		fairness:   f,
	}
}

// Atomic returns an execution environment modeling atomic indivisible steps.
func Atomic() Env {
	return Env{
		atomic: true,
	}
}

// Crashable returns an execution environment with crash/recovery semantics
// parameterized by disk model d.
func Crashable(d DiskModel) Env {
	return Env{
		crashable: true,
		disk:      d,
	}
}

// AdversarialNet returns an execution environment with adversarial network
// behavior parameterized by n.
func AdversarialNet(n NetModel) Env {
	return Env{
		adversarialNet: true,
		net:            n,
	}
}

// CostTracked returns an execution environment recording the specified metrics.
func CostTracked(metrics ...Metric) Env {
	var mask uint64
	for _, m := range metrics {
		if m >= 0 && m < 64 {
			mask |= 1 << uint(m)
		}
	}
	return Env{
		costTracked: true,
		metrics:     mask,
	}
}

// With returns a new Env combining e with all environments in others.
func (e Env) With(others ...Env) Env {
	out := e
	for _, other := range others {
		if other.concurrent {
			out.concurrent = true
			if other.fairness > out.fairness {
				out.fairness = other.fairness
			}
		}
		if other.atomic {
			out.atomic = true
		}
		if other.crashable {
			out.crashable = true
			out.disk = other.disk
		}
		if other.adversarialNet {
			out.adversarialNet = true
			out.net = other.net
		}
		if other.costTracked {
			out.costTracked = true
			out.metrics |= other.metrics
		}
	}
	return out
}
