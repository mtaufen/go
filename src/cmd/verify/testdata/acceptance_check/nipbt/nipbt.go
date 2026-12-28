package nipbt

// KVStorage is the minimal key-value storage interface satisfied by verify.VirtualFS.
type KVStorage interface {
	WriteFile(path string, data []byte) error
	Append(path string, data []byte) error
	ReadFile(path string) ([]byte, error)
}

// ComputePublicView computes a public tag (independent of secretToken) and a
// parity bit intended for explicit declassification.
func ComputePublicView(pubID, secretToken int) (tag int, parity int) {
	tag = pubID*3 + 1
	parity = secretToken & 1
	return tag, parity
}

// PutSnapshot writes a deterministic snapshot for key in an idempotent manner.
func PutSnapshot(fs KVStorage, key string, val byte) error {
	return fs.WriteFile(key, []byte{val})
}

// RunStateMachine steps a state counter toward 0, reporting each state hash via
// onStep, and returns true once it reaches the terminal state 0.
func RunStateMachine(start int, onStep func(state uint64)) bool {
	cur := start
	for step := 0; step < 32; step++ {
		if cur <= 0 {
			onStep(0)
			return true
		}
		onStep(uint64(cur))
		cur--
	}
	return false
}
