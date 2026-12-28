package faultcost

// StorageFS is the minimal crash-aware storage interface satisfied by verify.VirtualFS.
type StorageFS interface {
	WriteFile(path string, data []byte) error
	ReadFile(path string) ([]byte, error)
	Fsync() error
	CrashAndRestart()
}

// Transport is the minimal message transport interface satisfied by verify.VirtualNet.
type Transport interface {
	Send(from, to string, payload []byte) error
	Recv(node string) (from string, payload []byte, ok bool)
}

// CommitRecord writes a payload and commit marker with explicit fsync barriers
// so that recovery after a crash never observes a commit without its payload.
func CommitRecord(fs StorageFS, payload string) error {
	if err := fs.WriteFile("wal.data", []byte(payload)); err != nil {
		return err
	}
	if err := fs.Fsync(); err != nil {
		return err
	}
	if err := fs.WriteFile("wal.commit", []byte("committed")); err != nil {
		return err
	}
	return fs.Fsync()
}

// RecoverRecord reads the committed payload after a crash/restart.
func RecoverRecord(fs StorageFS) (string, bool) {
	if _, err := fs.ReadFile("wal.commit"); err != nil {
		return "", false
	}
	data, err := fs.ReadFile("wal.data")
	if err != nil {
		return "", false
	}
	return string(data), true
}

// DeliverWithRetry retries sending a heartbeat until delivered under
// adversarial network conditions with eventual delivery.
func DeliverWithRetry(tr Transport, from, to, msg string, maxAttempts int) bool {
	payload := []byte(msg)
	for i := 0; i < maxAttempts; i++ {
		_ = tr.Send(from, to, payload)
		if sender, got, ok := tr.Recv(to); ok && sender == from && string(got) == msg {
			return true
		}
	}
	return false
}

// ChecksumNoAlloc computes a pure zero-allocation digest.
func ChecksumNoAlloc(a, b int) int {
	return (a*31 + b*17) ^ 0x5a5a
}

// DefaultLookupTable is a read-only S-box lookup table in global memory.
var DefaultLookupTable = [8]int{11, 22, 33, 44, 55, 66, 77, 88}

// ConstantTimeLookup selects table[secretIdx] without secret-dependent
// control-flow branches or secret-indexed memory reads.
func ConstantTimeLookup(table []int, secretIdx int) int {
	var acc int
	for i := 0; i < len(table); i++ {
		diff := uint64(i ^ secretIdx)
		isZero := (^diff & (diff - 1)) >> 63
		mask := -int(isZero)
		acc |= table[i] & mask
	}
	return acc
}
