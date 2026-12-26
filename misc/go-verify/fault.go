package verify

import (
	"errors"
	"io/fs"
	"net"
)

// VirtualFS models a crash-consistent virtual filesystem for verification runs.
// It embeds io/fs.FS so code under test can read files via standard library
// fs.FS helpers alongside explicit write, sync, and crash operations.
type VirtualFS interface {
	fs.FS
	WriteFile(path string, data []byte) error
	Append(path string, data []byte) error
	ReadFile(path string) ([]byte, error)
	Rename(oldPath, newPath string) error
	Remove(path string) error
	Fsync() error
	CrashAndRestart()
}

// VirtualNet models an adversarial virtual network supporting both
// message-level operations and standard library net.Listener/net.Conn
// transports.
type VirtualNet interface {
	Send(from, to string, payload []byte) error
	Recv(node string) (from string, payload []byte, ok bool)
	Listen(addr string) (net.Listener, error)
	Dial(from, addr string) (net.Conn, error)
	Partition(a, b string)
	Heal()
}

// MemAccess records a single memory read or write event in an execution trace.
type MemAccess struct {
	Write  bool
	ObjID  uint64
	Offset uintptr
	Size   uintptr
}

// TraceMetrics summarizes cost and trace observations collected during a Run.
type TraceMetrics struct {
	Steps    int64
	Allocs   int64
	MemAddrs []MemAccess
}

var (
	errNoVirtualNet = errors.New("verify: virtual net not configured")
	defaultNoopFS   VirtualFS  = noopVirtualFS{}
	defaultNoopNet  VirtualNet = noopVirtualNet{}
)

type noopVirtualFS struct{}

func (noopVirtualFS) Open(name string) (fs.File, error) {
	return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrNotExist}
}

func (noopVirtualFS) WriteFile(path string, data []byte) error {
	_, _ = path, data
	return nil
}

func (noopVirtualFS) Append(path string, data []byte) error {
	_, _ = path, data
	return nil
}

func (noopVirtualFS) ReadFile(path string) ([]byte, error) {
	return nil, &fs.PathError{Op: "read", Path: path, Err: fs.ErrNotExist}
}

func (noopVirtualFS) Rename(oldPath, newPath string) error {
	_, _ = oldPath, newPath
	return nil
}

func (noopVirtualFS) Remove(path string) error {
	_ = path
	return nil
}

func (noopVirtualFS) Fsync() error {
	return nil
}

func (noopVirtualFS) CrashAndRestart() {}

type noopVirtualNet struct{}

func (noopVirtualNet) Send(from, to string, payload []byte) error {
	_, _, _ = from, to, payload
	return nil
}

func (noopVirtualNet) Recv(node string) (from string, payload []byte, ok bool) {
	_ = node
	return "", nil, false
}

func (noopVirtualNet) Listen(addr string) (net.Listener, error) {
	_ = addr
	return nil, errNoVirtualNet
}

func (noopVirtualNet) Dial(from, addr string) (net.Conn, error) {
	_, _ = from, addr
	return nil, errNoVirtualNet
}

func (noopVirtualNet) Partition(a, b string) {
	_, _ = a, b
}

func (noopVirtualNet) Heal() {}
