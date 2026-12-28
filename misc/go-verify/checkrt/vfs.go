package checkrt

import (
	"bytes"
	"errors"
	"io"
	"io/fs"
	"path"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	verify "github.com/mtaufen/go-verify"
)

var (
	_ verify.VirtualFS = (*VirtualDisk)(nil)
	_ fs.ReadFileFS    = (*VirtualDisk)(nil)
)

type diskOpKind string

const (
	diskOpWrite  diskOpKind = "write"
	diskOpAppend diskOpKind = "append"
	diskOpRename diskOpKind = "rename"
	diskOpRemove diskOpKind = "remove"
)

type diskOp struct {
	kind    diskOpKind
	path    string
	newPath string
	data    []byte
}

// VirtualDisk implements verify.VirtualFS (including io/fs.FS) with separate
// volatile write buffers and durable fsync-committed snapshots, supporting
// deterministic crash-restart and write-reordering fault injection with 100%
// replay via Schedule.FaultEvents.
type VirtualDisk struct {
	mu           sync.Mutex
	model        verify.DiskModel
	exp          *Explorer
	prng         *splitMix64
	replayMode   bool
	replayEvents []FaultEvent
	replayIdx    int

	durable  map[string][]byte
	volatile map[string][]byte
	pending  []diskOp
}

// NewVirtualDisk constructs a VirtualDisk configured by model. When
// replayEvents is non-nil, CrashAndRestart replays recorded disk FaultEvents
// deterministically instead of consulting the PRNG.
func NewVirtualDisk(model verify.DiskModel, exp *Explorer, seed uint64, replayEvents []FaultEvent) *VirtualDisk {
	var diskReplay []FaultEvent
	replayMode := replayEvents != nil
	for _, ev := range replayEvents {
		if ev.Kind == "crash" && (ev.Target == "" || ev.Target == "disk") {
			diskReplay = append(diskReplay, ev)
		}
	}
	return &VirtualDisk{
		model:        model,
		exp:          exp,
		prng:         newSplitMix64(seed),
		replayMode:   replayMode,
		replayEvents: diskReplay,
		durable:      make(map[string][]byte),
		volatile:     make(map[string][]byte),
	}
}

func cleanVFSPath(p string) (string, error) {
	trimmed := strings.TrimPrefix(p, "/")
	if trimmed == "" || trimmed == "." {
		return ".", nil
	}
	cleaned := path.Clean(trimmed)
	if cleaned == "." || cleaned == ".." || strings.HasPrefix(cleaned, "../") {
		return "", fs.ErrInvalid
	}
	return cleaned, nil
}

func cloneBytes(b []byte) []byte {
	if b == nil {
		return nil
	}
	cp := make([]byte, len(b))
	copy(cp, b)
	return cp
}

func cloneFileMap(src map[string][]byte) map[string][]byte {
	dst := make(map[string][]byte, len(src))
	for k, v := range src {
		dst[k] = cloneBytes(v)
	}
	return dst
}

// Open implements io/fs.FS.
func (d *VirtualDisk) Open(name string) (fs.File, error) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	if !fs.ValidPath(name) {
		clean, err := cleanVFSPath(name)
		if err != nil {
			return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrInvalid}
		}
		name = clean
	}

	if name == "." {
		return d.openDirLocked("."), nil
	}
	if data, ok := d.volatile[name]; ok {
		return &vfsFile{
			name: path.Base(name),
			data: cloneBytes(data),
		}, nil
	}
	// Check if name is a virtual directory prefix.
	prefix := name + "/"
	for k := range d.volatile {
		if strings.HasPrefix(k, prefix) {
			return d.openDirLocked(name), nil
		}
	}
	return nil, &fs.PathError{Op: "open", Path: name, Err: fs.ErrNotExist}
}

func (d *VirtualDisk) openDirLocked(dir string) *vfsDir {
	seen := make(map[string]fs.DirEntry)
	prefix := ""
	if dir != "." {
		prefix = dir + "/"
	}
	for k, data := range d.volatile {
		if prefix != "" && !strings.HasPrefix(k, prefix) {
			continue
		}
		rel := strings.TrimPrefix(k, prefix)
		if rel == "" {
			continue
		}
		if idx := strings.IndexByte(rel, '/'); idx >= 0 {
			sub := rel[:idx]
			if _, ok := seen[sub]; !ok {
				seen[sub] = vfsFileInfo{name: sub, isDir: true}
			}
		} else {
			seen[rel] = vfsFileInfo{name: rel, size: int64(len(data))}
		}
	}
	names := make([]string, 0, len(seen))
	for n := range seen {
		names = append(names, n)
	}
	slices.Sort(names)
	entries := make([]fs.DirEntry, len(names))
	for i, n := range names {
		entries[i] = seen[n]
	}
	base := "."
	if dir != "." {
		base = path.Base(dir)
	}
	return &vfsDir{
		info:    vfsFileInfo{name: base, isDir: true},
		entries: entries,
	}
}

// ReadFile returns the current volatile contents of path.
func (d *VirtualDisk) ReadFile(p string) ([]byte, error) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	clean, err := cleanVFSPath(p)
	if err != nil || clean == "." {
		return nil, &fs.PathError{Op: "read", Path: p, Err: fs.ErrInvalid}
	}
	data, ok := d.volatile[clean]
	if !ok {
		return nil, &fs.PathError{Op: "read", Path: p, Err: fs.ErrNotExist}
	}
	return cloneBytes(data), nil
}

// WriteFile writes data to path in the volatile buffer (not durable until Fsync).
func (d *VirtualDisk) WriteFile(p string, data []byte) error {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	clean, err := cleanVFSPath(p)
	if err != nil || clean == "." {
		return &fs.PathError{Op: "write", Path: p, Err: fs.ErrInvalid}
	}
	cp := cloneBytes(data)
	d.volatile[clean] = cp
	d.pending = append(d.pending, diskOp{
		kind: diskOpWrite,
		path: clean,
		data: cloneBytes(cp),
	})
	return nil
}

// Append appends data to path in the volatile buffer (not durable until Fsync).
func (d *VirtualDisk) Append(p string, data []byte) error {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	clean, err := cleanVFSPath(p)
	if err != nil || clean == "." {
		return &fs.PathError{Op: "append", Path: p, Err: fs.ErrInvalid}
	}
	existing := d.volatile[clean]
	combined := make([]byte, len(existing)+len(data))
	copy(combined, existing)
	copy(combined[len(existing):], data)
	d.volatile[clean] = combined
	d.pending = append(d.pending, diskOp{
		kind: diskOpAppend,
		path: clean,
		data: cloneBytes(data),
	})
	return nil
}

// Rename renames oldPath to newPath in the volatile buffer (not durable until Fsync).
func (d *VirtualDisk) Rename(oldPath, newPath string) error {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	oldClean, err := cleanVFSPath(oldPath)
	if err != nil || oldClean == "." {
		return &fs.PathError{Op: "rename", Path: oldPath, Err: fs.ErrInvalid}
	}
	newClean, err := cleanVFSPath(newPath)
	if err != nil || newClean == "." {
		return &fs.PathError{Op: "rename", Path: newPath, Err: fs.ErrInvalid}
	}
	data, ok := d.volatile[oldClean]
	if !ok {
		return &fs.PathError{Op: "rename", Path: oldPath, Err: fs.ErrNotExist}
	}
	delete(d.volatile, oldClean)
	d.volatile[newClean] = data
	d.pending = append(d.pending, diskOp{
		kind:    diskOpRename,
		path:    oldClean,
		newPath: newClean,
	})
	return nil
}

// Remove deletes path from the volatile buffer (not durable until Fsync).
func (d *VirtualDisk) Remove(p string) error {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	clean, err := cleanVFSPath(p)
	if err != nil || clean == "." {
		return &fs.PathError{Op: "remove", Path: p, Err: fs.ErrInvalid}
	}
	if _, ok := d.volatile[clean]; !ok {
		return &fs.PathError{Op: "remove", Path: p, Err: fs.ErrNotExist}
	}
	delete(d.volatile, clean)
	d.pending = append(d.pending, diskOp{
		kind: diskOpRemove,
		path: clean,
	})
	return nil
}

// Fsync atomically promotes all volatile writes/renames/removes to the durable
// committed snapshot and clears the pending buffer.
func (d *VirtualDisk) Fsync() error {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	d.durable = cloneFileMap(d.volatile)
	d.pending = d.pending[:0]
	return nil
}

// Crash is an alias for CrashAndRestart.
func (d *VirtualDisk) Crash() {
	d.CrashAndRestart()
}

func (d *VirtualDisk) setExplorer(exp *Explorer) {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	d.exp = exp
	d.mu.Unlock()
}

// CrashAndRestart simulates a power-loss crash and restart: un-fsynced volatile
// operations are discarded (or partially reordered if DiskModel.ReorderWrites
// is enabled and multiple pending ops exist), reverting volatile state to the
// durable snapshot and recording a replayable FaultEvent.
func (d *VirtualDisk) CrashAndRestart() {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	detail := "drop_all"
	if d.replayMode && d.replayIdx < len(d.replayEvents) {
		detail = d.replayEvents[d.replayIdx].Detail
		d.replayIdx++
		if len(d.pending) == 0 && detail == "" {
			detail = "clean"
		}
	} else if len(d.pending) == 0 {
		detail = "clean"
	} else if d.model.ReorderWrites && len(d.pending) > 1 {
		// Deterministically choose between dropping all un-fsynced ops or
		// persisting a reordered strict subset (e.g., a later op without an
		// earlier op) to catch missing-fsync ordering bugs.
		if d.prng.Intn(2) == 1 {
			var kept []string
			for i := range d.pending {
				if d.prng.Intn(2) == 1 {
					kept = append(kept, strconv.Itoa(i))
				}
			}
			// Ensure we never accidentally persist all pending ops on crash.
			if len(kept) > 0 && len(kept) < len(d.pending) {
				detail = "reorder_keep=" + strings.Join(kept, ",")
			}
		}
	}

	if len(d.pending) > 0 && strings.HasPrefix(detail, "reorder_keep=") {
		list := strings.TrimPrefix(detail, "reorder_keep=")
		for _, tok := range strings.Split(list, ",") {
			idx, err := strconv.Atoi(tok)
			if err == nil && idx >= 0 && idx < len(d.pending) {
				applyDiskOp(d.durable, d.pending[idx])
			}
		}
	}

	d.volatile = cloneFileMap(d.durable)
	d.pending = d.pending[:0]

	if d.exp != nil {
		d.exp.RecordFault(FaultEvent{
			Kind:   "crash",
			Target: "disk",
			Detail: detail,
		})
	}
}

func applyDiskOp(fsMap map[string][]byte, op diskOp) {
	switch op.kind {
	case diskOpWrite:
		fsMap[op.path] = cloneBytes(op.data)
	case diskOpAppend:
		existing := fsMap[op.path]
		combined := make([]byte, len(existing)+len(op.data))
		copy(combined, existing)
		copy(combined[len(existing):], op.data)
		fsMap[op.path] = combined
	case diskOpRename:
		if data, ok := fsMap[op.path]; ok {
			delete(fsMap, op.path)
			fsMap[op.newPath] = data
		}
	case diskOpRemove:
		delete(fsMap, op.path)
	}
}

// IsDurable reports whether path's volatile state matches its durable committed
// state (no un-fsynced changes for path).
func (d *VirtualDisk) IsDurable(p string) bool {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	clean, err := cleanVFSPath(p)
	if err != nil || clean == "." {
		return false
	}
	vData, vOK := d.volatile[clean]
	dData, dOK := d.durable[clean]
	if vOK != dOK {
		return false
	}
	if !vOK {
		return true
	}
	return bytes.Equal(vData, dData)
}

// StateHash returns a deterministic FNV-1a 64-bit hash of both durable and
// volatile disk contents for liveness state fingerprinting.
func (d *VirtualDisk) StateHash() uint64 {
	if enterHook() {
		defer exitHook()
	}
	d.mu.Lock()
	defer d.mu.Unlock()

	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	h := uint64(offset64)
	mixBytes := func(b []byte) {
		for _, c := range b {
			h ^= uint64(c)
			h *= prime64
		}
		h ^= 0xff
		h *= prime64
	}
	hashMap := func(m map[string][]byte) {
		keys := make([]string, 0, len(m))
		for k := range m {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			mixBytes([]byte(k))
			mixBytes(m[k])
		}
	}
	hashMap(d.durable)
	h ^= 0x55aa55aa
	h *= prime64
	hashMap(d.volatile)
	return h
}

// --- io/fs.File, fs.ReadDirFile, fs.FileInfo, fs.DirEntry implementations ---

type vfsFileInfo struct {
	name  string
	size  int64
	isDir bool
}

func (fi vfsFileInfo) Name() string { return fi.name }
func (fi vfsFileInfo) Size() int64  { return fi.size }
func (fi vfsFileInfo) Mode() fs.FileMode {
	if fi.isDir {
		return fs.ModeDir | 0o755
	}
	return 0o644
}
func (fi vfsFileInfo) ModTime() time.Time         { return time.Time{} }
func (fi vfsFileInfo) IsDir() bool                { return fi.isDir }
func (fi vfsFileInfo) Sys() any                   { return nil }
func (fi vfsFileInfo) Type() fs.FileMode          { return fi.Mode().Type() }
func (fi vfsFileInfo) Info() (fs.FileInfo, error) { return fi, nil }

type vfsFile struct {
	name   string
	data   []byte
	offset int
	closed bool
}

func (f *vfsFile) Stat() (fs.FileInfo, error) {
	return vfsFileInfo{name: f.name, size: int64(len(f.data))}, nil
}

func (f *vfsFile) Read(p []byte) (int, error) {
	if f.closed {
		return 0, fs.ErrClosed
	}
	if f.offset >= len(f.data) {
		return 0, io.EOF
	}
	n := copy(p, f.data[f.offset:])
	f.offset += n
	return n, nil
}

func (f *vfsFile) Close() error {
	f.closed = true
	return nil
}

type vfsDir struct {
	info    vfsFileInfo
	entries []fs.DirEntry
	offset  int
	closed  bool
}

func (d *vfsDir) Stat() (fs.FileInfo, error) { return d.info, nil }
func (d *vfsDir) Read([]byte) (int, error) {
	return 0, &fs.PathError{Op: "read", Path: d.info.name, Err: errors.New("is a directory")}
}
func (d *vfsDir) Close() error {
	d.closed = true
	return nil
}
func (d *vfsDir) ReadDir(n int) ([]fs.DirEntry, error) {
	if d.closed {
		return nil, fs.ErrClosed
	}
	if n <= 0 {
		out := d.entries[d.offset:]
		d.offset = len(d.entries)
		return out, nil
	}
	if d.offset >= len(d.entries) {
		return nil, io.EOF
	}
	end := d.offset + n
	if end > len(d.entries) {
		end = len(d.entries)
	}
	out := d.entries[d.offset:end]
	d.offset = end
	return out, nil
}
