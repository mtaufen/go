package checkrt

import (
	"errors"
	"fmt"
	"io"
	"net"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	verify "github.com/mtaufen/go-verify"
)

var (
	_ verify.VirtualNet = (*VirtualNetwork)(nil)
	_ net.Listener      = (*virtualListener)(nil)
	_ net.Conn          = (*virtualConn)(nil)
)

const defaultEventualFaultBudget = 3

type netMsg struct {
	from    string
	to      string
	payload []byte
}

type nodePair struct {
	a, b string
}

func canonicalPair(a, b string) nodePair {
	if a <= b {
		return nodePair{a: a, b: b}
	}
	return nodePair{a: b, b: a}
}

// VirtualNetwork implements verify.VirtualNet using pure in-memory
// deterministic queues and in-memory net.Listener / net.Conn transports (zero
// real OS sockets). Adversarial faults (drop, duplicate, reorder, partition)
// are driven deterministically by PRNG and recorded/replayed via
// Schedule.FaultEvents.
type VirtualNetwork struct {
	mu           sync.Mutex
	model        verify.NetModel
	exp          *Explorer
	prng         *splitMix64
	replayMode   bool
	replayByOp   map[int][]FaultEvent
	opSeq        int
	faultBudget  int
	faultCount   int

	inboxes        map[string][]netMsg
	partitions     map[nodePair]bool
	autoPartitions map[nodePair]bool
	listeners      map[string]*virtualListener
}

// NewVirtualNetwork creates a VirtualNetwork configured by model. When
// replayEvents is non-nil, recorded network FaultEvents are replayed
// deterministically by op sequence number.
func NewVirtualNetwork(model verify.NetModel, exp *Explorer, seed uint64, replayEvents []FaultEvent) *VirtualNetwork {
	replayMode := replayEvents != nil
	var replayByOp map[int][]FaultEvent
	if replayMode {
		replayByOp = make(map[int][]FaultEvent)
		for _, ev := range replayEvents {
			if op, ok := parseNetOpSeq(ev.Detail); ok {
				replayByOp[op] = append(replayByOp[op], ev)
			}
		}
	}
	return &VirtualNetwork{
		model:          model,
		exp:            exp,
		prng:           newSplitMix64(seed),
		replayMode:     replayMode,
		replayByOp:     replayByOp,
		faultBudget:    defaultEventualFaultBudget,
		inboxes:        make(map[string][]netMsg),
		partitions:     make(map[nodePair]bool),
		autoPartitions: make(map[nodePair]bool),
		listeners:      make(map[string]*virtualListener),
	}
}

func parseNetOpSeq(detail string) (int, bool) {
	for _, part := range strings.Split(detail, ",") {
		if strings.HasPrefix(part, "op=") {
			n, err := strconv.Atoi(strings.TrimPrefix(part, "op="))
			if err == nil {
				return n, true
			}
		}
	}
	return 0, false
}

func parseNetSwapIdx(detail string) (int, bool) {
	for _, part := range strings.Split(detail, ",") {
		if strings.HasPrefix(part, "idx=") {
			n, err := strconv.Atoi(strings.TrimPrefix(part, "idx="))
			if err == nil {
				return n, true
			}
		}
	}
	return 0, false
}

func (vn *VirtualNetwork) isPartitionedLocked(a, b string) bool {
	p := canonicalPair(a, b)
	return vn.partitions[p] || vn.autoPartitions[p]
}

func (vn *VirtualNetwork) recordFaultLocked(ev FaultEvent) {
	if vn.exp != nil {
		vn.exp.RecordFault(ev)
	}
}

// Send enqueues payload from -> to, applying deterministic adversarial network
// faults (partition, drop, duplicate, reorder) according to NetModel or replay.
func (vn *VirtualNetwork) Send(from, to string, payload []byte) error {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

	vn.opSeq++
	seq := vn.opSeq
	cp := cloneBytes(payload)

	// In EventualDelivery mode, once the bounded adversarial fault budget is
	// exhausted, heal any auto-injected partitions and deliver normally so
	// retrying protocols can make liveness progress.
	if vn.model.EventualDelivery && !vn.replayMode && vn.faultCount >= vn.faultBudget && len(vn.autoPartitions) > 0 {
		clear(vn.autoPartitions)
		vn.recordFaultLocked(FaultEvent{
			Kind:   "heal",
			Target: "auto",
			Detail: fmt.Sprintf("op=%d,eventual_delivery", seq),
		})
	}

	if vn.isPartitionedLocked(from, to) {
		if vn.autoPartitions[canonicalPair(from, to)] {
			vn.faultCount++
		}
		vn.recordFaultLocked(FaultEvent{
			Kind:   "drop",
			Target: from + "->" + to,
			Detail: fmt.Sprintf("op=%d,partitioned", seq),
		})
		return nil
	}

	if vn.replayMode {
		evs := vn.replayByOp[seq]
		dropped := false
		duplicated := false
		reorderIdx := -1
		partitioned := false
		for _, ev := range evs {
			switch ev.Kind {
			case "drop":
				dropped = true
				vn.recordFaultLocked(ev)
			case "duplicate":
				duplicated = true
				vn.recordFaultLocked(ev)
			case "reorder":
				if idx, ok := parseNetSwapIdx(ev.Detail); ok {
					reorderIdx = idx
				}
				vn.recordFaultLocked(ev)
			case "partition":
				partitioned = true
				vn.recordFaultLocked(ev)
			}
		}
		if partitioned {
			vn.autoPartitions[canonicalPair(from, to)] = true
		}
		if dropped {
			return nil
		}
		vn.inboxes[to] = append(vn.inboxes[to], netMsg{from: from, to: to, payload: cp})
		if duplicated {
			vn.inboxes[to] = append(vn.inboxes[to], netMsg{from: from, to: to, payload: cloneBytes(cp)})
		}
		if reorderIdx >= 0 && reorderIdx < len(vn.inboxes[to])-1 {
			last := len(vn.inboxes[to]) - 1
			vn.inboxes[to][reorderIdx], vn.inboxes[to][last] = vn.inboxes[to][last], vn.inboxes[to][reorderIdx]
		}
		return nil
	}

	canInjectDropOrPart := !vn.model.EventualDelivery || vn.faultCount < vn.faultBudget

	if vn.model.Partition && canInjectDropOrPart && vn.prng.Intn(7) == 0 {
		vn.autoPartitions[canonicalPair(from, to)] = true
		vn.faultCount++
		vn.recordFaultLocked(FaultEvent{
			Kind:   "partition",
			Target: from + "<->" + to,
			Detail: fmt.Sprintf("op=%d", seq),
		})
		vn.recordFaultLocked(FaultEvent{
			Kind:   "drop",
			Target: from + "->" + to,
			Detail: fmt.Sprintf("op=%d", seq),
		})
		return nil
	}

	if vn.model.Drop && canInjectDropOrPart && vn.prng.Intn(4) == 0 {
		vn.faultCount++
		vn.recordFaultLocked(FaultEvent{
			Kind:   "drop",
			Target: from + "->" + to,
			Detail: fmt.Sprintf("op=%d", seq),
		})
		return nil
	}

	vn.inboxes[to] = append(vn.inboxes[to], netMsg{from: from, to: to, payload: cp})

	if vn.model.Duplicate && vn.prng.Intn(4) == 0 {
		vn.inboxes[to] = append(vn.inboxes[to], netMsg{from: from, to: to, payload: cloneBytes(cp)})
		vn.recordFaultLocked(FaultEvent{
			Kind:   "duplicate",
			Target: from + "->" + to,
			Detail: fmt.Sprintf("op=%d", seq),
		})
	}

	if vn.model.Reorder && len(vn.inboxes[to]) >= 2 && vn.prng.Intn(2) == 0 {
		last := len(vn.inboxes[to]) - 1
		idx := vn.prng.Intn(last)
		vn.inboxes[to][idx], vn.inboxes[to][last] = vn.inboxes[to][last], vn.inboxes[to][idx]
		vn.recordFaultLocked(FaultEvent{
			Kind:   "reorder",
			Target: to,
			Detail: fmt.Sprintf("op=%d,idx=%d", seq, idx),
		})
	}

	return nil
}

// Recv pops the next queued message for node.
func (vn *VirtualNetwork) Recv(node string) (from string, payload []byte, ok bool) {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

	q := vn.inboxes[node]
	if len(q) == 0 {
		return "", nil, false
	}
	msg := q[0]
	vn.inboxes[node] = q[1:]
	return msg.from, cloneBytes(msg.payload), true
}

// Partition blocks message delivery and dials between nodes a and b until Heal.
func (vn *VirtualNetwork) Partition(a, b string) {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

	vn.partitions[canonicalPair(a, b)] = true
	vn.recordFaultLocked(FaultEvent{
		Kind:   "partition",
		Target: a + "<->" + b,
	})
}

// Heal clears all active partitions (both explicit and auto-injected).
func (vn *VirtualNetwork) Heal() {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

	clear(vn.partitions)
	clear(vn.autoPartitions)
	vn.recordFaultLocked(FaultEvent{
		Kind:   "heal",
		Target: "all",
	})
}

// Listen registers an in-memory net.Listener at addr (zero OS sockets).
func (vn *VirtualNetwork) Listen(addr string) (net.Listener, error) {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

	if _, exists := vn.listeners[addr]; exists {
		return nil, fmt.Errorf("vnet: address %q already in use", addr)
	}
	ln := &virtualListener{
		vn:       vn,
		addr:     virtualAddr(addr),
		acceptCh: make(chan net.Conn, 64),
		closeCh:  make(chan struct{}),
	}
	vn.listeners[addr] = ln
	return ln, nil
}

// Dial opens an in-memory net.Conn from node `from` to the listener at `addr`.
func (vn *VirtualNetwork) Dial(from, addr string) (net.Conn, error) {
	var ln *virtualListener
	var clientConn, serverConn *virtualConn

	if enterHook() {
		vn.mu.Lock()
		if vn.isPartitionedLocked(from, addr) {
			vn.mu.Unlock()
			exitHook()
			return nil, fmt.Errorf("vnet: network partition between %q and %q", from, addr)
		}
		var ok bool
		ln, ok = vn.listeners[addr]
		if !ok {
			vn.mu.Unlock()
			exitHook()
			return nil, fmt.Errorf("vnet: connection refused to %q", addr)
		}
		c2s := make(chan []byte, 64)
		s2c := make(chan []byte, 64)
		clientClose := make(chan struct{})
		serverClose := make(chan struct{})
		clientConn = &virtualConn{
			vn:          vn,
			local:       virtualAddr(from),
			remote:      virtualAddr(addr),
			txCh:        c2s,
			rxCh:        s2c,
			closeCh:     clientClose,
			peerCloseCh: serverClose,
		}
		serverConn = &virtualConn{
			vn:          vn,
			local:       virtualAddr(addr),
			remote:      virtualAddr(from),
			txCh:        s2c,
			rxCh:        c2s,
			closeCh:     serverClose,
			peerCloseCh: clientClose,
		}
		vn.mu.Unlock()
		exitHook()
	}

	// Enqueue server side onto listener's accept channel outside enterHook so
	// the -verifycheck scheduler can yield if acceptCh is full.
	select {
	case ln.acceptCh <- serverConn:
		return clientConn, nil
	case <-ln.closeCh:
		return nil, net.ErrClosed
	}
}

// StateHash returns a deterministic FNV-1a 64-bit hash of pending network
// messages and active partitions for liveness state fingerprinting.
func (vn *VirtualNetwork) StateHash() uint64 {
	if enterHook() {
		defer exitHook()
	}
	vn.mu.Lock()
	defer vn.mu.Unlock()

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
		h ^= 0xfe
		h *= prime64
	}

	nodes := make([]string, 0, len(vn.inboxes))
	for n := range vn.inboxes {
		if len(vn.inboxes[n]) > 0 {
			nodes = append(nodes, n)
		}
	}
	slices.Sort(nodes)
	for _, n := range nodes {
		mixBytes([]byte(n))
		for _, msg := range vn.inboxes[n] {
			mixBytes([]byte(msg.from))
			mixBytes(msg.payload)
		}
	}

	parts := make([]string, 0, len(vn.partitions)+len(vn.autoPartitions))
	for p := range vn.partitions {
		parts = append(parts, p.a+"<->"+p.b)
	}
	for p := range vn.autoPartitions {
		parts = append(parts, "auto:"+p.a+"<->"+p.b)
	}
	slices.Sort(parts)
	for _, p := range parts {
		mixBytes([]byte(p))
	}
	return h
}

// --- In-memory net.Addr, net.Listener, net.Conn ---

type virtualAddr string

func (a virtualAddr) Network() string { return "vnet" }
func (a virtualAddr) String() string  { return string(a) }

type virtualListener struct {
	vn       *VirtualNetwork
	addr     virtualAddr
	acceptCh chan net.Conn
	closeCh  chan struct{}
	once     sync.Once
}

func (l *virtualListener) Accept() (net.Conn, error) {
	select {
	case c := <-l.acceptCh:
		return c, nil
	case <-l.closeCh:
		return nil, net.ErrClosed
	}
}

func (l *virtualListener) Close() error {
	if enterHook() {
		defer exitHook()
	}
	l.once.Do(func() {
		l.vn.mu.Lock()
		if cur, ok := l.vn.listeners[string(l.addr)]; ok && cur == l {
			delete(l.vn.listeners, string(l.addr))
		}
		l.vn.mu.Unlock()
		close(l.closeCh)
	})
	return nil
}

func (l *virtualListener) Addr() net.Addr { return l.addr }

type virtualConn struct {
	vn          *VirtualNetwork
	local       virtualAddr
	remote      virtualAddr
	txCh        chan []byte
	rxCh        chan []byte
	closeCh     chan struct{}
	peerCloseCh chan struct{}

	mu      sync.Mutex
	readBuf []byte
	closed  bool
	once    sync.Once
}

func (c *virtualConn) Read(b []byte) (int, error) {
	if len(b) == 0 {
		return 0, nil
	}
	var buffered []byte
	var closed bool
	if enterHook() {
		c.mu.Lock()
		closed = c.closed
		if len(c.readBuf) > 0 {
			n := copy(b, c.readBuf)
			c.readBuf = c.readBuf[n:]
			c.mu.Unlock()
			exitHook()
			return n, nil
		}
		c.mu.Unlock()
		exitHook()
	}
	if closed {
		return 0, net.ErrClosed
	}

	// Non-blocking drain check before blocking select so buffered messages are
	// delivered even if the peer already closed.
	select {
	case chunk := <-c.rxCh:
		buffered = chunk
	default:
		select {
		case chunk := <-c.rxCh:
			buffered = chunk
		case <-c.closeCh:
			return 0, net.ErrClosed
		case <-c.peerCloseCh:
			select {
			case chunk := <-c.rxCh:
				buffered = chunk
			default:
				return 0, io.EOF
			}
		}
	}

	n := copy(b, buffered)
	if n < len(buffered) {
		if enterHook() {
			c.mu.Lock()
			c.readBuf = append(c.readBuf, buffered[n:]...)
			c.mu.Unlock()
			exitHook()
		}
	}
	return n, nil
}

func (c *virtualConn) Write(b []byte) (int, error) {
	var closed bool
	var partitioned bool
	if enterHook() {
		c.mu.Lock()
		closed = c.closed
		c.mu.Unlock()
		c.vn.mu.Lock()
		partitioned = c.vn.isPartitionedLocked(string(c.local), string(c.remote))
		c.vn.mu.Unlock()
		exitHook()
	}
	if closed {
		return 0, net.ErrClosed
	}
	if partitioned {
		return 0, errors.New("vnet: write failed due to network partition")
	}
	cp := cloneBytes(b)
	select {
	case c.txCh <- cp:
		return len(b), nil
	case <-c.closeCh:
		return 0, net.ErrClosed
	case <-c.peerCloseCh:
		return 0, io.ErrClosedPipe
	}
}

func (c *virtualConn) Close() error {
	if enterHook() {
		defer exitHook()
	}
	c.once.Do(func() {
		c.mu.Lock()
		c.closed = true
		c.mu.Unlock()
		close(c.closeCh)
	})
	return nil
}

func (c *virtualConn) LocalAddr() net.Addr                { return c.local }
func (c *virtualConn) RemoteAddr() net.Addr               { return c.remote }
func (c *virtualConn) SetDeadline(t time.Time) error      { return nil }
func (c *virtualConn) SetReadDeadline(t time.Time) error  { return nil }
func (c *virtualConn) SetWriteDeadline(t time.Time) error { return nil }
