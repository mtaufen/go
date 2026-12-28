package syncbugs

import "sync"

// ConfigCache provides lazy initialization via sync.Once and concurrent
// read/write access protected by sync.RWMutex.
type ConfigCache struct {
	once   sync.Once
	mu     sync.RWMutex
	values map[string]int
}

func (c *ConfigCache) init() {
	c.once.Do(func() {
		c.values = map[string]int{"limit": 10}
	})
}

func (c *ConfigCache) Get(key string) int {
	c.init()
	c.mu.RLock()
	v := c.values[key]
	c.mu.RUnlock()
	return v
}

func (c *ConfigCache) Set(key string, val int) {
	c.init()
	c.mu.Lock()
	c.values[key] = val
	c.mu.Unlock()
}

// BoundedQueue is a mutex + condvar producer/consumer queue.
type BoundedQueue struct {
	mu       sync.Mutex
	notEmpty *sync.Cond
	items    []int
}

func NewBoundedQueue() *BoundedQueue {
	q := &BoundedQueue{}
	q.notEmpty = sync.NewCond(&q.mu)
	return q
}

func (q *BoundedQueue) Push(v int) {
	q.mu.Lock()
	q.items = append(q.items, v)
	q.notEmpty.Signal()
	q.mu.Unlock()
}

func (q *BoundedQueue) Pop() int {
	q.mu.Lock()
	for len(q.items) == 0 {
		q.notEmpty.Wait()
	}
	v := q.items[0]
	q.items = q.items[1:]
	q.mu.Unlock()
	return v
}

// TransferLedger exercises two mutexes with consistent lock ordering,
// sync.WaitGroup coordination, and select over notification channels.
type TransferLedger struct {
	muA  sync.Mutex
	muB  sync.Mutex
	balA int
	balB int
}

func NewTransferLedger(a, b int) *TransferLedger {
	return &TransferLedger{balA: a, balB: b}
}

func (l *TransferLedger) TransferAToB(amount int) {
	l.muA.Lock()
	l.muB.Lock()
	l.balA -= amount
	l.balB += amount
	l.muB.Unlock()
	l.muA.Unlock()
}

func (l *TransferLedger) TransferBToA(amount int) {
	l.muA.Lock()
	l.muB.Lock()
	l.balB -= amount
	l.balA += amount
	l.muB.Unlock()
	l.muA.Unlock()
}

func (l *TransferLedger) Total() int {
	l.muA.Lock()
	l.muB.Lock()
	sum := l.balA + l.balB
	l.muB.Unlock()
	l.muA.Unlock()
	return sum
}

// RunConcurrentWorkload exercises Once, RWMutex, Mutex, Cond, WaitGroup, and select.
func RunConcurrentWorkload() int {
	cache := &ConfigCache{}
	queue := NewBoundedQueue()
	ledger := NewTransferLedger(100, 100)

	notify := make(chan int, 2)
	done := make(chan struct{})

	var wg sync.WaitGroup
	wg.Add(4)

	go func() {
		defer wg.Done()
		cache.Set("limit", 20)
		notify <- cache.Get("limit")
	}()

	go func() {
		defer wg.Done()
		_ = cache.Get("limit")
		queue.Push(42)
	}()

	go func() {
		defer wg.Done()
		ledger.TransferAToB(15)
		notify <- queue.Pop()
	}()

	go func() {
		defer wg.Done()
		ledger.TransferBToA(10)
	}()

	go func() {
		wg.Wait()
		close(done)
	}()

	received := 0
	for received < 2 {
		select {
		case v := <-notify:
			received++
			_ = v
		case <-done:
			if received < 2 {
				<-notify
				received++
			}
		}
	}
	<-done
	return ledger.Total()
}
