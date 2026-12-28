package nondet

// SelectPrimaryRoute iterates over a map of route weights and returns an
// order-independent aggregate (the maximum weight across all routes).
func SelectPrimaryRoute(weights map[string]int) int {
	best := 0
	for _, w := range weights {
		if w > best {
			best = w
		}
	}
	return best
}

// MergeWorkerResults spawns two concurrent workers sending to separate channels
// and drains them using a multi-case select in an order-independent manner.
func MergeWorkerResults(a, b int) int {
	chA := make(chan int, 1)
	chB := make(chan int, 1)

	go func() {
		chA <- a
	}()
	go func() {
		chB <- b
	}()

	total := 0
	for i := 0; i < 2; i++ {
		select {
		case v := <-chA:
			total += v
		case v := <-chB:
			total += v
		}
	}
	return total
}

// RunRoutingPipeline exercises map iteration, multi-case select, and
// goroutine interleavings together.
func RunRoutingPipeline() int {
	routes := map[string]int{
		"alpha": 10,
		"beta":  20,
		"gamma": 30,
		"delta": 40,
	}
	primary := SelectPrimaryRoute(routes)
	merged := MergeWorkerResults(primary, 5)
	return merged
}
