package pipeline

// RunPipeline spawns a producer goroutine that sends n sequential integers
// into a buffered channel and closes it, while the consumer receives every
// item and returns the total count delivered.
func RunPipeline(n int) int {
	if n <= 0 {
		return 0
	}
	ch := make(chan int, 2)
	go func() {
		for i := 0; i < n; i++ {
			ch <- i
		}
		close(ch)
	}()
	delivered := 0
	for {
		_, ok := <-ch
		if !ok {
			break
		}
		delivered++
	}
	return delivered
}
