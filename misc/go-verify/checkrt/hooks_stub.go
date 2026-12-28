//go:build !verifycheck

package checkrt

func isVerifyCheckBuild() bool { return false }

func trackCurrentGoroutine(gid uint64) {}

func untrackCurrentGoroutine() {}

func currentTrackedGID() (uint64, bool) {
	if s := activeSchedulerPtr.Load(); s != nil {
		if gid := s.currentGIDAtomic.Load(); gid != 0 {
			return gid, true
		}
	}
	return 1, true
}

func enterHook() bool { return true }

func exitHook() {}

func inspectChan(ptr uintptr, isSend bool) ChanInfo {
	return ChanInfo{Ptr: ptr, IsSend: isSend}
}

func installSchedulerHooks(s *Scheduler) {}

func uninstallSchedulerHooks() {}
