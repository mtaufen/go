//go:build verifycheck

package checkrt

import "runtime"

func isVerifyCheckBuild() bool { return true }

func trackCurrentGoroutine(gid uint64) {
	runtime.VerifyCheckTrackCurrent(gid)
}

func untrackCurrentGoroutine() {
	runtime.VerifyCheckUntrackCurrent()
}

func currentTrackedGID() (uint64, bool) {
	return runtime.VerifyCheckCurrentGID()
}

func enterHook() bool {
	return runtime.VerifyCheckEnterHook()
}

func exitHook() {
	runtime.VerifyCheckExitHook()
}

func inspectChan(ptr uintptr, isSend bool) ChanInfo {
	ci := runtime.VerifyCheckInspectChan(ptr, isSend)
	return ChanInfo{
		Ptr:    ci.Ptr,
		Cap:    ci.Cap,
		QCount: ci.QCount,
		Closed: ci.Closed,
		IsSend: ci.IsSend,
	}
}

func toChanInfo(ci runtime.VerifyCheckChanInfo) ChanInfo {
	return ChanInfo{
		Ptr:    ci.Ptr,
		Cap:    ci.Cap,
		QCount: ci.QCount,
		Closed: ci.Closed,
		IsSend: ci.IsSend,
	}
}

func installSchedulerHooks(s *Scheduler) {
	runtime.VerifyCheckSetHooks(&runtime.VerifyCheckHooks{
		OnPoint:         s.OnPoint,
		OnBlock:         s.OnBlock,
		OnGo:            s.OnGo,
		OnRead:          s.OnRead,
		OnWrite:         s.OnWrite,
		OnAlloc:         s.OnAlloc,
		OnChanSendPre:   func(ci runtime.VerifyCheckChanInfo) { s.OnChanSendPre(toChanInfo(ci)) },
		OnChanSendPost:  func(ci runtime.VerifyCheckChanInfo) { s.OnChanSendPost(toChanInfo(ci)) },
		OnChanRecvPre:   func(ci runtime.VerifyCheckChanInfo) { s.OnChanRecvPre(toChanInfo(ci)) },
		OnChanRecvPost:  func(ci runtime.VerifyCheckChanInfo) { s.OnChanRecvPost(toChanInfo(ci)) },
		OnChanClosePre:  func(ci runtime.VerifyCheckChanInfo) { s.OnChanClosePre(toChanInfo(ci)) },
		OnChanClosePost: func(ci runtime.VerifyCheckChanInfo) { s.OnChanClosePost(toChanInfo(ci)) },
		OnSelect: func(cases []runtime.VerifyCheckChanInfo, hasDefault bool) int {
			conv := make([]ChanInfo, len(cases))
			for i, ci := range cases {
				conv[i] = toChanInfo(ci)
			}
			return s.OnSelect(conv, hasDefault)
		},
		OnSelectDone:      s.OnSelectDone,
		OnMapIterStart:    s.OnMapIterStart,
		OnMapRead:         s.OnMapRead,
		OnMapWrite:        s.OnMapWrite,
		OnAtomicPre:       s.OnAtomicPre,
		OnAtomicPost:      s.OnAtomicPost,
		OnMutexLock:       s.OnMutexLock,
		OnMutexTryLock:    s.OnMutexTryLock,
		OnMutexUnlock:     s.OnMutexUnlock,
		OnRWMutexRLock:    s.OnRWMutexRLock,
		OnRWMutexTryRLock: s.OnRWMutexTryRLock,
		OnRWMutexRUnlock:  s.OnRWMutexRUnlock,
		OnRWMutexLock:     s.OnRWMutexLock,
		OnRWMutexTryLock:  s.OnRWMutexTryLock,
		OnRWMutexUnlock:   s.OnRWMutexUnlock,
		OnCondWait:        s.OnCondWait,
		OnCondSignal:      s.OnCondSignal,
		OnCondBroadcast:   s.OnCondBroadcast,
		OnWaitGroupAdd:    s.OnWaitGroupAdd,
		OnWaitGroupWait:   s.OnWaitGroupWait,
		OnWaitGroupGo:     s.OnWaitGroupGo,
		OnOnceDo:          s.OnOnceDo,
	})
}

func uninstallSchedulerHooks() {
	runtime.VerifyCheckSetHooks(nil)
}
