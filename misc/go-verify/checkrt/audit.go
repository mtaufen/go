package checkrt

import (
	"fmt"
	"math"
	"reflect"
	"runtime"
	"strings"

	verify "github.com/mtaufen/go-verify"
)

// AuditResult summarizes a Rung 1 runtime audit of AssumeContract,
// AssumeRelContract, or RefModel.
// Its JSON schema matches cmd/internal/verifycheck.AuditResult verbatim.
type AuditResult struct {
	Kind           string          `json:"kind"` // "assume_contract", "assume_rel_contract", "ref_model"
	Target         string          `json:"target"`
	Status         string          `json:"status"` // "passed", "failed", "inconclusive", "audit_skipped"
	Trials         int             `json:"trials"`
	PassedTrials   int             `json:"passed_trials"`
	Note           string          `json:"note,omitempty"`
	Counterexample *Counterexample `json:"counterexample,omitempty"`
}

type auditSpec struct {
	kind        string // "assume_contract", "assume_rel_contract", "ref_model"
	fn          any
	modelFn     any
	contract    verify.Contract
	relContract verify.RelContract
}

const (
	defaultAuditTrials    = 48
	maxAuditTrials        = 128
	maxSynthDepth         = 3
	maxSynthSliceLen      = 6
	maxSynthMapLen        = 5
	maxSynthArrayLen      = 64
	threadSafeScheduleCap = 16
)

func auditTrialBudget(cfg ExploreConfig) int {
	n := cfg.MaxSchedules
	if n <= 0 {
		n = defaultAuditTrials
	}
	if n < 32 {
		n = 32
	}
	if n > maxAuditTrials {
		n = maxAuditTrials
	}
	return n
}

func funcTargetName(fn any) string {
	if fn == nil {
		return "<nil>"
	}
	v := reflect.ValueOf(fn)
	if v.Kind() != reflect.Func {
		return fmt.Sprintf("<non-func:%T>", fn)
	}
	if f := runtime.FuncForPC(v.Pointer()); f != nil && f.Name() != "" {
		return f.Name()
	}
	return v.Type().String()
}

// checkSynthesizable reports whether values of type t can be deterministically
// synthesized without violating Go encapsulation or inventing arbitrary
// interface/func/chan implementations.
func checkSynthesizable(t reflect.Type, seen map[reflect.Type]bool) (bool, string) {
	if t == nil {
		return false, "nil type cannot be synthesized"
	}
	if seen[t] {
		return true, ""
	}
	switch t.Kind() {
	case reflect.Bool,
		reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.Float32, reflect.Float64,
		reflect.String:
		return true, ""

	case reflect.Slice:
		seen[t] = true
		ok, reason := checkSynthesizable(t.Elem(), seen)
		delete(seen, t)
		return ok, reason

	case reflect.Array:
		if t.Len() > maxSynthArrayLen {
			return false, fmt.Sprintf("array type %s exceeds max synthesizable length %d", t.String(), maxSynthArrayLen)
		}
		seen[t] = true
		ok, reason := checkSynthesizable(t.Elem(), seen)
		delete(seen, t)
		return ok, reason

	case reflect.Map:
		seen[t] = true
		ok, reason := checkSynthesizable(t.Key(), seen)
		if ok {
			ok, reason = checkSynthesizable(t.Elem(), seen)
		}
		delete(seen, t)
		return ok, reason

	case reflect.Pointer:
		seen[t] = true
		ok, reason := checkSynthesizable(t.Elem(), seen)
		delete(seen, t)
		return ok, reason

	case reflect.Struct:
		seen[t] = true
		defer delete(seen, t)
		for i := 0; i < t.NumField(); i++ {
			f := t.Field(i)
			if !f.IsExported() {
				return false, fmt.Sprintf("struct %s has unexported field %q (%s)", t.String(), f.Name, f.Type.String())
			}
			if ok, reason := checkSynthesizable(f.Type, seen); !ok {
				return false, fmt.Sprintf("struct %s field %q: %s", t.String(), f.Name, reason)
			}
		}
		return true, ""

	case reflect.Interface:
		return false, fmt.Sprintf("interface type %s cannot be synthesized", t.String())
	case reflect.Func:
		return false, fmt.Sprintf("function type %s cannot be synthesized", t.String())
	case reflect.Chan:
		return false, fmt.Sprintf("channel type %s cannot be synthesized", t.String())
	case reflect.UnsafePointer:
		return false, "unsafe.Pointer cannot be synthesized"
	default:
		return false, fmt.Sprintf("type %s (kind %s) cannot be synthesized", t.String(), t.Kind().String())
	}
}

func checkFuncInputsSynthesizable(fnType reflect.Type) (bool, string) {
	for i := 0; i < fnType.NumIn(); i++ {
		paramType := fnType.In(i)
		if ok, reason := checkSynthesizable(paramType, make(map[reflect.Type]bool)); !ok {
			return false, fmt.Sprintf("parameter %d (%s): %s", i, paramType.String(), reason)
		}
	}
	return true, ""
}

type inputSynth struct {
	rng            *splitMix64
	preferNonEmpty bool
}

func newInputSynth(seed uint64, preferNonEmpty bool) *inputSynth {
	return &inputSynth{
		rng:            newSplitMix64(seed),
		preferNonEmpty: preferNonEmpty,
	}
}

var (
	interestingInts   = []int64{0, 1, -1, 2, -2, 3, -3, 7, -7, 16, -16, 42, -42, 100, -100, 127, -128}
	interestingUints  = []uint64{0, 1, 2, 3, 7, 16, 42, 100, 127, 255}
	interestingFloats = []float64{0, 1, -1, 0.5, -0.5, 2.5, -2.5, 10, -10, 100, -100}
	interestingStrs   = []string{"", "a", "ab", "hello", "0", " ", "verify"}
)

func (s *inputSynth) synthArgs(fnType reflect.Type, trial int) []reflect.Value {
	n := fnType.NumIn()
	args := make([]reflect.Value, n)
	for i := 0; i < n; i++ {
		args[i] = s.synthValue(fnType.In(i), trial, 0)
	}
	return args
}

func (s *inputSynth) synthValue(t reflect.Type, trial int, depth int) reflect.Value {
	if depth > maxSynthDepth {
		return reflect.Zero(t)
	}
	// Trial 0 exercises zero/empty defaults unless preferNonEmpty asks for
	// populated mutable containers.
	if trial == 0 && !s.preferNonEmpty {
		return reflect.Zero(t)
	}

	switch t.Kind() {
	case reflect.Bool:
		v := reflect.New(t).Elem()
		v.SetBool(s.rng.Uint64()&1 == 1)
		return v

	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		var val int64
		if s.rng.Intn(3) == 0 {
			val = interestingInts[s.rng.Intn(len(interestingInts))]
		} else {
			val = int64(s.rng.Intn(201)) - 100
		}
		bits := t.Bits()
		minV := -(int64(1) << (bits - 1))
		maxV := (int64(1) << (bits - 1)) - 1
		if val < minV {
			val = minV
		}
		if val > maxV {
			val = maxV
		}
		v := reflect.New(t).Elem()
		v.SetInt(val)
		return v

	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		var val uint64
		if s.rng.Intn(3) == 0 {
			val = interestingUints[s.rng.Intn(len(interestingUints))]
		} else {
			val = uint64(s.rng.Intn(256))
		}
		bits := t.Bits()
		if bits < 64 {
			mask := (uint64(1) << bits) - 1
			val &= mask
		}
		v := reflect.New(t).Elem()
		v.SetUint(val)
		return v

	case reflect.Float32, reflect.Float64:
		var val float64
		if s.rng.Intn(3) == 0 {
			val = interestingFloats[s.rng.Intn(len(interestingFloats))]
		} else {
			// Bounded finite floats avoid NaN != NaN false positives in Pure/RefModel.
			val = float64(int64(s.rng.Intn(2001))-1000) / 10.0
		}
		if math.IsNaN(val) || math.IsInf(val, 0) {
			val = 0
		}
		v := reflect.New(t).Elem()
		v.SetFloat(val)
		return v

	case reflect.String:
		var str string
		if s.rng.Intn(3) == 0 {
			str = interestingStrs[s.rng.Intn(len(interestingStrs))]
		} else {
			n := s.rng.Intn(8)
			buf := make([]byte, n)
			for i := range buf {
				buf[i] = byte('a' + s.rng.Intn(26))
			}
			str = string(buf)
		}
		v := reflect.New(t).Elem()
		v.SetString(str)
		return v

	case reflect.Slice:
		if !s.preferNonEmpty && s.rng.Intn(6) == 0 {
			return reflect.Zero(t) // nil slice
		}
		minLen := 0
		if s.preferNonEmpty {
			minLen = 1
		}
		n := minLen + s.rng.Intn(maxSynthSliceLen-minLen+1)
		sl := reflect.MakeSlice(t, n, n)
		for i := 0; i < n; i++ {
			sl.Index(i).Set(s.synthValue(t.Elem(), trial+i+1, depth+1))
		}
		return sl

	case reflect.Array:
		arr := reflect.New(t).Elem()
		for i := 0; i < t.Len(); i++ {
			arr.Index(i).Set(s.synthValue(t.Elem(), trial+i+1, depth+1))
		}
		return arr

	case reflect.Map:
		if !s.preferNonEmpty && s.rng.Intn(6) == 0 {
			return reflect.Zero(t) // nil map
		}
		minLen := 0
		if s.preferNonEmpty {
			minLen = 1
		}
		n := minLen + s.rng.Intn(maxSynthMapLen-minLen+1)
		m := reflect.MakeMapWithSize(t, n)
		for i := 0; i < n; i++ {
			k := s.synthValue(t.Key(), trial+i+1, depth+1)
			val := s.synthValue(t.Elem(), trial+i+17, depth+1)
			m.SetMapIndex(k, val)
		}
		return m

	case reflect.Pointer:
		if depth >= maxSynthDepth || (!s.preferNonEmpty && s.rng.Intn(6) == 0) {
			return reflect.Zero(t)
		}
		p := reflect.New(t.Elem())
		p.Elem().Set(s.synthValue(t.Elem(), trial+1, depth+1))
		return p

	case reflect.Struct:
		st := reflect.New(t).Elem()
		for i := 0; i < t.NumField(); i++ {
			f := t.Field(i)
			if f.IsExported() {
				st.Field(i).Set(s.synthValue(f.Type, trial+i+1, depth+1))
			}
		}
		return st

	default:
		return reflect.Zero(t)
	}
}

type visitKey struct {
	ptr uintptr
	typ reflect.Type
}

type eqVisitKey struct {
	aPtr uintptr
	bPtr uintptr
	typ  reflect.Type
}

// deepCloneValue returns an independent deep copy of v for synthesizable/clonable
// types, breaking pointer/slice/map cycles cleanly.
func deepCloneValue(v reflect.Value) reflect.Value {
	return deepCloneValueRec(v, make(map[visitKey]reflect.Value))
}

func deepCloneValueRec(v reflect.Value, seen map[visitKey]reflect.Value) reflect.Value {
	if !v.IsValid() {
		return v
	}
	t := v.Type()
	switch v.Kind() {
	case reflect.Bool,
		reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.Float32, reflect.Float64,
		reflect.Complex64, reflect.Complex128,
		reflect.String:
		cp := reflect.New(t).Elem()
		cp.Set(v)
		return cp

	case reflect.Slice:
		if v.IsNil() {
			return reflect.Zero(t)
		}
		if v.Len() > 0 {
			key := visitKey{ptr: v.Pointer(), typ: t}
			if existing, ok := seen[key]; ok && existing.Len() == v.Len() {
				return existing
			}
			cp := reflect.MakeSlice(t, v.Len(), v.Len())
			seen[key] = cp
			for i := 0; i < v.Len(); i++ {
				cp.Index(i).Set(deepCloneValueRec(v.Index(i), seen))
			}
			return cp
		}
		return reflect.MakeSlice(t, 0, 0)

	case reflect.Array:
		cp := reflect.New(t).Elem()
		for i := 0; i < v.Len(); i++ {
			cp.Index(i).Set(deepCloneValueRec(v.Index(i), seen))
		}
		return cp

	case reflect.Map:
		if v.IsNil() {
			return reflect.Zero(t)
		}
		key := visitKey{ptr: v.Pointer(), typ: t}
		if existing, ok := seen[key]; ok {
			return existing
		}
		cp := reflect.MakeMapWithSize(t, v.Len())
		seen[key] = cp
		iter := v.MapRange()
		for iter.Next() {
			cp.SetMapIndex(deepCloneValueRec(iter.Key(), seen), deepCloneValueRec(iter.Value(), seen))
		}
		return cp

	case reflect.Pointer:
		if v.IsNil() {
			return reflect.Zero(t)
		}
		key := visitKey{ptr: v.Pointer(), typ: t}
		if existing, ok := seen[key]; ok {
			return existing
		}
		cp := reflect.New(t.Elem())
		seen[key] = cp
		cp.Elem().Set(deepCloneValueRec(v.Elem(), seen))
		return cp

	case reflect.Struct:
		cp := reflect.New(t).Elem()
		cp.Set(v)
		for i := 0; i < t.NumField(); i++ {
			if t.Field(i).IsExported() {
				cp.Field(i).Set(deepCloneValueRec(v.Field(i), seen))
			}
		}
		return cp

	case reflect.Interface:
		if v.IsNil() {
			return reflect.Zero(t)
		}
		cp := reflect.New(t).Elem()
		cp.Set(deepCloneValueRec(v.Elem(), seen))
		return cp

	default:
		cp := reflect.New(t).Elem()
		cp.Set(v)
		return cp
	}
}

func deepCloneValues(vals []reflect.Value) []reflect.Value {
	seen := make(map[visitKey]reflect.Value)
	cp := make([]reflect.Value, len(vals))
	for i, v := range vals {
		cp[i] = deepCloneValueRec(v, seen)
	}
	return cp
}

func floatsEqual(a, b float64) bool {
	return a == b || (math.IsNaN(a) && math.IsNaN(b))
}

func complexEqual(a, b complex128) bool {
	return floatsEqual(real(a), real(b)) && floatsEqual(imag(a), imag(b))
}

// valueDeepEqual compares two reflect.Values deeply, treating NaN == NaN
// (including inside composite types and complex numbers) and breaking pointer,
// slice, and map cycles cleanly.
func valueDeepEqual(a, b reflect.Value, seen map[eqVisitKey]bool) bool {
	if !a.IsValid() || !b.IsValid() {
		return a.IsValid() == b.IsValid()
	}
	if a.Type() != b.Type() {
		return false
	}
	switch a.Kind() {
	case reflect.Bool:
		return a.Bool() == b.Bool()
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return a.Int() == b.Int()
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return a.Uint() == b.Uint()
	case reflect.Float32, reflect.Float64:
		return floatsEqual(a.Float(), b.Float())
	case reflect.Complex64, reflect.Complex128:
		return complexEqual(a.Complex(), b.Complex())
	case reflect.String:
		return a.String() == b.String()

	case reflect.Pointer:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		if a.Pointer() == b.Pointer() {
			return true
		}
		key := eqVisitKey{aPtr: a.Pointer(), bPtr: b.Pointer(), typ: a.Type()}
		if seen[key] {
			return true
		}
		seen[key] = true
		return valueDeepEqual(a.Elem(), b.Elem(), seen)

	case reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		return valueDeepEqual(a.Elem(), b.Elem(), seen)

	case reflect.Slice:
		if a.IsNil() != b.IsNil() || a.Len() != b.Len() {
			return false
		}
		if a.Len() == 0 {
			return true
		}
		if a.Pointer() == b.Pointer() {
			return true
		}
		key := eqVisitKey{aPtr: a.Pointer(), bPtr: b.Pointer(), typ: a.Type()}
		if seen[key] {
			return true
		}
		seen[key] = true
		for i := 0; i < a.Len(); i++ {
			if !valueDeepEqual(a.Index(i), b.Index(i), seen) {
				return false
			}
		}
		return true

	case reflect.Array:
		for i := 0; i < a.Len(); i++ {
			if !valueDeepEqual(a.Index(i), b.Index(i), seen) {
				return false
			}
		}
		return true

	case reflect.Map:
		if a.IsNil() != b.IsNil() || a.Len() != b.Len() {
			return false
		}
		if a.Len() == 0 {
			return true
		}
		if a.Pointer() == b.Pointer() {
			return true
		}
		key := eqVisitKey{aPtr: a.Pointer(), bPtr: b.Pointer(), typ: a.Type()}
		if seen[key] {
			return true
		}
		seen[key] = true
		iter := a.MapRange()
		for iter.Next() {
			bv := b.MapIndex(iter.Key())
			if !bv.IsValid() || !valueDeepEqual(iter.Value(), bv, seen) {
				return false
			}
		}
		return true

	case reflect.Struct:
		for i := 0; i < a.NumField(); i++ {
			if !valueDeepEqual(a.Field(i), b.Field(i), seen) {
				return false
			}
		}
		return true

	default:
		if a.CanInterface() && b.CanInterface() {
			return reflect.DeepEqual(a.Interface(), b.Interface())
		}
		return a.Pointer() == b.Pointer()
	}
}

func valuesDeepEqual(a, b []reflect.Value) bool {
	if len(a) != len(b) {
		return false
	}
	seen := make(map[eqVisitKey]bool)
	for i := range a {
		if !valueDeepEqual(a[i], b[i], seen) {
			return false
		}
	}
	return true
}

func formatValues(vals []reflect.Value) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		if !v.IsValid() {
			parts[i] = "<invalid>"
		} else {
			parts[i] = fmt.Sprintf("%#v", v.Interface())
		}
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

// mutateScalarInPlace flips or increments a settable scalar value.
func mutateScalarInPlace(v reflect.Value) bool {
	if !v.CanSet() {
		return false
	}
	switch v.Kind() {
	case reflect.Bool:
		v.SetBool(!v.Bool())
		return true
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		v.SetInt(v.Int() ^ 1)
		return true
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		v.SetUint(v.Uint() ^ 0x5A)
		return true
	case reflect.Float32, reflect.Float64:
		f := v.Float()
		if math.IsNaN(f) || math.IsInf(f, 0) {
			v.SetFloat(1.0)
		} else {
			v.SetFloat(f + 1.0)
		}
		return true
	case reflect.String:
		v.SetString(v.String() + "_mut")
		return true
	default:
		return false
	}
}

// mutateValueInPlace mutates caller-owned mutable buffers (slices, maps,
// pointers, or structs containing them) in place and reports whether any
// mutation occurred, breaking pointer/slice/map cycles cleanly.
func mutateValueInPlace(v reflect.Value) bool {
	return mutateValueInPlaceRec(v, make(map[visitKey]bool))
}

func mutateValueInPlaceRec(v reflect.Value, seen map[visitKey]bool) bool {
	if !v.IsValid() {
		return false
	}
	switch v.Kind() {
	case reflect.Slice:
		if v.IsNil() || v.Len() == 0 {
			return false
		}
		key := visitKey{ptr: v.Pointer(), typ: v.Type()}
		if seen[key] {
			return false
		}
		seen[key] = true
		mutated := false
		for i := 0; i < v.Len(); i++ {
			elem := v.Index(i)
			if mutateScalarInPlace(elem) || mutateValueInPlaceRec(elem, seen) {
				mutated = true
			}
		}
		return mutated

	case reflect.Map:
		if v.IsNil() || v.Len() == 0 {
			return false
		}
		key := visitKey{ptr: v.Pointer(), typ: v.Type()}
		if seen[key] {
			return false
		}
		seen[key] = true
		mutated := false
		keys := v.MapKeys()
		for _, k := range keys {
			val := deepCloneValue(v.MapIndex(k))
			if mutateScalarInPlace(val) || mutateValueInPlaceRec(val, seen) {
				v.SetMapIndex(k, val)
				mutated = true
			} else {
				v.SetMapIndex(k, reflect.Value{})
				mutated = true
			}
		}
		return mutated

	case reflect.Pointer:
		if v.IsNil() {
			return false
		}
		key := visitKey{ptr: v.Pointer(), typ: v.Type()}
		if seen[key] {
			return false
		}
		seen[key] = true
		elem := v.Elem()
		if mutateScalarInPlace(elem) {
			return true
		}
		return mutateValueInPlaceRec(elem, seen)

	case reflect.Array:
		mutated := false
		for i := 0; i < v.Len(); i++ {
			elem := v.Index(i)
			if mutateScalarInPlace(elem) || mutateValueInPlaceRec(elem, seen) {
				mutated = true
			}
		}
		return mutated

	case reflect.Struct:
		mutated := false
		t := v.Type()
		for i := 0; i < t.NumField(); i++ {
			if t.Field(i).IsExported() {
				field := v.Field(i)
				if mutateScalarInPlace(field) || mutateValueInPlaceRec(field, seen) {
					mutated = true
				}
			}
		}
		return mutated

	default:
		return false
	}
}

func mutateValuesInPlace(vals []reflect.Value) bool {
	seen := make(map[visitKey]bool)
	mutated := false
	for _, v := range vals {
		if mutateValueInPlaceRec(v, seen) {
			mutated = true
		}
	}
	return mutated
}

func callSafe(fnVal reflect.Value, args []reflect.Value) (out []reflect.Value, panicked bool, panicVal any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			panicVal = r
		}
	}()
	if fnVal.Type().IsVariadic() {
		out = fnVal.CallSlice(args)
	} else {
		out = fnVal.Call(args)
	}
	return out, false, nil
}

func typesAssignable(from []reflect.Type, fnType reflect.Type) bool {
	if len(from) != fnType.NumIn() {
		return false
	}
	for i, ft := range from {
		if !ft.AssignableTo(fnType.In(i)) {
			return false
		}
	}
	return true
}

func inTypes(fnType reflect.Type) []reflect.Type {
	out := make([]reflect.Type, fnType.NumIn())
	for i := 0; i < fnType.NumIn(); i++ {
		out[i] = fnType.In(i)
	}
	return out
}

func outTypes(fnType reflect.Type) []reflect.Type {
	out := make([]reflect.Type, fnType.NumOut())
	for i := 0; i < fnType.NumOut(); i++ {
		out[i] = fnType.Out(i)
	}
	return out
}

func validatePre(pre any, fnType reflect.Type) (bool, string) {
	if pre == nil {
		return true, ""
	}
	if _, ok := pre.(bool); ok {
		return true, ""
	}
	pv := reflect.ValueOf(pre)
	if pv.Kind() != reflect.Func {
		return false, fmt.Sprintf("Pre must be a bool or func, got %T", pre)
	}
	pt := pv.Type()
	if pt.NumOut() != 1 || pt.Out(0).Kind() != reflect.Bool {
		return false, fmt.Sprintf("Pre must return bool, got %s", pt.String())
	}
	if !typesAssignable(inTypes(fnType), pt) {
		return false, fmt.Sprintf("Pre signature %s does not match target inputs %s", pt.String(), fnType.String())
	}
	return true, ""
}

func evalPre(pre any, args []reflect.Value) bool {
	if pre == nil {
		return true
	}
	if b, ok := pre.(bool); ok {
		return b
	}
	pv := reflect.ValueOf(pre)
	out, panicked, _ := callSafe(pv, args)
	if panicked || len(out) != 1 {
		return false
	}
	return out[0].Bool()
}

type postCallMode int

const (
	postModeNone postCallMode = iota
	postModeBool
	postModeArgsAndResults
	postModeResultsOnly
)

func validatePost(post any, fnType reflect.Type) (postCallMode, string) {
	if post == nil {
		return postModeNone, ""
	}
	if _, ok := post.(bool); ok {
		return postModeBool, ""
	}
	pv := reflect.ValueOf(post)
	if pv.Kind() != reflect.Func {
		return postModeNone, fmt.Sprintf("Post must be a bool or func, got %T", post)
	}
	pt := pv.Type()
	if pt.NumOut() != 1 || pt.Out(0).Kind() != reflect.Bool {
		return postModeNone, fmt.Sprintf("Post must return bool, got %s", pt.String())
	}
	argsAndRes := append(inTypes(fnType), outTypes(fnType)...)
	if typesAssignable(argsAndRes, pt) {
		return postModeArgsAndResults, ""
	}
	if typesAssignable(outTypes(fnType), pt) {
		return postModeResultsOnly, ""
	}
	return postModeNone, fmt.Sprintf("Post signature %s does not match target %s", pt.String(), fnType.String())
}

func evalPost(post any, mode postCallMode, args, res []reflect.Value) (ok bool, panicked bool, panicVal any) {
	switch mode {
	case postModeNone:
		return true, false, nil
	case postModeBool:
		return post.(bool), false, nil
	case postModeArgsAndResults:
		callArgs := make([]reflect.Value, 0, len(args)+len(res))
		callArgs = append(callArgs, args...)
		callArgs = append(callArgs, res...)
		out, p, pv := callSafe(reflect.ValueOf(post), callArgs)
		if p {
			return false, true, pv
		}
		return len(out) == 1 && out[0].Bool(), false, nil
	case postModeResultsOnly:
		out, p, pv := callSafe(reflect.ValueOf(post), res)
		if p {
			return false, true, pv
		}
		return len(out) == 1 && out[0].Bool(), false, nil
	default:
		return true, false, nil
	}
}

func validateRelPre(relPre any, fnType reflect.Type) (bool, string) {
	if relPre == nil {
		return true, ""
	}
	if _, ok := relPre.(bool); ok {
		return true, ""
	}
	pv := reflect.ValueOf(relPre)
	if pv.Kind() != reflect.Func {
		return false, fmt.Sprintf("RelPre must be a bool or func, got %T", relPre)
	}
	pt := pv.Type()
	if pt.NumOut() != 1 || pt.Out(0).Kind() != reflect.Bool {
		return false, fmt.Sprintf("RelPre must return bool, got %s", pt.String())
	}
	both := append(inTypes(fnType), inTypes(fnType)...)
	if !typesAssignable(both, pt) {
		return false, fmt.Sprintf("RelPre signature %s does not match paired inputs of %s", pt.String(), fnType.String())
	}
	return true, ""
}

func evalRelPre(relPre any, args1, args2 []reflect.Value) bool {
	if relPre == nil {
		return true
	}
	if b, ok := relPre.(bool); ok {
		return b
	}
	callArgs := make([]reflect.Value, 0, len(args1)+len(args2))
	callArgs = append(callArgs, args1...)
	callArgs = append(callArgs, args2...)
	out, panicked, _ := callSafe(reflect.ValueOf(relPre), callArgs)
	if panicked || len(out) != 1 {
		return false
	}
	return out[0].Bool()
}

type relPostMode int

const (
	relPostNone relPostMode = iota
	relPostBool
	relPostA1R1A2R2
	relPostA1A2R1R2
	relPostR1R2
)

func validateRelPost(relPost any, fnType reflect.Type) (relPostMode, string) {
	if relPost == nil {
		return relPostNone, ""
	}
	if _, ok := relPost.(bool); ok {
		return relPostBool, ""
	}
	pv := reflect.ValueOf(relPost)
	if pv.Kind() != reflect.Func {
		return relPostNone, fmt.Sprintf("RelPost must be a bool or func, got %T", relPost)
	}
	pt := pv.Type()
	if pt.NumOut() != 1 || pt.Out(0).Kind() != reflect.Bool {
		return relPostNone, fmt.Sprintf("RelPost must return bool, got %s", pt.String())
	}
	inT := inTypes(fnType)
	outT := outTypes(fnType)

	a1r1a2r2 := make([]reflect.Type, 0, 2*(len(inT)+len(outT)))
	a1r1a2r2 = append(a1r1a2r2, inT...)
	a1r1a2r2 = append(a1r1a2r2, outT...)
	a1r1a2r2 = append(a1r1a2r2, inT...)
	a1r1a2r2 = append(a1r1a2r2, outT...)
	if typesAssignable(a1r1a2r2, pt) {
		return relPostA1R1A2R2, ""
	}

	a1a2r1r2 := make([]reflect.Type, 0, 2*(len(inT)+len(outT)))
	a1a2r1r2 = append(a1a2r1r2, inT...)
	a1a2r1r2 = append(a1a2r1r2, inT...)
	a1a2r1r2 = append(a1a2r1r2, outT...)
	a1a2r1r2 = append(a1a2r1r2, outT...)
	if typesAssignable(a1a2r1r2, pt) {
		return relPostA1A2R1R2, ""
	}

	r1r2 := append(append([]reflect.Type(nil), outT...), outT...)
	if typesAssignable(r1r2, pt) {
		return relPostR1R2, ""
	}

	return relPostNone, fmt.Sprintf("RelPost signature %s does not match target %s", pt.String(), fnType.String())
}

func evalRelPost(relPost any, mode relPostMode, args1, res1, args2, res2 []reflect.Value) (ok bool, panicked bool, panicVal any) {
	switch mode {
	case relPostNone:
		return true, false, nil
	case relPostBool:
		return relPost.(bool), false, nil
	case relPostA1R1A2R2:
		callArgs := make([]reflect.Value, 0, len(args1)+len(res1)+len(args2)+len(res2))
		callArgs = append(callArgs, args1...)
		callArgs = append(callArgs, res1...)
		callArgs = append(callArgs, args2...)
		callArgs = append(callArgs, res2...)
		out, p, pv := callSafe(reflect.ValueOf(relPost), callArgs)
		if p {
			return false, true, pv
		}
		return len(out) == 1 && out[0].Bool(), false, nil
	case relPostA1A2R1R2:
		callArgs := make([]reflect.Value, 0, len(args1)+len(args2)+len(res1)+len(res2))
		callArgs = append(callArgs, args1...)
		callArgs = append(callArgs, args2...)
		callArgs = append(callArgs, res1...)
		callArgs = append(callArgs, res2...)
		out, p, pv := callSafe(reflect.ValueOf(relPost), callArgs)
		if p {
			return false, true, pv
		}
		return len(out) == 1 && out[0].Bool(), false, nil
	case relPostR1R2:
		callArgs := make([]reflect.Value, 0, len(res1)+len(res2))
		callArgs = append(callArgs, res1...)
		callArgs = append(callArgs, res2...)
		out, p, pv := callSafe(reflect.ValueOf(relPost), callArgs)
		if p {
			return false, true, pv
		}
		return len(out) == 1 && out[0].Bool(), false, nil
	default:
		return true, false, nil
	}
}

type parsedQualifiers struct {
	pure          bool
	hasReads      bool
	readsSet      map[int]bool
	hasMutates    bool
	mutatesSet    map[int]bool
	noAliasRetain bool
	threadSafe    bool
}

func parseQualifiers(qs []verify.Qualifier) parsedQualifiers {
	pq := parsedQualifiers{
		readsSet:   make(map[int]bool),
		mutatesSet: make(map[int]bool),
	}
	for _, q := range qs {
		switch q.Kind() {
		case "pure":
			pq.pure = true
		case "reads":
			pq.hasReads = true
			for _, idx := range q.Args() {
				pq.readsSet[idx] = true
			}
		case "mutates":
			pq.hasMutates = true
			for _, idx := range q.Args() {
				pq.mutatesSet[idx] = true
			}
		case "no_alias_retain":
			pq.noAliasRetain = true
		case "thread_safe":
			pq.threadSafe = true
		}
	}
	return pq
}

func auditThreadSafe(cfg ExploreConfig, target string, fnVal reflect.Value, samples [][]reflect.Value) *Counterexample {
	if len(samples) == 0 {
		return nil
	}
	tsCfg := cfg.normalized()
	if tsCfg.MaxSchedules > threadSafeScheduleCap {
		tsCfg.MaxSchedules = threadSafeScheduleCap
	}
	tsCfg.Replay = nil

	exp := NewExplorer(tsCfg)
	rd := NewRaceDetector()
	idx := 0
	for exp.NextSchedule() {
		sample1 := deepCloneValues(samples[idx%len(samples)])
		sample2 := deepCloneValues(samples[(idx+1)%len(samples)])
		idx++

		sched := NewScheduler(tsCfg, exp, rd)
		fail := sched.Run(func() {
			if isVerifyCheckBuild() {
				go func() {
					if fnVal.Type().IsVariadic() {
						fnVal.CallSlice(sample1)
					} else {
						fnVal.Call(sample1)
					}
				}()
				go func() {
					if fnVal.Type().IsVariadic() {
						fnVal.CallSlice(sample2)
					} else {
						fnVal.Call(sample2)
					}
				}()
			} else {
				g1 := sched.OnGo(func() {
					if fnVal.Type().IsVariadic() {
						fnVal.CallSlice(sample1)
					} else {
						fnVal.Call(sample1)
					}
				})
				g2 := sched.OnGo(func() {
					if fnVal.Type().IsVariadic() {
						fnVal.CallSlice(sample2)
					} else {
						fnVal.Call(sample2)
					}
				})
				go g1()
				go g2()
			}
		})
		rec := exp.FinishSchedule()
		if fail != nil {
			kind := fail.Kind
			if kind == "" {
				kind = "contract_violation"
			}
			return &Counterexample{
				Kind:     kind,
				Message:  fmt.Sprintf("ThreadSafe violated for %s: %s", target, fail.Message),
				Property: target,
				Schedule: rec,
				Trace:    sched.Trace(),
			}
		}
	}
	return nil
}

// AuditContract runs an automatic runtime audit of an AssumeContract specification.
func AuditContract(cfg ExploreConfig, fn any, c verify.Contract) AuditResult {
	cfg = cfg.normalized()
	target := funcTargetName(fn)
	if fn == nil {
		return AuditResult{
			Kind:   "assume_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   "target function is nil",
		}
	}
	fnVal := reflect.ValueOf(fn)
	if fnVal.Kind() != reflect.Func {
		return AuditResult{
			Kind:   "assume_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("target is not a function (%T)", fn),
		}
	}
	fnType := fnVal.Type()

	if ok, reason := checkFuncInputsSynthesizable(fnType); !ok {
		return AuditResult{
			Kind:   "assume_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("unsynthesizable input: %s", reason),
		}
	}
	if ok, reason := validatePre(c.Pre, fnType); !ok {
		return AuditResult{
			Kind:   "assume_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   reason,
		}
	}
	postMode, postErr := validatePost(c.Post, fnType)
	if postErr != "" {
		return AuditResult{
			Kind:   "assume_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   postErr,
		}
	}

	pq := parseQualifiers(c.Qualifiers)
	preferNonEmpty := pq.noAliasRetain || pq.hasReads || pq.hasMutates || pq.pure
	synth := newInputSynth(cfg.Seed^0x4155444954, preferNonEmpty)

	targetTrials := auditTrialBudget(cfg)
	maxAttempts := targetTrials * 10
	attempts := 0
	passedTrials := 0
	var threadSafeSamples [][]reflect.Value

	for attempts < maxAttempts && passedTrials < targetTrials {
		attempts++
		trialSeed := cfg.Seed + uint64(attempts)*0x9e3779b97f4a7c15
		args := synth.synthArgs(fnType, attempts-1)
		if !evalPre(c.Pre, args) {
			continue
		}

		argsBefore := deepCloneValues(args)
		res, panicked, panicVal := callSafe(fnVal, args)
		if panicked {
			return AuditResult{
				Kind:         "assume_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("target %s panicked on inputs %s: %v", target, formatValues(argsBefore), panicVal),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}

		// 1. Check Post predicate.
		postOK, postPanicked, postPanicVal := evalPost(c.Post, postMode, args, res)
		if postPanicked {
			return AuditResult{
				Kind:         "assume_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("Post predicate panicked for %s on inputs %s -> results %s: %v", target, formatValues(argsBefore), formatValues(res), postPanicVal),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}
		if !postOK {
			return AuditResult{
				Kind:         "assume_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("Post violated for %s on inputs %s -> results %s", target, formatValues(argsBefore), formatValues(res)),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}

		// 2. Check Pure qualifier: no mutation of inputs + identical outputs on second call.
		if pq.pure {
			if !valuesDeepEqual(args, argsBefore) {
				return AuditResult{
					Kind:         "assume_contract",
					Target:       target,
					Status:       "failed",
					Trials:       attempts,
					PassedTrials: passedTrials,
					Counterexample: &Counterexample{
						Kind:     "contract_violation",
						Message:  fmt.Sprintf("Pure violated for %s: arguments mutated from %s to %s", target, formatValues(argsBefore), formatValues(args)),
						Property: target,
						Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
					},
				}
			}
			args2 := deepCloneValues(argsBefore)
			res2, panicked2, panicVal2 := callSafe(fnVal, args2)
			if panicked2 {
				return AuditResult{
					Kind:         "assume_contract",
					Target:       target,
					Status:       "failed",
					Trials:       attempts,
					PassedTrials: passedTrials,
					Counterexample: &Counterexample{
						Kind:     "contract_violation",
						Message:  fmt.Sprintf("Pure violated for %s: second call panicked on identical inputs %s: %v", target, formatValues(argsBefore), panicVal2),
						Property: target,
						Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
					},
				}
			}
			if !valuesDeepEqual(res, res2) {
				return AuditResult{
					Kind:         "assume_contract",
					Target:       target,
					Status:       "failed",
					Trials:       attempts,
					PassedTrials: passedTrials,
					Counterexample: &Counterexample{
						Kind:     "contract_violation",
						Message:  fmt.Sprintf("Pure violated for %s on inputs %s: first call returned %s, second call returned %s", target, formatValues(argsBefore), formatValues(res), formatValues(res2)),
						Property: target,
						Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
					},
				}
			}
		}

		// 3. Check Reads / Mutates qualifiers.
		if pq.hasMutates || pq.hasReads {
			for i := range args {
				if pq.hasMutates {
					if pq.mutatesSet[i] {
						continue
					}
					if !valuesDeepEqual([]reflect.Value{args[i]}, []reflect.Value{argsBefore[i]}) {
						return AuditResult{
							Kind:         "assume_contract",
							Target:       target,
							Status:       "failed",
							Trials:       attempts,
							PassedTrials: passedTrials,
							Counterexample: &Counterexample{
								Kind:     "contract_violation",
								Message:  fmt.Sprintf("Mutates violated for %s: argument %d was unexpectedly mutated from %s to %s", target, i, formatValues([]reflect.Value{argsBefore[i]}), formatValues([]reflect.Value{args[i]})),
								Property: target,
								Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
							},
						}
					}
				} else if pq.hasReads && pq.readsSet[i] {
					if !valuesDeepEqual([]reflect.Value{args[i]}, []reflect.Value{argsBefore[i]}) {
						return AuditResult{
							Kind:         "assume_contract",
							Target:       target,
							Status:       "failed",
							Trials:       attempts,
							PassedTrials: passedTrials,
							Counterexample: &Counterexample{
								Kind:     "contract_violation",
								Message:  fmt.Sprintf("Reads violated for %s: read-only argument %d was mutated from %s to %s", target, i, formatValues([]reflect.Value{argsBefore[i]}), formatValues([]reflect.Value{args[i]})),
								Property: target,
								Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
							},
						}
					}
				}
			}
		}

		// 4. Check NoAliasRetain qualifier: mutating caller's mutable arguments
		// after return must not alter the returned values.
		if pq.noAliasRetain && len(res) > 0 {
			resBefore := deepCloneValues(res)
			if mutateValuesInPlace(args) {
				if !valuesDeepEqual(res, resBefore) {
					return AuditResult{
						Kind:         "assume_contract",
						Target:       target,
						Status:       "failed",
						Trials:       attempts,
						PassedTrials: passedTrials,
						Counterexample: &Counterexample{
							Kind:     "contract_violation",
							Message:  fmt.Sprintf("NoAliasRetain violated for %s: mutating caller argument after return altered returned value from %s to %s", target, formatValues(resBefore), formatValues(res)),
							Property: target,
							Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
						},
					}
				}
			}
		}

		if pq.threadSafe && len(threadSafeSamples) < 4 {
			threadSafeSamples = append(threadSafeSamples, argsBefore)
		}
		passedTrials++
	}

	// Non-vacuous minimum passing-trial requirement.
	if c.Pre != nil && passedTrials == 0 {
		return AuditResult{
			Kind:         "assume_contract",
			Target:       target,
			Status:       "inconclusive",
			Trials:       attempts,
			PassedTrials: 0,
			Note:         fmt.Sprintf("Pre admitted 0 inputs across %d attempts (vacuous audit)", attempts),
		}
	}

	// 5. Check ThreadSafe qualifier under Scheduler + RaceDetector.
	if pq.threadSafe {
		if ce := auditThreadSafe(cfg, target, fnVal, threadSafeSamples); ce != nil {
			return AuditResult{
				Kind:           "assume_contract",
				Target:         target,
				Status:         "failed",
				Trials:         attempts,
				PassedTrials:   passedTrials,
				Counterexample: ce,
			}
		}
	}

	return AuditResult{
		Kind:         "assume_contract",
		Target:       target,
		Status:       "passed",
		Trials:       attempts,
		PassedTrials: passedTrials,
	}
}

// AuditRelContract runs an automatic runtime audit of an AssumeRelContract specification.
func AuditRelContract(cfg ExploreConfig, fn any, c verify.RelContract) AuditResult {
	cfg = cfg.normalized()
	target := funcTargetName(fn)
	if fn == nil {
		return AuditResult{
			Kind:   "assume_rel_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   "target function is nil",
		}
	}
	fnVal := reflect.ValueOf(fn)
	if fnVal.Kind() != reflect.Func {
		return AuditResult{
			Kind:   "assume_rel_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("target is not a function (%T)", fn),
		}
	}
	fnType := fnVal.Type()

	if ok, reason := checkFuncInputsSynthesizable(fnType); !ok {
		return AuditResult{
			Kind:   "assume_rel_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("unsynthesizable input: %s", reason),
		}
	}
	if ok, reason := validateRelPre(c.RelPre, fnType); !ok {
		return AuditResult{
			Kind:   "assume_rel_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   reason,
		}
	}
	relPostModeVal, relPostErr := validateRelPost(c.RelPost, fnType)
	if relPostErr != "" {
		return AuditResult{
			Kind:   "assume_rel_contract",
			Target: target,
			Status: "audit_skipped",
			Note:   relPostErr,
		}
	}

	synth := newInputSynth(cfg.Seed^0x52454c434f4e, false)
	targetTrials := auditTrialBudget(cfg)
	maxAttempts := targetTrials * 10
	attempts := 0
	passedTrials := 0

	for attempts < maxAttempts && passedTrials < targetTrials {
		attempts++
		trialSeed := cfg.Seed + uint64(attempts)*0x9e3779b97f4a7c15
		args1 := synth.synthArgs(fnType, attempts-1)
		var args2 []reflect.Value
		if attempts%5 == 0 {
			// Periodically test identical pairs so equality-based RelPre conditions
			// are exercised.
			args2 = deepCloneValues(args1)
		} else {
			args2 = synth.synthArgs(fnType, attempts+targetTrials)
		}

		if !evalRelPre(c.RelPre, args1, args2) {
			continue
		}

		args1Before := deepCloneValues(args1)
		args2Before := deepCloneValues(args2)

		res1, p1, pv1 := callSafe(fnVal, args1)
		if p1 {
			return AuditResult{
				Kind:         "assume_rel_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("target %s panicked on first trace inputs %s: %v", target, formatValues(args1Before), pv1),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}
		res2, p2, pv2 := callSafe(fnVal, args2)
		if p2 {
			return AuditResult{
				Kind:         "assume_rel_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("target %s panicked on second trace inputs %s: %v", target, formatValues(args2Before), pv2),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}

		ok, rp, rpv := evalRelPost(c.RelPost, relPostModeVal, args1, res1, args2, res2)
		if rp {
			return AuditResult{
				Kind:         "assume_rel_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("RelPost panicked for %s on (%s -> %s, %s -> %s): %v", target, formatValues(args1Before), formatValues(res1), formatValues(args2Before), formatValues(res2), rpv),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}
		if !ok {
			return AuditResult{
				Kind:         "assume_rel_contract",
				Target:       target,
				Status:       "failed",
				Trials:       attempts,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "contract_violation",
					Message:  fmt.Sprintf("RelPost violated for %s: run1 %s -> %s, run2 %s -> %s", target, formatValues(args1Before), formatValues(res1), formatValues(args2Before), formatValues(res2)),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}
		passedTrials++
	}

	if c.RelPre != nil && passedTrials == 0 {
		return AuditResult{
			Kind:         "assume_rel_contract",
			Target:       target,
			Status:       "inconclusive",
			Trials:       attempts,
			PassedTrials: 0,
			Note:         fmt.Sprintf("RelPre admitted 0 input pairs across %d attempts (vacuous audit)", attempts),
		}
	}

	return AuditResult{
		Kind:         "assume_rel_contract",
		Target:       target,
		Status:       "passed",
		Trials:       attempts,
		PassedTrials: passedTrials,
	}
}

// AuditRefModel runs differential fuzzing between realFn and modelFn.
func AuditRefModel(cfg ExploreConfig, realFn, modelFn any) AuditResult {
	cfg = cfg.normalized()
	target := funcTargetName(realFn)
	if realFn == nil || modelFn == nil {
		return AuditResult{
			Kind:   "ref_model",
			Target: target,
			Status: "audit_skipped",
			Note:   "RefModel requires non-nil realFn and modelFn",
		}
	}
	realVal := reflect.ValueOf(realFn)
	modelVal := reflect.ValueOf(modelFn)
	if realVal.Kind() != reflect.Func || modelVal.Kind() != reflect.Func {
		return AuditResult{
			Kind:   "ref_model",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("RefModel requires functions, got real=%T model=%T", realFn, modelFn),
		}
	}
	realType := realVal.Type()
	modelType := modelVal.Type()
	if realType.NumIn() != modelType.NumIn() || realType.NumOut() != modelType.NumOut() {
		return AuditResult{
			Kind:   "ref_model",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("RefModel signature mismatch: real %s vs model %s", realType.String(), modelType.String()),
		}
	}
	if !typesAssignable(inTypes(realType), modelType) {
		return AuditResult{
			Kind:   "ref_model",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("RefModel input types incompatible: real %s vs model %s", realType.String(), modelType.String()),
		}
	}
	if ok, reason := checkFuncInputsSynthesizable(realType); !ok {
		return AuditResult{
			Kind:   "ref_model",
			Target: target,
			Status: "audit_skipped",
			Note:   fmt.Sprintf("unsynthesizable input: %s", reason),
		}
	}

	synth := newInputSynth(cfg.Seed^0x5245464d4f44, false)
	trials := auditTrialBudget(cfg)
	passedTrials := 0

	for i := 0; i < trials; i++ {
		trialSeed := cfg.Seed + uint64(i+1)*0x9e3779b97f4a7c15
		baseArgs := synth.synthArgs(realType, i)
		realArgs := deepCloneValues(baseArgs)
		modelArgs := deepCloneValues(baseArgs)

		realOut, realPanic, realPanicVal := callSafe(realVal, realArgs)
		modelOut, modelPanic, modelPanicVal := callSafe(modelVal, modelArgs)

		if realPanic != modelPanic {
			return AuditResult{
				Kind:         "ref_model",
				Target:       target,
				Status:       "failed",
				Trials:       i + 1,
				PassedTrials: passedTrials,
				Counterexample: &Counterexample{
					Kind:     "refmodel_mismatch",
					Message:  fmt.Sprintf("RefModel panic divergence for %s on inputs %s: real panicked=%v (%v) vs model panicked=%v (%v)", target, formatValues(baseArgs), realPanic, realPanicVal, modelPanic, modelPanicVal),
					Property: target,
					Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
				},
			}
		}
		if !realPanic {
			if !valuesDeepEqual(realOut, modelOut) {
				return AuditResult{
					Kind:         "ref_model",
					Target:       target,
					Status:       "failed",
					Trials:       i + 1,
					PassedTrials: passedTrials,
					Counterexample: &Counterexample{
						Kind:     "refmodel_mismatch",
						Message:  fmt.Sprintf("RefModel output mismatch for %s on inputs %s: real=%s vs model=%s", target, formatValues(baseArgs), formatValues(realOut), formatValues(modelOut)),
						Property: target,
						Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
					},
				}
			}
			if !valuesDeepEqual(realArgs, modelArgs) {
				return AuditResult{
					Kind:         "ref_model",
					Target:       target,
					Status:       "failed",
					Trials:       i + 1,
					PassedTrials: passedTrials,
					Counterexample: &Counterexample{
						Kind:     "refmodel_mismatch",
						Message:  fmt.Sprintf("RefModel side-effect mismatch for %s on inputs %s: real mutated args to %s vs model %s", target, formatValues(baseArgs), formatValues(realArgs), formatValues(modelArgs)),
						Property: target,
						Schedule: Schedule{Seed: cfg.Seed, InputSeed: trialSeed},
					},
				}
			}
		}
		passedTrials++
	}

	return AuditResult{
		Kind:         "ref_model",
		Target:       target,
		Status:       "passed",
		Trials:       trials,
		PassedTrials: passedTrials,
	}
}
