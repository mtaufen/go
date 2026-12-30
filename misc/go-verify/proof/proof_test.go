package proof

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

func TestNamedBinderBuildersAndShadowing(t *testing.T) {
	A := Const("A")
	B := Const("B")
	C := Const("C")
	R := Const("R")
	List := Const("List")
	Nat := Const("Nat")
	zero := Const("Nat.zero")
	succ := Const("Nat.succ")
	add := Const("Nat.add")

	// 1. Nested ForAll with identical binder name "x" must bind outer x1 -> Var(1), inner x2 -> Var(0).
	gotForAll := ForAll("x", A, func(x1 Term) Term {
		return ForAll("x", B, func(x2 Term) Term {
			return Apps(R, x1, x2)
		})
	})
	wantForAll := Pi("x", A, Pi("x", B, Apps(R, Var(1), Var(0))))
	if !reflect.DeepEqual(gotForAll, wantForAll) {
		t.Fatalf("nested shadowed ForAll mismatch:\n got: %+v\nwant: %+v", gotForAll, wantForAll)
	}

	// 2. Shadowed outer x1 referenced inside BOTH inner domain and inner body.
	gotDep := ForAll("x", Type0(), func(x1 Term) Term {
		return ForAll("x", App(List, x1), func(x2 Term) Term {
			return Apps(R, x1, x2)
		})
	})
	wantDep := Pi("x", Type0(), Pi("x", App(List, Var(0)), Apps(R, Var(1), Var(0))))
	if !reflect.DeepEqual(gotDep, wantDep) {
		t.Fatalf("dependent shadowed ForAll mismatch:\n got: %+v\nwant: %+v", gotDep, wantDep)
	}

	// 3. Nested Fun with shadowing.
	gotFun := Fun("x", A, func(x1 Term) Term {
		return Fun("x", B, func(x2 Term) Term {
			return Apps(R, x1, x2)
		})
	})
	wantFun := Lam("x", A, Lam("x", B, Apps(R, Var(1), Var(0))))
	if !reflect.DeepEqual(gotFun, wantFun) {
		t.Fatalf("nested shadowed Fun mismatch:\n got: %+v\nwant: %+v", gotFun, wantFun)
	}

	// 4. Nested LetIn with shadowing and outer variable used in inner value and body.
	gotLet := LetIn("x", Nat, zero, func(x1 Term) Term {
		return LetIn("x", Nat, App(succ, x1), func(x2 Term) Term {
			return Apps(add, x1, x2)
		})
	})
	wantLet := Let("x", Nat, zero, Let("x", Nat, App(succ, Var(0)), Apps(add, Var(1), Var(0))))
	if !reflect.DeepEqual(gotLet, wantLet) {
		t.Fatalf("nested shadowed LetIn mismatch:\n got: %+v\nwant: %+v", gotLet, wantLet)
	}

	// 5. Named binder mixed with Arrow (must not prematurely shift placeholder).
	gotMixed := ForAll("x", Type0(), func(x Term) Term {
		return Arrow(x, x)
	})
	wantMixed := Pi("x", Type0(), Pi("_", Var(0), Var(1)))
	if !reflect.DeepEqual(gotMixed, wantMixed) {
		t.Fatalf("ForAll + Arrow mismatch:\n got: %+v\nwant: %+v", gotMixed, wantMixed)
	}

	// 6. Arrows (1, 2, 3 types) and Arrows referencing a ForAll binder.
	if !reflect.DeepEqual(Arrows(A), A) {
		t.Fatalf("Arrows(A) mismatch")
	}
	if !reflect.DeepEqual(Arrows(A, B), Arrow(A, B)) {
		t.Fatalf("Arrows(A, B) mismatch")
	}
	wantArrows3 := Arrow(A, Arrow(B, C))
	if !reflect.DeepEqual(Arrows(A, B, C), wantArrows3) {
		t.Fatalf("Arrows(A, B, C) mismatch:\n got: %+v\nwant: %+v", Arrows(A, B, C), wantArrows3)
	}
	gotArrowsBound := ForAll("x", Type0(), func(x Term) Term {
		return Arrows(x, x, x)
	})
	wantArrowsBound := Pi("x", Type0(), Pi("_", Var(0), Pi("_", Var(1), Var(2))))
	if !reflect.DeepEqual(gotArrowsBound, wantArrowsBound) {
		t.Fatalf("ForAll + Arrows mismatch:\n got: %+v\nwant: %+v", gotArrowsBound, wantArrowsBound)
	}

	// 7. Apps with zero and multiple arguments.
	if !reflect.DeepEqual(Apps(R), R) {
		t.Fatalf("Apps(R) should return R")
	}
	if !reflect.DeepEqual(Apps(R, A, B), App(App(R, A), B)) {
		t.Fatalf("Apps(R, A, B) should left-associate")
	}

	// 8. Shift adjusts free vars only, leaves bound vars untouched.
	tm := Pi("a", Var(0), Apps(Var(0), Var(1)))
	gotShift := Shift(tm, 2)
	wantShift := Pi("a", Var(2), Apps(Var(0), Var(3)))
	if !reflect.DeepEqual(gotShift, wantShift) {
		t.Fatalf("Shift mismatch:\n got: %+v\nwant: %+v", gotShift, wantShift)
	}
	if !reflect.DeepEqual(Shift(tm, 0), tm) {
		t.Fatalf("Shift by 0 should return identical term")
	}

	// 9. Scope: NewScope, Bind, Var, LookupVar, shadowing, immutability, unbound panic.
	s0 := NewScope()
	if _, ok := s0.LookupVar("x"); ok {
		t.Fatalf("empty scope should not contain x")
	}
	s1 := s0.Bind("x")
	s2 := s1.Bind("y")
	s3 := s2.Bind("x")
	if !reflect.DeepEqual(s1.Var("x"), Var(0)) {
		t.Fatalf("s1.Var(x) = %+v, want Var(0)", s1.Var("x"))
	}
	if !reflect.DeepEqual(s2.Var("y"), Var(0)) || !reflect.DeepEqual(s2.Var("x"), Var(1)) {
		t.Fatalf("s2 lookups wrong: y=%+v x=%+v", s2.Var("y"), s2.Var("x"))
	}
	if !reflect.DeepEqual(s3.Var("x"), Var(0)) || !reflect.DeepEqual(s3.Var("y"), Var(1)) {
		t.Fatalf("s3 shadowed lookups wrong: x=%+v y=%+v", s3.Var("x"), s3.Var("y"))
	}
	// Parent scope s2 must remain unaffected by s3.
	if !reflect.DeepEqual(s2.Var("x"), Var(1)) {
		t.Fatalf("parent scope mutated: s2.Var(x) = %+v, want Var(1)", s2.Var("x"))
	}
	// nil receiver must preserve the first binding (depth: 1).
	var nilScope *Scope
	ns := nilScope.Bind("x").Bind("y")
	if !reflect.DeepEqual(ns.Var("x"), Var(1)) || !reflect.DeepEqual(ns.Var("y"), Var(0)) {
		t.Fatalf("nil Scope.Bind lookups wrong: x=%+v y=%+v, want Var(1) Var(0)", ns.Var("x"), ns.Var("y"))
	}
	func() {
		defer func() {
			if r := recover(); r == nil {
				t.Fatalf("expected panic for unbound variable in Scope.Var")
			}
		}()
		_ = s0.Var("missing")
	}()

	// 10. Deterministic JSON round-trip.
	cert := Certificate{
		Version:    CertVersion,
		KernelHash: "deadbeef",
		Theorems: []TheoremCert{
			{
				Name:  "shadowed",
				Prop:  gotForAll,
				Proof: gotFun,
			},
			{
				Name:  "let_shadow",
				Prop:  gotDep,
				Proof: gotLet,
			},
		},
	}
	b1, err := json.Marshal(cert)
	if err != nil {
		t.Fatalf("json.Marshal(1) failed: %v", err)
	}
	b2, err := json.Marshal(cert)
	if err != nil {
		t.Fatalf("json.Marshal(2) failed: %v", err)
	}
	if !bytes.Equal(b1, b2) {
		t.Fatalf("JSON marshaling is not deterministic")
	}
	dec := json.NewDecoder(bytes.NewReader(b1))
	dec.DisallowUnknownFields()
	var rt Certificate
	if err := dec.Decode(&rt); err != nil {
		t.Fatalf("json.Decode round-trip failed: %v", err)
	}
	if !reflect.DeepEqual(rt, cert) {
		t.Fatalf("JSON round-trip mismatch:\n got: %+v\nwant: %+v", rt, cert)
	}
}

func TestEntryFuncIDHelpers(t *testing.T) {
	peano := func(n int) *Term {
		cur := Const("Nat.zero")
		for range n {
			cur = App(Const("Nat.succ"), cur)
		}
		return &cur
	}
	b := NewBuilder("example.com/demo")
	b.targetInfo = &Certificate{
		Version:    CertVersion,
		KernelHash: "abc",
		Decls: []Decl{
			{Kind: DeclDef, Name: EntryFuncIDDeclPrefix + "VerifyRefines", Val: peano(7)},
			{Kind: DeclDef, Name: ModelEntryFuncIDDeclPrefix + "VerifyRefines", Val: peano(12)},
		},
	}
	id, err := b.EntryFuncID("VerifyRefines")
	if err != nil || id != 7 {
		t.Fatalf("EntryFuncID = (%d, %v), want (7, nil)", id, err)
	}
	mid, err := b.ModelEntryFuncID("VerifyRefines")
	if err != nil || mid != 12 {
		t.Fatalf("ModelEntryFuncID = (%d, %v), want (12, nil)", mid, err)
	}
	if _, err := b.EntryFuncID("Missing"); err == nil {
		t.Fatal("expected error for missing EntryFuncID")
	}
}

func TestEmitCertDeterministicGzipAndLoadTargetInfo(t *testing.T) {
	dir := t.TempDir()
	b := NewBuilder("example.com/demo")
	b.SetKernelHash("deadbeef")
	prop := Arrow(Const("Prop"), Const("Prop"))
	pf := Fun("p", Const("Prop"), func(p Term) Term { return p })
	b.AddTheorem("id_prop", prop, pf)

	p1 := filepath.Join(dir, "c1.vcert")
	p2 := filepath.Join(dir, "c2.vcert")
	if err := b.EmitCert(p1); err != nil {
		t.Fatalf("EmitCert(1) failed: %v", err)
	}
	if err := b.EmitCert(p2); err != nil {
		t.Fatalf("EmitCert(2) failed: %v", err)
	}
	b1, err := os.ReadFile(p1)
	if err != nil {
		t.Fatalf("ReadFile(1) failed: %v", err)
	}
	b2, err := os.ReadFile(p2)
	if err != nil {
		t.Fatalf("ReadFile(2) failed: %v", err)
	}
	if len(b1) < 2 || b1[0] != 0x1f || b1[1] != 0x8b {
		t.Fatalf("EmitCert did not produce gzip header")
	}
	if !bytes.Equal(b1, b2) {
		t.Fatalf("EmitCert gzip output is not deterministic")
	}

	// Verify gzip decompresses to valid strict JSON Certificate.
	gzr, err := gzip.NewReader(bytes.NewReader(b1))
	if err != nil {
		t.Fatalf("gzip.NewReader failed: %v", err)
	}
	raw, err := io.ReadAll(gzr)
	if err != nil {
		t.Fatalf("gzip read failed: %v", err)
	}
	if err := gzr.Close(); err != nil {
		t.Fatalf("gzip close failed: %v", err)
	}
	var cert Certificate
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&cert); err != nil {
		t.Fatalf("decode cert JSON failed: %v", err)
	}
	if cert.KernelHash != "deadbeef" || len(cert.Theorems) != 1 || cert.Theorems[0].Name != "id_prop" {
		t.Fatalf("unexpected decoded cert: %+v", cert)
	}

	// Verify loadTargetInfo accepts both gzipped and plain JSON.
	t.Setenv("VERIFY_TARGET_INFO", p1)
	tiGZ, err := loadTargetInfo()
	if err != nil {
		t.Fatalf("loadTargetInfo(gzip) failed: %v", err)
	}
	plain := filepath.Join(dir, "plain.json")
	if err := os.WriteFile(plain, raw, 0o644); err != nil {
		t.Fatalf("WriteFile(plain) failed: %v", err)
	}
	t.Setenv("VERIFY_TARGET_INFO", plain)
	tiPlain, err := loadTargetInfo()
	if err != nil {
		t.Fatalf("loadTargetInfo(plain) failed: %v", err)
	}
	if !reflect.DeepEqual(tiGZ, tiPlain) {
		t.Fatalf("loadTargetInfo mismatch between gzip and plain JSON")
	}
}

func TestTacticStepConstructors(t *testing.T) {
	steps := []Step{Auto(), ByCC(), ByLIA(), ByBV(), ByFrame()}
	want := []string{"auto", "cc", "lia", "bv", "frame"}
	for i, s := range steps {
		if s.Tactic != want[i] {
			t.Fatalf("step %d tactic = %q, want %q", i, s.Tactic, want[i])
		}
	}

	b := NewBuilder("example.com/tactics")
	b.Prove("VerifyAuto", Auto(), ByCC(), ByLIA(), ByBV(), ByFrame())
	out := filepath.Join(t.TempDir(), "draft.vcert")
	if err := b.EmitCert(out); err != nil {
		t.Fatalf("EmitCert: %v", err)
	}
	raw, err := os.ReadFile(out)
	if err != nil {
		t.Fatalf("ReadFile: %v", err)
	}
	var draft certDraft
	if err := json.Unmarshal(raw, &draft); err != nil {
		t.Fatalf("Unmarshal draft: %v", err)
	}
	if len(draft.Theorems) != 1 || len(draft.Theorems[0].Steps) != 5 {
		t.Fatalf("unexpected draft theorems: %+v", draft.Theorems)
	}
	for i, s := range draft.Theorems[0].Steps {
		if s.Tactic != want[i] {
			t.Fatalf("round-trip step %d tactic = %q, want %q", i, s.Tactic, want[i])
		}
	}
}

