package verify

import "slices"

// Qualifier attaches a structural effect or aliasing summary to a contract.
type Qualifier struct {
	kind string
	args []int
}

// Pure qualifies a function as having no observable side effects.
func Pure() Qualifier {
	return Qualifier{kind: "pure"}
}

// Reads qualifies a function as reading only the specified argument indices.
func Reads(args ...int) Qualifier {
	return Qualifier{kind: "reads", args: slices.Clone(args)}
}

// Mutates qualifies a function as mutating only the specified argument indices.
func Mutates(args ...int) Qualifier {
	return Qualifier{kind: "mutates", args: slices.Clone(args)}
}

// NoAliasRetain qualifies a function as not retaining aliases to its arguments
// after returning.
func NoAliasRetain() Qualifier {
	return Qualifier{kind: "no_alias_retain"}
}

// ThreadSafe qualifies a function as safe for concurrent invocation.
func ThreadSafe() Qualifier {
	return Qualifier{kind: "thread_safe"}
}

// Contract specifies a single-trace pre/post-condition contract and qualifiers
// for a function.
type Contract struct {
	Qualifiers []Qualifier
	Pre        any
	Post       any
}

// RelContract specifies a relational (two-trace) contract and qualifiers for a
// function.
type RelContract struct {
	Qualifiers []Qualifier
	RelPre     any
	RelPost    any
}

// AssumeContract assumes contract c holds for function fn.
func AssumeContract(fn any, c Contract) {
	_, _ = fn, c
}

// AssumeRelContract assumes relational contract c holds for function fn.
func AssumeRelContract(fn any, c RelContract) {
	_, _ = fn, c
}

// RefModel declares modelFn as a reference specification model for realFn.
func RefModel(realFn, modelFn any) {
	_, _ = realFn, modelFn
}
