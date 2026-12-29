/-
  GoSSA.lean: Pure Lean 4 operational semantics for Go Generic SSA (pre-writebarrier).
  Zero external dependencies (pure Lean 4 stdlib only).
-/

namespace GoSSA

/-- Byte-addressed 64-bit memory. -/
abbrev Mem := BitVec 64 → BitVec 8

/-- Little-endian memory reads. -/
@[inline] def load8 (m : Mem) (a : BitVec 64) : BitVec 8 := m a

@[inline] def load16 (m : Mem) (a : BitVec 64) : BitVec 16 :=
  (load8 m (a + 1#64)) ++ (load8 m a)

@[inline] def load32 (m : Mem) (a : BitVec 64) : BitVec 32 :=
  (load16 m (a + 2#64)) ++ (load16 m a)

@[inline] def load64 (m : Mem) (a : BitVec 64) : BitVec 64 :=
  (load32 m (a + 4#64)) ++ (load32 m a)

@[inline] def loadBool (m : Mem) (a : BitVec 64) : Bool :=
  (m a) != 0#8

/-- Little-endian memory writes. -/
@[inline] def store8 (m : Mem) (a : BitVec 64) (v : BitVec 8) : Mem :=
  fun x => if x == a then v else m x

@[inline] def store16 (m : Mem) (a : BitVec 64) (v : BitVec 16) : Mem :=
  let m1 := store8 m a (v.extractLsb' 0 8)
  store8 m1 (a + 1#64) (v.extractLsb' 8 8)

@[inline] def store32 (m : Mem) (a : BitVec 64) (v : BitVec 32) : Mem :=
  let m1 := store16 m a (v.extractLsb' 0 16)
  store16 m1 (a + 2#64) (v.extractLsb' 16 16)

@[inline] def store64 (m : Mem) (a : BitVec 64) (v : BitVec 64) : Mem :=
  let m1 := store32 m a (v.extractLsb' 0 32)
  store32 m1 (a + 4#64) (v.extractLsb' 32 32)

@[inline] def storeBool (m : Mem) (a : BitVec 64) (v : Bool) : Mem :=
  store8 m a (if v then 1#8 else 0#8)

/-- Go-exact shift helpers (over-width shifts produce 0 for logical, sign-fill for arithmetic). -/
@[inline] def goLsh {w sw : Nat} (x : BitVec w) (s : BitVec sw) : BitVec w :=
  if s.toNat ≥ w then 0 else x <<< s.toNat

@[inline] def goRshU {w sw : Nat} (x : BitVec w) (s : BitVec sw) : BitVec w :=
  if s.toNat ≥ w then 0 else x >>> s.toNat

@[inline] def goRshS {w sw : Nat} (x : BitVec w) (s : BitVec sw) : BitVec w :=
  if s.toNat ≥ w then
    if x.msb then BitVec.allOnes w else 0
  else
    BitVec.sshiftRight x s.toNat

/-- Runtime values in Generic SSA. -/
inductive Val where
  | bv8 (v : BitVec 8)
  | bv16 (v : BitVec 16)
  | bv32 (v : BitVec 32)
  | bv64 (v : BitVec 64)
  | bool (b : Bool)
  | mem (m : Mem)
  | tuple (vs : List Val)
  | unit

/-- Generic SSA operations. -/
inductive Op where
  -- Constants
  | constBool (v : Bool)
  | const8 (v : BitVec 8)
  | const16 (v : BitVec 16)
  | const32 (v : BitVec 32)
  | const64 (v : BitVec 64)
  | constNil
  -- Parameters & initial state
  | initMem
  | sp
  | sb
  | argIntReg (idx : Nat)
  | arg (offset : Int)
  -- Arithmetic
  | add8 | add16 | add32 | add64 | addPtr
  | sub8 | sub16 | sub32 | sub64
  | mul8 | mul16 | mul32 | mul64
  | neg8 | neg16 | neg32 | neg64
  | div32 | div32u | mod32 | mod32u
  | div64 | div64u | mod64 | mod64u
  -- Bitwise & logical
  | and8 | and16 | and32 | and64
  | or8 | or16 | or32 | or64
  | xor8 | xor16 | xor32 | xor64
  | com8 | com16 | com32 | com64
  | not_
  -- Go-exact shifts
  | lsh64x64 | lsh64x32 | lsh32x64 | lsh32x32
  | rsh64x64 | rsh64x32 | rsh32x64 | rsh32x32
  | rsh64Ux64 | rsh64Ux32 | rsh32Ux64 | rsh32Ux32
  -- Comparisons
  | eq8 | eq16 | eq32 | eq64 | eqPtr | eqB
  | neq8 | neq16 | neq32 | neq64 | neqPtr | neqB
  | less8 | less16 | less32 | less64
  | less8U | less16U | less32U | less64U
  | leq8 | leq16 | leq32 | leq64
  | leq8U | leq16U | leq32U | leq64U
  | greater8 | greater16 | greater32 | greater64
  | greater8U | greater16U | greater32U | greater64U
  | geq8 | geq16 | geq32 | geq64
  | geq8U | geq16U | geq32U | geq64U
  -- Conversions
  | signExt8to16 | signExt8to32 | signExt8to64
  | signExt16to32 | signExt16to64 | signExt32to64
  | zeroExt8to16 | zeroExt8to32 | zeroExt8to64
  | zeroExt16to32 | zeroExt16to64 | zeroExt32to64
  | trunc16to8 | trunc32to8 | trunc32to16
  | trunc64to8 | trunc64to16 | trunc64to32
  | cvtBoolToUint8
  -- Bounds & nil checks
  | isInBounds
  | isSliceInBounds
  | nilCheck
  -- Memory & addresses
  | offPtr (offset : Int)
  | ptrIndex (elemSize : Nat)
  | addr (offset : Int)
  | load8 | load16 | load32 | load64 | loadBool
  | store8 | store16 | store32 | store64 | storeBool
  -- Control & misc
  | copy
  | condSelect
  | select0
  | select1
  | selectN (idx : Nat)
  | makeResult
  | varDef
  | varLive
  | keepAlive
  | convert
  | inlMark
  | panicBounds
  | unsupported (name : String)
  deriving Repr

/-- Phi node: maps each predecessor block ID to the SSA value ID to read. -/
structure Phi where
  id : Nat
  preds : List (Nat × Nat)
  deriving Repr

/-- Non-Phi SSA instruction. -/
structure Instr where
  id : Nat
  op : Op
  args : List Nat
  deriving Repr

/-- Block terminator. -/
inductive Term where
  | plain (next : Nat)
  | if_ (cond : Nat) (tBranch fBranch : Nat)
  | ret (ctrl : Nat)
  | exit (ctrl : Nat)
  | unsupported (kind : String)
  deriving Repr

/-- Basic block. -/
structure Block where
  id : Nat
  phis : List Phi
  instrs : List Instr
  term : Term
  deriving Repr

/-- SSA function. -/
structure Func where
  name : String
  entry : Nat
  blocks : List Block
  deriving Repr

/-- Function entry inputs (initial memory, stack/static base pointers, ABI arguments). -/
structure Inputs where
  mem : Mem
  sp : BitVec 64 := 0x00007fff00000000#64
  sb : BitVec 64 := 0x0000000010000000#64
  regs : Nat → Val := fun _ => .unit
  stackArgs : Int → Val := fun _ => .unit

/-- SSA value environment mapping value IDs to runtime values. -/
abbrev Env := Nat → Val

@[inline] def Env.empty : Env := fun _ => .unit

@[inline] def Env.set (env : Env) (k : Nat) (v : Val) : Env :=
  fun x => if x == k then v else env x

/-- Result of evaluating a single instruction. -/
inductive StepVal where
  | ok (v : Val)
  | panic
  | stuck (msg : String)

/-- Outcome of executing a function. -/
inductive Outcome where
  | returned (vals : List Val) (mem : Mem)
  | panicked
  | outOfFuel
  | stuck (msg : String)

/-- Guard-page threshold for NilCheck (matches Go's 4KB zero-page guard and smtverify). -/
def nilGuardLimit : Nat := 0x1000

/-- Evaluate a single Generic SSA operation on its evaluated argument values. -/
def evalOp (inp : Inputs) (op : Op) (args : List Val) : StepVal :=
  match op with
  -- Constants
  | .constBool v => .ok (.bool v)
  | .const8 v => .ok (.bv8 v)
  | .const16 v => .ok (.bv16 v)
  | .const32 v => .ok (.bv32 v)
  | .const64 v => .ok (.bv64 v)
  | .constNil => .ok (.bv64 0#64)
  -- Parameters & initial state
  | .initMem => .ok (.mem inp.mem)
  | .sp => .ok (.bv64 inp.sp)
  | .sb => .ok (.bv64 inp.sb)
  | .argIntReg idx => .ok (inp.regs idx)
  | .arg off => .ok (inp.stackArgs off)
  -- Arithmetic
  | .add8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a + b)) | _ => .stuck "add8"
  | .add16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a + b)) | _ => .stuck "add16"
  | .add32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a + b)) | _ => .stuck "add32"
  | .add64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a + b)) | _ => .stuck "add64"
  | .addPtr => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a + b)) | _ => .stuck "addPtr"
  | .sub8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a - b)) | _ => .stuck "sub8"
  | .sub16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a - b)) | _ => .stuck "sub16"
  | .sub32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a - b)) | _ => .stuck "sub32"
  | .sub64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a - b)) | _ => .stuck "sub64"
  | .mul8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a * b)) | _ => .stuck "mul8"
  | .mul16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a * b)) | _ => .stuck "mul16"
  | .mul32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a * b)) | _ => .stuck "mul32"
  | .mul64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a * b)) | _ => .stuck "mul64"
  | .neg8 => match args with | [.bv8 a] => .ok (.bv8 (-a)) | _ => .stuck "neg8"
  | .neg16 => match args with | [.bv16 a] => .ok (.bv16 (-a)) | _ => .stuck "neg16"
  | .neg32 => match args with | [.bv32 a] => .ok (.bv32 (-a)) | _ => .stuck "neg32"
  | .neg64 => match args with | [.bv64 a] => .ok (.bv64 (-a)) | _ => .stuck "neg64"
  | .div32 => match args with | [.bv32 a, .bv32 b] => if b == 0#32 then .panic else .ok (.bv32 (BitVec.sdiv a b)) | _ => .stuck "div32"
  | .div32u => match args with | [.bv32 a, .bv32 b] => if b == 0#32 then .panic else .ok (.bv32 (a / b)) | _ => .stuck "div32u"
  | .mod32 => match args with | [.bv32 a, .bv32 b] => if b == 0#32 then .panic else .ok (.bv32 (BitVec.srem a b)) | _ => .stuck "mod32"
  | .mod32u => match args with | [.bv32 a, .bv32 b] => if b == 0#32 then .panic else .ok (.bv32 (a % b)) | _ => .stuck "mod32u"
  | .div64 => match args with | [.bv64 a, .bv64 b] => if b == 0#64 then .panic else .ok (.bv64 (BitVec.sdiv a b)) | _ => .stuck "div64"
  | .div64u => match args with | [.bv64 a, .bv64 b] => if b == 0#64 then .panic else .ok (.bv64 (a / b)) | _ => .stuck "div64u"
  | .mod64 => match args with | [.bv64 a, .bv64 b] => if b == 0#64 then .panic else .ok (.bv64 (BitVec.srem a b)) | _ => .stuck "mod64"
  | .mod64u => match args with | [.bv64 a, .bv64 b] => if b == 0#64 then .panic else .ok (.bv64 (a % b)) | _ => .stuck "mod64u"
  -- Bitwise & logical
  | .and8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a &&& b)) | _ => .stuck "and8"
  | .and16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a &&& b)) | _ => .stuck "and16"
  | .and32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a &&& b)) | _ => .stuck "and32"
  | .and64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a &&& b)) | _ => .stuck "and64"
  | .or8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a ||| b)) | _ => .stuck "or8"
  | .or16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a ||| b)) | _ => .stuck "or16"
  | .or32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a ||| b)) | _ => .stuck "or32"
  | .or64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a ||| b)) | _ => .stuck "or64"
  | .xor8 => match args with | [.bv8 a, .bv8 b] => .ok (.bv8 (a ^^^ b)) | _ => .stuck "xor8"
  | .xor16 => match args with | [.bv16 a, .bv16 b] => .ok (.bv16 (a ^^^ b)) | _ => .stuck "xor16"
  | .xor32 => match args with | [.bv32 a, .bv32 b] => .ok (.bv32 (a ^^^ b)) | _ => .stuck "xor32"
  | .xor64 => match args with | [.bv64 a, .bv64 b] => .ok (.bv64 (a ^^^ b)) | _ => .stuck "xor64"
  | .com8 => match args with | [.bv8 a] => .ok (.bv8 (~~~a)) | _ => .stuck "com8"
  | .com16 => match args with | [.bv16 a] => .ok (.bv16 (~~~a)) | _ => .stuck "com16"
  | .com32 => match args with | [.bv32 a] => .ok (.bv32 (~~~a)) | _ => .stuck "com32"
  | .com64 => match args with | [.bv64 a] => .ok (.bv64 (~~~a)) | _ => .stuck "com64"
  | .not_ => match args with | [.bool a] => .ok (.bool (!a)) | _ => .stuck "not"
  -- Go-exact shifts
  | .lsh64x64 => match args with | [.bv64 a, .bv64 s] => .ok (.bv64 (goLsh a s)) | _ => .stuck "lsh64x64"
  | .lsh64x32 => match args with | [.bv64 a, .bv32 s] => .ok (.bv64 (goLsh a s)) | _ => .stuck "lsh64x32"
  | .lsh32x64 => match args with | [.bv32 a, .bv64 s] => .ok (.bv32 (goLsh a s)) | _ => .stuck "lsh32x64"
  | .lsh32x32 => match args with | [.bv32 a, .bv32 s] => .ok (.bv32 (goLsh a s)) | _ => .stuck "lsh32x32"
  | .rsh64x64 => match args with | [.bv64 a, .bv64 s] => .ok (.bv64 (goRshS a s)) | _ => .stuck "rsh64x64"
  | .rsh64x32 => match args with | [.bv64 a, .bv32 s] => .ok (.bv64 (goRshS a s)) | _ => .stuck "rsh64x32"
  | .rsh32x64 => match args with | [.bv32 a, .bv64 s] => .ok (.bv32 (goRshS a s)) | _ => .stuck "rsh32x64"
  | .rsh32x32 => match args with | [.bv32 a, .bv32 s] => .ok (.bv32 (goRshS a s)) | _ => .stuck "rsh32x32"
  | .rsh64Ux64 => match args with | [.bv64 a, .bv64 s] => .ok (.bv64 (goRshU a s)) | _ => .stuck "rsh64Ux64"
  | .rsh64Ux32 => match args with | [.bv64 a, .bv32 s] => .ok (.bv64 (goRshU a s)) | _ => .stuck "rsh64Ux32"
  | .rsh32Ux64 => match args with | [.bv32 a, .bv64 s] => .ok (.bv32 (goRshU a s)) | _ => .stuck "rsh32Ux64"
  | .rsh32Ux32 => match args with | [.bv32 a, .bv32 s] => .ok (.bv32 (goRshU a s)) | _ => .stuck "rsh32Ux32"
  -- Comparisons
  | .eq8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (a == b)) | _ => .stuck "eq8"
  | .eq16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (a == b)) | _ => .stuck "eq16"
  | .eq32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (a == b)) | _ => .stuck "eq32"
  | .eq64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (a == b)) | _ => .stuck "eq64"
  | .eqPtr => match args with | [.bv64 a, .bv64 b] => .ok (.bool (a == b)) | _ => .stuck "eqPtr"
  | .eqB => match args with | [.bool a, .bool b] => .ok (.bool (a == b)) | _ => .stuck "eqB"
  | .neq8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (a != b)) | _ => .stuck "neq8"
  | .neq16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (a != b)) | _ => .stuck "neq16"
  | .neq32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (a != b)) | _ => .stuck "neq32"
  | .neq64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (a != b)) | _ => .stuck "neq64"
  | .neqPtr => match args with | [.bv64 a, .bv64 b] => .ok (.bool (a != b)) | _ => .stuck "neqPtr"
  | .neqB => match args with | [.bool a, .bool b] => .ok (.bool (a != b)) | _ => .stuck "neqB"
  | .less8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.slt a b)) | _ => .stuck "less8"
  | .less16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.slt a b)) | _ => .stuck "less16"
  | .less32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.slt a b)) | _ => .stuck "less32"
  | .less64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.slt a b)) | _ => .stuck "less64"
  | .less8U => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.ult a b)) | _ => .stuck "less8U"
  | .less16U => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.ult a b)) | _ => .stuck "less16U"
  | .less32U => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.ult a b)) | _ => .stuck "less32U"
  | .less64U => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.ult a b)) | _ => .stuck "less64U"
  | .leq8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.sle a b)) | _ => .stuck "leq8"
  | .leq16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.sle a b)) | _ => .stuck "leq16"
  | .leq32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.sle a b)) | _ => .stuck "leq32"
  | .leq64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.sle a b)) | _ => .stuck "leq64"
  | .leq8U => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.ule a b)) | _ => .stuck "leq8U"
  | .leq16U => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.ule a b)) | _ => .stuck "leq16U"
  | .leq32U => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.ule a b)) | _ => .stuck "leq32U"
  | .leq64U => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.ule a b)) | _ => .stuck "leq64U"
  | .greater8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.slt b a)) | _ => .stuck "greater8"
  | .greater16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.slt b a)) | _ => .stuck "greater16"
  | .greater32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.slt b a)) | _ => .stuck "greater32"
  | .greater64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.slt b a)) | _ => .stuck "greater64"
  | .greater8U => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.ult b a)) | _ => .stuck "greater8U"
  | .greater16U => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.ult b a)) | _ => .stuck "greater16U"
  | .greater32U => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.ult b a)) | _ => .stuck "greater32U"
  | .greater64U => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.ult b a)) | _ => .stuck "greater64U"
  | .geq8 => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.sle b a)) | _ => .stuck "geq8"
  | .geq16 => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.sle b a)) | _ => .stuck "geq16"
  | .geq32 => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.sle b a)) | _ => .stuck "geq32"
  | .geq64 => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.sle b a)) | _ => .stuck "geq64"
  | .geq8U => match args with | [.bv8 a, .bv8 b] => .ok (.bool (BitVec.ule b a)) | _ => .stuck "geq8U"
  | .geq16U => match args with | [.bv16 a, .bv16 b] => .ok (.bool (BitVec.ule b a)) | _ => .stuck "geq16U"
  | .geq32U => match args with | [.bv32 a, .bv32 b] => .ok (.bool (BitVec.ule b a)) | _ => .stuck "geq32U"
  | .geq64U => match args with | [.bv64 a, .bv64 b] => .ok (.bool (BitVec.ule b a)) | _ => .stuck "geq64U"
  -- Conversions
  | .signExt8to16 => match args with | [.bv8 a] => .ok (.bv16 (a.signExtend 16)) | _ => .stuck "signExt8to16"
  | .signExt8to32 => match args with | [.bv8 a] => .ok (.bv32 (a.signExtend 32)) | _ => .stuck "signExt8to32"
  | .signExt8to64 => match args with | [.bv8 a] => .ok (.bv64 (a.signExtend 64)) | _ => .stuck "signExt8to64"
  | .signExt16to32 => match args with | [.bv16 a] => .ok (.bv32 (a.signExtend 32)) | _ => .stuck "signExt16to32"
  | .signExt16to64 => match args with | [.bv16 a] => .ok (.bv64 (a.signExtend 64)) | _ => .stuck "signExt16to64"
  | .signExt32to64 => match args with | [.bv32 a] => .ok (.bv64 (a.signExtend 64)) | _ => .stuck "signExt32to64"
  | .zeroExt8to16 => match args with | [.bv8 a] => .ok (.bv16 (a.zeroExtend 16)) | _ => .stuck "zeroExt8to16"
  | .zeroExt8to32 => match args with | [.bv8 a] => .ok (.bv32 (a.zeroExtend 32)) | _ => .stuck "zeroExt8to32"
  | .zeroExt8to64 => match args with | [.bv8 a] => .ok (.bv64 (a.zeroExtend 64)) | _ => .stuck "zeroExt16to32"
  | .zeroExt16to32 => match args with | [.bv16 a] => .ok (.bv32 (a.zeroExtend 32)) | _ => .stuck "zeroExt16to32"
  | .zeroExt16to64 => match args with | [.bv16 a] => .ok (.bv64 (a.zeroExtend 64)) | _ => .stuck "zeroExt16to64"
  | .zeroExt32to64 => match args with | [.bv32 a] => .ok (.bv64 (a.zeroExtend 64)) | _ => .stuck "zeroExt32to64"
  | .trunc16to8 => match args with | [.bv16 a] => .ok (.bv8 (a.truncate 8)) | _ => .stuck "trunc16to8"
  | .trunc32to8 => match args with | [.bv32 a] => .ok (.bv8 (a.truncate 8)) | _ => .stuck "trunc32to8"
  | .trunc32to16 => match args with | [.bv32 a] => .ok (.bv16 (a.truncate 16)) | _ => .stuck "trunc32to16"
  | .trunc64to8 => match args with | [.bv64 a] => .ok (.bv8 (a.truncate 8)) | _ => .stuck "trunc64to8"
  | .trunc64to16 => match args with | [.bv64 a] => .ok (.bv16 (a.truncate 16)) | _ => .stuck "trunc64to16"
  | .trunc64to32 => match args with | [.bv64 a] => .ok (.bv32 (a.truncate 32)) | _ => .stuck "trunc64to32"
  | .cvtBoolToUint8 => match args with | [.bool b] => .ok (.bv8 (if b then 1#8 else 0#8)) | _ => .stuck "cvtBoolToUint8"
  -- Bounds & nil checks
  | .isInBounds => match args with
    | [.bv64 idx, .bv64 len] => .ok (.bool (BitVec.ult idx len))
    | [.bv32 idx, .bv32 len] => .ok (.bool (BitVec.ult idx len))
    | _ => .stuck "isInBounds"
  | .isSliceInBounds => match args with
    | [.bv64 idx, .bv64 len] => .ok (.bool (BitVec.ule idx len))
    | [.bv32 idx, .bv32 len] => .ok (.bool (BitVec.ule idx len))
    | _ => .stuck "isSliceInBounds"
  | .nilCheck => match args with
    | [.bv64 ptr, _] => if ptr.toNat < nilGuardLimit then .panic else .ok (.bv64 ptr)
    | _ => .stuck "nilCheck"
  -- Memory & addresses
  | .offPtr off => match args with | [.bv64 base] => .ok (.bv64 (base + BitVec.ofInt 64 off)) | _ => .stuck "offPtr"
  | .ptrIndex elemSize => match args with | [.bv64 base, .bv64 idx] => .ok (.bv64 (base + idx * BitVec.ofNat 64 elemSize)) | _ => .stuck "ptrIndex"
  | .addr off => match args with | [.bv64 base] => .ok (.bv64 (base + BitVec.ofInt 64 off)) | _ => .stuck "addr"
  | .load8 => match args with | [.bv64 ptr, .mem m] => .ok (.bv8 (load8 m ptr)) | _ => .stuck "load8"
  | .load16 => match args with | [.bv64 ptr, .mem m] => .ok (.bv16 (load16 m ptr)) | _ => .stuck "load16"
  | .load32 => match args with | [.bv64 ptr, .mem m] => .ok (.bv32 (load32 m ptr)) | _ => .stuck "load32"
  | .load64 => match args with | [.bv64 ptr, .mem m] => .ok (.bv64 (load64 m ptr)) | _ => .stuck "load64"
  | .loadBool => match args with | [.bv64 ptr, .mem m] => .ok (.bool (loadBool m ptr)) | _ => .stuck "loadBool"
  | .store8 => match args with | [.bv64 ptr, .bv8 v, .mem m] => .ok (.mem (store8 m ptr v)) | _ => .stuck "store8"
  | .store16 => match args with | [.bv64 ptr, .bv16 v, .mem m] => .ok (.mem (store16 m ptr v)) | _ => .stuck "store16"
  | .store32 => match args with | [.bv64 ptr, .bv32 v, .mem m] => .ok (.mem (store32 m ptr v)) | _ => .stuck "store32"
  | .store64 => match args with | [.bv64 ptr, .bv64 v, .mem m] => .ok (.mem (store64 m ptr v)) | _ => .stuck "store64"
  | .storeBool => match args with | [.bv64 ptr, .bool v, .mem m] => .ok (.mem (storeBool m ptr v)) | _ => .stuck "storeBool"
  -- Control & misc
  | .copy => match args with | [v] => .ok v | _ => .stuck "copy"
  | .condSelect => match args with | [tVal, fVal, .bool c] => .ok (if c then tVal else fVal) | _ => .stuck "condSelect"
  | .select0 => match args with | [.tuple (v :: _)] => .ok v | _ => .stuck "select0"
  | .select1 => match args with | [.tuple (_ :: v :: _)] => .ok v | _ => .stuck "select1"
  | .selectN idx => match args with
    | [.tuple vs] => match vs[idx]? with | some v => .ok v | none => .stuck "selectN out of range"
    | _ => .stuck "selectN"
  | .makeResult => .ok (.tuple args)
  | .varDef => match args with | [.mem m] => .ok (.mem m) | _ => .stuck "varDef"
  | .varLive => match args with | [.mem m] => .ok (.mem m) | _ => .stuck "varLive"
  | .keepAlive => match args with | [_, .mem m] => .ok (.mem m) | _ => .stuck "keepAlive"
  | .convert => match args with | [v, _] => .ok v | _ => .stuck "convert"
  | .inlMark => .ok .unit
  | .panicBounds => .panic
  | .unsupported name => .stuck ("unsupported op: " ++ name)

/-- Evaluate all Phi nodes simultaneously from the incoming environment. -/
def evalPhi (prev : Option Nat) (env : Env) (p : Phi) : Option (Nat × Val) :=
  match prev with
  | none => none
  | some pid =>
    match p.preds.find? (fun (b, _) => b == pid) with
    | some (_, vid) => some (p.id, env vid)
    | none => none

def collectPhis (prev : Option Nat) (env : Env) : List Phi → Option (List (Nat × Val))
  | [] => some []
  | p :: ps =>
    match evalPhi prev env p, collectPhis prev env ps with
    | some kv, some rest => some (kv :: rest)
    | _, _ => none

def applyUpdates (env : Env) : List (Nat × Val) → Env
  | [] => env
  | (k, v) :: rest => applyUpdates (Env.set env k v) rest

def evalPhis (prev : Option Nat) (env : Env) (phis : List Phi) : Option Env :=
  match collectPhis prev env phis with
  | some updates => some (applyUpdates env updates)
  | none => none

/-- Evaluate a block's instructions sequentially, short-circuiting on panic or stuck. -/
inductive InstrsResult where
  | ok (env : Env)
  | panic
  | stuck (msg : String)

def evalInstrs (inp : Inputs) (env : Env) : List Instr → InstrsResult
  | [] => .ok env
  | instr :: rest =>
    match evalOp inp instr.op (instr.args.map env) with
    | .ok v => evalInstrs inp (Env.set env instr.id v) rest
    | .panic => .panic
    | .stuck msg => .stuck msg

/-- Look up a basic block by ID. -/
def findBlock (fn : Func) (bid : Nat) : Option Block :=
  fn.blocks.find? (fun b => b.id == bid)

/-- Fuel-based execution starting at block `bid` with predecessor `prev` and environment `env`. -/
def exec (fn : Func) (inp : Inputs) : Nat → Nat → Option Nat → Env → Outcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, bid, prev, env =>
    match findBlock fn bid with
    | none => .stuck "missing block"
    | some blk =>
      match evalPhis prev env blk.phis with
      | none => .stuck "missing phi predecessor"
      | some env1 =>
        match evalInstrs inp env1 blk.instrs with
        | .panic => .panicked
        | .stuck msg => .stuck msg
        | .ok env2 =>
          match blk.term with
          | .plain next => exec fn inp fuel next (some bid) env2
          | .if_ cond tB fB =>
            match env2 cond with
            | .bool true => exec fn inp fuel tB (some bid) env2
            | .bool false => exec fn inp fuel fB (some bid) env2
            | _ => .stuck "if condition not bool"
          | .ret ctrl =>
            match env2 ctrl with
            | .mem m => .returned [] m
            | .tuple vs =>
              match vs.reverse with
              | .mem m :: revVals => .returned revVals.reverse m
              | _ => .stuck "ret tuple missing mem"
            | _ => .stuck "ret control not mem or tuple"
          | .exit _ => .panicked
          | .unsupported kind => .stuck ("unsupported term: " ++ kind)

/-- Execute a function from its entry block with an empty initial environment. -/
def execFromEntry (fn : Func) (inp : Inputs) (fuel : Nat) : Outcome :=
  exec fn inp fuel fn.entry none Env.empty

/-! ### Core Lemmas -/

@[simp] theorem env_set_same (env : Env) (k : Nat) (v : Val) :
    Env.set env k v k = v := by
  simp [Env.set]

@[simp] theorem env_set_ne (env : Env) (k x : Nat) (v : Val) (h : x ≠ k) :
    Env.set env k v x = env x := by
  simp [Env.set, h]

@[simp] theorem collectPhis_nil (prev : Option Nat) (env : Env) :
    collectPhis prev env [] = some [] := rfl

@[simp] theorem applyUpdates_nil (env : Env) :
    applyUpdates env [] = env := rfl

@[simp] theorem applyUpdates_cons (env : Env) (k : Nat) (v : Val) (rest : List (Nat × Val)) :
    applyUpdates env ((k, v) :: rest) = applyUpdates (Env.set env k v) rest := rfl

@[simp] theorem evalPhis_nil (prev : Option Nat) (env : Env) :
    evalPhis prev env [] = some env := rfl

@[simp] theorem evalInstrs_nil (inp : Inputs) (env : Env) :
    evalInstrs inp env [] = .ok env := rfl

@[simp] theorem evalInstrs_cons (inp : Inputs) (env : Env) (i : Instr) (is : List Instr) :
    evalInstrs inp env (i :: is) =
      match evalOp inp i.op (i.args.map env) with
      | .ok v => evalInstrs inp (Env.set env i.id v) is
      | .panic => .panic
      | .stuck msg => .stuck msg := rfl

theorem exec_plain_step {fn : Func} {inp : Inputs} {fuel bid next : Nat}
    {prev : Option Nat} {env env1 env2 : Env} {blk : Block}
    (hblk : findBlock fn bid = some blk)
    (hphis : evalPhis prev env blk.phis = some env1)
    (hinstrs : evalInstrs inp env1 blk.instrs = .ok env2)
    (hterm : blk.term = .plain next) :
    exec fn inp (fuel + 1) bid prev env = exec fn inp fuel next (some bid) env2 := by
  simp [exec, hblk, hphis, hinstrs, hterm]

theorem exec_if_true_step {fn : Func} {inp : Inputs} {fuel bid cond tB fB : Nat}
    {prev : Option Nat} {env env1 env2 : Env} {blk : Block}
    (hblk : findBlock fn bid = some blk)
    (hphis : evalPhis prev env blk.phis = some env1)
    (hinstrs : evalInstrs inp env1 blk.instrs = .ok env2)
    (hterm : blk.term = .if_ cond tB fB)
    (hcond : env2 cond = .bool true) :
    exec fn inp (fuel + 1) bid prev env = exec fn inp fuel tB (some bid) env2 := by
  simp [exec, hblk, hphis, hinstrs, hterm, hcond]

theorem exec_if_false_step {fn : Func} {inp : Inputs} {fuel bid cond tB fB : Nat}
    {prev : Option Nat} {env env1 env2 : Env} {blk : Block}
    (hblk : findBlock fn bid = some blk)
    (hphis : evalPhis prev env blk.phis = some env1)
    (hinstrs : evalInstrs inp env1 blk.instrs = .ok env2)
    (hterm : blk.term = .if_ cond tB fB)
    (hcond : env2 cond = .bool false) :
    exec fn inp (fuel + 1) bid prev env = exec fn inp fuel fB (some bid) env2 := by
  simp [exec, hblk, hphis, hinstrs, hterm, hcond]

theorem exec_ret_tuple_step {fn : Func} {inp : Inputs} {fuel bid ctrl : Nat}
    {prev : Option Nat} {env env1 env2 : Env} {blk : Block}
    {vs : List Val} {m : Mem}
    (hblk : findBlock fn bid = some blk)
    (hphis : evalPhis prev env blk.phis = some env1)
    (hinstrs : evalInstrs inp env1 blk.instrs = .ok env2)
    (hterm : blk.term = .ret ctrl)
    (hctrl : env2 ctrl = .tuple (vs ++ [.mem m])) :
    exec fn inp (fuel + 1) bid prev env = .returned vs m := by
  simp [exec, hblk, hphis, hinstrs, hterm, hctrl]

theorem exec_fuel_mono {fn : Func} {inp : Inputs} {f1 f2 : Nat} {bid : Nat}
    {prev : Option Nat} {env : Env} {res : Outcome}
    (hle : f1 ≤ f2) (hne : res ≠ .outOfFuel)
    (h : exec fn inp f1 bid prev env = res) :
    exec fn inp f2 bid prev env = res := by
  induction f1 generalizing f2 bid prev env with
  | zero =>
    simp [exec] at h
    exact absurd h.symm hne
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [exec] at h ⊢
      split at h
      · exact h
      · split at h
        · exact h
        · split at h
          · exact h
          · exact h
          · split at h
            · exact ih (by omega) h
            · split at h
              · exact ih (by omega) h
              · exact ih (by omega) h
              · exact h
            · exact h
            · exact h
            · exact h

/-- Byte-level memory lemmas. -/
@[simp] theorem load8_store8_same (m : Mem) (a : BitVec 64) (v : BitVec 8) :
    load8 (store8 m a v) a = v := by
  simp [load8, store8]

@[simp] theorem load8_store8_ne (m : Mem) (a b : BitVec 64) (v : BitVec 8) (h : b ≠ a) :
    load8 (store8 m a v) b = load8 m b := by
  simp [load8, store8, h]

/-- Go shift sanity lemmas. -/
theorem goLsh_ge {w sw : Nat} (x : BitVec w) (s : BitVec sw) (h : s.toNat ≥ w) :
    goLsh x s = 0 := by
  simp [goLsh, h]

theorem goRshU_ge {w sw : Nat} (x : BitVec w) (s : BitVec sw) (h : s.toNat ≥ w) :
    goRshU x s = 0 := by
  simp [goRshU, h]

theorem goRshS_ge_neg {w sw : Nat} (x : BitVec w) (s : BitVec sw)
    (h : s.toNat ≥ w) (hmsb : x.msb = true) :
    goRshS x s = BitVec.allOnes w := by
  simp [goRshS, h, hmsb]

theorem goRshS_ge_nonneg {w sw : Nat} (x : BitVec w) (s : BitVec sw)
    (h : s.toNat ≥ w) (hmsb : x.msb = false) :
    goRshS x s = 0 := by
  simp [goRshS, h, hmsb]

end GoSSA
