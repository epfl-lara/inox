/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.SetDistinct
import Inox.Lowered.SubstA

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-! ## Operations on bit-vectors

A signed bit-vector of the input is the signed view of an unsigned one in the query, as Logos
reads bit-vectors. The operations whose bits don't depend on the signedness of their operands
(`BvBin.flips`, `BvUn.flips`) are lowered to the signed view of the operation on the unsigned
ones, and those that do (`signedOut`) to the signed view of the unsigned view of the operation
on the signed views, which is what the query reads them as. -/

/-- The binary operations on bit-vectors that are lowered as themselves. -/
inductive BvBin where
  | and | or | xor | shl | ashr | lshr | plus | minus | times
  deriving DecidableEq

def BvBin.e : BvBin → Expr → Expr → Expr
  | .and, a, b => .BVAnd a b
  | .or, a, b => .BVOr a b
  | .xor, a, b => .BVXor a b
  | .shl, a, b => .BVShiftLeft a b
  | .ashr, a, b => .BVAShiftRight a b
  | .lshr, a, b => .BVLShiftRight a b
  | .plus, a, b => .Plus a b
  | .minus, a, b => .Minus a b
  | .times, a, b => .Times a b

def BvBin.f : BvBin → Value → Value → Result Value
  | .and, a, b => bv_binary .AndOp a b
  | .or, a, b => bv_binary .OrOp a b
  | .xor, a, b => bv_binary .XorOp a b
  | .shl, a, b => bv_binary .ShiftLeftOp a b
  | .ashr, a, b => bv_binary .AShiftRightOp a b
  | .lshr, a, b => bv_binary .LShiftRightOp a b
  | .plus, a, b => arith_plus a b
  | .minus, a, b => arith_minus a b
  | .times, a, b => arith_times a b

/-- The binary operation that an expression is, with its operands. -/
def binOf : Expr → Option (BvBin × Expr × Expr)
  | .BVAnd a b => some (.and, a, b)
  | .BVOr a b => some (.or, a, b)
  | .BVXor a b => some (.xor, a, b)
  | .BVShiftLeft a b => some (.shl, a, b)
  | .BVAShiftRight a b => some (.ashr, a, b)
  | .BVLShiftRight a b => some (.lshr, a, b)
  | .Plus a b => some (.plus, a, b)
  | .Minus a b => some (.minus, a, b)
  | .Times a b => some (.times, a, b)
  | _ => none

theorem binOf_spec {e a b : Expr} {o : BvBin} (h : binOf e = some (o, a, b)) : e = o.e a b := by
  unfold binOf at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The unary operations on bit-vectors that are lowered as themselves. -/
inductive BvUn where
  | not | neg | wide (v : Int) | narrow (v : Int)
  deriving DecidableEq

def BvUn.e : BvUn → Expr → Expr
  | .not, a => .BVNot a
  | .neg, a => .UMinus a
  | .wide v, a => .BVWideningCast a v
  | .narrow v, a => .BVNarrowingCast a v

def bvNotV : Value → Result Value
  | .BVV s w x => .Ok (.BVV s w (pow2 w - 1 - x))
  | _ => .Stuck

def BvUn.f : BvUn → Value → Result Value
  | .not, a => bvNotV a
  | .neg, a => arith_neg a
  | .wide v, a => bv_cast a v
  | .narrow v, a => bv_cast a v

/-- Whether the bits of the result don't depend on the signedness of the operand. -/
def BvUn.flips : BvUn → Bool
  | .not | .neg => true
  | _ => false

/-- The unary operation that an expression is, with its operand. -/
def unOf : Expr → Option (BvUn × Expr)
  | .BVNot a => some (.not, a)
  | .UMinus a => some (.neg, a)
  | .BVWideningCast a v => some (.wide v, a)
  | .BVNarrowingCast a v => some (.narrow v, a)
  | _ => none

theorem unOf_spec {e a : Expr} {o : BvUn} (h : unOf e = some (o, a)) : e = o.e a := by
  unfold unOf at h
  split at h <;> first | (cases h; rfl) | cases h

/-- The expressions whose values are signed bit-vectors where they have one: the operations
whose result depends on the signedness of the operands, on a signed operand, and a signed
view. -/
def signedOut : Expr → Bool
  | .Division (.BVUnsignedToSigned _) _ | .Remainder (.BVUnsignedToSigned _) _
  | .Modulo (.BVUnsignedToSigned _) _ | .BVWideningCast (.BVUnsignedToSigned _) _ => true
  | _ => false

/-- The width of the bit-vectors that an expression evaluates to, where its form tells it. -/
def widthE : Expr → Option Int
  | .BVLiteral _ w _ => some w
  | .BVWideningCast _ v | .BVNarrowingCast _ v => some v
  | .BVSignedToUnsigned a | .BVUnsignedToSigned a => widthE a
  | _ => none

/-- The rules of the operations on bit-vectors, where `rec` is the check of the operands. -/
def bvArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) : Bool :=
  (match binOf e, binOf e' with
    | some (o, a, b), some (o', a', b') =>
      decide (o = o') && rec Γ a a' .any && rec Γ b b' .any
    | _, _ => false) ||
  (match binOf e, e' with
    | some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b') => decide (o = o') &&
        rec Γ a (.BVUnsignedToSigned a') .prim &&
        rec Γ b (.BVUnsignedToSigned b') .prim
      | none => false
    | _, _ => false) ||
  (match unOf e, unOf e' with
    | some (o, a), some (o', a') => decide (o = o') && rec Γ a a' .any
    | _, _ => false) ||
  (match unOf e, e' with
    | some (o, a), .BVUnsignedToSigned e'' =>
      match unOf e'' with
      | some (o', a') => decide (o = o') && o.flips &&
        rec Γ a (.BVUnsignedToSigned a') .prim
      | none => false
    | _, _ => false) ||
  (match e, e' with
    | .BVNarrowingCast a v, .BVUnsignedToSigned (.BVNarrowingCast a' v') =>
      match widthE a' with
      | some u => decide (v = v') && decide (v ≤ u) &&
        rec Γ a (.BVUnsignedToSigned a') .prim
      | none => false
    | _, _ => false) ||
  (match e' with
    | .BVUnsignedToSigned (.BVSignedToUnsigned e'') =>
      signedOut e'' && rec Γ e e'' .prim
    | _ => false) ||
  (match e' with
    | .BVUnsignedToSigned (.IfExpr c' a' b') =>
      rec Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) .prim
    | _ => false)

/-- The kinds of the characters and of the unit type. -/
def LK.conv : LK → Bool
  | .char | .unit => true
  | _ => false

theorem LK.conv_spec {k : LK} (h : k.conv = true) : k = .char ∨ k = .unit := by
  cases k <;> simp_all [LK.conv]

/-- The kind of the characters or of the unit type, where the kind of a variable or the form of
an expression tells it. -/
def convKindOf (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .Variable x => match Γ x with
    | some (_, .char) => some .char
    | some (_, .unit) => some .unit
    | _ => none
  | .CharLiteral _ => some .char
  | .UnitLiteral => some .unit
  | .IfExpr _ a _ => convKindOf Γ a
  | _ => none

/-- The kind of a floating-point value or a rounding mode, where the kind of a variable or the
form of an expression tells it. -/
def fpRmKindOf (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .Variable x => match Γ x with
    | some (_, .fp e s) => some (.fp e s)
    | some (_, .rm) => some .rm
    | _ => none
  | .FPLiteral e s _ => some (.fp e s)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .rm
  | .IfExpr _ a _ => fpRmKindOf Γ a
  | _ => none

/-- The neutral element of the binary operation `o` on unsigned bit-vectors of the width `w`:
Logos reads `bvadd`, `bvmul`, `bvand`, `bvor` and `bvxor` with it as their last operand. -/
def BvBin.unit : BvBin → Int → Option Int
  | .plus, _ | .or, _ | .xor, _ => some 0
  | .times, _ => some 1
  | .and, w => some (2 ^ w.toNat - 1)
  | _, _ => none

/-- The operand `b'` and the width `w` of `o.e b' n`, where `n` is the neutral element of `o` at
the width `w`. -/
def neutralOf (o : BvBin) (e : Expr) : Option (Expr × Int) :=
  match binOf e with
  | some (o', b', .BVLiteral false w n) =>
    if o' = o ∧ o.unit w = some n then some (b', w) else none
  | _ => none

theorem neutralOf_spec {o : BvBin} {e b' : Expr} {w : Int} (h : neutralOf o e = some (b', w)) :
    ∃ n, e = o.e b' (.BVLiteral false w n) ∧ o.unit w = some n := by
  unfold neutralOf at h
  split at h
  · next o' b0 w0 n he =>
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hn⟩ := hc
      exact ⟨n, binOf_spec he, hn⟩
    · cases h
  · cases h

/-- The width of the results of the unary operation `o` on bit-vectors of the width `u`. -/
def BvUn.width : BvUn → Int → Option Int
  | .not, u | .neg, u => some u
  | .wide v, _ | .narrow v, _ => if 0 < v then some v else none

/-- The signedness and the width of the bit-vectors that an expression evaluates to, where the
kinds of its variables or its form tell it: what the check of the lowering of a narrowing tries
the operand at. -/
def bvKindOf (Γ : Id → Option (Expr × LK)) : Expr → Option (Bool × Int)
  | .Variable x => match Γ x with
    | some (_, .bv s w) => some (s, w)
    | _ => none
  | .BVLiteral s w _ => some (s, w)
  | .BVNarrowingCast a v | .BVWideningCast a v => (bvKindOf Γ a).map fun (s, _) => (s, v)
  | .BVNot a | .UMinus a => bvKindOf Γ a
  | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _ | .BVAShiftRight a _
  | .BVLShiftRight a _ | .Plus a _ | .Minus a _ | .Times a _ => bvKindOf Γ a
  | .IfExpr _ a _ => bvKindOf Γ a
  | _ => none

/-- Whether `x` are the bits of a bit-vector of the width `w`. -/
def bitsOk (w x : Int) : Bool := 0 < w && 0 ≤ x && x < 2 ^ w.toNat

theorem bitsOk_spec {w x : Int} (h : bitsOk w x = true) : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  simpa [bitsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The rules of the bit-vectors of a width (`LK.bv`), where `rec` is the check of the operands:
literals, the operations on operands of the width, the trailing neutral element of the
operations that Logos reads with one, and the narrowing of an operand of a known width. -/
def bvWArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  (match e, e' with
    | .BVLiteral s w x, .BVLiteral s' w' x' =>
      !s && !s' && w == w' && x == x' && bitsOk w x && Sub (.bv false w) k
    | .BVLiteral s w x, .BVUnsignedToSigned (.BVLiteral s' w' x') =>
      s && !s' && w == w' && x == x' && bitsOk w x && Sub (.bv true w) k
    | _, _ => false) ||
  (match binOf e, binOf e' with
    | some (o, a, b), some (o', a', b'') => decide (o = o') &&
      match neutralOf o b'' with
      | some (b', w) => Sub (.bv false w) k && rec Γ a a' (.bv false w) &&
        rec Γ b b' (.bv false w)
      | none => false
    | _, _ => false) ||
  (match binOf e, e' with
    | some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b'') => decide (o = o') &&
        match neutralOf o b'' with
        | some (b', w) => Sub (.bv true w) k && rec Γ a (.BVUnsignedToSigned a') (.bv true w) &&
          rec Γ b (.BVUnsignedToSigned b') (.bv true w)
        | none => false
      | none => false
    | _, _ => false) ||
  (match k, binOf e, binOf e' with
    | .bv false w, some (o, a, b), some (o', a', b') => decide (o = o') &&
      rec Γ a a' (.bv false w) && rec Γ b b' (.bv false w)
    | _, _, _ => false) ||
  (match k, binOf e, e' with
    | .bv true w, some (o, a, b), .BVUnsignedToSigned e'' =>
      match binOf e'' with
      | some (o', a', b') => decide (o = o') && rec Γ a (.BVUnsignedToSigned a') (.bv true w) &&
        rec Γ b (.BVUnsignedToSigned b') (.bv true w)
      | none => false
    | _, _, _ => false) ||
  (match unOf e, unOf e', bvKindOf Γ e with
    | some (o, a), some (o', a'), some (_, v) => decide (o = o') &&
      match bvKindOf Γ a with
      | some (_, u) => o.width u == some v && Sub (.bv false v) k && rec Γ a a' (.bv false u)
      | none => false
    | _, _, _ => false) ||
  (match unOf e, e' with
    | some (o, a), .BVUnsignedToSigned e'' =>
      match unOf e'', bvKindOf Γ a with
      | some (o', a'), some (_, u) => decide (o = o') && o.flips && Sub (.bv true u) k &&
        rec Γ a (.BVUnsignedToSigned a') (.bv true u)
      | _, _ => false
    | _, _ => false) ||
  (match e, e' with
    | .BVNarrowingCast a v, .BVUnsignedToSigned (.BVNarrowingCast a' v') =>
      match bvKindOf Γ a with
      | some (_, u) => v == v' && decide (0 < v) && decide (v ≤ u) && Sub (.bv true v) k &&
        rec Γ a (.BVUnsignedToSigned a') (.bv true u)
      | none => false
    | _, _ => false) ||
  (match k, e' with
    | .bv true _, .BVUnsignedToSigned (.IfExpr c' a' b') =>
      rec Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) k
    | _, _ => false)

/-- The function and the operand of the test of NaN of the conversion of a floating-point number
to a bit-vector, as Inox prints it (`fpToBvEnc`), lowered. -/
def nanTestOf : Expr → Option (Id × Expr)
  | .IfExpr (.FunctionInvocation g _ [a']) _ _ => some (g, a')
  | .BVUnsignedToSigned (.IfExpr (.FunctionInvocation g _ [a']) _ _) => some (g, a')
  | _ => none

/-- The rounding mode of an expression of the input that is one. -/
def rmOf : Expr → Option RoundingMode
  | .RoundNearestTiesToEven => some .RNE
  | .RoundNearestTiesToAway => some .RNA
  | .RoundTowardPositive => some .RTP
  | .RoundTowardNegative => some .RTN
  | .RoundTowardZero => some .RTZ
  | _ => none

theorem rmOf_spec {e : Expr} {m : RoundingMode} (h : rmOf e = some m) : e = rmExpr m := by
  unfold rmOf at h
  split at h <;> cases h <;> rfl

/-- The comparison of floating-point numbers that an expression of the input is, with its
operands. -/
def cmpOf : Expr → Option (FpCmp × Expr × Expr)
  | .FPEquals a b => some (.eq, a, b)
  | .FPLessThan a b => some (.lt, a, b)
  | .FPGreaterThan a b => some (.gt, a, b)
  | .FPLessEquals a b => some (.le, a, b)
  | .FPGreaterEquals a b => some (.ge, a, b)
  | _ => none

theorem cmpOf_spec {e a b : Expr} {c : FpCmp} (h : cmpOf e = some (c, a, b)) :
    e = c.expr a b := by
  unfold cmpOf at h
  split at h <;> cases h <;> rfl

/-- The test of a class of floating-point numbers that an expression of the input is, with its
operand. -/
def clsOf : Expr → Option (FPClass × Expr)
  | .FPIsZero a => some (.ZeroClass, a)
  | .FPIsInfinite a => some (.InfiniteClass, a)
  | .FPIsNaN a => some (.NaNClass, a)
  | .FPIsNegative a => some (.NegativeClass, a)
  | .FPIsPositive a => some (.PositiveClass, a)
  | .FPIsNormal a => some (.NormalClass, a)
  | .FPIsSubnormal a => some (.SubnormalClass, a)
  | _ => none

theorem clsOf_spec {e a : Expr} {c : FPClass} (h : clsOf e = some (c, a)) :
    e = fpClassExpr c a := by
  unfold clsOf at h
  split at h <;> cases h <;> rfl

deriving instance DecidableEq for FPClass

/-- The operation without a rounding mode on a floating-point number that an expression of the
input is, with its operand. -/
def fpuOf : Expr → Option (FpU × Expr)
  | .FPUMinus a => some (.neg, a)
  | .FPAbs a => some (.abs, a)
  | _ => none

theorem fpuOf_spec {e a : Expr} {u : FpU} (h : fpuOf e = some (u, a)) : e = u.expr a := by
  unfold fpuOf at h
  split at h <;> cases h <;> rfl

/-- The operation without a rounding mode on two floating-point numbers that an expression of the
input is, with its operands. -/
def fpbOf : Expr → Option (FpB × Expr × Expr)
  | .FPMin a b => some (.min, a, b)
  | .FPMax a b => some (.max, a, b)
  | _ => none

theorem fpbOf_spec {e a b : Expr} {o : FpB} (h : fpbOf e = some (o, a, b)) :
    e = o.expr a b := by
  unfold fpbOf at h
  split at h <;> cases h <;> rfl

/-- The operation with a rounding mode on a floating-point number that an expression of the
input is, with its rounding mode and its operand. -/
def fpruOf : Expr → Option (FpRU × Expr × Expr)
  | .Sqrt r a => some (.sqrt, r, a)
  | .FPRound r a => some (.rti, r, a)
  | _ => none

theorem fpruOf_spec {e r a : Expr} {u : FpRU} (h : fpruOf e = some (u, r, a)) :
    e = u.expr r a := by
  unfold fpruOf at h
  split at h <;> cases h <;> rfl

/-- The operation with a rounding mode on two floating-point numbers that an expression of the
input is, with its rounding mode and its operands. -/
def fprbOf : Expr → Option (FpRB × Expr × Expr × Expr)
  | .FPAdd r a b => some (.add, r, a, b)
  | .FPSub r a b => some (.sub, r, a, b)
  | .FPMul r a b => some (.mul, r, a, b)
  | .FPDiv r a b => some (.div, r, a, b)
  | _ => none

theorem fprbOf_spec {e r a b : Expr} {o : FpRB} (h : fprbOf e = some (o, r, a, b)) :
    e = o.expr r a b := by
  unfold fprbOf at h
  split at h <;> cases h <;> rfl

/-- The rules of floating-point numbers, which Logos reads as the bit-vectors of their bits
(`Inox/Opaque.lean`): a literal is lowered to the bit-vector of its bits, a rounding mode to that
of its code (`rmCode`), and an operation to the call of the function of Logos that stands for it
on these bits and codes (`S.fps`). The operations whose results are floating-point numbers are of
formats of at least one bit of exponent and two of significand, where the semantics gives bits of
the format (`Inox/Lowered/FpRange.lean`). -/
def fpArm (S : LSig) (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  (match e, e' with
    | .FPLiteral es ss x, .BVLiteral sg w y =>
      !sg && w == es + ss && y == fp_canonical es ss x && bitsOk w y && Sub (.fp es ss) k
    | _, _ => false) ||
  (match rmOf e, e' with
    | some m, .BVLiteral sg w c => !sg && w == 3 && c == rmCode m && Sub .rm k
    | _, _ => false) ||
  (match cmpOf e, e' with
    | some (c, a, b), .FunctionInvocation g _ [a', b'] =>
      match S.fps g with
      | some (.cmp c' es ss) =>
        decide (c = c') && rec Γ a a' (.fp es ss) && rec Γ b b' (.fp es ss) && Sub .bool k
      | _ => false
    | _, _ => false) ||
  (match clsOf e, e' with
    | some (c, a), .FunctionInvocation g _ [a'] =>
      match S.fps g with
      | some (.cls c' es ss) => decide (c = c') && rec Γ a a' (.fp es ss) && Sub .bool k
      | _ => false
    | _, _ => false) ||
  (match fpuOf e, e' with
    | some (u, a), .FunctionInvocation g _ [a'] =>
      match S.fps g with
      | some (.un u' es ss) =>
        decide (u = u') && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ a a' (.fp es ss) &&
          Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match fpbOf e, e' with
    | some (o, a, b), .FunctionInvocation g _ [a', b'] =>
      match S.fps g with
      | some (.bin o' es ss) =>
        decide (o = o') && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ a a' (.fp es ss) &&
          rec Γ b b' (.fp es ss) && Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match fpruOf e, e' with
    | some (u, r, a), .FunctionInvocation g _ [r', a'] =>
      match S.fps g with
      | some (.run u' es ss) =>
        decide (u = u') && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm &&
          rec Γ a a' (.fp es ss) && Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match fprbOf e, e' with
    | some (o, r, a, b), .FunctionInvocation g _ [r', a', b'] =>
      match S.fps g with
      | some (.rbin o' es ss) =>
        decide (o = o') && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm &&
          rec Γ a a' (.fp es ss) && rec Γ b b' (.fp es ss) && Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match e, e' with
    | .FPFMA r a b c, .FunctionInvocation g _ [r', a', b', c'] =>
      match S.fps g with
      | some (.fma es ss) =>
        decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm && rec Γ a a' (.fp es ss) &&
          rec Γ b b' (.fp es ss) && rec Γ c c' (.fp es ss) && Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match e, e' with
    | .FPCast es ss r a, .FunctionInvocation g _ [r', a'] =>
      match S.fps g with
      | some (.cast es' ss' e2 s2) =>
        es == es' && ss == ss' && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm &&
          rec Γ a a' (.fp e2 s2) && Sub (.fp es ss) k
      | some (.ofBv sg w es' ss') =>
        es == es' && ss == ss' && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm &&
          rec Γ a a' (.bv sg w) && Sub (.fp es ss) k
      | some (.ofReal es' ss') =>
        es == es' && ss == ss' && decide (1 ≤ es ∧ 2 ≤ ss) && rec Γ r r' .rm &&
          rec Γ a a' .real && Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match e, e' with
    | .FPFromBinary es ss a, .FunctionInvocation g _ [a'] =>
      match S.fps g with
      | some (.fromBits es' ss') =>
        es == es' && ss == ss' && decide (1 ≤ es ∧ 2 ≤ ss) &&
          (rec Γ a a' (.bv false (es + ss)) || rec Γ a a' (.bv true (es + ss))) &&
          Sub (.fp es ss) k
      | _ => false
    | _, _ => false) ||
  (match e, e' with
    | .FPToReal a, .FunctionInvocation g _ [a'] =>
      match S.fps g with
      | some (.toReal es ss) => rec Γ a a' (.fp es ss) && Sub .real k
      | _ => false
    | _, _ => false) ||
  (match e, e' with
    | .FPToBV w sg r a, .FunctionInvocation g _ [r', a'] =>
      match S.fps g with
      | some (.toBv sg' w' es ss) =>
        !sg && !sg' && w == w' && decide (1 ≤ es ∧ 2 ≤ ss ∧ 0 < w) && rec Γ r r' .rm &&
          rec Γ a a' (.fp es ss) && Sub (.bv false w) k
      | _ => false
    | .FPToBV w sg r a, .BVUnsignedToSigned (.FunctionInvocation g _ [r', a']) =>
      match S.fps g with
      | some (.toBv sg' w' es ss) =>
        sg && sg' && w == w' && decide (1 ≤ es ∧ 2 ≤ ss ∧ 0 < w) && rec Γ r r' .rm &&
          rec Γ a a' (.fp es ss) && Sub (.bv true w) k
      | _ => false
    | _, _ => false) ||
  (match e, nanTestOf e' with
    | .FPToBV w sg r a, some (g, a') =>
      match S.fps g with
      | some (.cls .NaNClass es ss) =>
        decide (1 ≤ es ∧ 2 ≤ ss ∧ ss - 1 ≤ fp_bias es ∧ 1 ≤ w) && rec Γ a a' (.fp es ss) &&
          rec Γ (fpToBvEnc w sg es ss r a) e' k
      | _ => false
    | _, _ => false)

/-- The operands of an operation of the input whose value, on real numbers, is the reduced
fraction that the semantics makes of their sum, difference, product or quotient (`real`). -/
def ratBinOf : Expr → Option (Expr × Expr)
  | .Plus a b | .Minus a b | .Times a b | .Division a b => some (a, b)
  | _ => none

/-- Whether `es` are the variables `ys`, in order. -/
def varsEq : List Expr → List Id → Bool
  | [], [] => true
  | .Variable x :: es, y :: ys => x == y && varsEq es ys
  | _, _ => false

theorem varsEq_eq : ∀ {es : List Expr} {ys : List Id}, varsEq es ys = true →
    es = ys.map .Variable
  | [], [], _ => rfl
  | .Variable x :: es, y :: ys, h => by
    simp only [varsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, varsEq_eq h.2]; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [varsEq] at h
  | e :: _, _ :: _, h => by
    cases e <;> simp [varsEq] at h
    rw [h.1, varsEq_eq h.2]; rfl

/-- Whether `es` are the lowerings in `Γ` of the integer variables of `ps`, in order: the arguments
of the call of the constant of a lambda that captures them. -/
def capsEq (Γ : Id → Option (Expr × LK)) : List Expr → List (Id × Id) → Bool
  | [], [] => true
  | e :: es, p :: ps => (match Γ p.1 with
      | some (a, .int) => exprEq 10000 e a
      | _ => false) && capsEq Γ es ps
  | _, _ => false

theorem capsEq_spec {Γ : Id → Option (Expr × LK)} : ∀ {es : List Expr} {ps : List (Id × Id)},
    capsEq Γ es ps = true → List.Forall₂ (fun p a => Γ p.1 = some (a, .int)) ps es
  | [], [], _ => .nil
  | e :: es, p :: ps, h => by
    simp only [capsEq, Bool.and_eq_true] at h
    refine .cons ?_ (capsEq_spec h.2)
    have h1 := h.1
    split at h1
    · rename_i a hΓ; rw [exprEq_eq _ _ _ h1]; exact hΓ
    · cases h1
  | [], _ :: _, h | _ :: _, [], h => by simp [capsEq] at h

mutual
/-- Whether `e` is lowered to `e'` with values of the kind `k`, in at most `n` steps of the
check. -/
def lowersCheck (S : LSig) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, e, e', k =>
    match e, e' with
    | .Error, _ => true
    | .Variable x, e' =>
      match Γ x with
      | some (y, k0) => exprEq 1000 y e' && Sub k0 k
      | none => false
    | .Let x a b, e' =>
      (match a with
        | .Lambda _ _ => match Inox.Simplified.subst x a 1000 b with
          | some b' => lowersCheck S n Γ b' e' k
          | none => false
        | _ => false) ||
      match findVar x 1000 b e' with
      | some a' =>
        (lowersCheck S n Γ a a' .int && lowersCheck S n (bindCtx Γ x (some (a', .int))) b e' k) ||
        (lowersCheck S n Γ a a' .real && lowersCheck S n (bindCtx Γ x (some (a', .real))) b e' k) ||
        (lowersCheck S n Γ a a' .prim &&
          lowersCheck S n (bindCtx Γ x (some (a', .prim))) b e' k) ||
        (lowersCheck S n Γ a a' .any && lowersCheck S n (bindCtx Γ x (some (a', .any))) b e' k)
      | none => lowersCheck S n (bindCtx Γ x none) b e' k
    | .IntegerLiteral a, .IntegerLiteral b => a == b && Sub .int k
    | .BooleanLiteral a, .BooleanLiteral b => a == b && Sub .bool k
    | .FractionLiteral a b, .FractionLiteral c d => a == c && b == d && Sub .real k
    | .CharLiteral c, .BVLiteral s w x =>
      !s && w == 16 && x == c && decide (0 ≤ c) && decide (c < 65536) && Sub .char k
    | .UnitLiteral, .Tuple [] => Sub .unit k
    | .BVLiteral s w x, .BVLiteral s' w' x' => s == s' && w == w' && x == x' && Sub .prim k ||
      bvWArm (lowersCheck S n) Γ (.BVLiteral s w x) (.BVLiteral s' w' x') k
    | .BVLiteral s w x, .BVUnsignedToSigned (.BVLiteral s' w' x') =>
      s && !s' && w == w' && x == x' && Sub .prim k ||
        bvWArm (lowersCheck S n) Γ (.BVLiteral s w x) (.BVUnsignedToSigned (.BVLiteral s' w' x')) k
    | .BVSignedToUnsigned a, e' => Sub .prim k && lowersCheck S n Γ a (.BVUnsignedToSigned e') .prim
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => Sub .prim k && lowersCheck S n Γ a a' .any
    | .BVToInt a, .BVToInt a' => Sub .int k && lowersCheck S n Γ a a' .any
    | .IntToBV w s a, .IntToBV w' s' a' =>
      w == w' && s == s' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .IntToBV w s a, .BVUnsignedToSigned (.IntToBV w' s' a') =>
      s && !s' && w == w' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .StringLiteral cs, .StringLiteral cs' => cs == cs' && Sub .prim k
    | .StringConcat a b, .StringConcat a' b' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim &&
        match b' with
        | .StringConcat b'' (.StringLiteral z) => z.isEmpty && lowersCheck S n Γ b b'' .prim
        | _ => false) ||
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .prim)
    | .StringLength a, .StringLength a' => Sub .int k && lowersCheck S n Γ a a' .prim
    | .SubString a b c, .SubString a' b' c' =>
      Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .int &&
        lowersCheck S n Γ c c' .int
    | .Plus a b, .Plus a' b' =>
      (Sub .real k && lowersCheck S n Γ a a' .real &&
        match b' with
        | .Plus b'' (.FractionLiteral z d) => z == 0 && d != 0 && lowersCheck S n Γ b b'' .real
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int &&
        match b' with
        | .Plus b'' (.IntegerLiteral z) => z == 0 && lowersCheck S n Γ b b'' .int
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real) ||
      bvWArm (lowersCheck S n) Γ (.Plus a b) (.Plus a' b') k
    | .Minus a b, .Minus a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real) ||
      bvWArm (lowersCheck S n) Γ (.Minus a b) (.Minus a' b') k
    | .Times a b, .Times a' b' =>
      (Sub .real k && lowersCheck S n Γ a a' .real &&
        match b' with
        | .Times b'' (.FractionLiteral z d) => z == d && d != 0 && lowersCheck S n Γ b b'' .real
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int &&
        match b' with
        | .Times b'' (.IntegerLiteral z) => z == 1 && lowersCheck S n Γ b b'' .int
        | _ => false) ||
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real) ||
      bvWArm (lowersCheck S n) Γ (.Times a b) (.Times a' b') k
    | .UMinus a, .UMinus a' =>
      (Sub .int k && lowersCheck S n Γ a a' .int) || (Sub .prim k && lowersCheck S n Γ a a' .any) ||
      (Sub .real k && lowersCheck S n Γ a a' .real) ||
      bvWArm (lowersCheck S n) Γ (.UMinus a) (.UMinus a') k
    | .Division a b, .Division a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real)
    | .Remainder a b, .Remainder a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any)
    | .Modulo a b, .Modulo a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any)
    | .LessThan a b, .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .GreaterThan a b, .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .LessEquals a b, .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .GreaterEquals a b, .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Equals a b, .Equals a' b' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .prim) ||
      (Sub .prim k && lowersCheck S n Γ a (.BVUnsignedToSigned a') .prim &&
        lowersCheck S n Γ b (.BVUnsignedToSigned b') .prim) ||
      (Sub .prim k && match wrapOf S Γ a with
        | some c => lowersCheck S n Γ a a' (.wrap c) && lowersCheck S n Γ b b' (.wrap c)
        | none => false) ||
      (Sub .prim k && match (dataKindOf S Γ a).orElse fun _ => dataKindOf S Γ b with
        | some s => S.eqSorts s && lowersCheck S n Γ a a' (.data s) &&
          lowersCheck S n Γ b b' (.data s)
        | none => false) ||
      (Sub .prim k && match elemKindOf S Γ 100 a with
        | some e => e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e)
        | none => false) ||
      (Sub .prim k && match (convKindOf Γ a).orElse fun _ => convKindOf Γ b with
        | some kc => kc.conv && lowersCheck S n Γ a a' kc &&
          lowersCheck S n Γ b b' kc
        | none => false) ||
      (Sub .prim k && match (mapKindOf Γ 100 a).orElse fun _ => mmapKindOf S Γ 100 a with
        | some (kk, w) => kk.ok S.eqSorts && w.ok S.eqSorts &&
          lowersCheck S n Γ a a' (.mmap kk w) && lowersCheck S n Γ b b' (.mmap kk w)
        | none => false) ||
      (Sub .prim k && match tupKindOf S Γ a with
        | some ks => eqLKs S.eqSorts ks &&
          lowersCheck S n Γ a a' (.tuple ks) && lowersCheck S n Γ b b' (.tuple ks)
        | none => false) ||
      (Sub .prim k && match (fpRmKindOf Γ a).orElse fun _ => fpRmKindOf Γ b with
        | some kf => eqLK S.eqSorts kf && lowersCheck S n Γ a a' kf &&
          lowersCheck S n Γ b b' kf
        | none => false)
    | .Not a, .Not a' => Sub .prim k && lowersCheck S n Γ a a' .any
    | .Implies a b, .Implies a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any ||
      Sub .prim k && isTrueLit a' && lowersCheck S n Γ (.Implies a b) b' .any
    | .And es, .And es' => Sub .prim k && (lowersAll S n Γ es es' ||
      match es, es' with
      | [a, b], [a', .IfExpr c' b' (.BooleanLiteral false)] =>
        lowersCheck S n Γ a a' .any && lowersCheck S n Γ a c' .any && lowersCheck S n Γ b b' .any
      | _, _ => false)
    | .Or es, .Or es' => Sub .prim k && lowersAll S n Γ es es'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S n Γ c c' .any && lowersCheck S n Γ b b' k &&
        (lowersCheck S n Γ a a' k || match c with
          | .Variable x => lowersCheck S n (trueCtx Γ x) a a' k
          | _ => false)
    | .Assume p a, .Assume p' a' => lowersCheck S n Γ p p' .any && lowersCheck S n Γ a a' k
    | .FunctionInvocation f tps es, .FunctionInvocation g _ es' =>
      (match S.funs f with
      | some (g0, ks, k0) => g0 == g && Sub k0 k && finstOk S f tps && lowersArgs S n Γ es es' ks
      | none => false) ||
      (match S.gfuns f with
      | some (g0, ks, k0) => g0 == g && Sub k0 k && k0.primLike && ks.all LK.primLike &&
        lowersArgs S n Γ es es' ks
      | none => false)
    | .Application f es, .FunctionInvocation g _ (f' :: es') =>
      match S.apps g with
      | some (ks, k0) =>
        lowersCheck S n Γ f f' (.code g) && Sub k0 k && lowersArgs S n Γ es es' ks
      | none => false
    | .Application (.Variable x) es, .Application f' es' =>
      match Γ x with
      | some (_, .fn h m) =>
        match S.apps h with
        | some (ks, k0) => ks.length == m &&
          lowersCheck S n Γ (.Variable x) f' (.fn h m) && Sub k0 k && lowersArgs S n Γ es es' ks
        | none => false
      | _ => false
    | .Application (.Lambda ps b) es, e' =>
      lowersCheck S n (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b e' k
    | .Application (.FunctionInvocation f _ []) es, e' =>
      match S.inl f with
      | some ([], .Lambda ps b) =>
        S.tenv.isEmpty && lowersCheck S n (inlineCtx Γ (param_ids ps) es) b e' k
      | _ => false
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (c' :: es') =>
      (match S.unints f, S.apps g with
      | some (c, g'), some (ks, k0) =>
        tps.isEmpty && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false) ||
      (match S.unintsT f, S.apps g with
      | some (θ, c, g'), some (ks, k0) =>
        tysAtB S.tenv tps θ && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false)
    | .UninterpretedCall f tps es, .Assume p' e0 =>
      (match e0 with
      | .FunctionInvocation g tps' (c' :: es') =>
        match S.unints f, S.apps g, S.urefs.lookup f with
        | some (c, g'), some (ks, k0), some (xs, r, pred) =>
          tps.isEmpty && g' == g && nullaryOf c' == some c && Sub k0 k &&
            lowersArgs S n Γ es es' ks &&
            (lowersCheck S.base n (refCtx xs ks es' r k0 (.FunctionInvocation g tps' (c' :: es')))
              pred p' .any ||
            match p', S.rtyp f with
            | .And (.FunctionInvocation t _ [.FunctionInvocation g2 _ (c2 :: es2)] :: ps'),
                some t' =>
              t' == t && g2 == g && nullaryOf c2 == some c && k0.primLike &&
                lowersArgs S n Γ es es2 ks &&
                (lowersCheck S.base n (refCtx xs ks es' r k0
                    (.FunctionInvocation g tps' (c' :: es'))) pred (.And ps') .any ||
                  match ps' with
                  | [q'] => lowersCheck S.base n (refCtx xs ks es' r k0
                      (.FunctionInvocation g tps' (c' :: es'))) pred q' .any
                  | _ => false)
            | _, _ => false)
        | _, _, _ => false
      | _ => false) ||
      (match p', S.unints f, S.utyp f with
      | .FunctionInvocation t _ [c'], some (c, _), some t' =>
        tps.isEmpty && t' == t && nullaryOf c' == some c &&
          lowersCheck S n Γ (.UninterpretedCall f [] es) e0 k
      | _, _, _ => false)
    | .FunctionInvocation f tps es, e' =>
      (match S.inl f with
      | some (ps, b) => S.tenv.isEmpty && ps.length == es.length &&
        lowersCheck S n (inlineCtx Γ ps es) b e' k
      | none => false) ||
      (match e', S.funs f with
      | .BVUnsignedToSigned (.FunctionInvocation g _ es'), some (g0, ks, .sbv w) =>
        g0 == g && Sub (.bv true w) k && finstOk S f tps && lowersArgs S n Γ es es' ks
      | _, _ => false)
    | .ADT c tps es, .ADT c' _ es' =>
      match S.ctors c with
      | some c0 => c0 == c' &&
        ((match S.kinds c with
          | some (s, tps0, ks) => closedTys (tps.map (tyAt S.tenv)) && tysEqB (erase_all (tps.map (tyAt S.tenv))) tps0 &&
            Sub (.data s) k &&
            lowersArgs S n Γ es es' ks &&
            ks.all LK.plain
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
      | none => false
    | .ADT c tps es, .Assume J (.ADT c' _ es') =>
      match S.ctors c, S.invs c with
      | some c0, some (p, fields, B) => c0 == c' &&
        (match instInv c p fields es 1000 B with
          | some I => lowersCheck S n Γ I J .prim
          | none => false) &&
        ((match S.kinds c with
          | some (s, tps0, ks) => closedTys (tps.map (tyAt S.tenv)) && tysEqB (erase_all (tps.map (tyAt S.tenv))) tps0 &&
            Sub (.data s) k &&
            lowersArgs S n Γ es es' ks &&
            ks.all LK.plain
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
      | _, _ => false
    | .IsConstructor a c, .IsConstructor a' c' =>
      match S.ctors c with
      | some c0 => c0 == c' && Sub .prim k && lowersCheck S n Γ a a' .any
      | none => false
    | .ADTSelector a f, .ADTSelector a' f' =>
      match S.fields f with
      | some f0 => f0 == f' &&
        ((match S.fieldKinds f with
          | some (s, kf) => Sub kf k && kf.plain && lowersCheck S n Γ a a' (.data s)
          | none => false) ||
          (Sub .any k && lowersCheck S n Γ a a' .any))
      | none => false
    | .Forall ps b, .Forall ps' b' =>
      Sub .any k && S.urefs.isEmpty &&
        match primKs S.tenv ps ps' with
        | some ks =>
          lowersCheck S n (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b' (propK b)
        | none => false
    | .PropAssume p a, .PropAssume p' a' =>
      lowersCheck S n Γ p p' (propK p) && lowersCheck S n Γ a a' k
    | .PropNot a, .PropNot a' => Sub .any k && lowersCheck S n Γ a a' (propK a)
    | .PropImplies a b, .PropImplies a' b' =>
      Sub .any k && lowersCheck S n Γ a a' (propK a) && lowersCheck S n Γ b b' (propK b)
    | .PropEquals a b, .PropEquals a' b' =>
      Sub .any k && lowersCheck S n Γ a a' (propK a) && lowersCheck S n Γ b b' (propK b)
    | .PropIf c a b, .PropIf c' a' b' =>
      Sub .any k && lowersCheck S n Γ c c' (propK c) && lowersCheck S n Γ a a' (propK a) &&
        lowersCheck S n Γ b b' (propK b)
    | .PropAnd es, .PropAnd es' => Sub .any k && es.length == es'.length &&
      (es.zip es').all fun p => lowersCheck S n Γ p.1 p.2 (propK p.1)
    | .PropOr es, .PropOr es' => Sub .any k && es.length == es'.length &&
      (es.zip es').all fun p => lowersCheck S n Γ p.1 p.2 (propK p.1)
    | .TupleSelect (.Tuple es) i, e' =>
      match nthE es i with
      | some e => lowersCheck S n Γ e e' k
      | none => false
    | .TupleSelect a i, .TupleSelect a' i' =>
      i == i' && ((Sub .any k && lowersCheck S n Γ a a' .any) ||
        match tupKindOf S Γ a with
        | some ks => match nthK ks i with
          | some k0 => Sub k0 k && lowersCheck S n Γ a a' (.tuple ks)
          | none => false
        | none => false)
    | .Tuple es, .Tuple es' =>
      (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)) ||
        match k with
        | .tuple ks => lowersArgs S n Γ es es' ks
        | _ => false
    | .Not (.GreaterThan a b), .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.GreaterEquals a b), .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.LessThan a b), .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not (.LessEquals a b), .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any
    | .Not a, .Implies (.BooleanLiteral true) a' =>
      Sub .prim k && lowersCheck S n Γ (.Not a) a' .any
    | .Not (.And []), .Or [] => Sub .prim k
    | .Not (.And (a :: es)), .Or (a' :: es') =>
      Sub .prim k && lowersCheck S n Γ (.Not a) a' .any &&
        lowersCheck S n Γ (.Not (.And es)) (.Or es') .prim
    | .Implies a b, .Or [na, b'] =>
      Sub .prim k && lowersCheck S n Γ (.Not a) na .any && lowersCheck S n Γ b b' .any
    | .IfExpr c a (.BooleanLiteral true), .Or [nc, a'] =>
      Sub .prim k && boolHead a && lowersCheck S n Γ (.Not c) nc .any &&
        lowersCheck S n Γ a a' .any
    | .Not (.Implies a b), .And [a', nb] =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ (.Not b) nb .any
    | .ElementOfSet a t, .ElementOfSet a' t' =>
      Sub .prim k && match elemKindOf S Γ 100 t with
        | some e => (lowersCheck S n Γ a a' e.lk && lowersCheck S n Γ t t' (.set e) &&
          e.ok S.eqSorts) ||
          (e.ok S.eqSorts && lowersCheck S n Γ a a' e.lk && lowersCheck S n Γ t t' (.mset e))
        | none => false
    | .SubsetOf a b, .SubsetOf a' b' =>
      Sub .prim k && match elemKindOf S Γ 100 a with
        | some e => e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e)
        | none => false
    | .SetAdd t a, .SetAdd t' a' =>
      match elemKindOf S Γ 100 (.SetAdd t a) with
      | some e => (Sub (.set e) k && lowersCheck S n Γ t t' (.set e) &&
        lowersCheck S n Γ a a' e.lk && e.ok S.eqSorts) ||
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.SetAdd t a) (.SetAdd t' a') ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ t t' (.mset e) &&
          lowersCheck S n Γ a a' e.lk)
      | none => false
    | .SetUnion a b, .SetUnion a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .SetIntersection a b, .SetIntersection a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .SetDifference a b, .SetDifference a' b' =>
      match elemKindOf S Γ 100 a with
      | some e =>
        (Sub (.set e) k && lowersCheck S n Γ a a' (.set e) && lowersCheck S n Γ b b' (.set e) &&
          e.ok S.eqSorts) ||
        (Sub (.mset e) k && e.ok S.eqSorts && lowersCheck S n Γ a a' (.mset e) &&
          lowersCheck S n Γ b b' (.mset e))
      | none => false
    | .FiniteSet es T, .FiniteSet es' T' =>
      match elemKindOf S Γ 100 (.FiniteSet es T) with
      | some e => (Sub (.set e) k && lowersArgs S n Γ es es' (es.map fun _ => e.lk) &&
        e.ok S.eqSorts) ||
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.FiniteSet es T)
          (.FiniteSet es' T')
      | none => false
    | .MapApply m x, .MapApply m' x' =>
      match mapKindOf Γ 100 m with
      | some (kk, w) =>
        Sub w.lk k && lowersCheck S n Γ m m' (.map kk w) && lowersCheck S n Γ x x' kk.lk &&
          kk.ok S.eqSorts
      | none => match mmapKindOf S Γ 100 m with
        | some (kk, w) =>
          Sub w.lk k && lowersCheck S n Γ m m' (.mmap kk w) && lowersCheck S n Γ x x' kk.lk &&
            kk.ok S.eqSorts
        | none => false
    | .MapUpdated m x y, .MapUpdated m' x' y' =>
      match mapKindOf Γ 100 m with
      | some (kk, w) =>
        Sub (.map kk w) k && lowersCheck S n Γ m m' (.map kk w) && lowersCheck S n Γ x x' kk.lk &&
          lowersCheck S n Γ y y' w.lk && kk.ok S.eqSorts
      | none => match mmapKindOf S Γ 100 m with
        | some (kk, w) =>
          Sub (.mmap kk w) k && lowersCheck S n Γ m m' (.mmap kk w) &&
            lowersCheck S n Γ x x' kk.lk && lowersCheck S n Γ y y' w.lk && kk.ok S.eqSorts
        | none => false
    | .MapMerge t a b, .FunctionInvocation g _ [t', a', b'] =>
      match mapKindOf Γ 100 a with
      | some (kk, w) =>
        S.merges g kk && Sub (.map kk w) k && lowersCheck S n Γ t t' (.set kk) &&
          lowersCheck S n Γ a a' (.map kk w) && lowersCheck S n Γ b b' (.map kk w) &&
          kk.key && w.key
      | none => match mmapKindOf S Γ 100 a with
        | some (kk, w) =>
          S.merges g kk && Sub (.mmap kk w) k && lowersCheck S n Γ t t' (.set kk) &&
            lowersCheck S n Γ a a' (.mmap kk w) && lowersCheck S n Γ b b' (.mmap kk w) &&
            kk.key && w.key
        | none => false
    | .FiniteMap [] d K V, .FunctionInvocation g _ [d'] =>
      match primEK K, primEK V with
      | some kk, some w => S.consts g && Sub (.map kk w) k && lowersCheck S n Γ d d' w.lk
      | _, _ => false
    | .FiniteMap (p :: ps) d K V, .MapUpdated m' x' y' =>
      match (p :: ps).reverse with
      | .ExprPair x y :: revInit =>
        match primEK K, primEK V with
        | some kk, some w =>
          kk.ok S.eqSorts && Sub (.map kk w) k &&
          lowersCheck S n Γ (.FiniteMap revInit.reverse d K V) m' (.map kk w) &&
          lowersCheck S n Γ x x' kk.lk &&
          lowersCheck S n Γ y y' w.lk
        | _, _ => false
      | [] => false
    | .SetAdd t a, .FiniteSet es' T' =>
      (match t, es', elemKindOf S Γ 100 (.SetAdd t a) with
        | .FiniteSet [] _, [a'], some e =>
          Sub (.set e) k && lowersCheck S n Γ a a' e.lk && e.ok S.eqSorts
        | _, _, _ => false) ||
      foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.SetAdd t a)
        (.FiniteSet es' T')
    | .FiniteSet es T, .SetAdd t' a' =>
      foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el.lk) k (.FiniteSet es T)
        (.SetAdd t' a')
    | .Lambda ps b, .FunctionInvocation c _ args =>
      match S.lams c with
      | some (ps0, b0, h, m, caps) =>
        exprEq 10000 (.Lambda ps0 b0) (.Lambda ps b) && Sub (.fn h m) k && (caps.all fun p =>
          occurs_free p.1 (.Lambda ps b) && match Γ p.1 with
          | some (.FunctionInvocation y [] [], .int) | some (.FunctionInvocation y [] [], .prim)
          | some (.FunctionInvocation y [] [], .bool) => y == p.2
          | _ => false) &&
        capsEq Γ args (S.lamArgs c) && (S.lamArgs c).all fun p => occurs_free p.1 (.Lambda ps b)
      | none => false
    | e, e' => Sub .prim k && bvArm (lowersCheck S n) Γ e e' || bvWArm (lowersCheck S n) Γ e e' k ||
      fpArm S (lowersCheck S n) Γ e e' k ||
      (match e with
        | .Plus a (.IntegerLiteral 0) => Sub .int k && lowersCheck S n Γ a e' .any
        | _ => false) ||
      (match e, e' with
        | .Minus (.IntegerLiteral 0) a, .UMinus a' => Sub .int k && lowersCheck S n Γ a a' .int
        | _, _ => false)

/-- Whether each of `es` is lowered to the expression of `es'` at its position, with any
values. -/
def lowersAll (S : LSig) : Nat → (Id → Option (Expr × LK)) → List Expr → List Expr → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => true
  | n + 1, Γ, a :: es, a' :: es' => lowersCheck S n Γ a a' .any && lowersAll S n Γ es es'
  | _ + 1, _, _, _ => false

/-- Whether each of the arguments `es` is lowered to that of `es'` at its position, of the kind
of `ks` at its position. -/
def lowersArgs (S : LSig) :
    Nat → (Id → Option (Expr × LK)) → List Expr → List Expr → List LK → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, [], [], [] => true
  | n + 1, Γ, a :: es, a' :: es', k :: ks =>
    (match k with
    | .sbv w => lowersCheck S n Γ a (.BVUnsignedToSigned a') (.bv true w)
    | k => lowersCheck S n Γ a a' k) && lowersArgs S n Γ es es' ks
  | _ + 1, _, _, _, _ => false
end


/-- `Lowers S Γ e e' k`: the expression `e` of the input is lowered to `e'`, and its values are
of the kind `k`, where each variable `x` of `Γ` is lowered to the expression `y` of
`Γ x = some (y, k)`, of the kind `k`: a variable, or what the value of a let is lowered to where
the lowering inlines it. The functions, the constructors and the fields of the input are those
of `S`. -/
inductive Lowers (S : LSig) : (Id → Option (Expr × LK)) → Expr → Expr → LK → Prop where
  | var {Γ : Id → Option (Expr × LK)} {x : Id} {y : Expr} {k : LK} (h : Γ x = some (y, k)) :
      Lowers S Γ (.Variable x) y k
  /-- A let whose value the lowering inlines. -/
  | letIn {Γ : Id → Option (Expr × LK)} {x : Id} {a a' b e' : Expr} {ka k : LK}
      (ha : Lowers S Γ a a' ka) (hb : Lowers S (bindCtx Γ x (some (a', ka))) b e' k) :
      Lowers S Γ (.Let x a b) e' k
  /-- A let whose variable the lowering drops. -/
  | letDrop {Γ : Id → Option (Expr × LK)} {x : Id} {a b e' : Expr} {k : LK}
      (hb : Lowers S (bindCtx Γ x none) b e' k) : Lowers S Γ (.Let x a b) e' k
  /-- A let of a lambda, which the lowering inlines in the body of the let, of no binders
  (`subst`): applications of the lambda are then those of `beta`. -/
  | letLam {Γ : Id → Option (Expr × LK)} {x : Id} {ps : List Param} {lb b b' e' : Expr} {k : LK}
      {m : Nat} (hs : Inox.Simplified.subst x (.Lambda ps lb) m b = some b')
      (hb : Lowers S Γ b' e' k) : Lowers S Γ (.Let x (.Lambda ps lb) b) e' k
  | int {Γ : Id → Option (Expr × LK)} (n : Int) :
      Lowers S Γ (.IntegerLiteral n) (.IntegerLiteral n) .int
  | bool {Γ : Id → Option (Expr × LK)} (b : Bool) :
      Lowers S Γ (.BooleanLiteral b) (.BooleanLiteral b) .bool
  /-- A fraction, which the semantics reduces (`real`). -/
  | frac {Γ : Id → Option (Expr × LK)} (n d : Int) :
      Lowers S Γ (.FractionLiteral n d) (.FractionLiteral n d) .real
  | bvLit {Γ : Id → Option (Expr × LK)} (s : Bool) (w x : Int) :
      Lowers S Γ (.BVLiteral s w x) (.BVLiteral s w x) .prim
  /-- A signed bit-vector, as Logos reads it: the signed view of an unsigned one. -/
  | bvSignedLit {Γ : Id → Option (Expr × LK)} (w x : Int) :
      Lowers S Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) .prim
  /-- The unsigned view of what is lowered to the signed view of an unsigned bit-vector. -/
  | toUnsigned {Γ : Id → Option (Expr × LK)} {a a' : Expr}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) :
      Lowers S Γ (.BVSignedToUnsigned a) a' .prim
  | toSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.BVUnsignedToSigned a) (.BVUnsignedToSigned a') .prim
  /-- A signed bit-vector of a width, at the kind of its unsigned bits. -/
  | sbvOf {Γ : Id → Option (Expr × LK)} {a a' : Expr} {w : Int}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true w)) : Lowers S Γ a a' (.sbv w)
  /-- What is lowered to unsigned bits, as the signed bit-vector of a width. -/
  | ofSbv {Γ : Id → Option (Expr × LK)} {a a' : Expr} {w : Int} (ha : Lowers S Γ a a' (.sbv w)) :
      Lowers S Γ a (.BVUnsignedToSigned a') (.bv true w)
  /-- Signed bit-vectors are equal where their unsigned views are. -/
  | eqSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim)
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') .prim) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- A binary operation on bit-vectors, of operands lowered as themselves. -/
  | bin {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin) (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (o.e a b) (o.e a' b') .prim
  /-- A binary operation on signed bit-vectors: the signed view of the operation on their
  unsigned views, whose bits are the same. -/
  | binSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim)
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') .prim) :
      Lowers S Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) .prim
  /-- A unary operation on bit-vectors, of an operand lowered as itself. -/
  | un {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (o.e a) (o.e a') .prim
  /-- A unary operation on a signed bit-vector whose bits don't depend on its signedness. -/
  | unSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ho : o.flips = true)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) :
      Lowers S Γ (o.e a) (.BVUnsignedToSigned (o.e a')) .prim
  /-- The low bits of a signed bit-vector of a known width: those of its unsigned view. -/
  | narrowSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') .prim) (hw : widthE a' = some u) (hv : v ≤ u) :
      Lowers S Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) .prim
  /-- A character, as the unsigned bit-vector of 16 bits of its code. -/
  | charLit {Γ : Id → Option (Expr × LK)} {c : Int} (h : 0 ≤ c ∧ c < 65536) :
      Lowers S Γ (.CharLiteral c) (.BVLiteral false 16 c) .char
  /-- The value of the unit type, as the constructor of `Unit`, which the script reads as the
  empty tuple. -/
  | unitLit {Γ : Id → Option (Expr × LK)} : Lowers S Γ .UnitLiteral (.Tuple []) .unit
  /-- The equality of characters, or of values of the unit type, is that of what they are
  lowered to. -/
  | eqConv {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {k : LK} (hk : k = .char ∨ k = .unit)
      (ha : Lowers S Γ a a' k) (hb : Lowers S Γ b b' k) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- An unsigned bit-vector of the width `w`. -/
  | bvLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Lowers S Γ (.BVLiteral false w x) (.BVLiteral false w x) (.bv false w)
  /-- A signed bit-vector of the width `w`, as Logos reads it. -/
  | bvSignedLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Lowers S Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) (.bv true w)
  /-- A binary operation on unsigned bit-vectors of the width `w`. -/
  | binW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : Lowers S Γ a a' (.bv false w)) (hb : Lowers S Γ b b' (.bv false w)) :
      Lowers S Γ (o.e a b) (o.e a' b') (.bv false w)
  /-- A binary operation on signed bit-vectors of the width `w`. -/
  | binSignedW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true w))
      (hb : Lowers S Γ b (.BVUnsignedToSigned b') (.bv true w)) :
      Lowers S Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) (.bv true w)
  /-- An unsigned bit-vector of the width `w` is the operation `o` on it and the neutral element
  of `o`, which Logos reads as the last operand of `o`. -/
  | neutral {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : Lowers S Γ e e' (.bv false w)) :
      Lowers S Γ e (o.e e' (.BVLiteral false w n)) (.bv false w)
  /-- The same of the unsigned view of a signed bit-vector. -/
  | neutralSigned {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : Lowers S Γ e (.BVUnsignedToSigned e') (.bv true w)) :
      Lowers S Γ e (.BVUnsignedToSigned (o.e e' (.BVLiteral false w n))) (.bv true w)
  /-- A unary operation on an unsigned bit-vector of the width `u`. -/
  | unW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int} (o : BvUn)
      (hv : o.width u = some v) (ha : Lowers S Γ a a' (.bv false u)) :
      Lowers S Γ (o.e a) (o.e a') (.bv false v)
  /-- A unary operation on a signed bit-vector of the width `u` whose bits don't depend on its
  signedness. -/
  | unSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u : Int} (o : BvUn)
      (ho : o.flips = true) (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true u)) :
      Lowers S Γ (o.e a) (.BVUnsignedToSigned (o.e a')) (.bv true u)
  /-- The low bits of a signed bit-vector of the width `u`: those of its unsigned view. -/
  | narrowSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : Lowers S Γ a (.BVUnsignedToSigned a') (.bv true u)) (hv : 0 < v) (hvu : v ≤ u) :
      Lowers S Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) (.bv true v)
  /-- A conditional of signed bit-vectors: the signed view of the conditional of their unsigned
  views. -/
  | pullIte {Γ : Id → Option (Expr × LK)} {e c' a' b' : Expr} {k : LK}
      (h : Lowers S Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) k) :
      Lowers S Γ e (.BVUnsignedToSigned (.IfExpr c' a' b')) k
  /-- A signed bit-vector is the signed view of its unsigned view. -/
  | resign {Γ : Id → Option (Expr × LK)} {e e' : Expr} (h : Lowers S Γ e e' .prim)
      (hs : signedOut e' = true) :
      Lowers S Γ e (.BVUnsignedToSigned (.BVSignedToUnsigned e')) .prim
  /-- An error has no value, whatever it is lowered to. -/
  | error {Γ : Id → Option (Expr × LK)} (e' : Expr) (k : LK) : Lowers S Γ .Error e' k
  | weaken {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k k' : LK} (h : Lowers S Γ e e' k)
      (hs : Sub k k' = true) : Lowers S Γ e e' k'
  | plusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Plus a b) (.Plus a' b') .int
  /-- A sum of two integers, as Logos reads it. -/
  | plusZero {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) :
      Lowers S Γ (.Plus a b) (.Plus a' (.Plus b' (.IntegerLiteral 0))) .int
  | plus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Plus a b) (.Plus a' b') .prim
  /-- The sum of a value and zero, as the value, which Inox simplifies it to (the sum is only
  defined where the value is an integer). -/
  | plusZeroId {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.Plus a (.IntegerLiteral 0)) a' .int
  | minusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Minus a b) (.Minus a' b') .int
  | minus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Minus a b) (.Minus a' b') .prim
  | timesInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Times a b) (.Times a' b') .int
  | times {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Times a b) (.Times a' b') .prim
  | uminusInt {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.UMinus a) (.UMinus a') .int
  /-- The difference of zero and an integer, as its negation, which Logos prints it as. -/
  | minusZeroNeg {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.Minus (.IntegerLiteral 0) a) (.UMinus a') .int
  /-- The integer of a bit-vector, which is that of the bit-vector it is lowered to, the same
  value. -/
  | bv2int {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.BVToInt a) (.BVToInt a') .int
  /-- The bit-vector of an integer. -/
  | int2bv {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int) (s : Bool)
      (ha : Lowers S Γ a a' .int) : Lowers S Γ (.IntToBV w s a) (.IntToBV w s a') .prim
  /-- The signed bit-vector of an integer, as Logos reads it: the signed view of the unsigned
  one. -/
  | int2bvSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int)
      (ha : Lowers S Γ a a' .int) :
      Lowers S Γ (.IntToBV w true a) (.BVUnsignedToSigned (.IntToBV w false a')) .prim
  /-- A string literal, the same string. -/
  | strLit {Γ : Id → Option (Expr × LK)} (cs : List Int) :
      Lowers S Γ (.StringLiteral cs) (.StringLiteral cs) .prim
  /-- The concatenation of strings, those that they are lowered to. -/
  | strConcat {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .prim)
      (hb : Lowers S Γ b b' .prim) : Lowers S Γ (.StringConcat a b) (.StringConcat a' b') .prim
  /-- A concatenation of two strings, as Logos reads it: of a list of strings that ends with the
  empty one. -/
  | concatNil {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .prim)
      (hb : Lowers S Γ b b' .prim) :
      Lowers S Γ (.StringConcat a b) (.StringConcat a' (.StringConcat b' (.StringLiteral []))) .prim
  /-- The length of a string. -/
  | strLen {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .prim) :
      Lowers S Γ (.StringLength a) (.StringLength a') .int
  /-- A substring, between integers. -/
  | substr {Γ : Id → Option (Expr × LK)} {a a' b b' c c' : Expr} (ha : Lowers S Γ a a' .prim)
      (hb : Lowers S Γ b b' .int) (hc : Lowers S Γ c c' .int) :
      Lowers S Γ (.SubString a b c) (.SubString a' b' c') .prim
  | uminus {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.UMinus a) (.UMinus a') .prim
  /-- A sum, difference, product or quotient of real numbers, which the semantics reduces
  (`real`): the operation, lowered as a primitive value, of operands that are reduced fractions
  of positive denominators. -/
  | ratBin {Γ : Id → Option (Expr × LK)} {e e' a a' b b' : Expr} (h : Lowers S Γ e e' .prim)
      (ho : ratBinOf e = some (a, b)) (ha : Lowers S Γ a a' .real) (hb : Lowers S Γ b b' .real) :
      Lowers S Γ e e' .real
  /-- The negation of a reduced fraction of a positive denominator, which is one. -/
  | ratNeg {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .real) :
      Lowers S Γ (.UMinus a) (.UMinus a') .real
  /-- A sum of two real numbers, as Logos reads it: of a list that ends with the fraction zero. -/
  | plusZeroReal {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {d : Int} (hd : d ≠ 0)
      (ha : Lowers S Γ a a' .real) (hb : Lowers S Γ b b' .real) :
      Lowers S Γ (.Plus a b) (.Plus a' (.Plus b' (.FractionLiteral 0 d))) .real
  /-- A product of two real numbers, as Logos reads it: of a list that ends with the fraction
  one. -/
  | timesOneReal {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {d : Int} (hd : d ≠ 0)
      (ha : Lowers S Γ a a' .real) (hb : Lowers S Γ b b' .real) :
      Lowers S Γ (.Times a b) (.Times a' (.Times b' (.FractionLiteral d d))) .real
  /-- A product of two integers, as Logos reads it. -/
  | timesOne {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) :
      Lowers S Γ (.Times a b) (.Times a' (.Times b' (.IntegerLiteral 1))) .int
  | divInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Division a b) (.Division a' b') .int
  | modInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Modulo a b) (.Modulo a' b') .int
  | remInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .int)
      (hb : Lowers S Γ b b' .int) : Lowers S Γ (.Remainder a b) (.Remainder a' b') .int
  | div {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Division a b) (.Division a' b') .prim
  | rem {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Remainder a b) (.Remainder a' b') .prim
  | mod {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Modulo a b) (.Modulo a' b') .prim
  | lt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.LessThan a b) (.LessThan a' b') .prim
  | gt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.GreaterThan a b) (.GreaterThan a' b') .prim
  | le {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.LessEquals a b) (.LessEquals a' b') .prim
  | ge {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.GreaterEquals a b) (.GreaterEquals a' b') .prim
  /-- Primitive values are equal alike in both programs. -/
  | eq {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .prim)
      (hb : Lowers S Γ b b' .prim) : Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  | not {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.Not a) (.Not a') .prim
  /-- The negation of a comparison, as Logos reads it: the opposite comparison. -/
  | notGt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.GreaterThan a b)) (.LessEquals a' b') .prim
  | notGe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.GreaterEquals a b)) (.LessThan a' b') .prim
  | notLt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.LessThan a b)) (.GreaterEquals a' b') .prim
  | notLe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.Not (.LessEquals a b)) (.GreaterThan a' b') .prim
  /-- A negation, as what is implied by true. -/
  | notTrue {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : Lowers S Γ (.Not a) a' .any) :
      Lowers S Γ (.Not a) (.Implies (.BooleanLiteral true) a') .prim
  /-- An implication, as the disjunction of the negation of its premise and its conclusion. -/
  | implOr {Γ : Id → Option (Expr × LK)} {a b na b' : Expr} (ha : Lowers S Γ (.Not a) na .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Implies a b) (.Or [na, b']) .prim
  /-- A conditional whose else branch is `true` and whose then branch is a Boolean, as the
  disjunction of the negation of its condition and its then branch. -/
  | iteOr {Γ : Id → Option (Expr × LK)} {c a nc a' : Expr} (hh : boolHead a = true)
      (hc : Lowers S Γ (.Not c) nc .any) (ha : Lowers S Γ a a' .any) :
      Lowers S Γ (.IfExpr c a (.BooleanLiteral true)) (.Or [nc, a']) .prim
  /-- The negation of an implication, as the conjunction of its premise and the negation of its
  conclusion. -/
  | notImpl {Γ : Id → Option (Expr × LK)} {a b a' nb : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ (.Not b) nb .any) : Lowers S Γ (.Not (.Implies a b)) (.And [a', nb]) .prim
  /-- An implication, as what is implied by true. -/
  | implTrue {Γ : Id → Option (Expr × LK)} {a b e' : Expr}
      (h : Lowers S Γ (.Implies a b) e' .any) :
      Lowers S Γ (.Implies a b) (.Implies (.BooleanLiteral true) e') .prim
  /-- The negation of a conjunction, as the disjunction of the negations. -/
  | notAndNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Not (.And [])) (.Or []) .prim
  | notAndCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ (.Not a) a' .any) (hr : Lowers S Γ (.Not (.And es)) (.Or es') .prim) :
      Lowers S Γ (.Not (.And (a :: es))) (.Or (a' :: es')) .prim
  | implies {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : Lowers S Γ a a' .any)
      (hb : Lowers S Γ b b' .any) : Lowers S Γ (.Implies a b) (.Implies a' b') .prim
  | andNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.And []) (.And []) .prim
  | andCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' .any) (hr : Lowers S Γ (.And es) (.And es') .prim) :
      Lowers S Γ (.And (a :: es)) (.And (a' :: es')) .prim
  /-- The second of two conjuncts, lowered under the condition that the first holds, as where
  Logos guards a call by its path. -/
  | andGuard {Γ : Id → Option (Expr × LK)} {a a' c' b b' : Expr}
      (ha : Lowers S Γ a a' .any) (hc : Lowers S Γ a c' .any) (hb : Lowers S Γ b b' .any) :
      Lowers S Γ (.And [a, b]) (.And [a', .IfExpr c' b' (.BooleanLiteral false)]) .prim
  | orNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Or []) (.Or []) .prim
  | orCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' .any) (hr : Lowers S Γ (.Or es) (.Or es') .prim) :
      Lowers S Γ (.Or (a :: es)) (.Or (a' :: es')) .prim
  | ite {Γ : Id → Option (Expr × LK)} {c c' a a' b b' : Expr} {k : LK}
      (hc : Lowers S Γ c c' .any) (ha : Lowers S Γ a a' k) (hb : Lowers S Γ b b' k) :
      Lowers S Γ (.IfExpr c a b) (.IfExpr c' a' b') k
  /-- A conditional on a variable, whose first branch is lowered where the variable is
  `true`. -/
  | iteVar {Γ : Id → Option (Expr × LK)} {x : Id} {c' a a' b b' : Expr} {k : LK}
      (hc : Lowers S Γ (.Variable x) c' .any) (ha : Lowers S (trueCtx Γ x) a a' k)
      (hb : Lowers S Γ b b' k) : Lowers S Γ (.IfExpr (.Variable x) a b) (.IfExpr c' a' b') k
  | assume {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK}
      (hp : Lowers S Γ p p' .any) (ha : Lowers S Γ a a' k) :
      Lowers S Γ (.Assume p a) (.Assume p' a') k
  /-- A universal quantifier over the integers and the Booleans: a proposition, whose body is
  one or has a primitive value. -/
  | forallQ {Γ : Id → Option (Expr × LK)} {ps ps' : List Param} {ks : List LK} {b b' : Expr}
      (hT : PrimPs S.tenv ps ps' ks)
      (hnr : S.urefs = [])
      (hb : Lowers S (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b' (propK b)) :
      Lowers S Γ (.Forall ps b) (.Forall ps' b') .any
  /-- An assumption of a proposition. -/
  | propAssume {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK}
      (hp : Lowers S Γ p p' (propK p)) (ha : Lowers S Γ a a' k) :
      Lowers S Γ (.PropAssume p a) (.PropAssume p' a') k
  /-- The negation of a proposition. -/
  | propNot {Γ : Id → Option (Expr × LK)} {a a' : Expr}
      (ha : Lowers S Γ a a' (propK a)) : Lowers S Γ (.PropNot a) (.PropNot a') .any
  /-- An implication of propositions. -/
  | propImplies {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : Lowers S Γ a a' (propK a)) (hb : Lowers S Γ b b' (propK b)) :
      Lowers S Γ (.PropImplies a b) (.PropImplies a' b') .any
  /-- An equivalence of propositions. -/
  | propEquals {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : Lowers S Γ a a' (propK a)) (hb : Lowers S Γ b b' (propK b)) :
      Lowers S Γ (.PropEquals a b) (.PropEquals a' b') .any
  /-- A conditional of propositions. -/
  | propIf {Γ : Id → Option (Expr × LK)} {c c' a a' b b' : Expr}
      (hc : Lowers S Γ c c' (propK c)) (ha : Lowers S Γ a a' (propK a))
      (hb : Lowers S Γ b b' (propK b)) :
      Lowers S Γ (.PropIf c a b) (.PropIf c' a' b') .any
  /-- Conjunctions and disjunctions of propositions. -/
  | propAndNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.PropAnd []) (.PropAnd []) .any
  | propAndCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' (propK a)) (hr : Lowers S Γ (.PropAnd es) (.PropAnd es') .any) :
      Lowers S Γ (.PropAnd (a :: es)) (.PropAnd (a' :: es')) .any
  | propOrNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.PropOr []) (.PropOr []) .any
  | propOrCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : Lowers S Γ a a' (propK a)) (hr : Lowers S Γ (.PropOr es) (.PropOr es') .any) :
      Lowers S Γ (.PropOr (a :: es)) (.PropOr (a' :: es')) .any
  | tupleNil {Γ : Id → Option (Expr × LK)} : Lowers S Γ (.Tuple []) (.Tuple []) (.tuple [])
  | tupleCons {Γ : Id → Option (Expr × LK)} {e e' : Expr} {es es' : List Expr} {k : LK}
      {ks : List LK} (he : Lowers S Γ e e' k)
      (hr : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks))
  /-- A call of a function, whatever its type arguments. -/
  | call {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {k : LK} {tps tps' : List Ty}
      {es es' : List Expr} (hf : S.funs f = some (g, ks, k))
      (hi : ∀ θ, S.finst f = some θ → TysAt S.tenv tps θ)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.FunctionInvocation f tps es) (.FunctionInvocation g tps' es') k
  /-- A call of a function of the input that is lowered to a call of a free function of the
  program of Logos that the graph answers as the function (`LSig.gfuns`), of integers and
  Booleans. -/
  | callG {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {k : LK} {tps tps' : List Ty}
      {es es' : List Expr} (hf : S.gfuns f = some (g, ks, k)) (hk : k.primLike = true)
      (hks : ks.all LK.primLike = true)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.FunctionInvocation f tps es) (.FunctionInvocation g tps' es') k
  /-- An application of a function value, of the code kind of `g`, which is a call of `g` with
  its code and the arguments. -/
  | app {Γ : Id → Option (Expr × LK)} {f f' : Expr} {g : Id} {ks : List LK} {k : LK}
      {tps' : List Ty} {es es' : List Expr} (hf : Lowers S Γ f f' (.code g))
      (hg : S.apps g = some (ks, k)) (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.Application f es) (.FunctionInvocation g tps' (f' :: es')) k
  /-- An application of a function value of the kind `.fn h n`, which is lowered to a closure
  that applies it through `h` (`mkClo`): the application of the closure to the arguments. -/
  | appFn {Γ : Id → Option (Expr × LK)} {f f' : Expr} {h : Id} {n : Nat} {ks : List LK} {k : LK}
      {es es' : List Expr} (hf : Lowers S Γ f f' (.fn h n)) (hg : S.apps h = some (ks, k))
      (hn : ks.length = n) (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.Application f es) (.Application f' es') k
  /-- The application of a lambda: its body, where its parameters are its arguments, variables
  or integers, and the variables that it captures are those of `Γ`. -/
  | beta {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {es : List Expr} {e' : Expr}
      {k : LK} (hb : Lowers S (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b e' k) :
      Lowers S Γ (.Application (.Lambda ps b) es) e' k
  /-- The application of a call of a function of the input without parameters whose body is a
  lambda: the body of the lambda, where its parameters are the arguments, variables or
  integers. -/
  | betaInl {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {ps : List Param} {b : Expr}
      {es : List Expr} {e' : Expr} {k : LK} (hf : S.inl f = some ([], .Lambda ps b))
      (h0 : S.tenv = []) (hb : Lowers S (inlineCtx Γ (param_ids ps) es) b e' k) :
      Lowers S Γ (.Application (.FunctionInvocation f tps []) es) e' k
  /-- A call of an uninterpreted function without type arguments: the call of the function that
  applications of function values of the code of its interpretation call, with that code, which
  a function of no parameters gives, and the arguments. -/
  | unint {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps' tpc : List Ty} {es es' : List Expr} (hu : S.unints f = some (c, g))
      (hg : S.apps g = some (ks, k)) (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function with type arguments, of their types at its one
  instance: the call of the function that applications of function values of the code of its
  interpretation at that instance call, with that code, which a function of no parameters gives,
  and the arguments. -/
  | unintT {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps θ tps' tpc : List Ty} {es es' : List Expr} (hu : S.unintsT f = some (θ, c, g))
      (ht : TysAt S.tenv tps θ) (hg : S.apps g = some (ks, k))
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      Lowers S Γ (.UninterpretedCall f tps es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function without type arguments whose result is refined: the
  call of `unint`, under the assumption of the refinement, lowered with `S.base` where its
  parameters are the lowered arguments and its result is the lowered call. -/
  | unintRef {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id} {ks : List LK}
      {k : LK} {tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      (hu : S.unints f = some (c, g)) (hg : S.apps g = some (ks, k))
      (hr : S.urefs.lookup f = some (xs, r, pred))
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred p' .any = true) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.Assume p' (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- A call of an uninterpreted function without type arguments whose refined result is also
  guarded by its typing: as `unintRef`, where the lowered refinement is a conjunction of the
  typing symbol of the integers or the Booleans that the result refines, applied to the call
  (whose arguments are lowered again), and of the conjuncts of the lowering of the refinement, or
  of the lowering of the refinement alone. -/
  | unintRefTyp {Γ : Id → Option (Expr × LK)} {f c g r t : Id} {xs : List Id} {ks : List LK}
      {k : LK} {tps' tpc tps2 tpc2 tpt : List Ty} {es es' es2 ps' : List Expr} {pred : Expr}
      {n : Nat}
      (hu : S.unints f = some (c, g)) (hg : S.apps g = some (ks, k)) (hkp : k.primLike = true)
      (hr : S.urefs.lookup f = some (xs, r, pred)) (ht : S.rtyp f = some t)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (ha2 : Lowers S Γ (.Tuple es) (.Tuple es2) (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred (.And ps') .any
          = true ∨
        ∃ q', ps' = [q'] ∧ lowersCheck S.base n (refCtx xs ks es' r k
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred q' .any = true) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.Assume (.And (.FunctionInvocation t tpt
            [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)] :: ps'))
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- A call of an uninterpreted function without type arguments under the assumption that the
  code of its interpretation, which a function of no parameters gives, has its typing: the call
  lowered as without it. -/
  | unintTyp {Γ : Id → Option (Expr × LK)} {f c g t : Id} {k : LK} {tpt tpc : List Ty}
      {es : List Expr} {e' : Expr} (hu : S.unints f = some (c, g)) (ht : S.utyp f = some t)
      (h : Lowers S Γ (.UninterpretedCall f [] es) e' k) :
      Lowers S Γ (.UninterpretedCall f [] es)
        (.Assume (.FunctionInvocation t tpt [.FunctionInvocation c tpc []]) e') k
  /-- A call of a function of the input that is inlined: its body, where its parameters are
  its arguments. -/
  | inline {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {es : List Expr} {e' : Expr}
      {k : LK} {ps : List Id} {body : Expr} (hf : S.inl f = some (ps, body))
      (h0 : S.tenv = []) (hl : ps.length = es.length)
      (hb : Lowers S (inlineCtx Γ ps es) body e' k) :
      Lowers S Γ (.FunctionInvocation f tps es) e' k
  /-- A call of a function of the input that is inlined at an instance: its body, where its
  parameters are its arguments and its type parameters `tparams` the types `θ` of the type
  arguments, lowered as the check `lowersCheck` lowers it at that instance. -/
  | inlineAt {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
      {e' : Expr} {k : LK} {ps tparams : List Id} {body : Expr} (n : Nat)
      (hf : S.inl f = some (ps, body)) (ht : S.inlT f = some tparams)
      (hθ : TysAt S.tenv tps θ) (hl : ps.length = es.length)
      (hb : lowersCheck (S.at (tparams.zip θ)) n (inlineCtx Γ ps es) body e' k = true) :
      Lowers S Γ (.FunctionInvocation f tps es) e' k
  /-- The selection of a component of a tuple that is constructed: the component. -/
  | tupleSel {Γ : Id → Option (Expr × LK)} {es : List Expr} {i : Int} {e e' : Expr} {k : LK}
      (hi : nthE es i = some e) (h : Lowers S Γ e e' k) :
      Lowers S Γ (.TupleSelect (.Tuple es) i) e' k
  /-- The selection of a component of a tuple of any values. -/
  | tupSel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} (he : Lowers S Γ e e' .any) :
      Lowers S Γ (.TupleSelect e i) (.TupleSelect e' i) .any
  /-- The selection of a component of a tuple of components of their kinds: the selection, of
  the kind of the component. -/
  | tupSelK {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} {ks : List LK} {k : LK}
      (he : Lowers S Γ e e' (.tuple ks)) (hk : nthK ks i = some k) :
      Lowers S Γ (.TupleSelect e i) (.TupleSelect e' i) k
  /-- A tuple of values of kinds that relate them as any values. -/
  | tupAny {Γ : Id → Option (Expr × LK)} {ks : List LK} {es es' : List Expr}
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : ks.all LK.plain = true) :
      Lowers S Γ (.Tuple es) (.Tuple es') .any
  /-- A construction, of a constructor of a sort without an invariant (`Ctors`). -/
  | adt {Γ : Id → Option (Expr × LK)} {c c' : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} (hc : S.ctors c = some c')
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.ADT c' tps' es') .any
  | isCtor {Γ : Id → Option (Expr × LK)} {e e' : Expr} {c c' : Id} (hc : S.ctors c = some c')
      (he : Lowers S Γ e e' .any) : Lowers S Γ (.IsConstructor e c) (.IsConstructor e' c') .prim
  | sel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' : Id} (hf : S.fields f = some f')
      (he : Lowers S Γ e e' .any) : Lowers S Γ (.ADTSelector e f) (.ADTSelector e' f') .any
  /-- A construction of a value of a datatype, from fields of their kinds. -/
  | adtData {Γ : Id → Option (Expr × LK)} {c c' s : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} {tps0 : List Ty} (hc : S.ctors c = some c')
      (hk : S.kinds c = some (s, tps0, ks))
      (htp : closedTys (tps.map (tyAt S.tenv)) = true ∧ erase_all (tps.map (tyAt S.tenv)) = tps0)
      (ha : Lowers S Γ (.Tuple es) (.Tuple
          es') (.tuple ks))
      (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.ADT c' tps' es') (.data s)
  /-- A construction of a constructor of a sort with an invariant, which holds of the arguments
  where the construction has a value: any value, or one of the datatype of the constructor where
  the arguments are of the kinds of its fields. -/
  | adtInv {Γ : Id → Option (Expr × LK)} {c c' p : Id} {fields : List Param} {B I J : Expr}
      {n : Nat} {ks : List LK} {k : LK} {tps tps' : List Ty} {es es' : List Expr}
      (hc : S.ctors c = some c') (hv : S.invs c = some (p, fields, B))
      (hI : instInv c p fields es n B = some I) (hi : Lowers S Γ I J .prim)
      (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∨ ∃ s tps0, k = .data s ∧ S.kinds c = some (s, tps0, ks) ∧
        closedTys (tps.map (tyAt S.tenv)) = true ∧ erase_all (tps.map (tyAt S.tenv)) = tps0)
      (hp : ks.all LK.plain = true) :
      Lowers S Γ (.ADT c tps es) (.Assume J (.ADT c' tps' es')) k
  /-- A selection of a field of a value of a datatype, of the kind of the field. -/
  | selData {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' s : Id} {k : LK}
      (hf : S.fields f = some f') (hk : S.fieldKinds f = some (s, k)) (hp : k.plain = true)
      (he : Lowers S Γ e e' (.data s)) : Lowers S Γ (.ADTSelector e f) (.ADTSelector e' f') k
  /-- Values of an uninterpreted sort are equal where their wrappers are. -/
  | eqWrap {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {c : Id}
      (ha : Lowers S Γ a a' (.wrap c)) (hb : Lowers S Γ b b' (.wrap c)) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- Values of a datatype whose equality is kept are equal where what they are lowered to
  are. -/
  | eqData {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {s : Id}
      (hs : S.eqSorts s = true) (ha : Lowers S Γ a a' (.data s))
      (hb : Lowers S Γ b b' (.data s)) : Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- The membership of an element in a set, of elements of a kind of `EK`. -/
  | member {Γ : Id → Option (Expr × LK)} {a a' t t' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' e.lk) (ht : Lowers S Γ t t' (.set e)) :
      Lowers S Γ (.ElementOfSet a t) (.ElementOfSet a' t') .prim
  /-- The membership of an element in a set that is lowered member by member. -/
  | memberM {Γ : Id → Option (Expr × LK)} {a a' t t' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' e.lk) (ht : Lowers S Γ t t' (.mset e)) :
      Lowers S Γ (.ElementOfSet a t) (.ElementOfSet a' t') .prim
  /-- The inclusion of a set in another, of sets related member by member. -/
  | subsetM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SubsetOf a b) (.SubsetOf a' b') .prim
  /-- The equality of sets related member by member. -/
  | eqSetM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- The equality of maps related member by member, of keys and values of kinds whose equality
  the lowering keeps. -/
  | eqMapM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {kk w : EK}
      (hk : kk.ok S.eqSorts = true) (hw : w.ok S.eqSorts = true)
      (ha : Lowers S Γ a a' (.mmap kk w)) (hb : Lowers S Γ b b' (.mmap kk w)) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- The equality of values of a kind whose equality the lowering keeps (`eqLK`), composite
  kinds such as tuples included. -/
  | eqKept {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {k : LK}
      (hk : eqLK S.eqSorts k = true) (ha : Lowers S Γ a a' k) (hb : Lowers S Γ b b' k) :
      Lowers S Γ (.Equals a b) (.Equals a' b') .prim
  /-- A set that is built of elements (`flat`) is lowered to a finite set of what they are
  lowered to, in any order, with or without repetitions: member by member. -/
  | foldSet {Γ : Id → Option (Expr × LK)} {t t' : Expr} {es es1' es' : List Expr}
      {e : EK} {T : Ty} (hok : e.ok S.eqSorts = true) (hf : flat t = some es)
      (hT : flatTy t = some T) (hTo : e.StoredOk T)
      (h : Lowers S Γ (.Tuple es) (.Tuple es1') (.tuple (es.map fun _ => e.lk)))
      (hf' : flat t' = some es')
      (h1 : ∀ x ∈ es', x ∈ es1') (h2 : ∀ x ∈ es1', x ∈ es') :
      Lowers S Γ t t' (.mset e)
  /-- The empty set with one more element is lowered to the set of that element. -/
  | addEmpty {Γ : Id → Option (Expr × LK)} {a a' : Expr} {T T' : Ty} {e : EK}
      (hok : e.ok S.eqSorts = true) (hT : e.StoredOk T) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd (.FiniteSet [] T) a) (.FiniteSet [a'] T') (.set e)
  /-- A set with one more element, of elements of a kind of `EK`. -/
  | setAdd {Γ : Id → Option (Expr × LK)} {t t' a a' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ht : Lowers S Γ t t' (.set e)) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd t a) (.SetAdd t' a') (.set e)
  /-- The union of two sets of elements of a kind of `EK`. -/
  | setUnion {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetUnion a b) (.SetUnion a' b') (.set e)
  /-- The intersection of two sets of elements of a kind of `EK`. -/
  | setInter {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetIntersection a b) (.SetIntersection a' b') (.set e)
  /-- The difference of two sets of elements of a kind of `EK`. -/
  | setDiff {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.set e)) (hb : Lowers S Γ b b' (.set e)) :
      Lowers S Γ (.SetDifference a b) (.SetDifference a' b') (.set e)
  /-- A set with one more element, of a kind of sets that are related member by member. -/
  | setAddM {Γ : Id → Option (Expr × LK)} {t t' a a' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ht : Lowers S Γ t t' (.mset e)) (ha : Lowers S Γ a a' e.lk) :
      Lowers S Γ (.SetAdd t a) (.SetAdd t' a') (.mset e)
  /-- The union of two sets that are related member by member. -/
  | setUnionM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetUnion a b) (.SetUnion a' b') (.mset e)
  /-- The intersection of two sets that are related member by member. -/
  | setInterM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetIntersection a b) (.SetIntersection a' b') (.mset e)
  /-- The difference of two sets that are related member by member. -/
  | setDiffM {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {e : EK}
      (hok : e.ok S.eqSorts = true) (ha : Lowers S Γ a a' (.mset e))
      (hb : Lowers S Γ b b' (.mset e)) :
      Lowers S Γ (.SetDifference a b) (.SetDifference a' b') (.mset e)
  /-- The set of elements of a kind of `EK`, of a type of elements of their type where they are
  primitive. -/
  | finiteSet {Γ : Id → Option (Expr × LK)} {es es' : List Expr} {T T' : Ty} {e : EK}
      (hok : e.ok S.eqSorts = true) (hT : e.StoredOk T)
      (h : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple (es.map fun _ => e.lk))) :
      Lowers S Γ (.FiniteSet es T) (.FiniteSet es' T') (.set e)
  /-- The value of a key in a map, of keys and values of kinds of `EK`. -/
  | mapApply {Γ : Id → Option (Expr × LK)} {m m' x x' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.map kk w)) (hx : Lowers S Γ x x' kk.lk) :
      Lowers S Γ (.MapApply m x) (.MapApply m' x') w.lk
  /-- A map with the value of a key updated, of keys and values of kinds of `EK`. -/
  | mapUpdated {Γ : Id → Option (Expr × LK)} {m m' x x' y y' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.map kk w))
      (hx : Lowers S Γ x x' kk.lk) (hy : Lowers S Γ y y' w.lk) :
      Lowers S Γ (.MapUpdated m x y) (.MapUpdated m' x' y') (.map kk w)
  /-- The value of a key in a map lowered member by member (`.mmap`): a
  lookup finds the first entry of an equal key, and the entries of equal keys keep their order. -/
  | mapApplyM {Γ : Id → Option (Expr × LK)} {m m' x x' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.mmap kk w))
      (hx : Lowers S Γ x x' kk.lk) :
      Lowers S Γ (.MapApply m x) (.MapApply m' x') w.lk
  /-- A map lowered member by member with the value of a key updated. -/
  | mapUpdatedM {Γ : Id → Option (Expr × LK)} {m m' x x' y y' : Expr} {kk w : EK}
      (hok : kk.ok S.eqSorts = true) (hm : Lowers S Γ m m' (.mmap kk w))
      (hx : Lowers S Γ x x' kk.lk) (hy : Lowers S Γ y y' w.lk) :
      Lowers S Γ (.MapUpdated m x y) (.MapUpdated m' x' y') (.mmap kk w)
  /-- A merge of maps, lowered to a call of a function that evaluates to the merge of its
  arguments (`MergeOk`). -/
  | mapMerge {Γ : Id → Option (Expr × LK)} {t t' a a' b b' : Expr} {kk w : EK} {g : Id}
      {tps : List Ty} (hg : S.merges g kk = true) (hkk : kk.key = true) (hw : w.key = true)
      (ht : Lowers S Γ t t' (.set kk)) (ha : Lowers S Γ a a' (.map kk w))
      (hb : Lowers S Γ b b' (.map kk w)) :
      Lowers S Γ (.MapMerge t a b) (.FunctionInvocation g tps [t', a', b']) (.map kk w)
  /-- A merge of maps lowered member by member, lowered to a call of a function that evaluates to
  the merge of its arguments (`MergeOk`): the entries of each class of keys keep their order. -/
  | mapMergeM {Γ : Id → Option (Expr × LK)} {t t' a a' b b' : Expr} {kk w : EK} {g : Id}
      {tps : List Ty} (hg : S.merges g kk = true) (hkk : kk.key = true) (hw : w.key = true)
      (ht : Lowers S Γ t t' (.set kk)) (ha : Lowers S Γ a a' (.mmap kk w))
      (hb : Lowers S Γ b b' (.mmap kk w)) :
      Lowers S Γ (.MapMerge t a b) (.FunctionInvocation g tps [t', a', b']) (.mmap kk w)
  /-- A constant map, lowered to a call of a function that evaluates to the constant map of its
  argument (`ConstOk`), which Logos reads where it doesn't read constant arrays. -/
  | constMap {Γ : Id → Option (Expr × LK)} {d d' : Expr} {K V : Ty} {kk w : EK} {g : Id}
      {tps : List Ty} (hg : S.consts g = true) (hK : kk.StoredOk K) (hV : w.StoredOk V)
      (hd : Lowers S Γ d d' w.lk) :
      Lowers S Γ (.FiniteMap [] d K V) (.FunctionInvocation g tps [d']) (.map kk w)
  /-- A non-empty finite map, updating a finite map prefix with each key-value pair
  left-to-right (matching `eval_map_entries`). -/
  | finiteMapCons {Γ : Id → Option (Expr × LK)} {ps : List ExprPair} {d x y m' x' y' : Expr}
      {K V : Ty} {kk w : EK} (hok : kk.ok S.eqSorts = true)
      (hm : Lowers S Γ (.FiniteMap ps d K V) m' (.map kk w))
      (hx : Lowers S Γ x x' kk.lk) (hy : Lowers S Γ y y' w.lk) :
      Lowers S Γ (.FiniteMap (ps ++ [.ExprPair x y]) d K V) (.MapUpdated m' x' y') (.map kk w)
  /-- A floating-point literal, lowered to the bit-vector of its bits, as Logos reads
  floating-point numbers (`Inox/Opaque.lean`). -/
  | fpLit {Γ : Id → Option (Expr × LK)} {e s x : Int}
      (h : 0 < e + s ∧ 0 ≤ fp_canonical e s x ∧ fp_canonical e s x < 2 ^ (e + s).toNat) :
      Lowers S Γ (.FPLiteral e s x) (.BVLiteral false (e + s) (fp_canonical e s x)) (.fp e s)
  /-- A rounding mode, lowered to the bit-vector of its code. -/
  | rmLit {Γ : Id → Option (Expr × LK)} (m : RoundingMode) :
      Lowers S Γ (rmExpr m) (.BVLiteral false 3 (rmCode m)) .rm
  /-- A comparison of floating-point numbers, lowered to a call of a function that evaluates to
  it on the bits of its arguments (`FpOk`). -/
  | fpCmp {Γ : Id → Option (Expr × LK)} {c : FpCmp} {e s : Int} {g : Id} {tps : List Ty}
      {a a' b b' : Expr} (hg : S.fps g = some (.cmp c e s)) (ha : Lowers S Γ a a' (.fp e s))
      (hb : Lowers S Γ b b' (.fp e s)) :
      Lowers S Γ (c.expr a b) (.FunctionInvocation g tps [a', b']) .bool
  /-- A test of a class of floating-point numbers, lowered to a call of a function that evaluates
  to it on the bits of its argument (`FpOk`). -/
  | fpCls {Γ : Id → Option (Expr × LK)} {c : FPClass} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.cls c e s)) (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (fpClassExpr c a) (.FunctionInvocation g tps [a']) .bool
  /-- An operation without a rounding mode on a floating-point number, lowered to a call of a
  function that evaluates to it on the bits of its argument (`FpOk`). -/
  | fpUn {Γ : Id → Option (Expr × LK)} {u : FpU} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.un u e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (u.expr a) (.FunctionInvocation g tps [a']) (.fp e s)
  /-- An operation without a rounding mode on two floating-point numbers, lowered to a call of a
  function that evaluates to it on the bits of its arguments (`FpOk`). -/
  | fpBin {Γ : Id → Option (Expr × LK)} {o : FpB} {e s : Int} {g : Id} {tps : List Ty}
      {a a' b b' : Expr} (hg : S.fps g = some (.bin o e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : Lowers S Γ a a' (.fp e s)) (hb : Lowers S Γ b b' (.fp e s)) :
      Lowers S Γ (o.expr a b) (.FunctionInvocation g tps [a', b']) (.fp e s)
  /-- An operation with a rounding mode on a floating-point number, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its argument
  (`FpOk`). -/
  | fpRUn {Γ : Id → Option (Expr × LK)} {u : FpRU} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.run u e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (u.expr r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- An operation with a rounding mode on two floating-point numbers, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its arguments
  (`FpOk`). -/
  | fpRBin {Γ : Id → Option (Expr × LK)} {o : FpRB} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' b b' : Expr} (hg : S.fps g = some (.rbin o e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s))
      (hb : Lowers S Γ b b' (.fp e s)) :
      Lowers S Γ (o.expr r a b) (.FunctionInvocation g tps [r', a', b']) (.fp e s)
  /-- A fused multiplication and addition of floating-point numbers, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its arguments
  (`FpOk`). -/
  | fpFma {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' b b' c c' : Expr} (hg : S.fps g = some (.fma e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s))
      (hb : Lowers S Γ b b' (.fp e s)) (hc : Lowers S Γ c c' (.fp e s)) :
      Lowers S Γ (.FPFMA r a b c) (.FunctionInvocation g tps [r', a', b', c']) (.fp e s)
  /-- A conversion of a floating-point number to another format, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the bits of its argument (`FpOk`). -/
  | fpCast {Γ : Id → Option (Expr × LK)} {e s e2 s2 : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.cast e s e2 s2)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e2 s2)) :
      Lowers S Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- A conversion of a bit-vector to a floating-point number, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the bits of its argument (`FpOk`). -/
  | fpOfBv {Γ : Id → Option (Expr × LK)} {sg : Bool} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.ofBv sg w e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.bv sg w)) :
      Lowers S Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- A conversion of a real number to a floating-point number, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the real number (`FpOk`). -/
  | fpOfReal {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.ofReal e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' .real) :
      Lowers S Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- The floating-point number of bits, lowered to a call of a function that evaluates to it on
  the bits (`FpOk`). -/
  | fpFromBits {Γ : Id → Option (Expr × LK)} {sg : Bool} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.fromBits e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : Lowers S Γ a a' (.bv sg (e + s))) :
      Lowers S Γ (.FPFromBinary e s a) (.FunctionInvocation g tps [a']) (.fp e s)
  /-- The real number of a floating-point number, lowered to a call of a function that evaluates
  to it on its bits (`FpOk`). -/
  | fpToReal {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty} {a a' : Expr}
      (hg : S.fps g = some (.toReal e s)) (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (.FPToReal a) (.FunctionInvocation g tps [a']) .real
  /-- A conversion of a floating-point number to an unsigned bit-vector, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its argument
  (`FpOk`). -/
  | fpToBvU {Γ : Id → Option (Expr × LK)} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.toBv false w e s)) (hes : 1 ≤ e ∧ 2 ≤ s ∧ 0 < w)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (.FPToBV w false r a) (.FunctionInvocation g tps [r', a']) (.bv false w)
  /-- A conversion of a floating-point number to a signed bit-vector, lowered to the signed
  bit-vector of a call of a function that evaluates to its bits on the code of the rounding mode
  and the bits of its argument (`FpOk`). -/
  | fpToBvS {Γ : Id → Option (Expr × LK)} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.toBv true w e s)) (hes : 1 ≤ e ∧ 2 ≤ s ∧ 0 < w)
      (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s)) :
      Lowers S Γ (.FPToBV w true r a)
        (.BVUnsignedToSigned (.FunctionInvocation g tps [r', a'])) (.bv true w)
  /-- A conversion of a floating-point number to a bit-vector, lowered as Inox prints it, guarded
  by its saturation (`fpToBvEnc`), which agrees with it where the integers of `s` bits are numbers
  of the format (`Inox/Lowered/FpToInt.lean`). -/
  | fpToBvEnc {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool} {r a a' e' : Expr} {k : LK}
      (hes : 1 ≤ e ∧ 2 ≤ s ∧ s - 1 ≤ fp_bias e ∧ 1 ≤ w) (ha : Lowers S Γ a a' (.fp e s))
      (h : Lowers S Γ (fpToBvEnc w sg e s r a) e' k) :
      Lowers S Γ (.FPToBV w sg r a) e' k
  /-- A lambda whose closures the query names by the constant `c`, read as a call of a function
without parameters: its value applies the code of the lambda's closures through `h` (`mkClo`).
Each variable of primitive values that it captures is lowered to the call of a constant, whose
value doesn't depend on the environment, or, for the integer variables of `S.lamArgs c`, to its
lowering in `Γ`, which the call takes as its argument: a variable of the query in the query, and
an expression of the parameters of a function in its body. -/
  | lam {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {c h : Id} {n : Nat}
      {caps : List (Id × Id)} {tps : List Ty} (hl : S.lams c = some (ps, b, h, n, caps))
      (hcap : ∀ p ∈ caps, ∃ k, Γ p.1 = some (.FunctionInvocation p.2 [] [], k) ∧
        (k = .int ∨ k = .prim ∨ k = .bool))
      (hfree : ∀ p ∈ caps, occurs_free p.1 (.Lambda ps b) = true)
      {args : List Expr} (hvar : List.Forall₂ (fun p a => Γ p.1 = some (a, .int)) (S.lamArgs c) args)
      (hfreeA : ∀ p ∈ S.lamArgs c, occurs_free p.1 (.Lambda ps b) = true) :
      Lowers S Γ (.Lambda ps b) (.FunctionInvocation c tps args) (.fn h n)
  /-- A lambda whose closures' codes the query names by the constant `c`: the call of `c` on the
lowerings in `Γ` of the variables of integers (and of codes, where `S.lamFn c` says so) that the
lambda captures (`S.lamArgs c`) is the code of the closure, which the dispatcher `h` applies. -/
  | lamC {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {c h : Id}
      (hl : S.lamsC c = some (ps, b, h))
      {args : List Expr} (hvar : List.Forall₂ (fun p a => S.lamFn c p.1 = none ∧
        Γ p.1 = some (a, .int) ∨ ∃ g, S.lamFn c p.1 = some g ∧ Γ p.1 = some (a, .code g))
        (S.lamArgs c) args)
      (hfreeA : ∀ p ∈ S.lamArgs c, occurs_free p.1 (.Lambda ps b) = true) :
      Lowers S Γ (.Lambda ps b) (.FunctionInvocation c [] args) (.code h)

/-- The variables of the body of a function: its parameters `params`, which are the parameters
`params'` of the function that it is lowered to, of the kinds `ks`. -/
def paramEntry (y : Id) : LK → Expr × LK
  | .sbv w => (.BVUnsignedToSigned (.Variable y), .bv true w)
  | k => (.Variable y, k)

/-- The context of the parameters `params` of a function, whose values are those of `params'` of
the kinds `ks`, where a signed bit-vector is the signed view of its unsigned bits. -/
def paramsCtx (params params' : List Id) (ks : List LK) : Id → Option (Expr × LK) :=
  fun x => ((params.zip (params'.zip ks)).lookup x).map fun p => paramEntry p.1 p.2

/-- The functions of `S` are those of `Ps`, whose type parameters the relation ignores, and
their bodies are lowered to those of their functions in `P`, without type parameters, whose
parameters are distinct. -/
def Funs (Ps P : Program) (S : LSig) : Prop :=
  ∀ f g ks k, S.funs f = some (g, ks, k) → ∃ tparams params params' body body',
    FunIn f tparams params body Ps ∧ FunIn g [] params' body' P ∧ params'.Nodup ∧
      params.length = ks.length ∧ params'.length = ks.length ∧
      Lowers (S.scope f tparams) (paramsCtx params params' ks) body body' k

/-- The program has the constructor `c`, with the fields `fs`, of a sort without an
invariant. -/
def CtorOf (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs ss _ _ _ => ∃ s tps eq, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tps none eq)

/-- The program has the constructor `c`, with the fields `fs`. -/
def CtorIn (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs _ _ _ _ => ∃ s, lookup_ctor cs c = .Ok (.Constructor c s fs)

/-- The names of the fields. -/
def fieldNames : List Param → List Id
  | [] => []
  | .Param f _ :: fs => f :: fieldNames fs

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def FieldsOk (F : Id → Option Id) : List Id → List Id → Prop
  | [], [] => True
  | f :: fs, f' :: fs' => F f = some f' ∧ FieldsOk F fs fs'
  | _, _ => False

/-- The fields `fs` are of the datatype `s` and of the kinds `ks` in `F`, position by
position. -/
def FieldKinds (F : Id → Option (Id × LK)) (s : Id) : List Param → List LK → Prop
  | [], [] => True
  | .Param f _ :: fs, k :: ks => F f = some (s, k) ∧ FieldKinds F s fs ks
  | _, _ => False

/-- The constructors of `S` are those of `Ps`, and their constructors in `P` are of sorts
without invariants, with the fields of `S` at the same positions. The constructors and the
fields of `S` are distinct, as their names in `P` are. The constructors of `S.kinds` are those
of `Ps` too, whose fields are of the kinds of `S.fieldKinds`, and the invariants of `S.invs` are
those of the sorts of their constructors in `Ps`. -/
structure Ctors (Ps P : Program) (S : LSig) : Prop where
  ctor : ∀ c c', S.ctors c = some c' → ∃ fs fs', CtorIn c fs Ps ∧ CtorOf c' fs' P ∧
    FieldsOk S.fields (fieldNames fs) (fieldNames fs')
  ctorInj : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d
  fieldInj : ∀ f g f', S.fields f = some f' → S.fields g = some f' → f = g
  kinds : ∀ c s tps ks, S.kinds c = some (s, tps, ks) →
    ∃ fs, CtorIn c fs Ps ∧ FieldKinds S.fieldKinds s fs ks
  inv : ∀ c p fs B, S.invs c = some (p, fs, B) → ∃ fns cs ss is eqm ft c0 s s0 tps eq inv tparams,
    Ps = .Program fns cs ss is eqm ft ∧ lookup_ctor cs c = .Ok (.Constructor c0 s fs) ∧
      lookup_sort ss s = .Ok (.Sort s0 tps (some inv) eq) ∧ FunIn inv tparams [p] B Ps
  /-- the sorts of `P` have no equalities of their own, as those of Logos don't -/
  noEq : ∀ c, sort_equality P c = none
  /-- the fields of the datatypes of `eqSorts` are of the kinds of `eqKind` -/
  eqKinds : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → S.eqSorts s = true →
    ks.all (eqKind S.eqSorts) = true := by intros; simp_all
  /-- where the equality of a datatype is kept, the sorts of the input have no equalities of
  their own -/
  eqSrc : ∀ s, S.eqSorts s = true → ∀ c, sort_equality Ps c = none := by intros; simp_all

end Inox.Lowered
