/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Fold
public import Inox.Lowered.Kinds
public import Inox.Lowered.Shape
public import Inox.Lowered.Known
public import Inox.Lowered.SubstA
public import Inox.FLocal
public import Inox.Lowered.FuelFree
public import Inox.Levels
public import Inox.ArgVals
public import Inox.HeadEval
public import Inox.Joined.FreeVars
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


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
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (ko : LK := .any) : Bool :=
  (match binOf e, binOf e' with
    | some (o, a, b), some (o', a', b') =>
      decide (o = o') && rec Γ a a' ko && rec Γ b b' ko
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
    | some (o, a), some (o', a') => decide (o = o') && rec Γ a a' ko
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

/-- The unsigned bits and the width of the signed bit-vector whose integer `e'` is (`signedInt`). -/
def signedIntOf : Expr → Option (Expr × Int)
  | .IfExpr (.LessThan (.BVUnsignedToSigned a') (.BVUnsignedToSigned (.BVLiteral false w z)))
      (.Minus (.BVToInt a1) (.IntegerLiteral p)) (.BVToInt a2) =>
    if z == 0 && p == 2 ^ w.toNat && exprEq 1000 a' a1 && exprEq 1000 a' a2 then some (a', w)
    else none
  | _ => none

theorem signedIntOf_spec {e a' : Expr} {w : Int} (h : signedIntOf e = some (a', w)) :
    e = signedInt a' w := by
  unfold signedIntOf at h
  split at h
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := hc
      obtain rfl := exprEq_eq _ _ _ h1
      obtain rfl := exprEq_eq _ _ _ h2
      rfl
    · cases h
  · cases h

/-- The rule of the integer of a signed bit-vector (`signedInt`), where `rec` is the check of the
operand. -/
def bvIntArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  match e with
  | .BVToInt a => Sub .int k && match signedIntOf e' with
    | some (a', w) => rec Γ a (.BVUnsignedToSigned a') (.bv true w)
    | none => false
  | _ => false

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

/-- The characters of a string are those of SMT-LIB, of codes below `196608`. -/
def strBounded (cs : List Int) : Bool := cs.all fun c => decide (0 ≤ c ∧ c < 196608)

/-- Whether the string `e` of the input is lowered to `e'` with values of characters of SMT-LIB
(`LK.str`): a literal of such characters, a concatenation of such strings or a substring of one,
with the check `rec` of their operands. -/
def strArm (rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) : LK → Bool
  | .str => match e, e' with
    | .StringLiteral cs, .StringLiteral cs' => cs == cs' && strBounded cs
    | .StringConcat a b, .StringConcat a' b' =>
      rec Γ a a' .str && ((match b' with
        | .StringConcat b'' (.StringLiteral z) => z.isEmpty && rec Γ b b'' .str
        | _ => false) || rec Γ b b' .str)
    | .SubString a b c, .SubString a' b' c' =>
      rec Γ a a' .str && rec Γ b b' .int && rec Γ c c' .int
    | _, _ => false
  | _ => false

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
        decide (1 ≤ es ∧ 2 ≤ ss ∧ ss - 1 ≤ fp_bias es ∧ 1 ≤ w) && (!S.isPartial || rmLit r) &&
          rec Γ a a' (.fp es ss) && rec Γ (fpToBvEnc w sg es ss r a) e' k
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

/-- The lowering `a` in `Γ` of the variable of `p` that the lambda of the constant `c` of `lams`
captures, of its kind `lamKind`. -/
def CapArg (S : LSig) (c : Id) (Γ : Id → Option (Expr × LK)) (p : Id × Id) (a : Expr) : Prop :=
  ∃ a0 k, Γ p.1 = some (a0, k) ∧ capAt a0 k (S.lamKind c p.1) = some a

/-- Whether `es` are the lowerings in `Γ` of the captures `ps` of the lambda named by `c`
(`CapArg`). -/
def capsEq (S : LSig) (c : Id) (Γ : Id → Option (Expr × LK)) :
    List Expr → List (Id × Id) → Bool
  | [], [] => true
  | e :: es, p :: ps => (match Γ p.1 with
      | some (a, k) => (capAt a k (S.lamKind c p.1)).any (exprEq 10000 e)
      | none => false) && capsEq S c Γ es ps
  | _, _ => false

theorem capsEq_spec {S : LSig} {c : Id} {Γ : Id → Option (Expr × LK)} :
    ∀ {es : List Expr} {ps : List (Id × Id)}, capsEq S c Γ es ps = true →
      List.Forall₂ (CapArg S c Γ) ps es
  | [], [], _ => .nil
  | e :: es, p :: ps, h => by
    simp only [capsEq, Bool.and_eq_true] at h
    refine .cons ?_ (capsEq_spec h.2)
    have h1 := h.1
    split at h1
    · next a k hΓ =>
      obtain ⟨a', ha, h1⟩ := (Option.any_eq_true _ _).mp h1
      rw [exprEq_eq _ _ _ h1]; exact ⟨a, k, hΓ, ha⟩
    · cases h1
  | [], _ :: _, h => by simp [capsEq] at h
  | _ :: _, [], h => by simp [capsEq] at h

/-- The kind that a set or a map of the input that is lowered at the kind `k` is checked at: `k`
where it is a kind of sets or maps, or else the one that is apparent of `e`. -/
def collKind (S : LSig) (Γ : Id → Option (Expr × LK)) (k : LK) (e : Expr) : Option LK :=
  match k with
  | .mset _ _ | .mmap _ _ _ _ => some k
  | _ => (kindOf S Γ e).map LK.weak

mutual
/-- The kind apparent of one of two expressions, of tuples that of their components. -/
def pairKind (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .Tuple as, .Tuple bs => (pairKinds S Γ as bs).map .tuple
  | a, b => (kindOf S Γ a).orElse fun _ => kindOf S Γ b
/-- `pairKind` of each pair. -/
def pairKinds (S : LSig) (Γ : Id → Option (Expr × LK)) : List Expr → List Expr → Option (List LK)
  | [], [] => some []
  | a :: as, b :: bs => match pairKind S Γ a b, pairKinds S Γ as bs with
    | some k, some ks => some (k :: ks)
    | _, _ => none
  | _, _ => none
end

/-- The kind that the operands of an equality or of an inclusion are checked at: that which is
apparent of one of them. -/
def eqKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) (a b : Expr) : Option LK :=
  (pairKind S Γ a b).map LK.weak

/-- Whether the variables `xs` of lowered lets of the arguments `es'` are distinct, one for
each, and not free in them. -/
def letsOk (xs : List Id) (es' : List Expr) : Bool :=
  decide xs.Nodup && xs.length == es'.length && xs.all fun x => !occurs_free_exprs x es'

theorem letsOk_spec {xs : List Id} {es' : List Expr} (h : letsOk xs es' = true) :
    xs.Nodup ∧ xs.length = es'.length ∧ ∀ x ∈ xs, occurs_free_exprs x es' = false := by
  simp only [letsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The check `chk` of the invariant of the constructor `c`, of the variables `xs` of the kinds
`ks`, lowered to `J`. -/
def invLetChk (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool) (c : Id)
    (xs : List Id) (ks : List LK) (J : Expr) : Bool :=
  match S.invs c with
  | some (p, fields, B) => match instInv c p fields (xs.map .Variable) 1000 B with
    | some I => S.plainFields fields && chk (varsCtx xs ks) I J .prim
    | none => false
  | none => false

theorem invLetChk_spec {S : LSig} {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {c : Id} {xs : List Id} {ks : List LK} {J : Expr} (h : invLetChk S chk c xs ks J = true) :
    ∃ p fields B I, S.invs c = some (p, fields, B) ∧ S.plainFields fields = true ∧
      instInv c p fields (xs.map .Variable) 1000 B = some I ∧ chk (varsCtx xs ks) I J .prim = true := by
  unfold invLetChk at h
  split at h
  · next p fields B hv =>
    split at h
    · next I hI =>
      simp only [Bool.and_eq_true] at h
      exact ⟨p, fields, B, I, hv, h.1, hI, h.2⟩
    · cases h
  · cases h

/-- The check of the invariant of the constructor `c` at the type arguments `tps`, lowered to
`J`, as a call of the function of the invariant on the value, which is lowered to the construction
of `c'` at `tps'` of the variables `xs`, of the kind `k` (`adtInvCall`): with `chk`, or with `chkB`
where the signature checks these calls apart (`LSig.invSep`, `adtInvCallB`). The variable of the
value is named `c`. -/
def invCallChk (S : LSig) (chk chkB : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool) (c : Id)
    (tps : List Ty) (c' : Id) (tps' : List Ty) (xs : List Id) (k : LK) (J : Expr) : Bool :=
  match S.invFn c with
  | some f => (if S.invSep then chkB else chk)
      (bindCtx (fun _ => none) c (some (.ADT c' tps' (xs.map .Variable), k)))
      (.FunctionInvocation f tps [.Variable c]) J .prim
  | none => false

theorem invCallChk_spec {S : LSig} {chk chkB : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {c : Id} {tps : List Ty} {c' : Id} {tps' : List Ty} {xs : List Id} {k : LK} {J : Expr}
    (h : invCallChk S chk chkB c tps c' tps' xs k J = true) :
    ∃ f, S.invFn c = some f ∧
      (S.invSep = false ∧ chk (bindCtx (fun _ => none) c (some (.ADT c' tps' (xs.map .Variable), k)))
        (.FunctionInvocation f tps [.Variable c]) J .prim = true ∨
      S.invSep = true ∧ chkB (bindCtx (fun _ => none) c (some (.ADT c' tps' (xs.map .Variable), k)))
        (.FunctionInvocation f tps [.Variable c]) J .prim = true) := by
  unfold invCallChk at h
  split at h
  · next f hf =>
    refine ⟨f, hf, ?_⟩
    cases hs : S.invSep
    · simp only [hs] at h; exact .inl ⟨rfl, h⟩
    · simp only [hs] at h; exact .inr ⟨rfl, h⟩
  · cases h

/-- The assumption `J` of a construction of the constructor `c`, whose invariant gives a proposition,
lowered to the construction of `c'` at `tps'` of `vs` (`adtInvProp`): the call of the predicate of
the query that the invariant is lowered to (`LSig.invPred`) on that construction. -/
def invPropChk (S : LSig) (c c' : Id) (tps' : List Ty) (vs : List Expr) (k : LK) (J : Expr) : Bool :=
  match S.invFn c, S.invPred c with
  | some _, some (g, kp) => Sub k kp && exprEq 1000 J (.FunctionInvocation g [] [.ADT c' tps' vs])
  | _, _ => false

theorem invPropChk_spec {S : LSig} {c c' : Id} {tps' : List Ty} {vs : List Expr} {k : LK} {J : Expr}
    (h : invPropChk S c c' tps' vs k J = true) :
    ∃ f g kp, S.invFn c = some f ∧ S.invPred c = some (g, kp) ∧ Sub k kp = true ∧
      J = .FunctionInvocation g [] [.ADT c' tps' vs] := by
  unfold invPropChk at h
  split at h
  · next f g kp hf hg =>
    simp only [Bool.and_eq_true] at h
    exact ⟨f, g, kp, hf, hg, h.1, exprEq_eq _ _ _ h.2⟩
  · cases h

/-- The check of a construction with an invariant that is lowered to lets of its arguments
(`adtInvLet`, `adtInvCall`), with the checks `chk` of expressions and `args` of the arguments. -/
def adtInvLetArm (S : LSig) (chk chkB : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (args : List Expr → List Expr → List LK → Bool) (k : LK) (c : Id) (tps : List Ty)
    (es : List Expr) (e' : Expr) : Bool :=
  let u := unlets e'
  let chkI (ks : List LK) (J : Expr) : Bool := invLetChk S chk c u.1 ks J
  match u.2.2 with
  | .Assume J (.ADT c' tps' vs) =>
    S.ctorAtB c tps c' && varsEq vs u.1 && letsOk u.1 u.2.1 &&
      ((match S.kindsAt c tps with
        | some (s, ks) => Sub (.data s) k && args es u.2.1 ks && u.1.length == ks.length &&
          (chkI ks J || invCallChk S chk chkB c tps c' tps' u.1 (.data s) J)
        | none => false) ||
        (Sub .any k && args es u.2.1 (es.map fun _ => .any) && u.1.length == es.length &&
          (chkI (es.map fun _ => .any) J || invCallChk S chk chkB c tps c' tps' u.1 .any J)))
  | .PropAssume J (.ADT c' tps' vs) =>
    S.propAsm && !S.invSep && S.ctorAtB c tps c' && varsEq vs u.1 &&
      letsOk u.1 u.2.1 &&
      ((match S.kindsAt c tps with
        | some (s, ks) => Sub (.data s) k && invPropChk S c c' tps' vs (.data s) J &&
          args es u.2.1 ks && u.1.length == ks.length
        | none => false) ||
        (Sub .any k && invPropChk S c c' tps' vs .any J && args es u.2.1 (es.map fun _ => .any) &&
          u.1.length == es.length))
  | _ => false

/-- The check of a finite map that is lowered to lets of its keys, values and default
(`finiteMapLet`), with the check `chk` of expressions and `args` of the lowered values. -/
def mapLetArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (args : List Expr → List Expr → List LK → Bool) (k : LK)
    (ps : List ExprPair) (d : Expr) (K V : Ty) (e' : Expr) : Bool :=
  let u := unlets e'
  match collKind S Γ k (.FiniteMap ps d K V), u.1.reverse with
  | some (.mmap _ _ kk w), z :: rws =>
    let ks := pairKs kk w ps ++ [w]
    let kf := fun x => ((((pairKeys ps).zip (evens u.2.1)).find? fun q => exprEq 1000 q.1 x).map
      Prod.snd).getD x
    letsOk u.1 u.2.1 && rws.length == 2 * ps.length && elK S.eqSorts kk &&
      args (pairArgs ps ++ [d]) u.2.1 ks &&
      (pairKeys ps).all (fun x => chk Γ x (kf x) kk) &&
      chk (varsCtx u.1 ks) (.FiniteMap (pairVars rws.reverse) (.Variable z) K V) u.2.2 k
  | _, _ => false

/-- The check of a set of elements that is lowered to lets of its elements (`setLet`), with
the check `chk` of expressions and `args` of the lowered elements. -/
def setLetArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (args : List Expr → List Expr → List LK → Bool) (k : LK)
    (t e' : Expr) : Bool :=
  let u := unlets e'
  match setArgs t, collKind S Γ k t with
  | some es, some (.mset _ el) =>
    let ks := es.map fun _ => el
    let ef := fun x => ((((es.zip u.2.1).find? fun q => exprEq 1000 q.1 x).map Prod.snd).getD x)
    letsOk u.1 u.2.1 && u.1.length == es.length && S.insOk el && args es u.2.1 ks &&
      es.all (fun x => chk Γ x (ef x) el) &&
      chk (varsCtx u.1 ks) (setFillR t u.1.reverse) u.2.2 k
  | _, _ => false

/-- The refinement in `q`, the predicate that the lowering of a call with a refinement assumes: `q`
itself where the parameters have no refinement (`g` is `none`), and otherwise what `q` says where
the typing symbols of the parameters hold of the lowered arguments `es`. -/
def underGuard (g : Option (List (Option Id))) (es : List Expr) (q : Expr) : Option Expr :=
  match g, q with
  | none, q => some q
  | some ts, .Implies a p => if exprEq 1000 a (andE (guardCalls ts es)) then some p else none
  | some _, _ => none

theorem underGuard_guarded {g : Option (List (Option Id))} {es : List Expr} {q p : Expr}
    (h : underGuard g es q = some p) : q = guardedRef g es p := by
  unfold underGuard at h
  split at h
  · cases h; rfl
  · split at h
    · next he => cases h; rw [guardedRef, exprEq_eq _ _ _ he]
    · cases h
  · cases h

theorem underGuard_spec {g : Option (List (Option Id))} {es : List Expr} {q p : Expr}
    (h : underGuard g es q = some p) :
    (g = none ∧ q = p) ∨ ∃ ts, g = some ts ∧ q = .Implies (andE (guardCalls ts es)) p := by
  unfold underGuard at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨_, rfl, by rw [exprEq_eq _ _ _ he]⟩
    · cases h
  · cases h

/-- The predicate inside a possibly guarded assumption: strips `.Implies` when `g` is `some`. -/
def unGuardBody (g : Option (List (Option Id))) (p' : Expr) : Expr :=
  match g, p' with
  | some _, .Implies _ q => q
  | _, q => q

theorem underGuard_eq_body {g : Option (List (Option Id))} {es : List Expr} {q p : Expr}
    (h : underGuard g es q = some p) : p = unGuardBody g q := by
  unfold underGuard unGuardBody at *
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- `underGuard` of a proposition `q`. -/
def underGuardP (g : Option (List (Option Id))) (es : List Expr) (q : Expr) : Option Expr :=
  match g, q with
  | none, q => some q
  | some ts, .PropImplies a p => if exprEq 1000 a (andE (guardCalls ts es)) then some p else none
  | some _, _ => none

theorem underGuardP_guarded {g : Option (List (Option Id))} {es : List Expr} {q p : Expr}
    (h : underGuardP g es q = some p) : q = guardedProp g es p := by
  unfold underGuardP at h
  split at h
  · cases h; rfl
  · split at h
    · next he => cases h; rw [guardedProp, exprEq_eq _ _ _ he]
    · cases h
  · cases h

/-- The refinement of a result that a let names `y` is assumed as `q`: that of `chk`, or the conjunction of it
with the typing symbol of the type that the result refines (`LSig.rtyp`), applied to `y`. -/
def typedRefB (S : LSig) (chk : Expr → Bool) (f : Id) (θ : List Ty) (y : Id) (q : Expr) : Bool :=
  chk q || match q with
    | .And (.FunctionInvocation t _ [.Variable y'] :: ps) => S.rtyp f θ == some t && y' == y &&
      (chk (.And ps) || match ps with
        | [q'] => chk q'
        | _ => false)
    | _ => false

/-- The expression `q` that `typedRefB` accepts, where its check accepts `p`: `p`, or the conjunction of the
typing of `y` with `p` or its conjuncts. -/
def TypedRef (S : LSig) (f : Id) (θ : List Ty) (y : Id) (p q : Expr) : Prop :=
  q = p ∨ ∃ t tps ps, S.rtyp f θ = some t ∧ q = .And (.FunctionInvocation t tps [.Variable y] :: ps) ∧
    (p = .And ps ∨ ps = [p])

theorem typedRefB_spec {S : LSig} {chk : Expr → Bool} {f : Id} {θ : List Ty} {y : Id} {q : Expr}
    (h : typedRefB S chk f θ y q = true) : ∃ p, chk p = true ∧ TypedRef S f θ y p q := by
  unfold typedRefB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨q, h, .inl rfl⟩
  · split at h
    · rename_i t tps y' ps
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ht, rfl⟩, h | h⟩ := h
      · exact ⟨_, h, .inr ⟨t, tps, ps, ht, rfl, .inl rfl⟩⟩
      · split at h
        · exact ⟨_, h, .inr ⟨t, tps, _, ht, rfl, .inr rfl⟩⟩
        · cases h
    · cases h

/-- The check of an uninterpreted call with a refinement that is lowered to lets of its
arguments and of the call (`unintRefLet`), with the check `chkB` of the refinement and `args` of
the arguments. -/
def unintRefLetArm (S : LSig) (chkB : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (args : List Expr → List Expr → List LK → Bool) (k : LK) (f : Id) (tps : List Ty)
    (es : List Expr) (e' : Expr) : Bool :=
  let u := unlets e'
  match u.2.2, u.1.reverse, u.2.1.reverse with
  | .Assume p' (.Variable r1), r' :: rys, .FunctionInvocation g _ (c' :: vs) :: res =>
    match S.unintOf f tps, S.apps g with
    | some (θ, c, g'), some (ks, k0) => (match S.uref f θ with
    | some (xs, r, pred) =>
      g' == g && nullaryOf c' == some c && Sub k0 k && r1 == r' &&
        varsEq vs rys.reverse && decide (r' ∉ rys) && letsOk rys.reverse res.reverse &&
        args es res.reverse ks &&
        !Inox.FMono.propForm pred &&
        match underGuard (S.uguard f θ) (rys.reverse.map .Variable) p' with
        | some q => typedRefB S (chkB (refCtx xs ks (rys.reverse.map .Variable) r k0 (.Variable r')) pred · .any) f θ r' q
        | none => false
    | none => false)
    | _, _ => false
  | .PropAssume p' (.Variable r1), r' :: rys, .FunctionInvocation g _ (c' :: vs) :: res =>
    match S.unintOf f tps, S.apps g with
    | some (θ, c, g'), some (ks, k0) => (match S.uref f θ with
    | some (xs, r, pred) =>
      g' == g && nullaryOf c' == some c && Sub k0 k && r1 == r' &&
        varsEq vs rys.reverse && decide (r' ∉ rys) && letsOk rys.reverse res.reverse &&
        args es res.reverse ks &&
        Inox.FMono.propForm pred &&
        match underGuardP (S.uguard f θ) (rys.reverse.map .Variable) p' with
        | some q => chkB (refCtx xs ks (rys.reverse.map .Variable) r k0 (.Variable r')) pred q .any
        | none => false
    | none => false)
    | _, _ => false
  | _, _, _ => false

/-- The assumption `J` calls a function on the call of the class function `g` on the construction of `b'` with
`c'`, so that it gets stuck where that call does. -/
def invStuckB (g c' : Id) (b' : Expr) : Expr → Bool
  | .FunctionInvocation _ _ [.FunctionInvocation g1 _ [.ADT c1 _ [b1]]] => g1 == g && c1 == c' && exprEq 1000 b1 b'
  | _ => false

theorem invStuckB_spec {g c' : Id} {b' J : Expr} (h : invStuckB g c' b' J = true) :
    ∃ f' t1 t2 t3, J = .FunctionInvocation f' t1 [.FunctionInvocation g t2 [.ADT c' t3 [b']]] := by
  unfold invStuckB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases exprEq_eq _ _ _ h
    exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- The check of a construction of a value of a quotient with an invariant (`quotInv`), which is lowered to
the call `e1` of its class function under the assumption `J`, with the let `l` of the representation, if
any. The variable of the value is named `c`. -/
def quotInvChk (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (c : Id) (tps : List Ty) (a : Expr) (l : Option (Id × Expr))
    (J e1 : Expr) (k : LK) : Bool :=
  match e1, S.absAt c tps, S.invFn c with
  | .FunctionInvocation g tps' [.ADT c' tps0 [b']], some (g0, s, k0), some f =>
    (!S.isPartial || S.partInv c && invStuckB g c' b' J) && g0 == g && S.ctors c (erase_all (tps.map (tyAt S.tenv))) == some c' && Sub (.data s) k &&
      (match l with
        | none => chk Γ a b' k0
        | some (x, a') => (match b' with | .Variable y => y == x | _ => false) &&
          !occurs_free_exprs x [a'] && chk Γ a a' k0) &&
      chk (bindCtx (fun _ => none) c (some (.FunctionInvocation g tps' [.ADT c' tps0 [b']], .data s)))
        (.FunctionInvocation f tps [.Variable c]) J .prim
  | _, _, _ => false

/-- The checks of a construction of a value of a quotient (`quot`, `quotInv`) and of a call that reads its
representative (`read`), with the check `chk` of their arguments. -/
def quotArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  match e, e' with
  | .ADT c tps [a], .FunctionInvocation g _ [.ADT c' _ [a']] =>
    match S.absAt c tps with
    | some (g0, s, k0) => g0 == g && S.ctors c (erase_all (tps.map (tyAt S.tenv))) == some c' && (!S.isPartial || S.invTrue c [a] || S.partInv c) && Sub (.data s) k &&
      chk Γ a a' k0
    | none => false
  | .ADT c tps [a], .Assume J e1 => quotInvChk S chk Γ c tps a none J e1 k
  | .ADT c tps [a], .Let x a' (.Assume J e1) => quotInvChk S chk Γ c tps a (some (x, a')) J e1 k
  | .FunctionInvocation f _ [a], .ADTSelector a' f' =>
    (S.instsOf Γ a f).any fun s => match S.reads f s with
      | some (f0, k0) => f0 == f' && Sub k0 k && chk Γ a a' (.data s)
      | none => false
  | _, _ => false

/-- The check of an assumption of a call of a lemma (`LSig.lemmas`), lowered to the assumption of
the call of the lemma of the query, at arguments of the input whose values don't depend on the fuel,
with the check `chk` of the arguments and of the body. -/
def lemmaArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  match e, e' with
  | .PropAssume (.FunctionInvocation f _ es) a, .Assume (.FunctionInvocation g _ es') a' =>
    S.propAsm && (match S.lemmas f with
      | some (g0, ks) => g0 == g && es.all Inox.FMono.fuelFree &&
        chk Γ (.Tuple es) (.Tuple es') (.tuple ks)
      | none => false) && chk Γ a a' k
  | _, _ => false

/-- The width of the results of the uninterpreted function `f` at the type arguments `tps`, where
they are signed bit-vectors, lowered to their unsigned bits. -/
def unintWidth (S : LSig) (f : Id) (tps : List Ty) : Option Int :=
  let g := ((S.unints f).map (·.2)).orElse fun _ => (S.unintAt f tps).map (·.2)
  match g.bind S.apps with
  | some (_, .sbv w) => some w
  | _ => none

/-- The width of the results of the dispatcher `g` of function values, where they are signed
bit-vectors, lowered to their unsigned bits. -/
def appWidth (S : LSig) (g : Id) : Option Int := match S.apps g with
  | some (_, .sbv w) => some w
  | _ => none

/-- The width of the signed bit-vector `e`, a call of an uninterpreted function or an application of
a function value whose lowering `e'` is its unsigned bits. -/
def signedWidth (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option Int
  | .UninterpretedCall f tps _, _ => unintWidth S f tps
  | .Application _ _, .FunctionInvocation g _ _ => appWidth S g
  | .Application (.Variable x) _, .Application _ _ => match Γ x with
    | some (_, .fn h _) => appWidth S h
    | _ => none
  | _, _ => none

/-- Whether the values of `e` may be strings of characters of SMT-LIB (`LK.str`), from its
shape: the check binds the variable of a let of `e` at that kind only then. -/
def mayStr (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Bool
  | .StringLiteral _ | .StringConcat _ _ | .SubString _ _ _ => true
  | .Variable x => (Γ x).any (·.2 matches .str)
  | .FunctionInvocation f tps _ => (S.funAt f tps).any (·.2.2 matches .str)
  | .UninterpretedCall _ _ _ | .ADTSelector _ _ | .TupleSelect _ _ | .Application _ _
  | .MapApply _ _ => true
  | .IfExpr _ a _ | .Let _ _ a | .Assume _ a => mayStr S Γ a
  | _ => false

/-- What the parameters `ps` of a function whose body `b` is lowered to `e'` are lowered to, where
their arguments `es` aren't variables or integers: the expressions at the first positions where the
body reads them (`findVar`), of the first of the kinds that `chk` accepts for the argument. -/
def argLows (S : LSig) (Γ : Id → Option (Expr × LK)) (chk : Expr → Expr → LK → Bool)
    (ps : List Id) (es : List Expr) (b e' : Expr) : List (Id × Expr × LK) :=
  ps.filterMap fun p => ((ps.zip es).lookup p).bind fun a => (findVar p 1000 b e').bind fun a' =>
    (((kindOf S Γ a).toList ++ [LK.int, .real, .prim, .any]).find? (chk a a')).map fun k => (p, a', k)

/-- `argLows` gives what the arguments of the parameters are lowered to, as `chk` tells. -/
theorem argLows_spec {S : LSig} {Γ : Id → Option (Expr × LK)} {chk : Expr → Expr → LK → Bool}
    {ps : List Id} {es : List Expr} {b e' : Expr} {p : Id} {a' : Expr} {k : LK}
    (h : (argLows S Γ chk ps es b e').lookup p = some (a', k)) :
    ∃ a, (ps.zip es).lookup p = some a ∧ chk a a' k = true := by
  obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp h
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp
    (show (p, a', k) ∈ argLows S Γ chk ps es b e' by rw [hl]; simp)
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
  obtain ⟨a, ha, a1, -, k1, hk, he⟩ := hq
  cases he
  exact ⟨a, ha, by simpa using List.find?_some hk⟩

/-- The body `b` of a function of the parameters `ps`, at the arguments `es`. -/
def inlineBody (ps : List Id) (es : List Expr) (b : Expr) : Option Expr :=
  (ps.zip es).foldlM (m := Option) (fun e (x, a) => Inox.Simplified.substL x a 1000 e) b

/-- Whether `e` is a variable or an integer, which `inlineCtx` reads. -/
def isAtomArg : Expr → Bool
  | .Variable _ | .IntegerLiteral _ => true
  | _ => false

/-- The check of a call of a function that the query has inlined, with the check `chk` of expressions
and `chkB` of the function's body: its body at the parameters is lowered to `e'`. -/
def inlineArm (S : LSig) (chk chkB : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (k : LK) (f : Id) (es : List Expr) (e' : Expr) : Bool :=
  match S.inl f with
  | some (ps, b) => ps.length == es.length &&
    ((!S.strict || es.all (totalB 1000 Γ · .any)) && chkB (inlineCtx Γ ps es) b e' k ||
      -- the arguments that aren't variables or integers, inlined where the body reads them
      !es.all isAtomArg && (let ω := argLows S Γ (chk Γ) ps es b e'
        chkB (argsCtx Γ ps es (ω.lookup ·)) b e' k) &&
        (!S.strict || es.all (totalB 1000 Γ · .any) ||
          match inlineBody ps es b with
          | some b0 =>
            es.all (fun a => totalB 1000 Γ a .any || dropB S.noInvB 1000 Γ a b0) && chk Γ b0 e' k
          | none => false))
  | none => false

/-- Whether every constructor of the instance `s` that has the field `g` also has the field `f`
(`LSig.shapes`): where a value of `s` has no field `f`, it has no field `g` either. -/
def LSig.sibB (S : LSig) (s f g : Id) : Bool :=
  !S.quotf f && !S.quotf g && match S.shapes s with
  | some cs => cs.all fun (_, fns) => !fns.contains g || fns.contains f
  | none => false

/-- Whether the constructors `C` of the instance `s` have the field `f` (`LSig.shapes`). -/
def LSig.ctorFieldB (S : LSig) (s C f : Id) : Bool :=
  !S.quotf f && match S.shapes s with
  | some cs => cs.all fun (c, fns) => c != C || fns.contains f
  | none => false

/-- The subexpressions of `e`, `n` deep. -/
def subExprs : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => e :: match kids e with
    | some (_, es) => es.flatMap (subExprs n)
    | none => match e with
      | .FunctionInvocation _ _ es | .ADT _ _ es => es.flatMap (subExprs n)
      | .ADTSelector a _ | .IsConstructor a _ => subExprs n a
      | .Let _ a b => subExprs n a ++ subExprs n b
      | _ => []

/-- The expressions whose fields `e` selects, `n` deep. -/
def selTargets (n : Nat) (e : Expr) : List Expr :=
  (subExprs n e).filterMap fun | .ADTSelector a _ => some a | _ => none

/-- What the lowering inlines for the variable `x` of a let around `b`, which is lowered to `e'` (`findVar`): where `b` is a
lambda, under more lets or none, the argument of the function of its code that is for `x`. -/
def letArg (S : LSig) (x : Id) (b e' : Expr) : Option Expr :=
  if isLetsLam b then match e' with
    | .FunctionInvocation c _ args => (((S.lamArgs c).zip args).find? (·.1.1 == x)).map (·.2)
    | _ => none
  else findVar x 1000 b e'

/-- The constructor that the lowered expression `e'` builds its value with, past conditions, lets
and assumptions: in the first branch of a condition. -/
def loweredCtor : Expr → Option Id
  | .ADT c _ _ => some c
  | .IfExpr _ a _ => loweredCtor a
  | .Let _ _ b => loweredCtor b
  | .Assume _ b => loweredCtor b
  | _ => none

/-- The kind `k` of a tuple that is lowered to `e'`, a value of a datatype of one constructor that
Logos encodes tuples with (`LSig.tctors`): the kind of the construction of its components by it. -/
def tupdKind (S : LSig) (k : Option LK) (e' : Expr) : Option LK :=
  match k, loweredCtor e' with
  | some (.tuple ks), some c => if (S.tctors c).isSome then some (.tupd c ks) else some (.tuple ks)
  | k, _ => k

/-- The kind of the value `a` of the let of `letArg`: that of the capture, where the body is a lambda,
and of a tuple that is lowered to a value of a datatype of one constructor that Logos encodes tuples
with (`LSig.tctors`), the kind of the construction of its components by it. -/
def letKind (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (a b e' : Expr) : Option LK :=
  if isLetsLam b then match e' with
    | .FunctionInvocation c _ _ => some (S.lamKind c x)
    | _ => none
  else match letArg S x b e' with
    | some a' => tupdKind S (kindOf S Γ a) a'
    | none => kindOf S Γ a

mutual
/-- The arguments of the application `e`, or of the call of a function. -/
def argsOf : Expr → List Expr
  | .Application _ es | .UninterpretedCall _ _ es | .FunctionInvocation _ _ es => es
  | _ => []

/-- The conjuncts of a guard (`andE`). -/
def guardConjs : Expr → List Expr
  | .And es => es
  | e => [e]

/-- The argument `a` among `as` at the kind of `ks` that the call of a typing symbol `g` is of, as what
it is lowered to (`chk`): the symbol, `a`, its lowering and its kind. -/
def guardArg (S : LSig) (chk : Expr → Expr → LK → Bool) (as : List Expr) (ks : List LK) :
    Expr → Option (Option Id × Expr × Expr × LK)
  | .FunctionInvocation t _ [x'] => if S.typs t then
      as.findSome? fun a => (ks.find? (chk a x' ·)).map fun k => (some t, a, x', k)
    else none
  | _ => none

/-- Whether `g` is the conjunction of calls of typing symbols at what arguments of `e` are lowered to
(`Lowers.guardTyp`), where `e'` is what `e` is lowered to: under partial functions, or where `e` isn't
an application of a function value, at arguments that always have values. -/
def guardArm (S : LSig) (chk : Expr → Expr → LK → Bool) (Γ : Id → Option (Expr × LK))
    (e g e' : Expr) : Bool :=
  let ks := LK.any :: match e' with
    | .FunctionInvocation g0 _ _ => ((S.apps g0).map Prod.fst).getD []
    | _ => []
  match (guardConjs g).mapM (guardArg S chk (argsOf e) ks) with
  | some gs =>
    exprEq 1000 g (andE (guardCalls (gs.map (·.1)) (gs.map (·.2.2.1)))) &&
      gs.all (fun q => (match q.1 with | some t => S.typs t | none => true) &&
        chk q.2.1 q.2.2.1 q.2.2.2) &&
      (gs.all (fun q => totalB 1000 Γ q.2.1 q.2.2.2) || !S.isPartial && match e with
        | .Application _ es => gs.all fun q => es.any (exprEq 1000 q.2.1)
        | _ => false)
  | none => false

/-- Whether the refinement of the values of the constant `call` of the kind `k`, an uninterpreted
function `f` without parameters at the type arguments `θ`, is lowered to `p'`, as `chk` checks with
`S.base`. Under partial functions `p'` always evaluates the constant (`strictB`), as it needn't end
where this gets stuck. -/
def uconstRef (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool) (prop : Bool)
    (f : Id) (θ : List Ty) (k : LK) (call p' : Expr) : Bool :=
  match S.uref f θ with
  | some (_, r, pred) => Inox.FMono.propForm pred == prop &&
    (!S.isPartial || !prop && strictB (fun _ _ => false) 1000 (fun _ => none) call p') &&
    chk (refCtx [] [] [] r k call) pred p' .any
  | none => false

/-- Whether `e` is a call of an uninterpreted function without parameters that is lowered to the
constant `e'`, or to this constant under the assumption of the refinement of its type, as `chk`
checks. -/
def uconstArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool) (e e' : Expr)
    (k : LK) : Bool :=
  match e, e' with
  | .UninterpretedCall f tps [], .FunctionInvocation c _ [] =>
    match S.uconstAt f tps with
    | some (c0, g) => c0 == c && match S.apps g with
      | some ([], k0) => Sub k0 k
      | _ => false
    | none => false
  | .UninterpretedCall f tps [], .Assume p' (.FunctionInvocation c tpc [])
  | .UninterpretedCall f tps [], .PropAssume p' (.FunctionInvocation c tpc []) =>
    match S.uconstAt f tps with
    | some (c0, g) => c0 == c && match S.apps g with
      | some ([], k0) => Sub k0 k && uconstRef S chk (e' matches .PropAssume _ _) f
        (tps.map (tyAt S.tenv)) k0 (.FunctionInvocation c tpc []) p'
      | _ => false
    | none => false
  | _, _ => false

/-- Whether `e` is lowered to `e'` with values of the kind `k`, in at most `n` steps of the
check. -/
def lowersCheck (S : LSig) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, e, e', k =>
    -- under the assumption that the value of the expression, or the function value that it applies,
    -- has its typing, which holds of every value of the kind
    (match e' with
    | .Assume (.FunctionInvocation t _ [x']) e0 => !Inox.FMono.propForm e &&
      (((S.valKinds t).any (fun kk => lowersCheck S n Γ e x' kk || match e with
        | .Application f _ => lowersCheck S n Γ f x' kk
        | _ => false) ||
        -- or of what a variable of `e` is lowered to
        (Inox.Joined.fvE e).any fun y => match Γ y with
          | some (y', ky) => exprEq 1000 y' x' && (S.valKinds t).any (·.eqB ky)
          | none => false) ||
        -- or the typing of the result of the application of a function value
        match e, x' with
        | .Application f es, .FunctionInvocation g _ (f' :: es') => (match S.apps g with
          | some (ks, _) => S.apptyp g t && lowersCheck S n Γ f f' (.code g) && lowersArgs S n Γ es es' ks
          | none => false)
        | _, _ => false) && lowersCheck S n Γ e e0 k
    -- under an assumption that holds, or only where typing symbols of arguments do
    | .Assume (.Implies g p) e0 => !Inox.FMono.propForm e && guardArm S (lowersCheck S n Γ) Γ e g e0 &&
      lowersCheck S n Γ e e0 k && lowersCheck S n Γ e (.Assume p e0) k
    | _ => false) || quotArm S (lowersCheck S n) Γ e e' k || bvIntArm (lowersCheck S n) Γ e e' k ||
      lemmaArm S (lowersCheck S n) Γ e e' k ||
      (match e with
        | .Not (.Not a) => Sub .prim k && boolHead a && lowersCheck S n Γ a e' .any
        | _ => false) ||
      ctorArm S (lowersCheck S n) Γ e e' k || uconstArm S (lowersCheck S.base n) e e' k ||
      (shapeK Γ e).any (·.eqB k) && lowersCheck S n Γ e e' .prim ||
    (match e, e' with
    | .Error, e' => !S.isPartial || match e' with
      | .Assume (.BooleanLiteral false) _ => true
      | _ => false
    | .Variable x, e' =>
      match Γ x with
      | some (y, k0) => (exprEq 1000 y e' && Sub k0 k) ||
        -- the signed view of a variable of the kind of the unsigned bits
        (match e', k0 with
        | .BVUnsignedToSigned e0, .sbv w => exprEq 1000 y e0 && Sub (.bv true w) k
        | _, _ => false)
      | none => false
    | .Let x a b, e' =>
      -- a lambda under the let, or an inlined value of the let
      (if isLetsLam b then
        match e' with
        | .FunctionInvocation c tps args => match S.lamOf c (.Let x a b) with
          | some k0 =>
            Sub k0 k && tps.isEmpty && capsEq S c Γ args (S.lamArgs c) &&
              (!S.strict || letsTotalB Γ (peelLets (.Let x a b)).1) &&
              (S.lamArgs c).all fun p => occurs_free p.1 (.Let x a b)
          | none => false
        | _ => false
      else a matches .Lambda _ _ && match Inox.Simplified.substL x a 1000 b with
        | some b' => lowersCheck S n Γ b' e' k
        | none => false) ||
      (!S.strict || totalB 1000 Γ a .any) && ((match letArg S x b e' with
      | some a' =>
        (lowersCheck S n Γ a a' .int && lowersCheck S n (bindCtx Γ x (some (a', .int))) b e' k) ||
        (lowersCheck S n Γ a a' .real && lowersCheck S n (bindCtx Γ x (some (a', .real))) b e' k) ||
        (mayStr S Γ a && lowersCheck S n Γ a a' .str &&
          lowersCheck S n (bindCtx Γ x (some (a', .str))) b e' k) ||
        (lowersCheck S n Γ a a' .prim &&
          lowersCheck S n (bindCtx Γ x (some (a', .prim))) b e' k) ||
        (lowersCheck S n Γ a a' .any && lowersCheck S n (bindCtx Γ x (some (a', .any))) b e' k) ||
        match letKind S Γ x a b e' with
          | some ka => lowersCheck S n Γ a a' ka &&
            lowersCheck S n (bindCtx Γ x (some (a', ka))) b e' k
          | none => false
      | none => lowersCheck S n (bindCtx Γ x none) b e' k) ||
      (!(a matches .Lambda _ _) && !isLetsLam b && hasLam 1000 b &&
        match Inox.Simplified.substL x a 1000 b with
        | some b' => lowersCheck S n Γ b' e' k
        | none => false)) ||
      S.isPartial && !(a matches .Lambda _ _) && !isLetsLam b &&
        (match Inox.Simplified.substL x a 1000 b with
        | some b' => dropB S.noInvB 1000 Γ a b' && lowersCheck S n Γ b' e' k
        | none => false) ||
      -- a field of an expression, whose body reads another field of it first, which the values
      -- without the first don't have either
      S.isPartial && (match a with
        | .ADTSelector y f => match Inox.Simplified.substL x a 1000 b with
          | some b' =>
            let ss := (S.instsOf Γ y f).filter fun s => match S.shapes s with
              | some cs => cs.any fun (_, fns) => fns.any fun g =>
                S.sibB s f g && strictB S.noInvB 1000 Γ (.ADTSelector y g) b'
              | none => false
            !ss.isEmpty &&
              ((selTargets 30 e').any fun y' => ss.any fun s => lowersCheck S n Γ y y' (.data s)) &&
              lowersCheck S n Γ b' e' k
          | none => false
        | _ => false) ||
      -- a value that the lowering inlines, in a let that evaluates it first
      match e' with
      | .Let x' a' e1 => S.isPartial && !occurs_free x' e1 &&
        ((kindOf S Γ a).toList ++ [LK.int, .bool, .prim, .any]).any fun ka =>
          lowersCheck S n Γ a a' ka && lowersCheck S n (bindCtx Γ x (some (a', ka))) b e1 k
      | _ => false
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
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => (Sub .prim k && match widthE a' with
      | some w => lowersCheck S n Γ a a' (sK S w)
      | none => !S.isPartial && lowersCheck S n Γ a a' .any) ||
      S.isPartial && Sub .prim k && match bvTy Γ a with
      | some (false, _) => lowersCheck S n Γ a a' .prim
      | _ => false
    | .BVToInt a, .BVToInt a' => Sub .int k && lowersCheck S n Γ a a' .any
    | .IntToBV w s a, .IntToBV w' s' a' =>
      w == w' && s == s' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .IntToBV w s a, .BVUnsignedToSigned (.IntToBV w' s' a') =>
      s && !s' && w == w' && Sub .prim k && lowersCheck S n Γ a a' .int
    | .StringLiteral cs, .StringLiteral cs' => (cs == cs' && Sub .prim k) ||
      strArm (lowersCheck S n) Γ (.StringLiteral cs) (.StringLiteral cs') k
    | .StringConcat a b, .StringConcat a' b' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim &&
        match b' with
        | .StringConcat b'' (.StringLiteral z) => z.isEmpty && lowersCheck S n Γ b b'' .prim
        | _ => false) ||
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .prim) ||
      strArm (lowersCheck S n) Γ (.StringConcat a b) (.StringConcat a' b') k
    | .StringLength a, .StringLength a' => Sub .int k && lowersCheck S n Γ a a' .prim
    | .SubString a b c, .SubString a' b' c' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .int &&
        lowersCheck S n Γ c c' .int) ||
      strArm (lowersCheck S n) Γ (.SubString a b c) (.SubString a' b' c') k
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
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real) ||
      bvWArm (lowersCheck S n) Γ (.Plus a b) (.Plus a' b') k
    | .Minus a b, .Minus a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)) ||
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
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real) ||
      bvWArm (lowersCheck S n) Γ (.Times a b) (.Times a' b') k
    | .UMinus a, .UMinus a' =>
      (Sub .int k && lowersCheck S n Γ a a' .int) || (Sub .prim k && lowersCheck S n Γ a a' (opK S)) ||
      (Sub .real k && lowersCheck S n Γ a a' .real) ||
      bvWArm (lowersCheck S n) Γ (.UMinus a) (.UMinus a') k
    | .Division a b, .Division a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)) ||
      (Sub .real k && lowersCheck S n Γ a a' .real && lowersCheck S n Γ b b' .real)
    | .Remainder a b, .Remainder a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S))
    | .Modulo a b, .Modulo a' b' =>
      (Sub .int k && lowersCheck S n Γ a a' .int && lowersCheck S n Γ b b' .int) ||
      (Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S))
    | .LessThan a b, .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .GreaterThan a b, .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .LessEquals a b, .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .GreaterEquals a b, .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .Equals a b, .Equals a' b' =>
      (Sub .prim k && lowersCheck S n Γ a a' .prim && lowersCheck S n Γ b b' .prim) ||
      (Sub .prim k && lowersCheck S n Γ a (.BVUnsignedToSigned a') .prim &&
        lowersCheck S n Γ b (.BVUnsignedToSigned b') .prim) ||
      (Sub .prim k && match eqKindOf S Γ a b with
        | some k0 => S.eqOk k0 && lowersCheck S n Γ a a' k0 && lowersCheck S n Γ b b' k0
        | none => false)
    | .Not a, .Not a' => Sub .prim k && lowersCheck S n Γ a a' .any
    | .Implies a b, .Implies a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ b b' .any ||
      Sub .prim k && isTrueLit a' && lowersCheck S n Γ (.Implies a b) b' .any
    | .And es, .And es' => Sub .prim k && (lowersAll S n Γ es es' ||
      match es, es' with
      | [a, b], [a', .IfExpr c' b' (.BooleanLiteral false)] =>
        lowersCheck S n Γ a a' .any && lowersCheck S n Γ a c' .any &&
          lowersCheck S n Γ b b' .any
      | _, _ => false) ||
      -- the first operands grouped into a conjunction of their own, as the query has them
      (match es' with
      | .And ys :: _ => 2 ≤ ys.length && es.length + 1 == es'.length + ys.length &&
          lowersCheck S n Γ (.And (.And (es.take ys.length) :: es.drop ys.length)) (.And es') k
      | _ => false)
    | .Or es, .Or es' => Sub .prim k && lowersAll S n Γ es es' ||
      -- a let of a field of an expression under the test that it is of a constructor with it
      (match es, es' with
      | [.Not (.IsConstructor y C), .Let x (.ADTSelector y0 f) b], .Not (.IsConstructor y' _) :: _ =>
        exprEq 1000 y y0 && (S.instsOf Γ y f).any (fun s => S.ctorFieldB s C f &&
          lowersCheck S n Γ y y' (.data s)) &&
        (match Inox.Simplified.substL x (.ADTSelector y f) 1000 b with
        | some b' => lowersCheck S n Γ (.Or [.Not (.IsConstructor y C), b']) (.Or es') k
        | none => false)
      | _, _ => false) ||
      -- the first operands grouped into a disjunction of their own, as Inox encodes those
      -- before an operand that needs a path of its own
      (match es' with
      | .Or ys :: _ => 2 ≤ ys.length && es.length + 1 == es'.length + ys.length &&
          lowersCheck S n Γ (.Or (.Or (es.take ys.length) :: es.drop ys.length)) (.Or es') k
      | _ => false)
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S n Γ c c' .any && lowersCheck S n Γ b b' k &&
        (lowersCheck S n Γ a a' k || match c with
          | .Variable x => lowersCheck S n (trueCtx Γ x) a a' k
          | _ => false)
    | .Assume p a, .Assume p' a' => lowersCheck S n Γ p p' .any && lowersCheck S n Γ a a' k ||
      !S.isPartial && lowersCheck S n Γ a (.Assume p' a') k
    | .FunctionInvocation f tps es, .FunctionInvocation g tps' es' =>
      (match S.funAt f tps with
      | some (g0, ks, k0) => g0 == g && Sub k0 k && lowersArgs S n Γ es es' ks
      | none => false) ||
      (match S.gfuns f with
      | some (g0, ks, k0) => g0 == g && Sub k0 k && lowersArgs S n Γ es es' ks
      | none => false) ||
      -- a function whose body is itself such a call
      inlineArm S (lowersCheck S n)
        (lowersCheck (S.at (S.inlEnv S.tenv f tps)) n) Γ k f es (.FunctionInvocation g tps' es')
    | .Application f es, .FunctionInvocation g tpg (f' :: es') =>
      match S.apps g with
      | some (ks, k0) =>
        lowersCheck S n Γ f f' (.code g) && Sub k0 k && lowersArgs S n Γ es es' ks
      -- a call of another function, such as the one that lifts a lambda that `f` returns
      | none => match f with
        | .Lambda ps b =>
          (S.betas (.Lambda ps b) &&
            (!S.isPartial || (ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any))))) &&
          lowersCheck S n (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b
            (.FunctionInvocation g tpg (f' :: es')) k
        | .FunctionInvocation f0 tps [] =>
          match S.inl f0 with
          | some ([], .Lambda ps b) =>
            S.betas (.Lambda ps b) &&
              (!S.isPartial || (ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any)))) &&
              lowersCheck (S.at (S.inlEnv S.tenv f0 tps)) n (inlineCtx Γ (param_ids ps) es) b
                (.FunctionInvocation g tpg (f' :: es')) k
          | _ => false
        | _ => false
    | .Application (.Variable x) es, .Application f' es' =>
      match Γ x with
      | some (_, .fn h m) =>
        match S.apps h with
        | some (ks, k0) => ks.length == m &&
          lowersCheck S n Γ (.Variable x) f' (.fn h m) && Sub k0 k && lowersArgs S n Γ es es' ks
        | none => false
      | _ => false
    | .Application (.Lambda ps b) es, e' =>
      (S.betas (.Lambda ps b) &&
        (!S.isPartial || (ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any))))) &&
      lowersCheck S n (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b e' k
    | .Application (.FunctionInvocation f tps []) es, e' =>
      match S.inl f with
      | some ([], .Lambda ps b) =>
        S.betas (.Lambda ps b) && (!S.isPartial || (ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any)))) &&
          lowersCheck (S.at (S.inlEnv S.tenv f tps)) n (inlineCtx Γ (param_ids ps) es) b e' k
      | _ => false
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (c' :: es') =>
      (match S.unints f, S.apps g with
      | some (c, g'), some (ks, k0) =>
        tps.isEmpty && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false) ||
      (match S.unintAt f tps, S.apps g with
      | some (c, g'), some (ks, k0) =>
        g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks
      | _, _ => false)
    | .UninterpretedCall f tps es, .Assume p' e0 =>
      (match e0 with
      | .FunctionInvocation g tps' (c' :: es') =>
        match S.unintOf f tps, S.apps g with
        | some (θ, c, g'), some (ks, k0) => (match S.uref f θ with
        | some (xs, r, pred) =>
          g' == g && nullaryOf c' == some c && Sub k0 k &&
            lowersArgs S n Γ es es' ks && !Inox.FMono.propForm pred &&
            ((match underGuard (S.uguard f θ) es' p' with
              | some q => lowersCheck S.base n
                (refCtx xs ks es' r k0 (.FunctionInvocation g tps' (c' :: es'))) pred q .any
              | none => false) && !S.isPartial ||
            (!S.isPartial || (es.length == es'.length &&
              (guardFree ((S.uguard f θ).getD []) es es').all fun p =>
                lowersCheck S n Γ p.1 p.2 .any && totalB 1000 Γ p.1 .any)) &&
            match underGuard (S.uguard f θ) es' p', S.rtyp f θ with
            | some (.And (.FunctionInvocation t _ [.FunctionInvocation g2 _ (c2 :: es2)] :: ps')),
                some t' =>
              t' == t && g2 == g && nullaryOf c2 == some c &&
                lowersArgs S n Γ es es2 ks &&
                (lowersCheck S.base n (refCtx xs ks es' r k0
                    (.FunctionInvocation g tps' (c' :: es'))) pred (.And ps') .any ||
                  match ps' with
                  | [q'] => lowersCheck S.base n (refCtx xs ks es' r k0
                      (.FunctionInvocation g tps' (c' :: es'))) pred q' .any
                  | _ => false)
            | _, _ => false)
        | none => false)
        | _, _ => false
      | _ => false) ||
      (match p', S.unintOf f tps with
      | .FunctionInvocation t _ [c'], some (θ, c, _) =>
        S.utyp f θ == some t && nullaryOf c' == some c &&
          lowersCheck S n Γ (.UninterpretedCall f tps es) e0 k
      | _, _ => false) ||
      (match S.unintOf f tps with
      | some (θ, c, g') =>
        match unGuardBody (S.uguard f θ) p' with
        | .FunctionInvocation t _ [.FunctionInvocation g _ (c' :: es2)] =>
          match S.apps g, underGuard (S.uguard f θ) es2 p' with
          | some (ks, _), some _ =>
            (match S.uguard f θ with
             | some ts => ts.all (fun | some u => S.typs u | none => true) &&
               (!S.isPartial || (es.length == es2.length &&
                 (guardFree ts es es2).all fun p =>
                   lowersCheck S n Γ p.1 p.2 .any && totalB 1000 Γ p.1 .any))
             | none => true) &&
            S.restyp f θ t && g' == g && nullaryOf c' == some c &&
            lowersArgs S n Γ es es2 ks && lowersCheck S n Γ (.UninterpretedCall f tps es) e0 k
          | _, _ => false
        | _ => false
      | none => false)
    | .UninterpretedCall f tps es, .PropAssume p' (.FunctionInvocation g tps' (c' :: es')) =>
      match S.unintOf f tps, S.apps g with
      | some (θ, c, g'), some (ks, k0) => (match S.uref f θ with
      | some (xs, r, pred) =>
        !S.isPartial && g' == g && nullaryOf c' == some c && Sub k0 k &&
          lowersArgs S n Γ es es' ks && Inox.FMono.propForm pred &&
          match underGuardP (S.uguard f θ) es' p' with
          | some q => lowersCheck S.base n
            (refCtx xs ks es' r k0 (.FunctionInvocation g tps' (c' :: es'))) pred q .any
          | none => false
      | none => false)
      | _, _ => false
    | .FunctionInvocation f tps es, e' =>
      inlineArm S (lowersCheck S n)
        (lowersCheck (S.at (S.inlEnv S.tenv f tps)) n) Γ k f es e' ||
      (match e', S.funAt f tps with
      | .BVUnsignedToSigned (.FunctionInvocation g _ es'), some (g0, ks, .sbv w) =>
        g0 == g && Sub (.bv true w) k && lowersArgs S n Γ es es' ks
      | _, _ => false)
    | .ADT c tps es, .Let x a b =>
      adtInvLetArm S (lowersCheck S n) (lowersCheck S.invB n) (lowersArgs S n Γ) k c tps es (.Let x a b)
    | .FiniteSet es T, .Let x a b =>
      setLetArm S (lowersCheck S n) Γ (lowersArgs S n Γ) k (.FiniteSet es T) (.Let x a b)
    | .SetAdd t c, .Let x a b =>
      setLetArm S (lowersCheck S n) Γ (lowersArgs S n Γ) k (.SetAdd t c) (.Let x a b)
    | .FiniteMap ps d K V, .Let x a b =>
      mapLetArm S (lowersCheck S n) Γ (lowersArgs S n Γ) k ps d K V (.Let x a b)
    | .UninterpretedCall f tps es, .Let x a b =>
      unintRefLetArm S (lowersCheck S.base n) (lowersArgs S n Γ) k f tps es (.Let x a b)
    | .ADT c tps es, .ADT c' _ es' =>
      S.ctorAtB c tps c' && (!S.isPartial || S.invTrue c es) &&
        ((match S.kindsAt c tps with
          | some (s, ks) => Sub (.data s) k && lowersArgs S n Γ es es' ks
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
    | .ADT c tps es, .Assume J (.ADT c' _ es') =>
      match S.invs c with
      | some (p, fields, B) => S.ctorAtB c tps c' &&
        (!S.strict || es.all (totalB 1000 Γ · .any)) &&
        (match instInv c p fields es 1000 B with
          | some I => S.plainFields fields && lowersCheck S n Γ I J .prim
          | none => false) &&
        ((match S.kindsAt c tps with
          | some (s, ks) => Sub (.data s) k && lowersArgs S n Γ es es' ks
          | none => false) ||
          (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)))
      | none => false
    | .IsConstructor a c, .IsConstructor a' c' =>
      Sub .prim k &&
        ((S.ctors1 c == some c' && lowersCheck S n Γ a a' .any) ||
          (S.instsOf Γ a c).any fun s =>
            S.ctors c (S.dtargs s) == some c' && lowersCheck S n Γ a a' (.data s))
    | .ADTSelector a f, .ADTSelector a' f' =>
      (!S.quotf f && (((S.instsOf Γ a f).any fun s => S.fields s f == some f' &&
        match S.fieldKinds s f with
          | some kf => Sub kf k && lowersCheck S n Γ a a' (.data s)
          | none => false) ||
        (S.fields1 f == some f' && Sub .any k && lowersCheck S n Γ a a' .any))) ||
      (S.instsOf Γ a f).any fun s => match S.selReads f s with
        | some (f0, k0) => f0 == f' && Sub k0 k && lowersCheck S n Γ a a' (.data s)
        | none => false
    | .Forall ps b, .Forall ps' b' =>
      (Sub .any k && !S.loose) &&
        match quantKs S ps ps' with
        | some (ks, gs) =>
          (bodyUnder (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b').any fun b' =>
            lowersCheck S n (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b' (propK b)
        | none => false
    | .PropAssume p a, .PropAssume p' a' =>
      (S.propAsm && lowersCheck S n Γ p p' (propK p)) && lowersCheck S n Γ a a' k ||
      !S.isPartial && lowersCheck S n Γ a (.PropAssume p' a') k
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
      | some e => (!S.strict || es.all fun a => exprEq 1000 a e || totalB 1000 Γ a .any) &&
        lowersCheck S n Γ e e' k
      | none => false
    | .TupleSelect a i, .TupleSelect a' i' =>
      i == i' && ((Sub .any k && lowersCheck S n Γ a a' .any) ||
        match kindOf S Γ a with
        | some (.tuple ks) => match nthK ks i with
          | some k0 => Sub k0 k && lowersCheck S n Γ a a' (.tuple ks)
          | none => false
        | _ => false)
    | .TupleSelect a i, .ADTSelector a' f' =>
      match tupdKind S (kindOf S Γ a) a' with
      | some (.tupd c ks) => match S.tctors c, nthK ks i with
        | some fs, some k0 => nthI fs i == some f' && Sub k0 k && lowersCheck S n Γ a a' (.tupd c ks)
        | _, _ => false
      | _ => false
    | .Tuple es, .ADT c' _ es' =>
      match k with
      | .tupd c ks => c' == c && (S.tctors c).isSome && lowersArgs S n Γ es es' ks
      | _ => false
    | .Tuple es, .Tuple es' =>
      (Sub .any k && lowersArgs S n Γ es es' (es.map fun _ => .any)) ||
        match k with
        | .tuple ks => lowersArgs S n Γ es es' ks
        | _ => false
    | .Not (.GreaterThan a b), .LessEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .Not (.GreaterEquals a b), .LessThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .Not (.LessThan a b), .GreaterEquals a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
    | .Not (.LessEquals a b), .GreaterThan a' b' =>
      Sub .prim k && lowersCheck S n Γ a a' (opK S) && lowersCheck S n Γ b b' (opK S)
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
    | .IfExpr c (.BooleanLiteral true) b, .Or [c', b'] =>
      Sub .prim k && boolHead b && lowersCheck S n Γ c c' .any &&
        lowersCheck S n Γ b b' .any
    | .Not (.Implies a b), .And [a', nb] =>
      Sub .prim k && lowersCheck S n Γ a a' .any && lowersCheck S n Γ (.Not b) nb .any
    | .ElementOfSet a t, .ElementOfSet a' t' =>
      Sub .prim k && match (kindOf S Γ t).map LK.weak with
        | some (.mset A e) => S.clOk e && lowersCheck S n Γ a a' e &&
          lowersCheck S n Γ t t' (.mset A e)
        | _ => false
    | .SubsetOf a b, .SubsetOf a' b' =>
      Sub .prim k && match eqKindOf S Γ a b with
        | some (.mset A e) => S.clOk e && lowersCheck S n Γ a a' (.mset A e) &&
          lowersCheck S n Γ b b' (.mset A e)
        | _ => false
    | .SetAdd t a, .SetAdd t' a' =>
      match collKind S Γ k (.SetAdd t a) with
      | some (.mset A e) => Sub (.mset A e) k &&
        (foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el) (.mset A e) (.SetAdd t a) (.SetAdd t' a') ||
          (S.insOk e && lowersCheck S n Γ t t' (.mset A e) && lowersCheck S n Γ a a' e))
      | _ => false
    | .SetUnion a b, .SetUnion a' b' =>
      match collKind S Γ k (.SetUnion a b) with
      | some (.mset A e) => Sub (.mset A e) k && S.insOk e &&
        lowersCheck S n Γ a a' (.mset A e) && lowersCheck S n Γ b b' (.mset A e)
      | _ => false
    | .SetIntersection a b, .SetIntersection a' b' =>
      match collKind S Γ k (.SetIntersection a b) with
      | some (.mset A e) => Sub (.mset A e) k && S.clOk e &&
        lowersCheck S n Γ a a' (.mset A e) && lowersCheck S n Γ b b' (.mset A e)
      | _ => false
    | .SetDifference a b, .SetDifference a' b' =>
      match collKind S Γ k (.SetDifference a b) with
      | some (.mset A e) => Sub (.mset A e) k && S.clOk e &&
        lowersCheck S n Γ a a' (.mset A e) && lowersCheck S n Γ b b' (.mset A e)
      | _ => false
    | .FiniteSet es T, .FiniteSet es' T' =>
      match collKind S Γ k (.FiniteSet es T) with
      | some k0 => Sub k0 k &&
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el) k0 (.FiniteSet es T) (.FiniteSet es' T')
      | none => false
    | .SetAdd t a, .FiniteSet es' T' =>
      match collKind S Γ k (.SetAdd t a) with
      | some k0 => Sub k0 k &&
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el) k0 (.SetAdd t a) (.FiniteSet es' T')
      | none => false
    | .FiniteSet es T, .SetAdd t' a' =>
      match collKind S Γ k (.FiniteSet es T) with
      | some k0 => Sub k0 k &&
        foldArm S Γ (fun el x x' => lowersCheck S n Γ x x' el) k0 (.FiniteSet es T) (.SetAdd t' a')
      | none => false
    | .MapApply m x, .MapApply m' x' =>
      match kindOf S Γ m with
      | some (.mmap _ _ kk w) =>
        let w0 := if Sub w k then w else k
        Sub w0 k && elK S.eqSorts kk.weak && lowersCheck S n Γ m m' (.mmap none none kk.weak w0) &&
          lowersCheck S n Γ x x' kk.weak
      | _ => false
    | .MapUpdated m x y, .MapUpdated m' x' y' =>
      match collKind S Γ k (.MapUpdated m x y) with
      | some (.mmap A B kk w) =>
        Sub (.mmap A B kk w) k && elK S.eqSorts kk && lowersCheck S n Γ m m' (.mmap A B kk w) &&
          lowersCheck S n Γ x x' kk && lowersCheck S n Γ y y' w
      | _ => false
    | .MapMerge t a b, .FunctionInvocation g _ [t', a', b'] =>
      match collKind S Γ k (.MapMerge t a b) with
      | some (.mmap A B kk w) =>
        S.merges g kk && Sub (.mmap A B kk w) k && lowersCheck S n Γ t t' (.mset none kk) &&
          lowersCheck S n Γ a a' (.mmap none none kk w) && lowersCheck S n Γ b b' (.mmap A B kk w) &&
          kk.key && w.key && !tabAtB A kk
      | _ => false
    | .FiniteMap [] d K V, .FunctionInvocation g _ [d'] =>
      match collKind S Γ k (.FiniteMap [] d K V) with
      | some (.mmap A B kk w) => S.consts g && Sub (.mmap A B kk w) k &&
        storedAtB S.tenv A K && storedAtB S.tenv B V && (S.constKey g).any (S.keyTyB A) &&
          lowersCheck S n Γ d d' w
      | _ => false
    | .FiniteMap (p :: ps) d K V, .MapUpdated m' x' y' =>
      match (p :: ps).reverse with
      | .ExprPair x y :: revInit =>
        match collKind S Γ k (.FiniteMap (p :: ps) d K V) with
        | some (.mmap A B kk w) =>
          elK S.eqSorts kk && Sub (.mmap A B kk w) k && (!S.isPartial || defTotalB S Γ d) &&
          lowersCheck S n Γ (.FiniteMap revInit.reverse d K V) m' (.mmap A B kk w) &&
          lowersCheck S n Γ x x' kk &&
          lowersCheck S n Γ y y' w
        | _ => false
      | [] => false
    | .Lambda ps b, .FunctionInvocation c tps args =>
      match S.lamOf c (.Lambda ps b) with
      | some k0 => Sub k0 k && tps.isEmpty &&
          capsEq S c Γ args (S.lamArgs c) &&
          (S.lamArgs c).all fun p => occurs_free p.1 (.Lambda ps b)
      | none => false
    | e, e' => Sub .prim k && bvArm (lowersCheck S n) Γ e e' (opK S) || bvWArm (lowersCheck S n) Γ e e' k ||
      fpArm S (lowersCheck S n) Γ e e' k ||
      (match e with
        | .Plus a (.IntegerLiteral 0) => Sub .int k && lowersCheck S n Γ a e' (zeroK S)
        | _ => false) ||
      (match e, e' with
        | .Minus (.IntegerLiteral 0) a, .UMinus a' => Sub .int k && lowersCheck S n Γ a a' .int
        | _, _ => false) ||
      -- the signed view of a call or an application whose result is of the kind of its unsigned bits
      (match e' with
        | .BVUnsignedToSigned e0 => match signedWidth S Γ e e0 with
          | some w => Sub (.bv true w) k && lowersCheck S n Γ e e0 (.sbv w)
          | none => false
        | _ => false) ||
      -- the body of an assumption that the query leaves out, where functions are total: Inox
      -- lifts the assumptions of the body of a quantifier that don't read its parameters out of it;
      -- or of a proposition that holds in every environment (`holdsP`)
      (match e with
        | .Assume _ a => !S.isPartial && lowersCheck S n Γ a e' k
        | .PropAssume p a => (!S.isPartial || S.propAsm && S.holdsP p) && lowersCheck S n Γ a e' k
        | _ => false)) ||
      -- a signed bit-vector whose lowering is its unsigned bits, such as an element of a set
      (match k with
        | .sbv w => (signedWidth S Γ e e').isNone &&
          lowersCheck S n Γ e (.BVUnsignedToSigned e') (.bv true w)
        | _ => false) ||
      -- or without the branches that the conditions around them leave out
      match known? S Γ e with
      | some e2 => lowersCheck S n Γ e2 e' k
      | none => false

/-- Whether each of `es` is lowered to the expression of `es'` at its position, with any
values. -/
def lowersAll (S : LSig) : Nat → (Id → Option (Expr × LK)) → List Expr → List Expr → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => true
  | n + 1, Γ, a :: es, a' :: es' => lowersCheck S n Γ a a' .any &&
    lowersAll S n Γ es es'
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


/-- A comparison of two operands, or its negation, and the comparison that it is lowered to. -/
inductive CmpE : (Expr → Expr → Expr) → (Expr → Expr → Expr) → Prop
  | lt : CmpE .LessThan .LessThan
  | gt : CmpE .GreaterThan .GreaterThan
  | le : CmpE .LessEquals .LessEquals
  | ge : CmpE .GreaterEquals .GreaterEquals
  | notLt : CmpE (fun a b => .Not (.LessThan a b)) .GreaterEquals
  | notGt : CmpE (fun a b => .Not (.GreaterThan a b)) .LessEquals
  | notLe : CmpE (fun a b => .Not (.LessEquals a b)) .GreaterThan
  | notGe : CmpE (fun a b => .Not (.GreaterEquals a b)) .LessThan

/-- A disjunction whose first operands are grouped into a disjunction of their own has the value
of the disjunction: its operands are evaluated from left to right, with the same fuel. -/
theorem feval_orA_group {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (xs ys : List Expr),
      feval_orA A G O P fuel env (.Or xs :: ys) = feval_orA A G O P fuel env (xs ++ ys)
  | [], ys => by
    conv => lhs; rw [feval_orA]
    simp [feval_boolA, fevalA, feval_orA]
  | x :: xs, ys => by
    have ih := feval_orA_group (A := A) (G := G) (O := O) (P := P) (fuel := fuel) (env := env) xs ys
    conv => lhs; rw [feval_orA]
    conv => rhs; rw [List.cons_append, feval_orA]
    rw [feval_orA] at ih
    simp only [feval_boolA, fevalA] at ih ⊢
    rw [feval_orA]
    cases hx : feval_boolA A G O P fuel env x with
    | Ok b => cases b <;> simp_all [feval_boolA]
    | Stuck => simp_all [feval_boolA]
    | OutOfFuel => simp_all [feval_boolA]

/-- A conjunction whose first operands are grouped into a conjunction of their own has the value
of the conjunction. -/
theorem feval_andA_group {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (xs ys : List Expr),
      feval_andA A G O P fuel env (.And xs :: ys) = feval_andA A G O P fuel env (xs ++ ys)
  | [], ys => by
    conv => lhs; rw [feval_andA]
    simp [feval_boolA, fevalA, feval_andA]
  | x :: xs, ys => by
    have ih := feval_andA_group (A := A) (G := G) (O := O) (P := P) (fuel := fuel) (env := env) xs ys
    conv => lhs; rw [feval_andA]
    conv => rhs; rw [List.cons_append, feval_andA]
    rw [feval_andA] at ih
    simp only [feval_boolA, fevalA] at ih ⊢
    rw [feval_andA]
    cases hx : feval_boolA A G O P fuel env x with
    | Ok b => cases b <;> simp_all [feval_boolA]
    | Stuck => simp_all [feval_boolA]
    | OutOfFuel => simp_all [feval_boolA]

/-- The disjunction of `es` evaluates as the one whose first `j` operands are grouped. -/
theorem feval_or_group {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (es : List Expr) (j : Nat) :
    fevalA A G O P fuel env (.Or (.Or (es.take j) :: es.drop j)) = fevalA A G O P fuel env (.Or es) := by
  simp only [fevalA]; rw [feval_orA_group, List.take_append_drop]

/-- The conjunction of `es` evaluates as the one whose first `j` operands are grouped. -/
theorem feval_and_group {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (es : List Expr) (j : Nat) :
    fevalA A G O P fuel env (.And (.And (es.take j) :: es.drop j)) = fevalA A G O P fuel env (.And es) := by
  simp only [fevalA]; rw [feval_andA_group, List.take_append_drop]

/-- `LowersAt S Θ Γ e e' k`, where the type parameters in scope have the types `Θ`: the expression `e`
of the input is lowered to `e'`, and its values are of the kind `k`, where each variable `x` of `Γ`
is lowered to the expression `y` of `Γ x = some (y, k)`, of the kind `k`: a variable, or what the
value of a let is lowered to where the lowering inlines it. The functions, the constructors
and the fields of the input are those of `S`, whose types of type parameters (`LSig.tenv`) aren't
read. -/
inductive LowersAt (S : LSig) : List (Id × Ty) → (Id → Option (Expr × LK)) → Expr → Expr → LK →
    Prop where
  | var {Γ : Id → Option (Expr × LK)} {x : Id} {y : Expr} {k : LK} (h : Γ x = some (y, k)) :
      LowersAt S Θ Γ (.Variable x) y k
  /-- A let whose value the lowering inlines. -/
  | letIn {Γ : Id → Option (Expr × LK)} {x : Id} {a a' b e' : Expr} {ka k : LK}
      (ha : LowersAt S Θ Γ a a' ka) (hb : LowersAt S Θ (bindCtx Γ x (some (a', ka))) b e' k)
      (ht : S.strict = true → TotalK Γ a .any) :
      LowersAt S Θ Γ (.Let x a b) e' k
  /-- A let lowered to a let, whose variable stands for the input's, in a context whose variables
  stand for other variables, such as the check of the result of a function at the top of its
  body. -/
  | letLet {Γ : Id → Option (Expr × LK)} {x x' : Id} {a a' b b' : Expr} {ka k : LK}
      (hfr : ∀ z e kz, Γ z = some (e, kz) → ∃ w, e = .Variable w ∧ w ≠ x')
      (ha : LowersAt S Θ Γ a a' ka) (hb :
      LowersAt S Θ (bindCtx Γ x (some (.Variable x', ka))) b b' k) :
      LowersAt S Θ Γ (.Let x a b) (.Let x' a' b') k
  /-- A let whose value the lowering inlines, in a let that evaluates it first, so that it needs no
  totality under partial functions. -/
  | letSeq {Γ : Id → Option (Expr × LK)} {x x' : Id} {a a' b e' : Expr} {ka k : LK}
      (hx : occurs_free x' e' = false) (ha : LowersAt S Θ Γ a a' ka)
      (hb : LowersAt S Θ (bindCtx Γ x (some (a', ka))) b e' k) :
      LowersAt S Θ Γ (.Let x a b) (.Let x' a' e') k
  /-- A let whose variable the lowering drops. -/
  | letDrop {Γ : Id → Option (Expr × LK)} {x : Id} {a b e' : Expr} {k : LK}
      (hb : LowersAt S Θ (bindCtx Γ x none) b e' k) (ht : S.strict = true → TotalK Γ a .any) :
      LowersAt S Θ Γ (.Let x a b) e' k
  /-- A let which the lowering inlines in the body of the let, whose lambdas that capture the
  variable then have the let around them (`substL`): applications of the lambda of a let are then
  those of `beta`. Under partial functions, the value of the let can't get stuck, or the body
  always reads it. -/
  | letSubst {Γ : Id → Option (Expr × LK)} {x : Id} {a b b' e' : Expr} {k : LK}
      {m : Nat} (hs : Inox.Simplified.substL x a m b = some b')
      (hb : LowersAt S Θ Γ b' e' k)
      (ht : S.strict = true → TotalK Γ a .any ∨ ∃ n, dropB S.noInvB n Γ a b' = true) :
      LowersAt S Θ Γ (.Let x a b) e' k
  /-- A let of a field `f` of an expression, which the lowering inlines, under partial functions,
  in a body that always reads another field `g` of the expression first, where the values of its
  instance without `f` have no `g` either (`LSig.sibB`): where the field gets stuck, so does the
  body. -/
  | letSib {Γ : Id → Option (Expr × LK)} {x f g s : Id} {y y' b b' e' : Expr} {k : LK} {m n : Nat}
      (hs : Inox.Simplified.substL x (.ADTSelector y f) m b = some b')
      (hy : LowersAt S Θ Γ y y' (.data s)) (hfg : S.sibB s f g = true)
      (hst : strictB S.noInvB n Γ (.ADTSelector y g) b' = true)
      (hb : LowersAt S Θ Γ b' e' k) :
      LowersAt S Θ Γ (.Let x (.ADTSelector y f) b) e' k
  | int {Γ : Id → Option (Expr × LK)} (n : Int) :
      LowersAt S Θ Γ (.IntegerLiteral n) (.IntegerLiteral n) .int
  | bool {Γ : Id → Option (Expr × LK)} (b : Bool) :
      LowersAt S Θ Γ (.BooleanLiteral b) (.BooleanLiteral b) .bool
  /-- A fraction, which the semantics reduces (`real`). -/
  | frac {Γ : Id → Option (Expr × LK)} (n d : Int) :
      LowersAt S Θ Γ (.FractionLiteral n d) (.FractionLiteral n d) .real
  | bvLit {Γ : Id → Option (Expr × LK)} (s : Bool) (w x : Int) :
      LowersAt S Θ Γ (.BVLiteral s w x) (.BVLiteral s w x) .prim
  /-- A signed bit-vector, as Logos reads it: the signed view of an unsigned one. -/
  | bvSignedLit {Γ : Id → Option (Expr × LK)} (w x : Int) :
      LowersAt S Θ Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) .prim
  /-- The unsigned view of what is lowered to the signed view of an unsigned bit-vector. -/
  | toUnsigned {Γ : Id → Option (Expr × LK)} {a a' : Expr}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') .prim) :
      LowersAt S Θ Γ (.BVSignedToUnsigned a) a' .prim
  | toSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int) (ha :
      LowersAt S Θ Γ a a' (sK S w)) :
      LowersAt S Θ Γ (.BVUnsignedToSigned a) (.BVUnsignedToSigned a') .prim
  /-- A signed bit-vector of a width, at the kind of its unsigned bits. -/
  | sbvOf {Γ : Id → Option (Expr × LK)} {a a' : Expr} {w : Int}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true w)) : LowersAt S Θ Γ a a' (.sbv w)
  /-- What is lowered to unsigned bits, as the signed bit-vector of a width. -/
  | ofSbv {Γ : Id → Option (Expr × LK)} {a a' : Expr} {w : Int} (ha :
      LowersAt S Θ Γ a a' (.sbv w)) :
      LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true w)
  /-- A bit-vector whose signedness and width the form of the expression tells. -/
  | bvTyped {Γ : Id → Option (Expr × LK)} {e e' : Expr} {s : Bool} {w : Int}
      (h : LowersAt S Θ Γ e e' .prim) (ht : bvTy Γ e = some (s, w)) : LowersAt S Θ Γ e e' (.bv s w)
  /-- Signed bit-vectors are equal where their unsigned views are. -/
  | eqSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') .prim)
      (hb : LowersAt S Θ Γ b (.BVUnsignedToSigned b') .prim) :
      LowersAt S Θ Γ (.Equals a b) (.Equals a' b') .prim
  /-- A binary operation on bit-vectors, of operands lowered as themselves. -/
  | bin {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin) (ha :
      LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (o.e a b) (o.e a' b') .prim
  /-- A binary operation on signed bit-vectors: the signed view of the operation on their
  unsigned views, whose bits are the same. -/
  | binSigned {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (o : BvBin)
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') .prim)
      (hb : LowersAt S Θ Γ b (.BVUnsignedToSigned b') .prim) :
      LowersAt S Θ Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) .prim
  /-- A unary operation on bit-vectors, of an operand lowered as itself. -/
  | un {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ha : LowersAt S Θ Γ a a' (opK S)) :
      LowersAt S Θ Γ (o.e a) (o.e a') .prim
  /-- A unary operation on a signed bit-vector whose bits don't depend on its signedness. -/
  | unSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (o : BvUn) (ho : o.flips = true)
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') .prim) :
      LowersAt S Θ Γ (o.e a) (.BVUnsignedToSigned (o.e a')) .prim
  /-- The low bits of a signed bit-vector of a known width: those of its unsigned view. -/
  | narrowSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') .prim)
      (hw : widthE a' = some u) (hv : v ≤ u) :
      LowersAt S Θ Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) .prim
  /-- A character, as the unsigned bit-vector of 16 bits of its code. -/
  | charLit {Γ : Id → Option (Expr × LK)} {c : Int} (h : 0 ≤ c ∧ c < 65536) :
      LowersAt S Θ Γ (.CharLiteral c) (.BVLiteral false 16 c) .char
  /-- The value of the unit type, as the constructor of `Unit`, which the script reads as the
  empty tuple. -/
  | unitLit {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ .UnitLiteral (.Tuple []) .unit
  /-- An unsigned bit-vector of the width `w`. -/
  | bvLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      LowersAt S Θ Γ (.BVLiteral false w x) (.BVLiteral false w x) (.bv false w)
  /-- A signed bit-vector of the width `w`, as Logos reads it. -/
  | bvSignedLitW {Γ : Id → Option (Expr × LK)} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      LowersAt S Θ Γ (.BVLiteral true w x) (.BVUnsignedToSigned (.BVLiteral false w x)) (.bv true w)
  /-- A binary operation on unsigned bit-vectors of the width `w`. -/
  | binW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : LowersAt S Θ Γ a a' (.bv false w)) (hb : LowersAt S Θ Γ b b' (.bv false w)) :
      LowersAt S Θ Γ (o.e a b) (o.e a' b') (.bv false w)
  /-- A binary operation on signed bit-vectors of the width `w`. -/
  | binSignedW {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {w : Int} (o : BvBin)
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true w))
      (hb : LowersAt S Θ Γ b (.BVUnsignedToSigned b') (.bv true w)) :
      LowersAt S Θ Γ (o.e a b) (.BVUnsignedToSigned (o.e a' b')) (.bv true w)
  /-- An unsigned bit-vector of the width `w` is the operation `o` on it and the neutral element
  of `o`, which Logos reads as the last operand of `o`. -/
  | neutral {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : LowersAt S Θ Γ e e' (.bv false w)) :
      LowersAt S Θ Γ e (o.e e' (.BVLiteral false w n)) (.bv false w)
  /-- The same of the unsigned view of a signed bit-vector. -/
  | neutralSigned {Γ : Id → Option (Expr × LK)} {e e' : Expr} {w n : Int} (o : BvBin)
      (hn : o.unit w = some n) (h : LowersAt S Θ Γ e (.BVUnsignedToSigned e') (.bv true w)) :
      LowersAt S Θ Γ e (.BVUnsignedToSigned (o.e e' (.BVLiteral false w n))) (.bv true w)
  /-- A unary operation on an unsigned bit-vector of the width `u`. -/
  | unW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int} (o : BvUn)
      (hv : o.width u = some v) (ha : LowersAt S Θ Γ a a' (.bv false u)) :
      LowersAt S Θ Γ (o.e a) (o.e a') (.bv false v)
  /-- A unary operation on a signed bit-vector of the width `u` whose bits don't depend on its
  signedness. -/
  | unSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u : Int} (o : BvUn)
      (ho : o.flips = true) (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true u)) :
      LowersAt S Θ Γ (o.e a) (.BVUnsignedToSigned (o.e a')) (.bv true u)
  /-- The low bits of a signed bit-vector of the width `u`: those of its unsigned view. -/
  | narrowSignedW {Γ : Id → Option (Expr × LK)} {a a' : Expr} {u v : Int}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true u)) (hv : 0 < v) (hvu : v ≤ u) :
      LowersAt S Θ Γ (.BVNarrowingCast a v) (.BVUnsignedToSigned (.BVNarrowingCast a' v)) (.bv
      true v)
  /-- A conditional of signed bit-vectors: the signed view of the conditional of their unsigned
  views. -/
  | pullIte {Γ : Id → Option (Expr × LK)} {e c' a' b' : Expr} {k : LK}
      (h : LowersAt S Θ Γ e (.IfExpr c' (.BVUnsignedToSigned a') (.BVUnsignedToSigned b')) k) :
      LowersAt S Θ Γ e (.BVUnsignedToSigned (.IfExpr c' a' b')) k
  /-- A signed bit-vector is the signed view of its unsigned view. -/
  | resign {Γ : Id → Option (Expr × LK)} {e e' : Expr} (h : LowersAt S Θ Γ e e' .prim)
      (hs : signedOut e' = true) :
      LowersAt S Θ Γ e (.BVUnsignedToSigned (.BVSignedToUnsigned e')) .prim
  /-- An error has no value, whatever it is lowered to. -/
  | error {Γ : Id → Option (Expr × LK)} (e' : Expr) (k : LK)
      (he : S.isPartial = true → ∃ x, e' = .Assume (.BooleanLiteral false) x) :
      LowersAt S Θ Γ .Error e' k
  | weaken {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k k' : LK} (h : LowersAt S Θ Γ e e' k)
      (hs : Sub k k' = true) : LowersAt S Θ Γ e e' k'
  /-- A primitive value is of the kind of what `e` gives (`shapeK`). -/
  | shape {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : LowersAt S Θ Γ e e' .prim)
      (hs : shapeK Γ e = some k) : LowersAt S Θ Γ e e' k
  /-- What an operation of `bvOf` gives is a bit-vector where its first operand is one. -/
  | opBv {Γ : Id → Option (Expr × LK)} {e e' a a' : Expr} {o : Option Bool × Option Int} {s : Bool}
      {w : Int}
      (h : LowersAt S Θ Γ e e' .prim) (ho : bvOf e = some (a, o))
      (ha : LowersAt S Θ Γ a a' (.bv s w)) :
      LowersAt S Θ Γ e e' (.bv (o.1.getD s) (o.2.getD w))
  | plusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Plus a b) (.Plus a' b') .int
  /-- A sum of two integers, as Logos reads it. -/
  | plusZero {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) :
      LowersAt S Θ Γ (.Plus a b) (.Plus a' (.Plus b' (.IntegerLiteral 0))) .int
  | plus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Plus a b) (.Plus a' b') .prim
  /-- The sum of a value and zero, as the value, which Inox simplifies it to (the sum is only
  defined where the value is an integer). -/
  | plusZeroId {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' (zeroK S)) :
      LowersAt S Θ Γ (.Plus a (.IntegerLiteral 0)) a' .int
  | minusInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Minus a b) (.Minus a' b') .int
  | minus {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Minus a b) (.Minus a' b') .prim
  | timesInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Times a b) (.Times a' b') .int
  | times {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Times a b) (.Times a' b') .prim
  | uminusInt {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .int) :
      LowersAt S Θ Γ (.UMinus a) (.UMinus a') .int
  /-- The difference of zero and an integer, as its negation, which Logos prints it as. -/
  | minusZeroNeg {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .int) :
      LowersAt S Θ Γ (.Minus (.IntegerLiteral 0) a) (.UMinus a') .int
  /-- The integer of a bit-vector, which is that of the bit-vector it is lowered to, the same
  value. -/
  | bv2int {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .any) :
      LowersAt S Θ Γ (.BVToInt a) (.BVToInt a') .int
  /-- The integer of a signed bit-vector of the width `w`, as Inox prints it (`signedInt`): that of
  its unsigned bits, less `2 ^ w` where it is negative. -/
  | bv2intSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} {w : Int}
      (ha : LowersAt S Θ Γ a (.BVUnsignedToSigned a') (.bv true w)) :
      LowersAt S Θ Γ (.BVToInt a) (signedInt a' w) .int
  /-- The bit-vector of an integer. -/
  | int2bv {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int) (s : Bool)
      (ha : LowersAt S Θ Γ a a' .int) : LowersAt S Θ Γ (.IntToBV w s a) (.IntToBV w s a') .prim
  /-- The signed bit-vector of an integer, as Logos reads it: the signed view of the unsigned
  one. -/
  | int2bvSigned {Γ : Id → Option (Expr × LK)} {a a' : Expr} (w : Int)
      (ha : LowersAt S Θ Γ a a' .int) :
      LowersAt S Θ Γ (.IntToBV w true a) (.BVUnsignedToSigned (.IntToBV w false a')) .prim
  /-- A string literal, the same string. -/
  | strLit {Γ : Id → Option (Expr × LK)} (cs : List Int) :
      LowersAt S Θ Γ (.StringLiteral cs) (.StringLiteral cs) .prim
  /-- The concatenation of strings, those that they are lowered to. -/
  | strConcat {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .prim)
      (hb : LowersAt S Θ Γ b b' .prim) :
      LowersAt S Θ Γ (.StringConcat a b) (.StringConcat a' b') .prim
  /-- A concatenation of two strings, as Logos reads it: of a list of strings that ends with the
  empty one. -/
  | concatNil {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .prim)
      (hb : LowersAt S Θ Γ b b' .prim) :
      LowersAt S Θ Γ (.StringConcat a b) (.StringConcat a' (.StringConcat b' (.StringLiteral
      []))) .prim
  /-- The length of a string. -/
  | strLen {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .prim) :
      LowersAt S Θ Γ (.StringLength a) (.StringLength a') .int
  /-- A substring, between integers. -/
  | substr {Γ : Id → Option (Expr × LK)} {a a' b b' c c' : Expr} (ha : LowersAt S Θ Γ a a' .prim)
      (hb : LowersAt S Θ Γ b b' .int) (hc : LowersAt S Θ Γ c c' .int) :
      LowersAt S Θ Γ (.SubString a b c) (.SubString a' b' c') .prim
  /-- A string literal of characters of SMT-LIB. -/
  | strLitS {Γ : Id → Option (Expr × LK)} {cs : List Int} (hb : ∀ c ∈ cs, 0 ≤ c ∧ c < 196608) :
      LowersAt S Θ Γ (.StringLiteral cs) (.StringLiteral cs) .str
  /-- A concatenation, lowered as a primitive value, of strings of characters of SMT-LIB. -/
  | strConcatS {Γ : Id → Option (Expr × LK)} {a a' b b' e' : Expr}
      (h : LowersAt S Θ Γ (.StringConcat a b) e' .prim) (ha : LowersAt S Θ Γ a a' .str)
      (hb : LowersAt S Θ Γ b b' .str) : LowersAt S Θ Γ (.StringConcat a b) e' .str
  /-- A substring, lowered as a primitive value, of a string of characters of SMT-LIB. -/
  | substrS {Γ : Id → Option (Expr × LK)} {a a' b c e' : Expr}
      (h : LowersAt S Θ Γ (.SubString a b c) e' .prim) (ha : LowersAt S Θ Γ a a' .str) :
      LowersAt S Θ Γ (.SubString a b c) e' .str
  | uminus {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' (opK S)) :
      LowersAt S Θ Γ (.UMinus a) (.UMinus a') .prim
  /-- A sum, difference, product or quotient of real numbers, which the semantics reduces
  (`real`): the operation, lowered as a primitive value, of operands that are reduced fractions
  of positive denominators. -/
  | ratBin {Γ : Id → Option (Expr × LK)} {e e' a a' b b' : Expr} (h : LowersAt S Θ Γ e e' .prim)
      (ho : ratBinOf e = some (a, b)) (ha : LowersAt S Θ Γ a a' .real) (hb :
      LowersAt S Θ Γ b b' .real) :
      LowersAt S Θ Γ e e' .real
  /-- The negation of a reduced fraction of a positive denominator, which is one. -/
  | ratNeg {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .real) :
      LowersAt S Θ Γ (.UMinus a) (.UMinus a') .real
  /-- A sum of two real numbers, as Logos reads it: of a list that ends with the fraction zero. -/
  | plusZeroReal {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {d : Int} (hd : d ≠ 0)
      (ha : LowersAt S Θ Γ a a' .real) (hb : LowersAt S Θ Γ b b' .real) :
      LowersAt S Θ Γ (.Plus a b) (.Plus a' (.Plus b' (.FractionLiteral 0 d))) .real
  /-- A product of two real numbers, as Logos reads it: of a list that ends with the fraction
  one. -/
  | timesOneReal {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {d : Int} (hd : d ≠ 0)
      (ha : LowersAt S Θ Γ a a' .real) (hb : LowersAt S Θ Γ b b' .real) :
      LowersAt S Θ Γ (.Times a b) (.Times a' (.Times b' (.FractionLiteral d d))) .real
  /-- A product of two integers, as Logos reads it. -/
  | timesOne {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) :
      LowersAt S Θ Γ (.Times a b) (.Times a' (.Times b' (.IntegerLiteral 1))) .int
  | divInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Division a b) (.Division a' b') .int
  | modInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Modulo a b) (.Modulo a' b') .int
  | remInt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .int)
      (hb : LowersAt S Θ Γ b b' .int) : LowersAt S Θ Γ (.Remainder a b) (.Remainder a' b') .int
  | div {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Division a b) (.Division a' b') .prim
  | rem {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Remainder a b) (.Remainder a' b') .prim
  | mod {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.Modulo a b) (.Modulo a' b') .prim
  | lt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) : LowersAt S Θ Γ (.LessThan a b) (.LessThan a' b') .prim
  | gt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.GreaterThan a b) (.GreaterThan a' b') .prim
  | le {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.LessEquals a b) (.LessEquals a' b') .prim
  | ge {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.GreaterEquals a b) (.GreaterEquals a' b') .prim
  /-- A comparison of two characters, as the one of their codes, which are unsigned bit-vectors. -/
  | cmpChar {Γ : Id → Option (Expr × LK)} {o o' : Expr → Expr → Expr} {e a a' b b' : Expr}
      (ho : CmpE o o') (he : e = o a b) (ha : LowersAt S Θ Γ a a' .char)
      (hb : LowersAt S Θ Γ b b' .char) :
      LowersAt S Θ Γ e (o' a' b') .prim
  | not {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ a a' .any) :
      LowersAt S Θ Γ (.Not a) (.Not a') .prim
  /-- The negation of a comparison, as Logos reads it: the opposite comparison. -/
  | notGt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.Not (.GreaterThan a b)) (.LessEquals a' b') .prim
  | notGe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.Not (.GreaterEquals a b)) (.LessThan a' b') .prim
  | notLt {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.Not (.LessThan a b)) (.GreaterEquals a' b') .prim
  | notLe {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' (opK S))
      (hb : LowersAt S Θ Γ b b' (opK S)) :
      LowersAt S Θ Γ (.Not (.LessEquals a b)) (.GreaterThan a' b') .prim
  /-- A double negation of an expression whose values are Booleans, as that expression. -/
  | notNot {Γ : Id → Option (Expr × LK)} {a a' : Expr} (hh : boolHead a = true)
      (ha : LowersAt S Θ Γ a a' .any) : LowersAt S Θ Γ (.Not (.Not a)) a' .prim
  /-- A negation, as what is implied by true. -/
  | notTrue {Γ : Id → Option (Expr × LK)} {a a' : Expr} (ha : LowersAt S Θ Γ (.Not a) a' .any) :
      LowersAt S Θ Γ (.Not a) (.Implies (.BooleanLiteral true) a') .prim
  /-- An implication, as the disjunction of the negation of its premise and its conclusion. -/
  | implOr {Γ : Id → Option (Expr × LK)} {a b na b' : Expr} (ha : LowersAt S Θ Γ (.Not a) na .any)
      (hb : LowersAt S Θ Γ b b' .any) : LowersAt S Θ Γ (.Implies a b) (.Or [na, b']) .prim
  /-- A conditional whose else branch is `true` and whose then branch is a Boolean, as the
  disjunction of the negation of its condition and its then branch. -/
  | iteOr {Γ : Id → Option (Expr × LK)} {c a nc a' : Expr} (hh : boolHead a = true)
      (hc : LowersAt S Θ Γ (.Not c) nc .any) (ha : LowersAt S Θ Γ a a' .any) :
      LowersAt S Θ Γ (.IfExpr c a (.BooleanLiteral true)) (.Or [nc, a']) .prim
  /-- A conditional whose then branch is `true` and whose else branch is a Boolean, as the
  disjunction of its condition and its else branch. -/
  | iteOrElse {Γ : Id → Option (Expr × LK)} {c b c' b' : Expr} (hh : boolHead b = true)
      (hc : LowersAt S Θ Γ c c' .any) (hb : LowersAt S Θ Γ b b' .any) :
      LowersAt S Θ Γ (.IfExpr c (.BooleanLiteral true) b) (.Or [c', b']) .prim
  /-- The negation of an implication, as the conjunction of its premise and the negation of its
  conclusion. -/
  | notImpl {Γ : Id → Option (Expr × LK)} {a b a' nb : Expr} (ha : LowersAt S Θ Γ a a' .any)
      (hb : LowersAt S Θ Γ (.Not b) nb .any) :
      LowersAt S Θ Γ (.Not (.Implies a b)) (.And [a', nb]) .prim
  /-- An implication, as what is implied by true. -/
  | implTrue {Γ : Id → Option (Expr × LK)} {a b e' : Expr}
      (h : LowersAt S Θ Γ (.Implies a b) e' .any) :
      LowersAt S Θ Γ (.Implies a b) (.Implies (.BooleanLiteral true) e') .prim
  /-- The negation of a conjunction, as the disjunction of the negations. -/
  | notAndNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.Not (.And [])) (.Or []) .prim
  | notAndCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : LowersAt S Θ Γ (.Not a) a' .any) (hr :
      LowersAt S Θ Γ (.Not (.And es)) (.Or es') .prim) :
      LowersAt S Θ Γ (.Not (.And (a :: es))) (.Or (a' :: es')) .prim
  | implies {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .any)
      (hb : LowersAt S Θ Γ b b' .any) : LowersAt S Θ Γ (.Implies a b) (.Implies a' b') .prim
  /-- An implication whose premise is true (`LSig.trueB`): its conclusion. -/
  | impTrue {Γ : Id → Option (Expr × LK)} {a b e' : Expr} {n : Nat} (ha : S.trueB Γ n a = true)
      (hb : LowersAt S Θ Γ b e' .bool) : LowersAt S Θ Γ (.Implies a b) e' .bool
  /-- A conditional with a Boolean literal as a branch, as a conjunction or a disjunction (`iteFold`), of
  which the operands may be spread. -/
  | iteJunct {Γ : Id → Option (Expr × LK)} {e c a c' a' : Expr} {j : Bool} {ka : LK}
      {es fs : List Expr} (hf : iteFold e = some (j, c, a))
      (hk : ka = .bool ∨ boolHead a = true ∧ ka = .any) (hs : Spread j c' es) (hs' : Spread j a' fs)
      (hc : LowersAt S Θ Γ c c' .any) (ha : LowersAt S Θ Γ a a' ka) :
      LowersAt S Θ Γ e (junct j (es ++ fs)) .prim
  /-- The selection of a field of a construction: the argument of the construction (`LSig.selAt`). -/
  | selCtor {Γ : Id → Option (Expr × LK)} {c : Id} {tps : List Ty} {as : List Expr} {f : Id}
      {a e' : Expr} {k : LK} (hs : S.selAt Γ c tps as f = some a) (ha : LowersAt S Θ Γ a e' k) :
      LowersAt S Θ Γ (.ADTSelector (.ADT c tps as) f) e' k
  | andNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.And []) (.And []) .prim
  | andCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : LowersAt S Θ Γ a a' .any) (hr : LowersAt S Θ Γ (.And es) (.And es') .prim) :
      LowersAt S Θ Γ (.And (a :: es)) (.And (a' :: es')) .prim
  /-- The second of two conjuncts, lowered under the condition that the first holds, as where
  Logos guards a call by its path. -/
  | andGuard {Γ : Id → Option (Expr × LK)} {a a' c' b b' : Expr}
      (ha : LowersAt S Θ Γ a a' .any) (hc : LowersAt S Θ Γ a c' .any) (hb :
      LowersAt S Θ Γ b b' .any) :
      LowersAt S Θ Γ (.And [a, b]) (.And [a', .IfExpr c' b' (.BooleanLiteral false)]) .prim
  | orNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.Or []) (.Or []) .prim
  | orCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : LowersAt S Θ Γ a a' .any) (hr : LowersAt S Θ Γ (.Or es) (.Or es') .prim) :
      LowersAt S Θ Γ (.Or (a :: es)) (.Or (a' :: es')) .prim
  /-- A disjunction whose first `j` operands the query groups into a disjunction of their own, as
  Inox encodes the operands before one that needs a path of its own (`feval_or_group`). -/
  | orGroup {Γ : Id → Option (Expr × LK)} {es : List Expr} {e' : Expr} {k : LK} (j : Nat)
      (h : LowersAt S Θ Γ (.Or (.Or (es.take j) :: es.drop j)) e' k) : LowersAt S Θ Γ (.Or es) e' k
  /-- A disjunction of the test that an expression is not of a constructor `C` and of a let of a
  field `f` of the expression, which the values of its instance of `C` have (`LSig.ctorFieldB`),
  as the disjunction with the let inlined: the let is read only where the field is there. -/
  | orGuardLet {Γ : Id → Option (Expr × LK)} {x C f s : Id} {y y' b b' e' : Expr} {k : LK} {m : Nat}
      (hy : LowersAt S Θ Γ y y' (.data s)) (hf : S.ctorFieldB s C f = true)
      (hs : Inox.Simplified.substL x (.ADTSelector y f) m b = some b')
      (h : LowersAt S Θ Γ (.Or [.Not (.IsConstructor y C), b']) e' k) :
      LowersAt S Θ Γ (.Or [.Not (.IsConstructor y C), .Let x (.ADTSelector y f) b]) e' k
  /-- A conjunction whose first `j` operands the query groups (`feval_and_group`). -/
  | andGroup {Γ : Id → Option (Expr × LK)} {es : List Expr} {e' : Expr} {k : LK} (j : Nat)
      (h : LowersAt S Θ Γ (.And (.And (es.take j) :: es.drop j)) e' k) :
      LowersAt S Θ Γ (.And es) e' k
  /-- An expression whose conditions decide some of its branches (`known`), as the one with these
  branches. -/
  | known {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
      (hp : Inox.FMono.propForm e = false)
      (h : LowersAt S Θ Γ (Inox.Lowered.known (S.at Θ) (dataCtx Γ) [] e) e' k) :
      LowersAt S Θ Γ e e' k
  | ite {Γ : Id → Option (Expr × LK)} {c c' a a' b b' : Expr} {k : LK}
      (hc : LowersAt S Θ Γ c c' .any) (ha : LowersAt S Θ Γ a a' k) (hb : LowersAt S Θ Γ b b' k) :
      LowersAt S Θ Γ (.IfExpr c a b) (.IfExpr c' a' b') k
  /-- A conditional on a variable, whose first branch is lowered where the variable is
  `true`. -/
  | iteVar {Γ : Id → Option (Expr × LK)} {x : Id} {c' a a' b b' : Expr} {k : LK}
      (hc : LowersAt S Θ Γ (.Variable x) c' .any) (ha : LowersAt S Θ (trueCtx Γ x) a a' k)
      (hb : LowersAt S Θ Γ b b' k) : LowersAt S Θ Γ (.IfExpr (.Variable x) a b) (.IfExpr c' a' b') k
  | assume {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK}
      (hp : LowersAt S Θ Γ p p' .any) (ha : LowersAt S Θ Γ a a' k) :
      LowersAt S Θ Γ (.Assume p a) (.Assume p' a') k
  /-- An assumption that the lowering leaves out, such as the check of the refinement of a
  function's result: where the assumption holds, the expression has the value of its body. -/
  | dropAssume {Γ : Id → Option (Expr × LK)} {p a a' : Expr} {k : LK}
      (hnp : S.isPartial = false) (ha : LowersAt S Θ Γ a a' k) : LowersAt S Θ Γ (.Assume p a) a' k
  /-- An assumption of a proposition that the lowering leaves out, such as the check of a
  quantified refinement of a function's result. -/
  | dropPropAssume {Γ : Id → Option (Expr × LK)} {p a a' : Expr} {k : LK}
      (hnp : S.isPartial = false ∨ S.propAsm = true ∧ S.holdsP p = true) (ha : LowersAt S Θ Γ a a' k) :
      LowersAt S Θ Γ (.PropAssume p a) a' k
  /-- A universal quantifier over the integers, the Booleans and the types of `LSig.qtys`: a proposition, whose body is
  one or has a primitive value, under the functions that guard its parameters (`quantBody`), where the
  instances that fail do in the query too (`LSig.loose`). Under
  partial functions, its instances that get stuck don't count, so the lowering has to keep those that do
  (`LSig.isPartial`). -/
  | forallQ {Γ : Id → Option (Expr × LK)} {ps ps' : List Param} {ks : List LK}
      {gs : List (Option Id)} {b b' : Expr}
      (hl : S.loose = false) (hT : QuantPs S.qtys Θ ps ps' ks gs) (hq : S.quants = true)
      (hn : guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup)
      (hb : LowersAt S Θ (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b' (propK b)) :
      LowersAt S Θ Γ (.Forall ps b) (.Forall ps'
        (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b')) .any
  /-- An assumption of a proposition. -/
  | propAssume {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK}
      (hpa : S.propAsm = true) (hp : LowersAt S Θ Γ p p' (propK p)) (ha : LowersAt S Θ Γ a a' k) :
      LowersAt S Θ Γ (.PropAssume p a) (.PropAssume p' a') k
  /-- An assumption of a call of a lemma, at arguments of the input whose values don't depend on
  the fuel (`fuelFree`), lowered to the assumption that the call of the lemma of the query gives `true`. -/
  | lemmaAssume {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} {a a' : Expr} {k : LK} (hpa : S.propAsm = true)
      (hf : S.lemmas f = some (g, ks)) (hfr : ∀ e ∈ es, Inox.FMono.fuelFree e = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hb : LowersAt S Θ Γ a a' k) :
      LowersAt S Θ Γ (.PropAssume (.FunctionInvocation f tps es) a)
        (.Assume (.FunctionInvocation g tps' es') a') k
  /-- The negation of a proposition. -/
  | propNot {Γ : Id → Option (Expr × LK)} {a a' : Expr}
      (ha : LowersAt S Θ Γ a a' (propK a)) : LowersAt S Θ Γ (.PropNot a) (.PropNot a') .any
  /-- An implication of propositions. -/
  | propImplies {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : LowersAt S Θ Γ a a' (propK a)) (hb : LowersAt S Θ Γ b b' (propK b)) :
      LowersAt S Θ Γ (.PropImplies a b) (.PropImplies a' b') .any
  /-- An equivalence of propositions. -/
  | propEquals {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr}
      (ha : LowersAt S Θ Γ a a' (propK a)) (hb : LowersAt S Θ Γ b b' (propK b)) :
      LowersAt S Θ Γ (.PropEquals a b) (.PropEquals a' b') .any
  /-- A conditional of propositions. -/
  | propIf {Γ : Id → Option (Expr × LK)} {c c' a a' b b' : Expr}
      (hc : LowersAt S Θ Γ c c' (propK c)) (ha : LowersAt S Θ Γ a a' (propK a))
      (hb : LowersAt S Θ Γ b b' (propK b)) :
      LowersAt S Θ Γ (.PropIf c a b) (.PropIf c' a' b') .any
  /-- Conjunctions and disjunctions of propositions. -/
  | propAndNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.PropAnd []) (.PropAnd []) .any
  | propAndCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : LowersAt S Θ Γ a a' (propK a)) (hr : LowersAt S Θ Γ (.PropAnd es) (.PropAnd es') .any) :
      LowersAt S Θ Γ (.PropAnd (a :: es)) (.PropAnd (a' :: es')) .any
  | propOrNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.PropOr []) (.PropOr []) .any
  | propOrCons {Γ : Id → Option (Expr × LK)} {a a' : Expr} {es es' : List Expr}
      (ha : LowersAt S Θ Γ a a' (propK a)) (hr : LowersAt S Θ Γ (.PropOr es) (.PropOr es') .any) :
      LowersAt S Θ Γ (.PropOr (a :: es)) (.PropOr (a' :: es')) .any
  | tupleNil {Γ : Id → Option (Expr × LK)} : LowersAt S Θ Γ (.Tuple []) (.Tuple []) (.tuple [])
  | tupleCons {Γ : Id → Option (Expr × LK)} {e e' : Expr} {es es' : List Expr} {k : LK}
      {ks : List LK} (he : LowersAt S Θ Γ e e' k)
      (hr : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks))
  /-- A call of a function, whatever its type arguments or at those of an instance. -/
  | call {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {k : LK} {tps tps' : List Ty}
      {es es' : List Expr} {o : Option (List Ty)} (hf : S.funs f o = some (g, ks, k))
      (hi : ∀ θ, o = some θ → TysAt Θ tps θ)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.FunctionInvocation f tps es) (.FunctionInvocation g tps' es') k
  /-- A call of a function of the input that is lowered to a call of a free function of the
  program of Logos that the graph answers as the function (`LSig.gfuns`), at the lowered
  arguments: what the graph answers is the lowering of the value of the call (`GfCalls`). -/
  | callG {Γ : Id → Option (Expr × LK)} {f g : Id} {ks : List LK} {k : LK} {tps tps' : List Ty}
      {es es' : List Expr} (hf : S.gfuns f = some (g, ks, k))
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.FunctionInvocation f tps es) (.FunctionInvocation g tps' es') k
  /-- An application of a function value, of the code kind of `g`, which is a call of `g` with
  its code and the arguments. -/
  | app {Γ : Id → Option (Expr × LK)} {f f' : Expr} {g : Id} {ks : List LK} {k : LK}
      {tps' : List Ty} {es es' : List Expr} (hf : LowersAt S Θ Γ f f' (.code g))
      (hg : S.apps g = some (ks, k)) (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.Application f es) (.FunctionInvocation g tps' (f' :: es')) k
  /-- An application of a function value of the kind `.fn h n`, which is lowered to a closure
  that applies it through `h` (`mkClo`): the application of the closure to the arguments. -/
  | appFn {Γ : Id → Option (Expr × LK)} {f f' : Expr} {h : Id} {n : Nat} {ks : List LK} {k : LK}
      {es es' : List Expr} (hf : LowersAt S Θ Γ f f' (.fn h n)) (hg : S.apps h = some (ks, k))
      (hn : ks.length = n) (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.Application f es) (.Application f' es') k
  /-- The application of a lambda: its body, where its parameters are its arguments, variables
  or integers, and the variables that it captures are those of `Γ`. -/
  | beta {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {es : List Expr} {e' : Expr}
      {k : LK} (hβ : S.betas (.Lambda ps b) = true) (hb : LowersAt S Θ (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b e' k)
      (ht : ArgsTotal S Γ es) (hl : S.isPartial = true → ps.length = es.length) :
      LowersAt S Θ Γ (.Application (.Lambda ps b) es) e' k
  /-- The application of a call of a function of the input without parameters whose body is a
  lambda: the body of the lambda, where its parameters are the arguments, variables or
  integers. -/
  | betaInl {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {ps : List Param} {b : Expr}
      {es : List Expr} {e' : Expr} {k : LK} (hf : S.inl f = some ([], .Lambda ps b))
      (hβ : S.betas (.Lambda ps b) = true)
      (hb : LowersAt S (S.inlEnv Θ f tps) (inlineCtx Γ (param_ids ps) es) b e' k)
      (ht : ArgsTotal S Γ es) (hl : S.isPartial = true → ps.length = es.length) :
      LowersAt S Θ Γ (.Application (.FunctionInvocation f tps []) es) e' k
  /-- A call of an uninterpreted function without type arguments: the call of the function that
  applications of function values of the code of its interpretation call, with that code, which
  a function of no parameters gives, and the arguments. -/
  | unint {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps' tpc : List Ty} {es es' : List Expr} (hu : S.unints f = some (c, g))
      (hg : S.apps g = some (ks, k)) (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.UninterpretedCall f [] es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function with type arguments, of their types at an
  instance: the call of the function that applications of function values of the code of its
  interpretation at that instance call, with that code, which a function of no parameters gives,
  and the arguments. -/
  | unintT {Γ : Id → Option (Expr × LK)} {f c g : Id} {ks : List LK} {k : LK}
      {tps θ tps' tpc : List Ty} {es es' : List Expr} (hu : S.unintsT f θ = some (c, g))
      (ht : TysAt Θ tps θ) (hte : erase_all θ = θ) (hg : S.apps g = some (ks, k))
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es')) k
  /-- A call of an uninterpreted function without parameters, at type arguments of their types at
  an instance: the call of the function of no parameters that has its value (`LSig.uconst`). -/
  | uconst {Γ : Id → Option (Expr × LK)} {f c g : Id} {k : LK} {tps θ tpc : List Ty}
      (hu : S.uconst f θ = some (c, g)) (ht : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some ([], k)) :
      LowersAt S Θ Γ (.UninterpretedCall f tps []) (.FunctionInvocation c tpc []) k
  /-- A call of an uninterpreted function without parameters, of a refined type: that of `uconst`
  under the assumption of the refinement, lowered with `S.base` where the result is the lowered call.
  Under partial functions the lowered refinement always evaluates this call (`strictB`). -/
  | uconstRef {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id} {k : LK}
      {tps θ tpc : List Ty} {pred p' : Expr} {n m : Nat} (hu : S.uconst f θ = some (c, g))
      (ht : TysAt Θ tps θ) (hte : erase_all θ = θ) (hg : S.apps g = some ([], k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (hp : lowersCheck S.base n (refCtx [] [] [] r k (.FunctionInvocation c tpc [])) pred p' .any
        = true)
      (hst : S.isPartial = true →
        strictB (fun _ _ => false) m (fun _ => none) (.FunctionInvocation c tpc []) p' = true) :
      LowersAt S Θ Γ (.UninterpretedCall f tps []) (.Assume p' (.FunctionInvocation c tpc [])) k
  /-- As `uconstRef`, where the refinement is a proposition. -/
  | uconstRefProp {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id} {k : LK}
      {tps θ tpc : List Ty} {pred p' : Expr} {n : Nat} (hu : S.uconst f θ = some (c, g))
      (ht : TysAt Θ tps θ) (hte : erase_all θ = θ) (hg : S.apps g = some ([], k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = true)
      (hp : lowersCheck S.base n (refCtx [] [] [] r k (.FunctionInvocation c tpc [])) pred p' .any
        = true) (hnp : S.isPartial = false) :
      LowersAt S Θ Γ (.UninterpretedCall f tps []) (.PropAssume p' (.FunctionInvocation c tpc [])) k
  /-- A call of an uninterpreted function whose result is refined: the call of `unint` or of
  `unintT`, under the assumption of the refinement, lowered with `S.base` where its
  parameters are the lowered arguments and its result is the lowered call. -/
  | unintRef {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id} {ks : List LK}
      {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred p' .any = true)
      (hnp : S.isPartial = false) (hug : S.uguard f θ = none) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.Assume p' (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- A call of an uninterpreted function whose refined result is also
  guarded by its typing: as `unintRef`, where the lowered refinement is a conjunction of the
  typing symbol of the type that the result refines, applied to the call
  (whose arguments are lowered again), and of the conjuncts of the lowering of the refinement, or
  of the lowering of the refinement alone. Where the parameters have refinements (`S.uguard`), this
  conjunction is only assumed if the typing symbols of the parameters hold of the lowered
  arguments. Under partial functions, the arguments that these pass over have values, so that a
  call that gets stuck doesn't diverge on them instead. -/
  | unintRefTyp {Γ : Id → Option (Expr × LK)} {f c g r t : Id} {xs : List Id} {ks : List LK}
      {k : LK} {tps θ tps' tpc tps2 tpc2 tpt : List Ty} {es es' es2 ps' : List Expr} {pred : Expr}
      {n : Nat}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (ht : S.rtyp f θ = some t)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (ha2 : LowersAt S Θ Γ (.Tuple es) (.Tuple es2) (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred (.And ps') .any
          = true ∨
        ∃ q', ps' = [q'] ∧ lowersCheck S.base n (refCtx xs ks es' r k
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred q' .any = true)
      (hgn : S.isPartial = true → es.length = es'.length)
      (hgl : S.isPartial = true → ∀ p ∈ guardFree ((S.uguard f θ).getD []) es es',
        LowersAt S Θ Γ p.1 p.2 .any)
      (hgt : S.isPartial = true → ∀ p ∈ guardFree ((S.uguard f θ).getD []) es es',
        TotalK Γ p.1 .any) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.Assume (guardedRef (S.uguard f θ) es' (.And (.FunctionInvocation t tpt
            [.FunctionInvocation g tps2 (.FunctionInvocation c tpc2 [] :: es2)] :: ps')))
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- A call of an uninterpreted function under the assumption that the
  code of its interpretation, which a function of no parameters gives, has its typing: the call
  lowered as without it. -/
  | unintTyp {Γ : Id → Option (Expr × LK)} {f c g t : Id} {k : LK} {tps θ tpt tpc : List Ty}
      {es : List Expr} {e' : Expr} (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ)
      (hte : erase_all θ = θ)
      (ht : S.utyp f θ = some t)
      (h : LowersAt S Θ Γ (.UninterpretedCall f tps es) e' k) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.Assume (.FunctionInvocation t tpt [.FunctionInvocation c tpc []]) e') k
  /-- An uninterpreted call of a function whose results are refined, lowered to lets of the
  lowered arguments to the variables `ys`, in order, and of the call of `g` to `r'`, around the
  refinement of `r'` and of the variables: the lowered expression evaluates the arguments and the
  call before the refinement, as the input evaluates them, so it is lowered under partial
  functions too. The refinement may come with the typing of `r'` (`TypedRef`). -/
  | unintRefLet {Γ : Id → Option (Expr × LK)} {f c g r r' : Id} {xs ys : List Id} {ks : List LK}
      {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      {p0 : Expr}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hy : (r' :: ys).Nodup) (hl : ys.length = es'.length)
      (hf : ∀ y ∈ ys, occurs_free_exprs y es' = false)
      (hp : lowersCheck S.base n (refCtx xs ks (ys.map .Variable) r k (.Variable r')) pred p0
        .any = true) (hug : S.uguard f θ = none)
      (hto : TypedRef S f θ r' p0 p') :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (lets ys es' (.Let r' (.FunctionInvocation g tps'
          (.FunctionInvocation c tpc [] :: ys.map .Variable)) (.Assume p' (.Variable r')))) k
  /-- A call of an uninterpreted function whose result is refined and whose parameters have
  refinements (`S.uguard`): as `unintRef`, where the refinement is only assumed if the typing
  symbols of the parameters hold of the lowered arguments. -/
  | unintRefGuard {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id}
      {ks : List LK} {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr}
      {n : Nat}
      {ts : List (Option Id)}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred p' .any = true)
      (hnp : S.isPartial = false) (hug : S.uguard f θ = some ts) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.Assume (.Implies (andE (guardCalls ts es')) p')
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- As `unintRefGuard`, with lets of the lowered arguments and of the call, as `unintRefLet`:
  under partial functions too. -/
  | unintRefGuardLet {Γ : Id → Option (Expr × LK)} {f c g r r' : Id}
      {xs ys : List Id} {ks : List LK}
      {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      {ts : List (Option Id)} {p0 : Expr}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hy : (r' :: ys).Nodup) (hl : ys.length = es'.length)
      (hf : ∀ y ∈ ys, occurs_free_exprs y es' = false)
      (hp : lowersCheck S.base n (refCtx xs ks (ys.map .Variable) r k (.Variable r')) pred p0
        .any = true) (hug : S.uguard f θ = some ts)
      (hto : TypedRef S f θ r' p0 p') :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (lets ys es' (.Let r' (.FunctionInvocation g tps'
          (.FunctionInvocation c tpc [] :: ys.map .Variable))
          (.Assume (.Implies (andE (guardCalls ts (ys.map .Variable))) p') (.Variable r')))) k
  /-- As `unintRef` and `unintRefGuard`, where the refinement is a proposition, such as a quantifier
  over the keys of a map. -/
  | unintRefProp {Γ : Id → Option (Expr × LK)} {f c g r : Id} {xs : List Id}
      {ks : List LK} {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr}
      {n : Nat}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hp : lowersCheck S.base n (refCtx xs ks es' r k
        (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) pred p' .any = true)
      (hnp : S.isPartial = false) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.PropAssume (guardedProp (S.uguard f θ) es' p')
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'))) k
  /-- As `unintRefLet` and `unintRefGuardLet`, where the refinement is a proposition. -/
  | unintRefPropLet {Γ : Id → Option (Expr × LK)} {f c g r r' : Id}
      {xs ys : List Id} {ks : List LK}
      {k : LK} {tps θ tps' tpc : List Ty} {es es' : List Expr} {pred p' : Expr} {n : Nat}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k))
      (hr : S.uref f θ = some (xs, r, pred)) (hq : Inox.FMono.propForm pred = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hy : (r' :: ys).Nodup) (hl : ys.length = es'.length)
      (hf : ∀ y ∈ ys, occurs_free_exprs y es' = false)
      (hp : lowersCheck S.base n (refCtx xs ks (ys.map .Variable) r k (.Variable r')) pred p'
        .any = true) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (lets ys es' (.Let r' (.FunctionInvocation g tps'
          (.FunctionInvocation c tpc [] :: ys.map .Variable))
          (.PropAssume (guardedProp (S.uguard f θ) (ys.map .Variable) p') (.Variable r')))) k
  /-- A call of an uninterpreted function under the assumption that its
  result, the call of `unint` (whose arguments are lowered again), has its typing: the call
  lowered as without it. Where the parameters have refinements (`S.uguard`), this typing is only
  assumed if the typing symbols of the parameters hold of the lowered arguments. Under partial
  functions, the arguments that these pass over have values, so that a call that gets stuck doesn't
  diverge on them instead. -/
  | unintRes {Γ : Id → Option (Expr × LK)} {f c g t : Id} {ks : List LK} {k k' : LK}
      {tps θ tpt tps' tpc : List Ty} {es es2 : List Expr} {e' : Expr}
      (hu : S.UnintAt f θ c g) (htt : TysAt Θ tps θ) (hte : erase_all θ = θ)
      (hg : S.apps g = some (ks, k')) (ht : S.restyp f θ t = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es2) (.tuple ks))
      (h : LowersAt S Θ Γ (.UninterpretedCall f tps es) e' k)
      (hts : ∀ ts, S.uguard f θ = some ts → ∀ u, some u ∈ ts → S.typs u = true)
      (hgn : ∀ ts, S.uguard f θ = some ts → S.isPartial = true → es.length = es2.length)
      (hgl : ∀ ts, S.uguard f θ = some ts → S.isPartial = true →
        ∀ p ∈ guardFree ts es es2, LowersAt S Θ Γ p.1 p.2 .any)
      (hgt : ∀ ts, S.uguard f θ = some ts → S.isPartial = true →
        ∀ p ∈ guardFree ts es es2, TotalK Γ p.1 .any) :
      LowersAt S Θ Γ (.UninterpretedCall f tps es)
        (.Assume (guardedRef (S.uguard f θ) es2 (.FunctionInvocation t tpt
          [.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)])) e') k
  /-- An expression under the assumption that its value, what `x'` gives, has the typing `t`, which
  holds of every value of the kind (`ValTypOk`): the expression lowered as without it. -/
  | valTyp {Γ : Id → Option (Expr × LK)} {t : Id} {kk k : LK} {tpt : List Ty} {e x' e' : Expr}
      (hp : Inox.FMono.propForm e = false) (ht : kk ∈ S.valKinds t) (hx : LowersAt S Θ Γ e x' kk)
      (h : LowersAt S Θ Γ e e' k) :
      LowersAt S Θ Γ e (.Assume (.FunctionInvocation t tpt [x']) e') k
  /-- An expression under an assumption `p` that it may be lowered under (`hp`), only where the typing
  symbols `ts` hold of the lowered arguments `as'`. The arguments always have values (`TotalK`),
      or are
  those of the application where the functions of the input are total.
  Inox assumes so the typing of the result of a function value whose parameters have refinements. -/
  | guardTyp {Γ : Id → Option (Expr × LK)} {k : LK} {ts : List (Option Id)} {ks : List LK}
      {as as' : List Expr} {p e e' : Expr} (hpf : Inox.FMono.propForm e = false)
      (hts : ∀ t, some t ∈ ts → S.typs t = true)
      (ha : LowersAt S Θ Γ (.Tuple as) (.Tuple as') (.tuple ks))
      (hat : List.Forall₂ (TotalK Γ) as ks ∨
        S.isPartial = false ∧ ∃ f es, e = .Application f es ∧ ∀ a ∈ as, a ∈ es)
      (h : LowersAt S Θ Γ e e' k) (hp : LowersAt S Θ Γ e (.Assume p e') k) :
      LowersAt S Θ Γ e (.Assume (.Implies (andE (guardCalls ts as')) p) e') k
  /-- An expression under the assumption that what a variable `y` of the input is lowered to, `x'`,
  has the typing `t`, which holds of every value of the kind of `y` (`ValTypOk`): the expression
  lowered as without it. Inox assumes so the typings of the variables of a constraint, such as those
  of the values of a type parameter, whose typing is uninterpreted. -/
  | varTyp {Γ : Id → Option (Expr × LK)} {t y : Id} {kk k : LK} {tpt : List Ty} {e x' e' : Expr}
      (hp : Inox.FMono.propForm e = false) (hy : Γ y = some (x', kk)) (ht : kk ∈ S.valKinds t)
      (h : LowersAt S Θ Γ e e' k) :
      LowersAt S Θ Γ e (.Assume (.FunctionInvocation t tpt [x']) e') k
  /-- An application under the assumption that the function value, what `x'` gives, has the typing
  `t`: the application lowered as without it. -/
  | appTyp {Γ : Id → Option (Expr × LK)} {t : Id} {kk k : LK} {tpt : List Ty} {f x' e' : Expr}
      {es : List Expr} (ht : kk ∈ S.valKinds t) (hx : LowersAt S Θ Γ f x' kk)
      (h : LowersAt S Θ Γ (.Application f es) e' k) :
      LowersAt S Θ Γ (.Application f es) (.Assume (.FunctionInvocation t tpt [x']) e') k
  /-- An application under the assumption that its result, what `x'` gives, has the typing `t` of the
  results of the function values that `g` applies (`AppTypOk`): the application lowered as without it. -/
  | appResTyp {Γ : Id → Option (Expr × LK)} {t g : Id} {ks : List LK} {k0 k : LK} {tpt : List Ty}
      {f f' x' e' : Expr} {es es' : List Expr} (hg : S.apps g = some (ks, k0)) (ht : S.apptyp g t = true)
      (hf : LowersAt S Θ Γ f f' (.code g)) (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hx : LowersAt S Θ Γ (.Application f es) x' k0) (h : LowersAt S Θ Γ (.Application f es) e' k) :
      LowersAt S Θ Γ (.Application f es) (.Assume (.FunctionInvocation t tpt [x']) e') k
  /-- A call of a function of the input that is inlined: its body, where its parameters are
  its arguments, and its type parameters the type arguments (`LSig.inlEnv`). -/
  | inline {Γ : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {es : List Expr} {e' : Expr}
      {k : LK} {ps : List Id} {body : Expr} (hf : S.inl f = some (ps, body))
      (hl : ps.length = es.length)
      (hb : LowersAt S (S.inlEnv Θ f tps) (inlineCtx Γ ps es) body e' k) (ht : ArgsTotal S Γ es) :
      LowersAt S Θ Γ (.FunctionInvocation f tps es) e' k
  /-- A call of a function of the input that is inlined, also at arguments `A p` that aren't
  variables or integers, which are lowered where the body reads the parameters `p`. Under partial
  functions, no argument can get stuck, unless it is one that an expression `b0`, such as the
      body at
  the arguments, always reads (`st`), which is lowered to the same as the call. -/
  | inlineArgs {Γ ω : Id → Option (Expr × LK)} {f : Id} {tps : List Ty} {es : List Expr}
      {e' : Expr} {k : LK} {ps : List Id} {body : Expr} {A : Id → Expr} {st : Bool} {b0 : Expr}
      (hf : S.inl f = some (ps, body)) (hl : ps.length = es.length)
      (hz : ∀ p a' ka, ω p = some (a', ka) → (ps.zip es).lookup p = some (A p))
      (ha : ∀ p a' ka, ω p = some (a', ka) → LowersAt S Θ Γ (A p) a' ka)
      (hb : LowersAt S (S.inlEnv Θ f tps) (argsCtx Γ ps es ω) body e' k)
      (hs : st = true → LowersAt S Θ Γ b0 e' k)
      (ht : S.strict = true → ∀ a ∈ es, TotalK Γ a .any ∨
        st = true ∧ ∃ m, dropB S.noInvB m Γ a b0 = true) :
      LowersAt S Θ Γ (.FunctionInvocation f tps es) e' k
  /-- The selection of a component of a tuple that is constructed: the component. -/
  | tupleSel {Γ : Id → Option (Expr × LK)} {es : List Expr} {i : Int} {e e' : Expr} {k : LK}
      (hi : nthE es i = some e) (h : LowersAt S Θ Γ e e' k)
      (ht : S.strict = true → ∀ a ∈ es, a = e ∨ TotalK Γ a .any) :
      LowersAt S Θ Γ (.TupleSelect (.Tuple es) i) e' k
  /-- The selection of a component of a tuple of any values. -/
  | tupSel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} (he : LowersAt S Θ Γ e e' .any) :
      LowersAt S Θ Γ (.TupleSelect e i) (.TupleSelect e' i) .any
  /-- The selection of a component of a tuple of components of their kinds: the selection, of
  the kind of the component. -/
  | tupSelK {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} {ks : List LK} {k : LK}
      (he : LowersAt S Θ Γ e e' (.tuple ks)) (hk : nthK ks i = some k) :
      LowersAt S Θ Γ (.TupleSelect e i) (.TupleSelect e' i) k
  /-- The selection of a component of a tuple that is lowered to a construction of the
  constructor `c` (`tupd`): the selection of the field of `c` at the position of the
  component. -/
  | tdSel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {i : Int} {c f' : Id} {fs : List Id}
      {ks : List LK} {k : LK} (he : LowersAt S Θ Γ e e' (.tupd c ks)) (hc : S.tctors c = some fs)
      (hf : nthI fs i = some f') (hk : nthK ks i = some k) :
      LowersAt S Θ Γ (.TupleSelect e i) (.ADTSelector e' f') k
  /-- A tuple of components of their kinds, lowered to the construction of a constructor of
  `tctors` from the lowerings of the components. -/
  | tdMk {Γ : Id → Option (Expr × LK)} {c : Id} {fs : List Id} {ks : List LK}
      {es es' : List Expr} {tps' : List Ty} (ha :
      LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hc : S.tctors c = some fs) :
      LowersAt S Θ Γ (.Tuple es) (.ADT c tps' es') (.tupd c ks)
  /-- A tuple of values of kinds in that of any value. -/
  | tupAny {Γ : Id → Option (Expr × LK)} {ks : List LK} {es es' : List Expr}
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : SubAny ks = true) :
      LowersAt S Θ Γ (.Tuple es) (.Tuple es') .any
  /-- A construction, whose value the invariant of the sort holds of under partial functions: the sort has none,
  or one that all the values of the constructor satisfy, or that the arguments decide (`LSig.invTrue`), so that
  the lowered expression doesn't check it. -/
  | adt {Γ : Id → Option (Expr × LK)} {c c' : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} (hc : (S.at Θ).CtorAt c tps c')
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks)) (hp : SubAny ks = true)
      (hni : S.isPartial = true → S.invTrue c es = true) :
      LowersAt S Θ Γ (.ADT c tps es) (.ADT c' tps' es') .any
  /-- A test of a constructor that is lowered to one constructor, of any value. -/
  | isCtor {Γ : Id → Option (Expr × LK)} {e e' : Expr} {c c' : Id} (hc : S.ctors1 c = some c')
      (he : LowersAt S Θ Γ e e' .any) :
      LowersAt S Θ Γ (.IsConstructor e c) (.IsConstructor e' c') .prim
  /-- A test of a constructor of a value of an instance of a datatype. -/
  | isCtorData {Γ : Id → Option (Expr × LK)} {e e' : Expr} {c c' s : Id}
      (hc : S.ctors c (S.dtargs s) = some c') (he : LowersAt S Θ Γ e e' (.data s)) :
      LowersAt S Θ Γ (.IsConstructor e c) (.IsConstructor e' c') .prim
  /-- A selection of a field that is lowered to one field, of any value. -/
  | sel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' : Id} (hf : S.fields1 f = some f')
      (hqf : S.quotf f = false) (he : LowersAt S Θ Γ e e' .any) :
      LowersAt S Θ Γ (.ADTSelector e f) (.ADTSelector e' f') .any
  /-- A construction of a value of a datatype, from fields of their kinds. -/
  | adtData {Γ : Id → Option (Expr × LK)} {c c' s : Id} {ks : List LK} {tps tps' : List Ty}
      {es es' : List Expr} (hc : (S.at Θ).CtorAt c tps c')
      (hk : S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks))
      (htp : boundTys Θ tps = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hni : S.isPartial = true → S.invTrue c es = true) :
      LowersAt S Θ Γ (.ADT c tps es) (.ADT c' tps' es') (.data s)
  /-- A construction of a constructor of a sort with an invariant, which holds of the arguments
  where the construction has a value: any value, or one of the datatype of the constructor where
  the arguments are of the kinds of its fields. -/
  | adtInv {Γ : Id → Option (Expr × LK)} {c c' p : Id} {fields : List Param} {B I J : Expr}
      {n : Nat} {ks : List LK} {k : LK} {tps tps' : List Ty} {es es' : List Expr}
      (hc : (S.at Θ).CtorAt c tps c') (hv : S.invs c = some (p, fields, B)) (hq : S.plainFields fields = true)
      (hI : instInv c p fields es n B = some I) (hi : LowersAt S Θ Γ I J .prim)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∧ SubAny ks = true ∨ ∃ s, k = .data s ∧
        S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧
        boundTys Θ tps = true) (ht : ArgsTotal S Γ es) :
      LowersAt S Θ Γ (.ADT c tps es) (.Assume J (.ADT c' tps' es')) k
  /-- A construction of a constructor with an invariant, lowered to lets of the lowered
  arguments to the variables `xs`, in order, around the check of the invariant of the variables
  and their construction: the lowered expression evaluates the arguments before the invariant, as
  the input does, so it needs no total arguments under partial functions. -/
  | adtInvLet {Γ : Id → Option (Expr × LK)} {c c' p : Id} {fields : List Param} {B I J : Expr}
      {n : Nat} {ks : List LK} {k : LK} {tps tps' : List Ty} {es es' : List Expr} {xs : List Id}
      (hc : (S.at Θ).CtorAt c tps c') (hv : S.invs c = some (p, fields, B)) (hq : S.plainFields fields = true)
      (hx : xs.Nodup) (hl : xs.length = es'.length) (hlk : xs.length = ks.length)
      (hf : ∀ x ∈ xs, occurs_free_exprs x es' = false)
      (hI : instInv c p fields (xs.map .Variable) n B = some I)
      (hi : LowersAt S Θ (varsCtx xs ks) I J .prim)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∧ SubAny ks = true ∨ ∃ s, k = .data s ∧
        S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧
        boundTys Θ tps = true) :
      LowersAt S Θ Γ (.ADT c tps es) (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) k
  /-- A construction of a constructor with an invariant, lowered as in `adtInvLet`, where the check of
  the invariant is the lowering `J` of a call of the function `f` of the invariant on a variable `q`
  of the value, which is the lowered construction of the variables `xs`, of the kind of the value: the
  input calls `f` on the value that it constructs, which is of its kind before the invariant holds of
  it (`Source.pre`), where the signature doesn't check these calls apart. -/
  | adtInvCall {Γ : Id → Option (Expr × LK)} {c c' f q : Id} {J : Expr} {ks : List LK} {k : LK}
      {tps tps' : List Ty} {es es' : List Expr} {xs : List Id}
      (hc : (S.at Θ).CtorAt c tps c') (hf : S.invFn c = some f) (hsep : S.invSep = false)
      (hx : xs.Nodup) (hl : xs.length = es'.length) (hlk : xs.length = ks.length)
      (hfr : ∀ x ∈ xs, occurs_free_exprs x es' = false)
      (hi : LowersAt S Θ (bindCtx (fun _ => none) q (some (.ADT c' tps' (xs.map .Variable), k)))
        (.FunctionInvocation f tps [.Variable q]) J .prim)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∧ SubAny ks = true ∨ ∃ s, k = .data s ∧
        S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧
        boundTys Θ tps = true) :
      LowersAt S Θ Γ (.ADT c tps es) (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) k
  /-- `adtInvCall` where the signature checks the calls of the invariants apart (`LSig.invSep`):
  the call is lowered by `LSig.invB`, where the value need not be of its kind before the invariant
  holds of it (`Source.call`). -/
  | adtInvCallB {Γ : Id → Option (Expr × LK)} {c c' f q : Id} {J : Expr} {ks : List LK} {k : LK}
      {tps tps' : List Ty} {es es' : List Expr} {xs : List Id} {n : Nat}
      (hc : (S.at Θ).CtorAt c tps c') (hf : S.invFn c = some f) (hsep : S.invSep = true)
      (hx : xs.Nodup) (hl : xs.length = es'.length) (hlk : xs.length = ks.length)
      (hfr : ∀ x ∈ xs, occurs_free_exprs x es' = false)
      (hi : lowersCheck (S.at Θ).invB n
        (bindCtx (fun _ => none) q (some (.ADT c' tps' (xs.map .Variable), k)))
        (.FunctionInvocation f tps [.Variable q]) J .prim = true)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∧ SubAny ks = true ∨ ∃ s, k = .data s ∧
        S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧
        boundTys Θ tps = true) :
      LowersAt S Θ Γ (.ADT c tps es) (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) k
  /-- A construction of a constructor whose invariant may give a proposition, lowered as in
  `adtInvCall` where the check of the invariant is the assumption of the call of the predicate of the
  query that the invariant is lowered to (`LSig.invPred`) on the lowered construction: the input
  decides the proposition of the invariant as an assumption and builds the value where it holds, as
  the query does of the call (`Source.invP`). -/
  | adtInvProp {Γ : Id → Option (Expr × LK)} {c c' f g : Id} {ks : List LK} {k kp : LK}
      {tps tps' : List Ty} {es es' : List Expr} {xs : List Id}
      (hc : (S.at Θ).CtorAt c tps c') (hf : S.invFn c = some f) (hg : S.invPred c = some (g, kp))
      (hkp : Sub k kp = true)
      (hsep : S.invSep = false) (hpa : S.propAsm = true)
      (hx : xs.Nodup) (hl : xs.length = es'.length) (hlk : xs.length = ks.length)
      (hfr : ∀ x ∈ xs, occurs_free_exprs x es' = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hk : k = .any ∧ SubAny ks = true ∨ ∃ s, k = .data s ∧
        S.kinds c (erase_all (tps.map (tyAt Θ))) = some (s, ks) ∧
        boundTys Θ tps = true) :
      LowersAt S Θ Γ (.ADT c tps es) (lets xs es'
        (.PropAssume (.FunctionInvocation g [] [.ADT c' tps' (xs.map .Variable)])
          (.ADT c' tps' (xs.map .Variable)))) k
  /-- A selection of a field of a value of a datatype, of the kind of the field. -/
  | selData {Γ : Id → Option (Expr × LK)} {e e' : Expr} {f f' s : Id} {k : LK}
      (hf : S.fields s f = some f') (hk : S.fieldKinds s f = some k)
      (hqf : S.quotf f = false) (he : LowersAt S Θ Γ e e' (.data s)) :
      LowersAt S Θ Γ (.ADTSelector e f) (.ADTSelector e' f') k
  /-- A construction of a value of a quotient, which is a call of the function that gives the class
  of the construction of the datatype it is lowered to (`LSig.absf`). Under partial functions, the invariant of
  the sort holds (`LSig.invTrue`), or the class function gets stuck where it fails (`LSig.partInv`). -/
  | quot {Γ : Id → Option (Expr × LK)} {c c' g s : Id} {k : LK} {tps tps' tps0 : List Ty}
      {a a' : Expr}
      (hq : S.absf c (erase_all (tps.map (tyAt Θ))) = some (g, s, k))
      (htp : boundTys Θ tps = true)
      (hc : S.ctors c (erase_all (tps.map (tyAt Θ))) = some c') (ha : LowersAt S Θ Γ a a' k)
      (hni : S.isPartial = true → S.invTrue c [a] = true ∨ S.partInv c = true) :
      LowersAt S Θ Γ (.ADT c tps [a]) (.FunctionInvocation g tps' [.ADT c' tps0 [a']]) (.data s)
  /-- A construction of a value of a quotient whose sort has an invariant: the call of the class function
  of `quot` under the assumption `J` of the invariant of its value, which is the lowering of a call of
  the function `f` of the invariant on a variable `q` of the value. The representation `b'` may be that of
  a let around both. Where the invariant fails, the class function gives no value. Under partial functions, it
  gets stuck there (`LSig.partInv`), and with it the assumption, as the construction of the input. -/
  | quotInv {Γ : Id → Option (Expr × LK)} {c c' f g q s : Id} {k : LK} {tps tps' tps0 : List Ty}
      {a a' b' J : Expr} {xs : List Id} {es' : List Expr}
      (hnp : S.isPartial = true → S.partInv c = true ∧ invStuckB g c' b' J = true)
      (hq : S.absf c (erase_all (tps.map (tyAt Θ))) = some (g, s, k))
      (htp : boundTys Θ tps = true)
      (hc : S.ctors c (erase_all (tps.map (tyAt Θ))) = some c')
      (hf : S.invFn c = some f)
      (hb : xs = [] ∧ es' = [] ∧ b' = a' ∨
        ∃ x, xs = [x] ∧ es' = [a'] ∧ b' = .Variable x ∧ occurs_free_exprs x [a'] = false)
      (hi : LowersAt S Θ (bindCtx (fun _ => none) q
        (some (.FunctionInvocation g tps' [.ADT c' tps0 [b']], .data s)))
        (.FunctionInvocation f tps [.Variable q]) J .prim)
      (ha : LowersAt S Θ Γ a a' k) :
      LowersAt S Θ Γ (.ADT c tps [a])
        (lets xs es' (.Assume J (.FunctionInvocation g tps' [.ADT c' tps0 [b']]))) (.data s)
  /-- A call of a function that reads the representative of the class of a value of a quotient, which
  is a selection of the field that has it (`LSig.reads`). -/
  | read {Γ : Id → Option (Expr × LK)} {f f' s : Id} {k : LK} {tps : List Ty} {a a' : Expr}
      (hr : S.reads f s = some (f', k)) (ha : LowersAt S Θ Γ a a' (.data s)) :
      LowersAt S Θ Γ (.FunctionInvocation f tps [a]) (.ADTSelector a' f') k
  /-- A selection of the representation of a value of a quotient, which is a selection of the field
  that has its representative (`LSig.selReads`). -/
  | selRead {Γ : Id → Option (Expr × LK)} {f f' s : Id} {k : LK} {a a' : Expr}
      (hr : S.selReads f s = some (f', k)) (ha : LowersAt S Θ Γ a a' (.data s)) :
      LowersAt S Θ Γ (.ADTSelector a f) (.ADTSelector a' f') k
  /-- The equality of values of a kind whose equality the lowering keeps (`eqLK`). -/
  | eqKept {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {k : LK}
      (hk : S.eqOk k = true) (ha : LowersAt S Θ Γ a a' k) (hb : LowersAt S Θ Γ b b' k) :
      LowersAt S Θ Γ (.Equals a b) (.Equals a' b') .prim
  /-- The membership of an element in a set. -/
  | member {Γ : Id → Option (Expr × LK)} {a a' t t' : Expr} {A : Option Ty} {e : LK}
      (hok : S.clOk e = true) (ha : LowersAt S Θ Γ a a' e) (ht : LowersAt S Θ Γ t t' (.mset A e)) :
      LowersAt S Θ Γ (.ElementOfSet a t) (.ElementOfSet a' t') .prim
  /-- The inclusion of a set in another. -/
  | subset {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {A B : Option Ty} {e : LK}
      (hok : S.clOk e = true) (ha : LowersAt S Θ Γ a a' (.mset A e))
      (hb : LowersAt S Θ Γ b b' (.mset B e)) :
      LowersAt S Θ Γ (.SubsetOf a b) (.SubsetOf a' b') .prim
  /-- A set that is built of elements (`flat`) is lowered to a finite set of what they are
  lowered to, in any order, with or without repetitions. Under partial functions, the elements are
  variables, which have values, or both sets evaluate them in the same order (`LitOf`). -/
  | foldSet {Γ : Id → Option (Expr × LK)} {t t' : Expr} {es es1' es' : List Expr}
      {A : Option Ty} {e : LK} {T : Ty} (hok : S.insOk e = true) (hf : flat t = some es)
      (hT : flatTy t = some T) (hTo : storedAtB Θ A T = true)
      (h : LowersAt S Θ Γ (.Tuple es) (.Tuple es1') (.tuple (es.map fun _ => e)))
      (hf' : flat t' = some es')
      (h1 : ∀ x ∈ es', x ∈ es1') (h2 : ∀ x ∈ es1', x ∈ es')
      (hnp : S.isPartial = true → (∀ a ∈ es, ∃ x y, a = .Variable x ∧ Γ x = some (y, e)) ∨
        LitOf t es ∧ ∃ T', t' = .FiniteSet es1' T') :
      LowersAt S Θ Γ t t' (.mset A e)
  /-- A set of elements, lowered to lets of its lowered elements to the variables `xs`, in the
  order in which the set evaluates them, around a lowering of the set of these variables
  (`setFillR`): the lowered expression evaluates the elements in the order of the input, so the
  set of variables may be reordered under partial functions (`foldSet`). The elements are
  lowered at `e` (`ef`), whose values without function values inside are compared without getting
  stuck. -/
  | setLet {Γ : Id → Option (Expr × LK)} {t b' : Expr} {es es' : List Expr} {e : LK}
      {ef : Expr → Expr} {xs : List Id} {ks : List LK} {k : LK}
      (hok : S.insOk e = true) (hs : setArgs t = some es)
      (hef : ∀ x ∈ es, LowersAt S Θ Γ x (ef x) e)
      (hx : xs.Nodup) (hl : xs.length = es'.length) (hlk : xs.length = ks.length)
      (hfr : ∀ x ∈ xs, occurs_free_exprs x es' = false)
      (ha : LowersAt S Θ Γ (.Tuple es) (.Tuple es') (.tuple ks))
      (hb : LowersAt S Θ (varsCtx xs ks) (setFillR t xs.reverse) b' k) :
      LowersAt S Θ Γ t (lets xs es' b') k
  /-- A set with one more element. -/
  | setAdd {Γ : Id → Option (Expr × LK)} {t t' a a' : Expr} {A : Option Ty} {e : LK}
      (hok : S.insOk e = true) (ht : LowersAt S Θ Γ t t' (.mset A e)) (ha : LowersAt S Θ Γ a a' e) :
      LowersAt S Θ Γ (.SetAdd t a) (.SetAdd t' a') (.mset A e)
  /-- The union of two sets. -/
  | setUnion {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {A B : Option Ty} {e : LK}
      (hok : S.insOk e = true) (ha : LowersAt S Θ Γ a a' (.mset A e))
      (hb : LowersAt S Θ Γ b b' (.mset B e)) :
      LowersAt S Θ Γ (.SetUnion a b) (.SetUnion a' b') (.mset A e)
  /-- The intersection of two sets. -/
  | setInter {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {A B : Option Ty} {e : LK}
      (hok : S.clOk e = true) (ha : LowersAt S Θ Γ a a' (.mset A e))
      (hb : LowersAt S Θ Γ b b' (.mset B e)) :
      LowersAt S Θ Γ (.SetIntersection a b) (.SetIntersection a' b') (.mset A e)
  /-- The difference of two sets. -/
  | setDiff {Γ : Id → Option (Expr × LK)} {a a' b b' : Expr} {A B : Option Ty} {e : LK}
      (hok : S.clOk e = true) (ha : LowersAt S Θ Γ a a' (.mset A e))
      (hb : LowersAt S Θ Γ b b' (.mset B e)) :
      LowersAt S Θ Γ (.SetDifference a b) (.SetDifference a' b') (.mset A e)
  /-- The value of a key in a map. -/
  | mapApply {Γ : Id → Option (Expr × LK)} {m m' x x' : Expr} {A B : Option Ty} {kk w : LK}
      (hok : elK S.eqSorts kk = true) (hm : LowersAt S Θ Γ m m' (.mmap A B kk w))
      (hx : LowersAt S Θ Γ x x' kk) : LowersAt S Θ Γ (.MapApply m x) (.MapApply m' x') w
  /-- A map with the value of a key updated. -/
  | mapUpdated {Γ : Id → Option (Expr × LK)} {m m' x x' y y' : Expr} {A B : Option Ty} {kk w : LK}
      (hok : elK S.eqSorts kk = true) (hm : LowersAt S Θ Γ m m' (.mmap A B kk w))
      (hx : LowersAt S Θ Γ x x' kk) (hy : LowersAt S Θ Γ y y' w) :
      LowersAt S Θ Γ (.MapUpdated m x y) (.MapUpdated m' x' y') (.mmap A B kk w)
  /-- A merge of maps, lowered to a call of a function that evaluates to the merge of its
  arguments (`MergeOk`), where the maps aren't tables (`tabAtB`). -/
  | mapMerge {Γ : Id → Option (Expr × LK)} {t t' a a' b b' : Expr} {A B A1 B1 A2 : Option Ty}
      {kk w : LK} {g : Id} {tps : List Ty} (hg : S.merges g kk = true) (hkk : kk.key = true)
      (hw : w.key = true) (htab : tabAtB A kk = false) (htab1 : tabAtB A1 kk = false)
      (ht : LowersAt S Θ Γ t t' (.mset A2 kk))
      (ha : LowersAt S Θ Γ a a' (.mmap A1 B1 kk w)) (hb : LowersAt S Θ Γ b b' (.mmap A B kk w)) :
      LowersAt S Θ Γ (.MapMerge t a b) (.FunctionInvocation g tps [t', a', b']) (.mmap A B kk w)
  /-- A constant map, lowered to a call of a function that evaluates to the constant map of its
  argument (`ConstOk`), which Logos reads where it doesn't read constant arrays. -/
  | constMap {Γ : Id → Option (Expr × LK)} {d d' : Expr} {K V : Ty} {A B : Option Ty} {kk w : LK}
      {g : Id} {tps : List Ty} (hg : S.consts g = true) (hK : storedAtB Θ A K = true)
      (hV : storedAtB Θ B V = true) (hk : (S.constKey g).any (S.keyTyB A) = true)
      (hd : LowersAt S Θ Γ d d' w) :
      LowersAt S Θ Γ (.FiniteMap [] d K V) (.FunctionInvocation g tps [d']) (.mmap A B kk w)
  /-- A non-empty finite map, updating a finite map prefix with each key-value pair
  left-to-right (matching `eval_map_entries`). -/
  | finiteMapCons {Γ : Id → Option (Expr × LK)} {ps : List ExprPair} {d x y m' x' y' : Expr}
      {K V : Ty} {A B : Option Ty} {kk w : LK} (hok : elK S.eqSorts kk = true)
      (hm : LowersAt S Θ Γ (.FiniteMap ps d K V) m' (.mmap A B kk w))
      (hx : LowersAt S Θ Γ x x' kk) (hy : LowersAt S Θ Γ y y' w)
      (hd : S.isPartial = true → DefTotal (S.at Θ) Γ d) :
      LowersAt S Θ Γ (.FiniteMap (ps ++ [.ExprPair x y]) d K V) (.MapUpdated m' x' y') (.mmap A B
      kk w)
  /-- A finite map, lowered to lets of its lowered keys, values and default to the variables
  `ws ++ [z]`, in the order in which the map evaluates them, around a lowering of the map of these
  variables: the lowered expression evaluates them in the order of the input, so the default needs
  no totality under partial functions. The keys are lowered at `kk` (`kf`), whose values are
  compared without getting stuck. -/
  | finiteMapLet {Γ : Id → Option (Expr × LK)} {ps : List ExprPair} {d b' : Expr} {K V : Ty}
      {kk : LK} {kf : Expr → Expr} {ws : List Id} {z : Id} {es' : List Expr} {ks : List LK}
      {k : LK} (hok : elK S.eqSorts kk = true)
      (hkf : ∀ x y, ExprPair.ExprPair x y ∈ ps → LowersAt S Θ Γ x (kf x) kk)
      (hx : (ws ++ [z]).Nodup) (hl : (ws ++ [z]).length = es'.length)
      (hlk : (ws ++ [z]).length = ks.length) (hw : ws.length = 2 * ps.length)
      (hfr : ∀ x ∈ ws ++ [z], occurs_free_exprs x es' = false)
      (ha : LowersAt S Θ Γ (.Tuple (pairArgs ps ++ [d])) (.Tuple es') (.tuple ks))
      (hb : LowersAt S Θ (varsCtx (ws ++ [z]) ks) (.FiniteMap (pairVars ws) (.Variable z) K V) b'
      k) :
      LowersAt S Θ Γ (.FiniteMap ps d K V) (lets (ws ++ [z]) es' b') k
  /-- A floating-point literal, lowered to the bit-vector of its bits, as Logos reads
  floating-point numbers (`Inox/Opaque.lean`). -/
  | fpLit {Γ : Id → Option (Expr × LK)} {e s x : Int}
      (h : 0 < e + s ∧ 0 ≤ fp_canonical e s x ∧ fp_canonical e s x < 2 ^ (e + s).toNat) :
      LowersAt S Θ Γ (.FPLiteral e s x) (.BVLiteral false (e + s) (fp_canonical e s x)) (.fp e s)
  /-- A rounding mode, lowered to the bit-vector of its code. -/
  | rmLit {Γ : Id → Option (Expr × LK)} (m : RoundingMode) :
      LowersAt S Θ Γ (rmExpr m) (.BVLiteral false 3 (rmCode m)) .rm
  /-- A comparison of floating-point numbers, lowered to a call of a function that evaluates to
  it on the bits of its arguments (`FpOk`). -/
  | fpCmp {Γ : Id → Option (Expr × LK)} {c : FpCmp} {e s : Int} {g : Id} {tps : List Ty}
      {a a' b b' : Expr} (hg : S.fps g = some (.cmp c e s)) (ha : LowersAt S Θ Γ a a' (.fp e s))
      (hb : LowersAt S Θ Γ b b' (.fp e s)) :
      LowersAt S Θ Γ (c.expr a b) (.FunctionInvocation g tps [a', b']) .bool
  /-- A test of a class of floating-point numbers, lowered to a call of a function that evaluates
  to it on the bits of its argument (`FpOk`). -/
  | fpCls {Γ : Id → Option (Expr × LK)} {c : FPClass} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.cls c e s)) (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (fpClassExpr c a) (.FunctionInvocation g tps [a']) .bool
  /-- An operation without a rounding mode on a floating-point number, lowered to a call of a
  function that evaluates to it on the bits of its argument (`FpOk`). -/
  | fpUn {Γ : Id → Option (Expr × LK)} {u : FpU} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.un u e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (u.expr a) (.FunctionInvocation g tps [a']) (.fp e s)
  /-- An operation without a rounding mode on two floating-point numbers, lowered to a call of a
  function that evaluates to it on the bits of its arguments (`FpOk`). -/
  | fpBin {Γ : Id → Option (Expr × LK)} {o : FpB} {e s : Int} {g : Id} {tps : List Ty}
      {a a' b b' : Expr} (hg : S.fps g = some (.bin o e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : LowersAt S Θ Γ a a' (.fp e s)) (hb : LowersAt S Θ Γ b b' (.fp e s)) :
      LowersAt S Θ Γ (o.expr a b) (.FunctionInvocation g tps [a', b']) (.fp e s)
  /-- An operation with a rounding mode on a floating-point number, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its argument
  (`FpOk`). -/
  | fpRUn {Γ : Id → Option (Expr × LK)} {u : FpRU} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.run u e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (u.expr r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- An operation with a rounding mode on two floating-point numbers, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its arguments
  (`FpOk`). -/
  | fpRBin {Γ : Id → Option (Expr × LK)} {o : FpRB} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' b b' : Expr} (hg : S.fps g = some (.rbin o e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e s))
      (hb : LowersAt S Θ Γ b b' (.fp e s)) :
      LowersAt S Θ Γ (o.expr r a b) (.FunctionInvocation g tps [r', a', b']) (.fp e s)
  /-- A fused multiplication and addition of floating-point numbers, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its arguments
  (`FpOk`). -/
  | fpFma {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' b b' c c' : Expr} (hg : S.fps g = some (.fma e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e s))
      (hb : LowersAt S Θ Γ b b' (.fp e s)) (hc : LowersAt S Θ Γ c c' (.fp e s)) :
      LowersAt S Θ Γ (.FPFMA r a b c) (.FunctionInvocation g tps [r', a', b', c']) (.fp e s)
  /-- A conversion of a floating-point number to another format, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the bits of its argument (`FpOk`). -/
  | fpCast {Γ : Id → Option (Expr × LK)} {e s e2 s2 : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.cast e s e2 s2)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e2 s2)) :
      LowersAt S Θ Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- A conversion of a bit-vector to a floating-point number, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the bits of its argument (`FpOk`). -/
  | fpOfBv {Γ : Id → Option (Expr × LK)} {sg : Bool} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.ofBv sg w e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.bv sg w)) :
      LowersAt S Θ Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- A conversion of a real number to a floating-point number, lowered to a call of a function
  that evaluates to it on the code of the rounding mode and the real number (`FpOk`). -/
  | fpOfReal {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.ofReal e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' .real) :
      LowersAt S Θ Γ (.FPCast e s r a) (.FunctionInvocation g tps [r', a']) (.fp e s)
  /-- The floating-point number of bits, lowered to a call of a function that evaluates to it on
  the bits (`FpOk`). -/
  | fpFromBits {Γ : Id → Option (Expr × LK)} {sg : Bool} {e s : Int} {g : Id} {tps : List Ty}
      {a a' : Expr} (hg : S.fps g = some (.fromBits e s)) (hes : 1 ≤ e ∧ 2 ≤ s)
      (ha : LowersAt S Θ Γ a a' (.bv sg (e + s))) :
      LowersAt S Θ Γ (.FPFromBinary e s a) (.FunctionInvocation g tps [a']) (.fp e s)
  /-- The real number of a floating-point number, lowered to a call of a function that evaluates
  to it on its bits (`FpOk`). -/
  | fpToReal {Γ : Id → Option (Expr × LK)} {e s : Int} {g : Id} {tps : List Ty} {a a' : Expr}
      (hg : S.fps g = some (.toReal e s)) (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (.FPToReal a) (.FunctionInvocation g tps [a']) .real
  /-- A conversion of a floating-point number to an unsigned bit-vector, lowered to a call of a
  function that evaluates to it on the code of the rounding mode and the bits of its argument
  (`FpOk`). -/
  | fpToBvU {Γ : Id → Option (Expr × LK)} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.toBv false w e s)) (hes : 1 ≤ e ∧ 2 ≤ s ∧ 0 < w)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (.FPToBV w false r a) (.FunctionInvocation g tps [r', a']) (.bv false w)
  /-- A conversion of a floating-point number to a signed bit-vector, lowered to the signed
  bit-vector of a call of a function that evaluates to its bits on the code of the rounding mode
  and the bits of its argument (`FpOk`). -/
  | fpToBvS {Γ : Id → Option (Expr × LK)} {w e s : Int} {g : Id} {tps : List Ty}
      {r r' a a' : Expr} (hg : S.fps g = some (.toBv true w e s)) (hes : 1 ≤ e ∧ 2 ≤ s ∧ 0 < w)
      (hr : LowersAt S Θ Γ r r' .rm) (ha : LowersAt S Θ Γ a a' (.fp e s)) :
      LowersAt S Θ Γ (.FPToBV w true r a)
        (.BVUnsignedToSigned (.FunctionInvocation g tps [r', a'])) (.bv true w)
  /-- A conversion of a floating-point number to a bit-vector, lowered as Inox prints it, guarded
  by its saturation (`fpToBvEnc`), which agrees with it where the integers of `s` bits are numbers
  of the format (`Inox/Lowered/FpToInt.lean`). -/
  | fpToBvEnc {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool} {r a a' e' : Expr} {k : LK}
      (hes : 1 ≤ e ∧ 2 ≤ s ∧ s - 1 ≤ fp_bias e ∧ 1 ≤ w) (ha : LowersAt S Θ Γ a a' (.fp e s))
      (h : LowersAt S Θ Γ (fpToBvEnc w sg e s r a) e' k)
      (hrl : S.isPartial = true → ∃ m, r = rmExpr m) :
      LowersAt S Θ Γ (.FPToBV w sg r a) e' k
  /-- A lambda whose closures the query names by the constant `c`: the call of `c` on the lowerings
  in `Γ` of the variables `S.lamArgs c` that the lambda captures (`CapArg`), variables of the query in
  the query and expressions of the parameters of a function in its body, gives the function value of
  the closure, of the kind `k`: the closure that calls the function that applies its code, or its
  code. -/
  | lam {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {c : Id} {k : LK}
      (hl : (S.at Θ).NamesLam c (.Lambda ps b) k)
      {args : List Expr} (hvar : List.Forall₂ (CapArg S c Γ) (S.lamArgs c) args)
      (hfreeA : ∀ p ∈ S.lamArgs c, occurs_free p.1 (.Lambda ps b) = true) :
      LowersAt S Θ Γ (.Lambda ps b) (.FunctionInvocation c [] args) k
  /-- `lam` where the constant names the closures of a lambda with lets around it, which bind
  variables that it captures: the arguments of the call are the lowerings of the variables that
  are free in these lets. -/
  | lamLet {Γ : Id → Option (Expr × LK)} {a b0 : Expr} {x c : Id} {k : LK}
      (hl : (S.at Θ).NamesLam c (.Let x a b0) k)
      {args : List Expr} (hvar : List.Forall₂ (CapArg S c Γ) (S.lamArgs c) args)
      (hfreeA : ∀ p ∈ S.lamArgs c, occurs_free p.1 (.Let x a b0) = true)
      (ht : S.strict = true → LetsTotal Γ (peelLets (.Let x a b0)).1) :
      LowersAt S Θ Γ (.Let x a b0) (.FunctionInvocation c [] args) k

/-- `Lowers S Γ e e' k`: the expression `e` of the input is lowered to `e'`, and its values are of
the kind `k`, where the type parameters in scope have the types of `S` (`LowersAt`). -/
def Lowers (S : LSig) (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Prop :=
  LowersAt (S.at []) S.tenv Γ e e' k

/-- Primitive values are equal alike in both programs. -/
theorem LowersAt.eq {S : LSig} {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {a a' b b' : Expr} (ha : LowersAt S Θ Γ a a' .prim) (hb : LowersAt S Θ Γ b b' .prim) :
    LowersAt S Θ Γ (.Equals a b) (.Equals a' b') .prim :=
  .eqKept (by simp [LSig.eqOk, eqLK, eqLKt]) ha hb

/-- The variables of the body of a function: its parameters `params`, which are the parameters
`params'` of the function that it is lowered to, of the kinds `ks`. -/
def paramEntry (y : Id) : LK → Expr × LK
  | .sbv w => (.BVUnsignedToSigned (.Variable y), .bv true w)
  | k => (.Variable y, k)

/-- The context of the parameters `params` of a function, whose values are those of `params'` of
the kinds `ks`, where a signed bit-vector is the signed view of its unsigned bits. -/
def paramsCtx (params params' : List Id) (ks : List LK) : Id → Option (Expr × LK) :=
  fun x => ((params.zip (params'.zip ks)).lookup x).map fun p => paramEntry p.1 p.2

/-- The program has the constructor `c`, with the fields `fs`. -/
def CtorIn (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs _ _ _ _ => ∃ s, lookup_ctor cs c = .Ok (.Constructor c s fs)

/-- `v1` stands for the value `v` of a function whose result is of the kind `k`: it is `v`, or both
are propositions, where the kind says nothing of their truth. -/
def SameV (k : LK) (v v1 : Value) : Prop :=
  v1 = v ∨ (k = .any ∧ (∃ p e, v = .PropV p e) ∧ ∃ p e, v1 = .PropV p e)

/-- The dispatcher of `S` of the function values of the type `T`, in a program without quotients. -/
def LSig.resFns (S : LSig) (T : Ty) : Option Id :=
  (S.cfn T).filter fun g => !S.hasQuots && (S.apps g).isSome

theorem LSig.resFns_spec {S : LSig} {T : Ty} {g : Id} (h : S.resFns T = some g) :
    S.cfn T = some g ∧ S.hasQuots = false ∧ (S.apps g).isSome = true := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- The kinds of `S`, for the facts of the steps in bodies: those of the constructors, and of the
function values in a program without quotients. -/
def LSig.tab (S : LSig) : Inox.Simplified.KindTab where
  kinds := S.kinds
  targs := S.dtargs
  resFns := S.resFns
  apps g := if S.hasQuots then none else S.apps g

theorem LSig.tab_apps {S : LSig} {g : Id} {p : List LK × LK} (h : S.tab.apps g = some p) :
    S.hasQuots = false ∧ S.apps g = some p := by
  simp only [LSig.tab] at h
  split at h
  · cases h
  · next hq => exact ⟨by simpa using hq, h⟩

/-- Where `S` has no dispatchers, or is next to quotients, there is nothing to say of them. -/
theorem LSig.results_none {S : LSig} (h : S.hasQuots = true ∨ ∀ g, S.apps g = none) {Cd : Vals}
    {G : Graph} {O : Oracle} {P : Program} {A : Asm} : Inox.Simplified.Results S.tab Cd G O P A where
  type _ _ g _ hg := by
    obtain ⟨-, h1, h2⟩ := LSig.resFns_spec hg
    rcases h with h | h
    · rw [h1] at h; cases h
    · rw [h g] at h2; cases h2
  kind g _ _ _ hg := by
    obtain ⟨h1, h2⟩ := LSig.tab_apps hg
    rcases h with h | h
    · rw [h1] at h; cases h
    · rw [h g] at h2; cases h2

/-- The body `b1` may stand for `b`, the body of a function of the input of the parameters
`params`, of the kinds `ks`, and of a result of the kind `k`: at arguments of their kinds, `b1`
has the value of `b` where `b` has one, with the same fuel and at every level of the truth of
quantifiers and of assumptions (`FMono.Lv`), and in a program with partial functions it
is stuck where `b` is, and terminates only where `b` does. The type parameters have the types `Θ`,
and the constructors that the kinds of `S` are about are those of `Ps`, at the type arguments of
their instances. The function values of the dispatchers have results of their types and kinds. -/
def BodyTo (Gs : Graph) (O : Oracle) (Ps : Program) (S : LSig) (Θ : List (Id × Ty))
    (params : List Id) (ks : List LK) (k : LK) (b b1 : Expr) : Prop :=
  ∀ A : Asm, Inox.FMono.Lv Gs O Ps A → Inox.FLocal.ALocal A →
    (∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps ∧ ∃ fs, CtorIn c fs Ps) →
    ∀ (Cd : Vals), Inox.Simplified.Results S.tab Cd Gs O Ps →
    ∀ tys vs bs, Has S.kinds Cd (.tuple ks) (.TupleV vs) → bind_all params vs = .Ok bs →
    TyOk O Θ (.Env tys bs) → ∀ fuel,
      (∀ v, fevalA A Gs O Ps fuel (.Env tys bs) b = .Ok v →
        ∃ v1, fevalA A Gs O Ps fuel (.Env tys bs) b1 = .Ok v1 ∧ SameV k v v1) ∧
      (S.isPartial = true →
        (fevalA A Gs O Ps fuel (.Env tys bs) b = .Stuck →
          fevalA A Gs O Ps fuel (.Env tys bs) b1 = .Stuck) ∧
        (0 ≤ fuel → fevalA A Gs O Ps fuel (.Env tys bs) b1 ≠ .OutOfFuel →
          ∃ m, 0 ≤ m ∧ fevalA A Gs O Ps m (.Env tys bs) b ≠ .OutOfFuel))

theorem BodyTo.refl {Gs : Graph} {O : Oracle} {Ps : Program} {S : LSig} {Θ : List (Id × Ty)}
    {params : List Id} {ks : List LK} {k : LK} {b : Expr} : BodyTo Gs O Ps S Θ params ks k b b :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun v h => ⟨v, h, .inl rfl⟩, fun _ => ⟨id, fun h0 h => ⟨_, h0, h⟩⟩⟩

/-- The functions of `S` are those of `Ps`, and where the graph `Gs` of `Ps` doesn't answer them,
their bodies, at each of the instances that `S` lowers, or what the simplifications of the input
make of them (`BodyTo`), are lowered to those of their functions in `P`, without type parameters,
whose parameters are distinct. -/
def Funs (Gs : Graph) (O : Oracle) (Ps P : Program) (S : LSig) : Prop :=
  ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
    ∃ tparams params params' body body1 body',
    FunIn f tparams params body Ps ∧ FunIn g [] params' body' P ∧ params'.Nodup ∧
      params.length = ks.length ∧ params'.length = ks.length ∧
      BodyTo Gs O Ps S (S.scope o tparams).tenv params ks k body body1 ∧
      Lowers (S.scope o tparams) (paramsCtx params params' ks) body1 body' k

/-- The graph `G` answers the functions of the query that `S.gfuns` lowers the calls of functions of
the input to: where such a call, at arguments of their kinds, has a value, the graph answers the
lowered arguments with the lowering of that value. -/
def GfCalls (Gs G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs vs' v,
    Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    fcall Gs O Ps fuel f tps tenv vs = .Ok v →
    Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ ∃ gg, G g = some gg ∧ gg vs' = .Ok v'

/-- The graph `G` gets stuck on the lowered arguments of the calls of the functions of `S.gfuns`
that get stuck. -/
def GfStuck (Gs G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop :=
  ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs vs',
    Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    fcall Gs O Ps fuel f tps tenv vs = .Stuck → ∃ gg, G g = some gg ∧ gg vs' = .Stuck

/-- `GfCalls` where `S.gfuns` lowers no call. -/
theorem gfCalls_none {Gs G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : ∀ f, S.gfuns f = none) : GfCalls Gs G O Ps S C Cd CT :=
  fun f _ _ _ hf => by rw [h f] at hf; cases hf

/-- `GfStuck` where `S.gfuns` lowers no call. -/
theorem gfStuck_none {Gs G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : ∀ f, S.gfuns f = none) : GfStuck Gs G O Ps S C Cd CT :=
  fun f _ _ _ hf => by rw [h f] at hf; cases hf

/-- The program has the constructor `c`, with the fields `fs`, of a sort without an
invariant. -/
def CtorOf (c : Id) (fs : List Param) : Program → Prop
  | .Program _ cs ss _ _ _ => ∃ s tps eq, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tps none eq)

/-- The program has the constructor `c`, of a sort with an invariant that all the values of `c` satisfy, as the
constructor of its argument decides it (`Inox.Joined.headE`). -/
def InvHead (c : Id) : Program → Prop
  | .Program fns cs ss _ _ _ => ∃ s fs s0 tps i eq tparams p Ts T b, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) ∧ lookup_fun fns i = .Ok (.FunDef i tparams [p] Ts T b) ∧
        Inox.Joined.headE [(p, .ctor c)] b = some (.bool true)

/-- Whether `InvHead` holds of a program with the functions `fns`, the constructors `cs` and the sorts `ss`. -/
def invHeadB (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor c0 s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some i) _) => match lookup_fun fns i with
      | .Ok (.FunDef f _ [p] _ _ b) => c0 == c && f == i && match Inox.Joined.headE [(p, .ctor c)] b with
        | some (.bool true) => true
        | _ => false
      | _ => false
    | _ => false
  | _ => false

theorem invHeadB_sound {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} {c : Id} (h : invHeadB fns cs ss c = true) :
    InvHead c (.Program fns cs ss is eqm ft) := by
  unfold invHeadB at h
  split at h
  swap
  · cases h
  next c0 s fs hc =>
  split at h
  swap
  · cases h
  next s0 tps i eq hs =>
  split at h
  swap
  · cases h
  next f tparams p Ts T b hf =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  split at h
  · next hb => exact ⟨s, fs, s0, tps, f, eq, tparams, p, Ts, T, b, hc, hs, hf, hb⟩
  · cases h

/-- A construction of a constructor whose values all satisfy the invariant of their sort has a value, with
fuel for the call of the invariant. -/
theorem InvHead.construct {A : Asm} {G : Graph} {O : Oracle} {P : Program} {c : Id} (h : InvHead c P)
    (hG : ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq, P = .Program fns cs ss is eqm ft →
      lookup_ctor cs c = .Ok (.Constructor c0 s fs) → lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → G i = none)
    (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA A G O P fuel env c tps vs = if fuel ≤ 0 then .OutOfFuel else
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases P with
  | Program fns cs ss is eqm ft =>
  obtain ⟨s, fs, s0, tps0, i, eq, tparams, p, Ts, T, b, hc, hs, hf, hb⟩ := h
  have hGi := hG _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hc hs
  rw [fconstructA]
  simp only [hc, hs]
  rw [fcallA]
  by_cases h0 : fuel ≤ 0
  · simp [h0]
  · obtain ⟨_, hv, rfl⟩ := Inox.Joined.headE_ok (A := A) (G := G) (O := O) (P := .Program fns cs ss is eqm ft)
      (n := fuel - 1) b (Γ := [(p, .ctor c)]) (env := .Env (bind_types tparams tps (env_types env))
        [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
      (fun y k hk => by
        rw [List.lookup_cons] at hk
        split at hk
        · next hy =>
          cases hk
          obtain rfl : y = p := by simpa using hy
          exact ⟨.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs,
            by simp [env_vars, lookup_var], _, _, rfl⟩
        · simp at hk) hb
    simp [h0, hGi, hf, bind_all, hv]

/-- The names of the fields. -/
def fieldNames : List Param → List Id
  | [] => []
  | .Param f _ :: fs => f :: fieldNames fs

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def FieldsOk (F : Id → Option Id) : List Id → List Id → Prop
  | [], [] => True
  | f :: fs, f' :: fs' => F f = some f' ∧ FieldsOk F fs fs'
  | _, _ => False

/-- The fields `fs` are of the kinds `ks` in `F`, position by position. -/
def FieldKinds (F : Id → Option LK) : List Param → List LK → Prop
  | [], [] => True
  | .Param f _ :: fs, k :: ks => F f = some k ∧ FieldKinds F fs ks
  | _, _ => False

/-- The constructors of `S` are those of `Ps`, at any type arguments, and their constructors in `P`
are of sorts without invariants, with the fields of the instance in `S` at the same positions. The
constructors and the fields of `S` are distinct, as their names in `P` are. The constructors of
`S.kinds` are those of `Ps` too, whose fields are of the kinds of `S.fieldKinds`, and the invariants
of `S.invs` are those of the sorts of their constructors in `Ps`. -/
structure Ctors (Ps P : Program) (S : LSig) : Prop where
  ctor : ∀ c tps c', S.ctors c tps = some c' → ∃ s fs fs', CtorIn c fs Ps ∧ CtorOf c' fs' P ∧
    FieldsOk (S.fields s) (fieldNames fs) (fieldNames fs') ∧
      ∀ s' ks, S.kinds c tps = some (s', ks) → s' = s
  ctorInj : ∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d
  /-- a constructor of `S.ctors1` is lowered to the same one at all type arguments -/
  ctor1 : ∀ c c', S.ctors1 c = some c' → ∀ tps, S.ctors c tps = some c'
  fieldInj : ∀ s f g f', S.fields s f = some f' → S.fields s g = some f' → f = g
  /-- a field of `S.fields1` is lowered to the same one in all the instances that have it, and no
  other field is, and its values in them are of kinds of any values -/
  field1 : ∀ f f', S.fields1 f = some f' → ∀ s,
    (S.fields s f = some f' ∧ (∀ k, S.fieldKinds s f = some k → Sub k .any = true) ∨
      S.fields s f = none) ∧ ∀ g, S.fields s g = some f' → g = f
  /-- the values of an instance have its type arguments -/
  targs : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps
  kinds : ∀ c s tps ks, S.kinds c tps = some (s, ks) →
    ∃ fs, CtorIn c fs Ps ∧ FieldKinds (S.fieldKinds s) fs ks
  inv : ∀ c p fs B, S.invs c = some (p, fs, B) → ∃ fns cs ss is eqm ft c0 s s0 tps eq inv tparams,
    Ps = .Program fns cs ss is eqm ft ∧ lookup_ctor cs c = .Ok (.Constructor c0 s fs) ∧
      lookup_sort ss s = .Ok (.Sort s0 tps (some inv) eq) ∧ FunIn inv tparams [p] B Ps
  /-- the constructors of `S.invHead` are ones whose values all satisfy the invariant of their sort -/
  invHead : ∀ c, S.invHead c = true → InvHead c Ps := by intros; simp_all
  /-- the function of the invariant of a constructor of `S.invFn` is that of its sort -/
  invFn : ∀ c f, S.invFn c = some f → ∃ fns cs ss is eqm ft c0 s fs s0 tps eq,
    Ps = .Program fns cs ss is eqm ft ∧ lookup_ctor cs c = .Ok (.Constructor c0 s fs) ∧
      lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) := by intros; simp_all
  /-- the sorts of `P` have no equalities of their own, as those of Logos don't -/
  noEq : ∀ c, sort_equality P c = none
  /-- the datatypes that wrap the integers of type parameters have no count in the lowered program,
  as the keys of the maps that it lowers maps over type parameters to -/
  wrapInf : ∀ s', S.wrapSort s' = true → NoCount P (.ADTType s' [])
  /-- the fields of the datatypes of `eqSorts` are of kinds whose equality the lowering keeps -/
  elFields : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.eqSorts s = true →
    elKs S.eqSorts ks = true := by intros; simp_all
  /-- the datatypes of `eqSorts` are of `clSorts`, whose fields are of the kinds of `clK` -/
  eqCl : ∀ s, S.eqSorts s = true → S.clSorts s = true := by intros; simp_all
  clFields : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.clSorts s = true →
    clKs S.eqSorts S.clSorts ks = true := by intros; simp_all
  /-- the fields of the constructors of quotients are those of `S.quotf` -/
  quotF : ∀ c fs, CtorIn c fs Ps → S.quots c = true → ∀ f ∈ fieldNames fs, S.quotf f = true := by
    intros; simp_all
  /-- the lowered program skips the stuck instances of quantifiers where the input does -/
  partialP : partialFns Ps = true → partialFns P = true
  /-- the input is total where the signature says so -/
  totalP : S.total = true → partialFns Ps = false
  /-- under partial functions, the constructors without an invariant in `S.invs` are of sorts
  without invariants in the input too, so that constructing them never gets stuck -/
  noInv : S.isPartial = true → ∀ c tps c', S.ctors c tps = some c' → S.invs c = none →
    ∃ fs, CtorOf c fs Ps := by intros; simp_all
  /-- the constructors that tuples are lowered to are those of `P`, with fields of distinct
  names -/
  tctor : ∀ c fs, S.tctors c = some fs → ∃ ps, CtorOf c ps P ∧ fieldNames ps = fs ∧ fs.Nodup :=
    by intros; simp_all
  /-- `S.shapes` has all the constructors of the values of each instance of a datatype -/
  shapes : ∀ i cs, S.shapes i = some cs → ∀ c tps ks, S.kinds c tps = some (i, ks) →
    ∀ fs, CtorIn c fs Ps → (c, fieldNames fs) ∈ cs := by intros; simp_all

theorem Ctors.kindsFn {Ps P : Program} {S : LSig} (h : Ctors Ps P S) : KindsFn S.kinds :=
  fun {_ _ _ _ _ _} h1 h2 => (h.targs _ _ _ _ h1).symm.trans (h.targs _ _ _ _ h2)

theorem Ctors.eqKinds {Ps P : Program} {S : LSig} (h : Ctors Ps P S) :
    ElCtors S.eqSorts S.kinds := ⟨h.kindsFn, h.elFields⟩

theorem Ctors.clKinds {Ps P : Program} {S : LSig} (h : Ctors Ps P S) :
    ClCtors S.eqSorts S.clSorts S.kinds := ⟨h.kindsFn, h.eqCl, h.clFields⟩

/-- The constructors that the kinds of `S` are about are those of `Ps`. -/
theorem Ctors.kindsIn {Ps P : Program} {S : LSig} (h : Ctors Ps P S) (c s : Id) (tps : List Ty)
    (ks : List LK) (hc : S.kinds c tps = some (s, ks)) : S.dtargs s = tps ∧ ∃ fs, CtorIn c fs Ps :=
  let ⟨fs, hi, _⟩ := h.kinds c s tps ks hc
  ⟨h.targs _ _ _ _ hc, fs, hi⟩

end Inox.Lowered
