/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVars
public import Inox.Local
import all Inox.Semantics

@[expose] public section

/-!
# Lambdas whose lifted subterms have the same values

Inox compares two lambdas after taking out of their bodies the subterms that read only captured
variables (`SymbolOps.normalizeStructure`): `λb. a * c + b` where `a = 2` is the same function as
`λb. a' * c + b` where `a' * c = 2 * c`, though `a` and `a'` differ. Such a body is a template
`e0` whose holes, variables of `σ`, are filled with these subterms: `cutE σ e0`, which puts the
terms in place of the holes at the positions that evaluation reaches with the fuel it starts with
(not in lambdas, propositions and the predicates of assumptions, which evaluation keeps as they are).
Where nothing binds the holes and the variables that the terms read (`noBind`), the two sides
`cutE (cut1 σ) e0` and `cutE (cut2 σ) e0` of a template evaluate alike in environments that give
the other free variables the same values, as soon as the terms of each hole have the same values
(`cut_eval_all`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The expression where each variable of `σ` at a position of evaluation is its term. The
propositions and the predicates of assumptions, which evaluation doesn't enter, are left alone. -/
def cutE (σ : List (Id × Expr)) : Expr → Expr
  | .Variable x => (σ.lookup x).getD (.Variable x)
  | .Let y x1 x2 => .Let y (cutE σ x1) (cutE σ x2)
  | .Lambda ps b => .Lambda ps b
  | .PropAssume p b => .PropAssume p (cutE σ b)
  | .Assume x0 x1 => .Assume (cutE σ x0) (cutE σ x1)
  | .Application x0 x1 => .Application (cutE σ x0) (cutEL σ x1)
  | .UninterpretedCall y0 x1 x2 => .UninterpretedCall y0 x1 (cutEL σ x2)
  | .FunctionInvocation y0 x1 x2 => .FunctionInvocation y0 x1 (cutEL σ x2)
  | .IfExpr x0 x1 x2 => .IfExpr (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .ADT y0 x1 x2 => .ADT y0 x1 (cutEL σ x2)
  | .IsConstructor x0 y0 => .IsConstructor (cutE σ x0) y0
  | .ADTSelector x0 y0 => .ADTSelector (cutE σ x0) y0
  | .Equals x0 x1 => .Equals (cutE σ x0) (cutE σ x1)
  | .And x0 => .And (cutEL σ x0)
  | .Or x0 => .Or (cutEL σ x0)
  | .Implies x0 x1 => .Implies (cutE σ x0) (cutE σ x1)
  | .Not x0 => .Not (cutE σ x0)
  | .StringConcat x0 x1 => .StringConcat (cutE σ x0) (cutE σ x1)
  | .SubString x0 x1 x2 => .SubString (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .StringLength x0 => .StringLength (cutE σ x0)
  | .Plus x0 x1 => .Plus (cutE σ x0) (cutE σ x1)
  | .Minus x0 x1 => .Minus (cutE σ x0) (cutE σ x1)
  | .UMinus x0 => .UMinus (cutE σ x0)
  | .Times x0 x1 => .Times (cutE σ x0) (cutE σ x1)
  | .Division x0 x1 => .Division (cutE σ x0) (cutE σ x1)
  | .Remainder x0 x1 => .Remainder (cutE σ x0) (cutE σ x1)
  | .Modulo x0 x1 => .Modulo (cutE σ x0) (cutE σ x1)
  | .LessThan x0 x1 => .LessThan (cutE σ x0) (cutE σ x1)
  | .GreaterThan x0 x1 => .GreaterThan (cutE σ x0) (cutE σ x1)
  | .LessEquals x0 x1 => .LessEquals (cutE σ x0) (cutE σ x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (cutE σ x0) (cutE σ x1)
  | .BVNot x0 => .BVNot (cutE σ x0)
  | .BVAnd x0 x1 => .BVAnd (cutE σ x0) (cutE σ x1)
  | .BVOr x0 x1 => .BVOr (cutE σ x0) (cutE σ x1)
  | .BVXor x0 x1 => .BVXor (cutE σ x0) (cutE σ x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (cutE σ x0) (cutE σ x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (cutE σ x0) (cutE σ x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (cutE σ x0) (cutE σ x1)
  | .BVNarrowingCast x0 y0 => .BVNarrowingCast (cutE σ x0) y0
  | .BVWideningCast x0 y0 => .BVWideningCast (cutE σ x0) y0
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (cutE σ x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (cutE σ x0)
  | .BVToInt x0 => .BVToInt (cutE σ x0)
  | .IntToBV y0 y1 x2 => .IntToBV y0 y1 (cutE σ x2)
  | .FPEquals x0 x1 => .FPEquals (cutE σ x0) (cutE σ x1)
  | .FPAdd x0 x1 x2 => .FPAdd (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .FPSub x0 x1 x2 => .FPSub (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .FPUMinus x0 => .FPUMinus (cutE σ x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (cutE σ x0) (cutE σ x1) (cutE σ x2) (cutE σ x3)
  | .FPMul x0 x1 x2 => .FPMul (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .FPDiv x0 x1 x2 => .FPDiv (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .FPAbs x0 => .FPAbs (cutE σ x0)
  | .FPMax x0 x1 => .FPMax (cutE σ x0) (cutE σ x1)
  | .FPMin x0 x1 => .FPMin (cutE σ x0) (cutE σ x1)
  | .FPRound x0 x1 => .FPRound (cutE σ x0) (cutE σ x1)
  | .Sqrt x0 x1 => .Sqrt (cutE σ x0) (cutE σ x1)
  | .FPCast y0 y1 x2 x3 => .FPCast y0 y1 (cutE σ x2) (cutE σ x3)
  | .FPFromBinary y0 y1 x2 => .FPFromBinary y0 y1 (cutE σ x2)
  | .FPToBV y0 y1 x2 x3 => .FPToBV y0 y1 (cutE σ x2) (cutE σ x3)
  | .FPToReal x0 => .FPToReal (cutE σ x0)
  | .FPLessThan x0 x1 => .FPLessThan (cutE σ x0) (cutE σ x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (cutE σ x0) (cutE σ x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (cutE σ x0) (cutE σ x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (cutE σ x0) (cutE σ x1)
  | .FPIsZero x0 => .FPIsZero (cutE σ x0)
  | .FPIsInfinite x0 => .FPIsInfinite (cutE σ x0)
  | .FPIsNaN x0 => .FPIsNaN (cutE σ x0)
  | .FPIsNegative x0 => .FPIsNegative (cutE σ x0)
  | .FPIsPositive x0 => .FPIsPositive (cutE σ x0)
  | .FPIsNormal x0 => .FPIsNormal (cutE σ x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (cutE σ x0)
  | .Tuple x0 => .Tuple (cutEL σ x0)
  | .TupleSelect x0 y0 => .TupleSelect (cutE σ x0) y0
  | .FiniteSet x0 y1 => .FiniteSet (cutEL σ x0) y1
  | .FiniteBag x0 y1 => .FiniteBag (cutEE σ x0) y1
  | .FiniteMap x0 x1 y2 y3 => .FiniteMap (cutEE σ x0) (cutE σ x1) y2 y3
  | .SetAdd x0 x1 => .SetAdd (cutE σ x0) (cutE σ x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (cutE σ x0) (cutE σ x1)
  | .SubsetOf x0 x1 => .SubsetOf (cutE σ x0) (cutE σ x1)
  | .SetIntersection x0 x1 => .SetIntersection (cutE σ x0) (cutE σ x1)
  | .SetUnion x0 x1 => .SetUnion (cutE σ x0) (cutE σ x1)
  | .SetDifference x0 x1 => .SetDifference (cutE σ x0) (cutE σ x1)
  | .BagAdd x0 x1 => .BagAdd (cutE σ x0) (cutE σ x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (cutE σ x0) (cutE σ x1)
  | .BagIntersection x0 x1 => .BagIntersection (cutE σ x0) (cutE σ x1)
  | .BagUnion x0 x1 => .BagUnion (cutE σ x0) (cutE σ x1)
  | .BagDifference x0 x1 => .BagDifference (cutE σ x0) (cutE σ x1)
  | .MapApply x0 x1 => .MapApply (cutE σ x0) (cutE σ x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | .MapMerge x0 x1 x2 => .MapMerge (cutE σ x0) (cutE σ x1) (cutE σ x2)
  | e => e
/-- `cutE` of each expression. -/
def cutEL (σ : List (Id × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => cutE σ e :: cutEL σ es
/-- `cutE` of both expressions of each pair. -/
def cutEE (σ : List (Id × Expr)) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (cutE σ a) (cutE σ b) :: cutEE σ es
end

mutual
/-- No let and no lambda at a position of evaluation binds a variable of `K`. -/
def noBind (K : Id → Bool) : Expr → Bool
  | .Let y x1 x2 => !K y && noBind K x1 && noBind K x2
  | .Lambda _ _ => true
  | .PropAssume _ b => noBind K b
  | .Assume x0 x1 => noBind K x0 && noBind K x1
  | .Application x0 x1 => noBind K x0 && noBindL K x1
  | .UninterpretedCall _ _ x2 => noBindL K x2
  | .FunctionInvocation _ _ x2 => noBindL K x2
  | .IfExpr x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .ADT _ _ x2 => noBindL K x2
  | .IsConstructor x0 _ => noBind K x0
  | .ADTSelector x0 _ => noBind K x0
  | .Equals x0 x1 => noBind K x0 && noBind K x1
  | .And x0 => noBindL K x0
  | .Or x0 => noBindL K x0
  | .Implies x0 x1 => noBind K x0 && noBind K x1
  | .Not x0 => noBind K x0
  | .StringConcat x0 x1 => noBind K x0 && noBind K x1
  | .SubString x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .StringLength x0 => noBind K x0
  | .Plus x0 x1 => noBind K x0 && noBind K x1
  | .Minus x0 x1 => noBind K x0 && noBind K x1
  | .UMinus x0 => noBind K x0
  | .Times x0 x1 => noBind K x0 && noBind K x1
  | .Division x0 x1 => noBind K x0 && noBind K x1
  | .Remainder x0 x1 => noBind K x0 && noBind K x1
  | .Modulo x0 x1 => noBind K x0 && noBind K x1
  | .LessThan x0 x1 => noBind K x0 && noBind K x1
  | .GreaterThan x0 x1 => noBind K x0 && noBind K x1
  | .LessEquals x0 x1 => noBind K x0 && noBind K x1
  | .GreaterEquals x0 x1 => noBind K x0 && noBind K x1
  | .BVNot x0 => noBind K x0
  | .BVAnd x0 x1 => noBind K x0 && noBind K x1
  | .BVOr x0 x1 => noBind K x0 && noBind K x1
  | .BVXor x0 x1 => noBind K x0 && noBind K x1
  | .BVShiftLeft x0 x1 => noBind K x0 && noBind K x1
  | .BVAShiftRight x0 x1 => noBind K x0 && noBind K x1
  | .BVLShiftRight x0 x1 => noBind K x0 && noBind K x1
  | .BVNarrowingCast x0 _ => noBind K x0
  | .BVWideningCast x0 _ => noBind K x0
  | .BVUnsignedToSigned x0 => noBind K x0
  | .BVSignedToUnsigned x0 => noBind K x0
  | .BVToInt x0 => noBind K x0
  | .IntToBV _ _ x2 => noBind K x2
  | .FPEquals x0 x1 => noBind K x0 && noBind K x1
  | .FPAdd x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .FPSub x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .FPUMinus x0 => noBind K x0
  | .FPFMA x0 x1 x2 x3 => noBind K x0 && noBind K x1 && noBind K x2 && noBind K x3
  | .FPMul x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .FPDiv x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .FPAbs x0 => noBind K x0
  | .FPMax x0 x1 => noBind K x0 && noBind K x1
  | .FPMin x0 x1 => noBind K x0 && noBind K x1
  | .FPRound x0 x1 => noBind K x0 && noBind K x1
  | .Sqrt x0 x1 => noBind K x0 && noBind K x1
  | .FPCast _ _ x2 x3 => noBind K x2 && noBind K x3
  | .FPFromBinary _ _ x2 => noBind K x2
  | .FPToBV _ _ x2 x3 => noBind K x2 && noBind K x3
  | .FPToReal x0 => noBind K x0
  | .FPLessThan x0 x1 => noBind K x0 && noBind K x1
  | .FPGreaterThan x0 x1 => noBind K x0 && noBind K x1
  | .FPLessEquals x0 x1 => noBind K x0 && noBind K x1
  | .FPGreaterEquals x0 x1 => noBind K x0 && noBind K x1
  | .FPIsZero x0 => noBind K x0
  | .FPIsInfinite x0 => noBind K x0
  | .FPIsNaN x0 => noBind K x0
  | .FPIsNegative x0 => noBind K x0
  | .FPIsPositive x0 => noBind K x0
  | .FPIsNormal x0 => noBind K x0
  | .FPIsSubnormal x0 => noBind K x0
  | .Tuple x0 => noBindL K x0
  | .TupleSelect x0 _ => noBind K x0
  | .FiniteSet x0 _ => noBindL K x0
  | .FiniteBag x0 _ => noBindE K x0
  | .FiniteMap x0 x1 _ _ => noBindE K x0 && noBind K x1
  | .SetAdd x0 x1 => noBind K x0 && noBind K x1
  | .ElementOfSet x0 x1 => noBind K x0 && noBind K x1
  | .SubsetOf x0 x1 => noBind K x0 && noBind K x1
  | .SetIntersection x0 x1 => noBind K x0 && noBind K x1
  | .SetUnion x0 x1 => noBind K x0 && noBind K x1
  | .SetDifference x0 x1 => noBind K x0 && noBind K x1
  | .BagAdd x0 x1 => noBind K x0 && noBind K x1
  | .MultiplicityInBag x0 x1 => noBind K x0 && noBind K x1
  | .BagIntersection x0 x1 => noBind K x0 && noBind K x1
  | .BagUnion x0 x1 => noBind K x0 && noBind K x1
  | .BagDifference x0 x1 => noBind K x0 && noBind K x1
  | .MapApply x0 x1 => noBind K x0 && noBind K x1
  | .MapUpdated x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | .MapMerge x0 x1 x2 => noBind K x0 && noBind K x1 && noBind K x2
  | _ => true
/-- `noBind` of each expression. -/
def noBindL (K : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => noBind K e && noBindL K es
/-- `noBind` of both expressions of each pair. -/
def noBindE (K : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => noBind K a && noBind K b && noBindE K es
end

/-! ## Values that the typed relation relates only to themselves -/

mutual
/-- Values that hold no set, bag, map, closure or proposition: scalars, and tuples and data values
of such values. -/
def rigidV : Value → Bool
  | .TupleV xs => rigidL xs
  | .ADTV _ _ xs => rigidL xs
  | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ClosureV _ _ _ | .PropV _ _ => false
  | _ => true
/-- `rigidV` of each value. -/
def rigidL : List Value → Bool
  | [] => true
  | v :: vs => rigidV v && rigidL vs
end

/-! ## The two sides -/

/-- The terms of the holes of `σ` on the first side. -/
def cut1 (σ : List (Id × Expr × Expr)) : List (Id × Expr) := σ.map fun p => (p.1, p.2.1)

/-- The terms of the holes of `σ` on the second side. -/
def cut2 (σ : List (Id × Expr × Expr)) : List (Id × Expr) := σ.map fun p => (p.1, p.2.2)

/-- The holes of `σ` and the variables that their terms read. -/
def cutKeys (σ : List (Id × Expr × Expr)) : List Id :=
  σ.map Prod.fst ++ σ.flatMap fun p => fvE p.2.1 ++ fvE p.2.2

/-- The variables that the terms of the holes of `σ` read. -/
def cutXs (σ : List (Id × Expr × Expr)) : List Id :=
  σ.flatMap fun p => fvE p.2.1 ++ fvE p.2.2

/-! ## Basic facts -/

mutual
theorem cutE_nil : (e : Expr) → cutE [] e = e
  | .Variable x => by simp [cutE]
  | .Forall _ _ => by simp only [cutE]
  | .Let y a b => by simp only [cutE, cutE_nil a, cutE_nil b]
  | .Lambda ps b => by simp only [cutE]
  | .PropAssume p b => by simp only [cutE, cutE_nil b]
  | .Assume x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Application x0 x1 => by simp only [cutE, cutE_nil x0, cutEL_nil x1]
  | .UninterpretedCall y0 x1 x2 => by simp only [cutE, cutEL_nil x2]
  | .FunctionInvocation y0 x1 x2 => by simp only [cutE, cutEL_nil x2]
  | .IfExpr x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .ADT y0 x1 x2 => by simp only [cutE, cutEL_nil x2]
  | .IsConstructor x0 y0 => by simp only [cutE, cutE_nil x0]
  | .ADTSelector x0 y0 => by simp only [cutE, cutE_nil x0]
  | .Equals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .And x0 => by simp only [cutE, cutEL_nil x0]
  | .Or x0 => by simp only [cutE, cutEL_nil x0]
  | .Implies x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Not x0 => by simp only [cutE, cutE_nil x0]
  | .StringConcat x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .SubString x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .StringLength x0 => by simp only [cutE, cutE_nil x0]
  | .Plus x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Minus x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .UMinus x0 => by simp only [cutE, cutE_nil x0]
  | .Times x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Division x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Remainder x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Modulo x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .LessThan x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .GreaterThan x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .LessEquals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .GreaterEquals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVNot x0 => by simp only [cutE, cutE_nil x0]
  | .BVAnd x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVOr x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVXor x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVShiftLeft x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVAShiftRight x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVLShiftRight x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BVNarrowingCast x0 y0 => by simp only [cutE, cutE_nil x0]
  | .BVWideningCast x0 y0 => by simp only [cutE, cutE_nil x0]
  | .BVUnsignedToSigned x0 => by simp only [cutE, cutE_nil x0]
  | .BVSignedToUnsigned x0 => by simp only [cutE, cutE_nil x0]
  | .BVToInt x0 => by simp only [cutE, cutE_nil x0]
  | .IntToBV y0 y1 x2 => by simp only [cutE, cutE_nil x2]
  | .FPEquals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPAdd x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .FPSub x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .FPUMinus x0 => by simp only [cutE, cutE_nil x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2, cutE_nil x3]
  | .FPMul x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .FPDiv x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .FPAbs x0 => by simp only [cutE, cutE_nil x0]
  | .FPMax x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPMin x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPRound x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .Sqrt x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPCast y0 y1 x2 x3 => by simp only [cutE, cutE_nil x2, cutE_nil x3]
  | .FPFromBinary y0 y1 x2 => by simp only [cutE, cutE_nil x2]
  | .FPToBV y0 y1 x2 x3 => by simp only [cutE, cutE_nil x2, cutE_nil x3]
  | .FPToReal x0 => by simp only [cutE, cutE_nil x0]
  | .FPLessThan x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPGreaterThan x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPLessEquals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPGreaterEquals x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .FPIsZero x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsInfinite x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsNaN x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsNegative x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsPositive x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsNormal x0 => by simp only [cutE, cutE_nil x0]
  | .FPIsSubnormal x0 => by simp only [cutE, cutE_nil x0]
  | .Tuple x0 => by simp only [cutE, cutEL_nil x0]
  | .TupleSelect x0 y0 => by simp only [cutE, cutE_nil x0]
  | .FiniteSet x0 y1 => by simp only [cutE, cutEL_nil x0]
  | .FiniteBag x0 y1 => by simp only [cutE, cutEE_nil x0]
  | .FiniteMap x0 x1 y2 y3 => by simp only [cutE, cutEE_nil x0, cutE_nil x1]
  | .SetAdd x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .ElementOfSet x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .SubsetOf x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .SetIntersection x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .SetUnion x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .SetDifference x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BagAdd x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .MultiplicityInBag x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BagIntersection x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BagUnion x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .BagDifference x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .MapApply x0 x1 => by simp only [cutE, cutE_nil x0, cutE_nil x1]
  | .MapUpdated x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .MapMerge x0 x1 x2 => by simp only [cutE, cutE_nil x0, cutE_nil x1, cutE_nil x2]
  | .Error => by simp only [cutE]
  | .CharLiteral _ => by simp only [cutE]
  | .BVLiteral _ _ _ => by simp only [cutE]
  | .IntegerLiteral _ => by simp only [cutE]
  | .FractionLiteral _ _ => by simp only [cutE]
  | .FPLiteral _ _ _ => by simp only [cutE]
  | .BooleanLiteral _ => by simp only [cutE]
  | .StringLiteral _ => by simp only [cutE]
  | .UnitLiteral => by simp only [cutE]
  | .RoundNearestTiesToEven => by simp only [cutE]
  | .RoundNearestTiesToAway => by simp only [cutE]
  | .RoundTowardPositive => by simp only [cutE]
  | .RoundTowardNegative => by simp only [cutE]
  | .RoundTowardZero => by simp only [cutE]
  | .PropAnd _ => by simp only [cutE]
  | .PropOr _ => by simp only [cutE]
  | .PropImplies _ _ => by simp only [cutE]
  | .PropNot _ => by simp only [cutE]
  | .PropEquals _ _ => by simp only [cutE]
  | .PropIf _ _ _ => by simp only [cutE]
  | .ExtEquals _ _ => by simp only [cutE]
  | .ExtElementOfSet _ _ => by simp only [cutE]
  | .ExtSubsetOf _ _ => by simp only [cutE]
theorem cutEL_nil : (es : List Expr) → cutEL [] es = es
  | [] => rfl
  | e :: es => by simp only [cutEL, cutE_nil e, cutEL_nil es]
theorem cutEE_nil : (es : List ExprPair) → cutEE [] es = es
  | [] => rfl
  | .ExprPair a b :: es => by simp only [cutEE, cutE_nil a, cutE_nil b, cutEE_nil es]
end



/-- An entry that a lookup finds is in the list. -/
theorem lookup_mem {τ : List (Id × Expr)} {x : Id} {t : Expr} (h : τ.lookup x = some t) : (x, t) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons p τ ih =>
    obtain ⟨y, u⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h
      exact List.mem_cons_self
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

mutual
/-- A variable that is no hole and that no term of a hole reads is free after the cut exactly where
it is before. -/
theorem cutE_free_eq {τ : List (Id × Expr)} {z : Id} (hz1 : τ.lookup z = none)
    (hz2 : ∀ p ∈ τ, occurs_free z p.2 = false) : (e : Expr) → occurs_free z (cutE τ e) = occurs_free z e
  | .Variable x => by
    cases h : τ.lookup x with
    | none => simp only [cutE, h, Option.getD_none]
    | some t =>
      have hm := lookup_mem h
      have hxz : z ≠ x := fun e => by subst e; rw [hz1] at h; cases h
      simp only [cutE, h, Option.getD_some, hz2 _ hm, occurs_free, hxz, decide_false]
  | .Let y a b => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 a, cutE_free_eq hz1 hz2 b]
  | .Lambda ps b => by simp only [cutE]
  | .Forall _ _ => by simp only [cutE]
  | .PropAssume p b => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 b]
  | .Assume x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Application x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutEL_free_eq hz1 hz2 x1]
  | .UninterpretedCall y0 x1 x2 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x2]
  | .FunctionInvocation y0 x1 x2 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x2]
  | .IfExpr x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .ADT y0 x1 x2 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x2]
  | .IsConstructor x0 y0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .ADTSelector x0 y0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .Equals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .And x0 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x0]
  | .Or x0 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x0]
  | .Implies x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Not x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .StringConcat x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SubString x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .StringLength x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .Plus x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Minus x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .UMinus x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .Times x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Division x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Remainder x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Modulo x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .LessThan x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .GreaterThan x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .LessEquals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .GreaterEquals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVNot x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .BVAnd x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVOr x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVXor x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVShiftLeft x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVAShiftRight x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVLShiftRight x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BVNarrowingCast x0 y0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .BVWideningCast x0 y0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .BVUnsignedToSigned x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .BVSignedToUnsigned x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .BVToInt x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .IntToBV y0 y1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x2]
  | .FPEquals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPAdd x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .FPSub x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .FPUMinus x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2, cutE_free_eq hz1 hz2 x3]
  | .FPMul x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .FPDiv x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .FPAbs x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPMax x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPMin x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPRound x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .Sqrt x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPCast y0 y1 x2 x3 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x2, cutE_free_eq hz1 hz2 x3]
  | .FPFromBinary y0 y1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x2]
  | .FPToBV y0 y1 x2 x3 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x2, cutE_free_eq hz1 hz2 x3]
  | .FPToReal x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPLessThan x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPGreaterThan x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPLessEquals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPGreaterEquals x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .FPIsZero x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsInfinite x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsNaN x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsNegative x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsPositive x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsNormal x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FPIsSubnormal x0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .Tuple x0 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x0]
  | .TupleSelect x0 y0 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0]
  | .FiniteSet x0 y1 => by simp only [cutE, occurs_free, cutEL_free_eq hz1 hz2 x0]
  | .FiniteBag x0 y1 => by simp only [cutE, occurs_free, cutEE_free_eq hz1 hz2 x0]
  | .FiniteMap x0 x1 y2 y3 => by simp only [cutE, occurs_free, cutEE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SetAdd x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .ElementOfSet x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SubsetOf x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SetIntersection x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SetUnion x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .SetDifference x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BagAdd x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .MultiplicityInBag x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BagIntersection x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BagUnion x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .BagDifference x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .MapApply x0 x1 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1]
  | .MapUpdated x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .MapMerge x0 x1 x2 => by simp only [cutE, occurs_free, cutE_free_eq hz1 hz2 x0, cutE_free_eq hz1 hz2 x1, cutE_free_eq hz1 hz2 x2]
  | .Error => by simp only [cutE]
  | .CharLiteral _ => by simp only [cutE]
  | .BVLiteral _ _ _ => by simp only [cutE]
  | .IntegerLiteral _ => by simp only [cutE]
  | .FractionLiteral _ _ => by simp only [cutE]
  | .FPLiteral _ _ _ => by simp only [cutE]
  | .BooleanLiteral _ => by simp only [cutE]
  | .StringLiteral _ => by simp only [cutE]
  | .UnitLiteral => by simp only [cutE]
  | .RoundNearestTiesToEven => by simp only [cutE]
  | .RoundNearestTiesToAway => by simp only [cutE]
  | .RoundTowardPositive => by simp only [cutE]
  | .RoundTowardNegative => by simp only [cutE]
  | .RoundTowardZero => by simp only [cutE]
  | .PropAnd _ => by simp only [cutE]
  | .PropOr _ => by simp only [cutE]
  | .PropImplies _ _ => by simp only [cutE]
  | .PropNot _ => by simp only [cutE]
  | .PropEquals _ _ => by simp only [cutE]
  | .PropIf _ _ _ => by simp only [cutE]
  | .ExtEquals _ _ => by simp only [cutE]
  | .ExtElementOfSet _ _ => by simp only [cutE]
  | .ExtSubsetOf _ _ => by simp only [cutE]
/-- `cutE_free_eq` of each expression. -/
theorem cutEL_free_eq {τ : List (Id × Expr)} {z : Id} (hz1 : τ.lookup z = none)
    (hz2 : ∀ p ∈ τ, occurs_free z p.2 = false) :
    (es : List Expr) → occurs_free_exprs z (cutEL τ es) = occurs_free_exprs z es
  | [] => by simp only [cutEL]
  | e :: es => by simp only [cutEL, occurs_free_exprs, cutE_free_eq hz1 hz2 e, cutEL_free_eq hz1 hz2 es]
/-- `cutE_free_eq` of both expressions of each pair. -/
theorem cutEE_free_eq {τ : List (Id × Expr)} {z : Id} (hz1 : τ.lookup z = none)
    (hz2 : ∀ p ∈ τ, occurs_free z p.2 = false) :
    (es : List ExprPair) → occurs_free_entries z (cutEE τ es) = occurs_free_entries z es
  | [] => by simp only [cutEE]
  | .ExprPair a b :: es => by
    simp only [cutEE, occurs_free_entries, cutE_free_eq hz1 hz2 a, cutE_free_eq hz1 hz2 b,
      cutEE_free_eq hz1 hz2 es]
end


theorem cutEL_map (σ : List (Id × Expr)) : ∀ es : List Expr, cutEL σ es = es.map (cutE σ)
  | [] => rfl
  | e :: es => by simp only [cutEL, List.map_cons, cutEL_map σ es]

/-- The holes of `σ`. -/
def cutHs (σ : List (Id × Expr × Expr)) : List Id := σ.map Prod.fst

/-- A variable is a hole with the same entry on both sides, or none. -/
theorem cut_lookup (x : Id) : ∀ σ : List (Id × Expr × Expr),
    ((cut1 σ).lookup x = none ∧ (cut2 σ).lookup x = none ∧ x ∉ cutHs σ) ∨
      ∃ p ∈ σ, (cut1 σ).lookup x = some p.2.1 ∧ (cut2 σ).lookup x = some p.2.2
  | [] => .inl ⟨rfl, rfl, by simp [cutHs]⟩
  | p :: σ => by
    by_cases h : x = p.1
    · refine .inr ⟨p, List.mem_cons_self, ?_, ?_⟩ <;> simp [cut1, cut2, h]
    · have hb : (x == p.1) = false := by simp [h]
      rcases cut_lookup x σ with ⟨h1, h2, h3⟩ | ⟨q, hq, h1, h2⟩
      · refine .inl ⟨?_, ?_, ?_⟩
        · simpa [cut1, List.lookup, hb] using h1
        · simpa [cut2, List.lookup, hb] using h2
        · simp only [cutHs, List.map_cons, List.mem_cons, not_or]
          exact ⟨h, h3⟩
      · refine .inr ⟨q, List.mem_cons_of_mem _ hq, ?_, ?_⟩
        · simpa [cut1, List.lookup, hb] using h1
        · simpa [cut2, List.lookup, hb] using h2

theorem mem_cutKeys_hole {σ : List (Id × Expr × Expr)} {x : Id} (h : x ∈ cutHs σ) :
    x ∈ cutKeys σ := List.mem_append_left _ h

theorem mem_cutKeys_fv {σ : List (Id × Expr × Expr)} {p : Id × Expr × Expr} (hp : p ∈ σ) {x : Id}
    (h : x ∈ fvE p.2.1 ∨ x ∈ fvE p.2.2) : x ∈ cutKeys σ :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, List.mem_append.2 h⟩)

/-! ## Evaluation of the two sides -/

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {σ : List (Id × Expr × Expr)}

set_option hygiene false in
/-- A side condition of `cut_eval_all`: a size, that the free variables of a part are free in the
whole, that no part binds a key, or that no hole is free in a part after the cut. -/
macro "cut_disch" : tactic => `(tactic| first
  | omega
  | (intro z (hz : _ = true); simp [occurs_free, hz]; done)
  | (simp only [noBind, noBindL, noBindE, Bool.and_eq_true] at hnb; simp [hnb]; done)
  | (show ∀ x ∈ cutHs σ, _; intro x hx; have h := hH x hx; simp only [cutE, cutEL, cutEE, occurs_free, occurs_free_exprs,
      occurs_free_entries, Bool.or_eq_false_iff] at h; simp [h]; done))

set_option maxHeartbeats 8000000 in
/-- The two sides of a template evaluate alike, with any answers, where the holes have terms of the
same values and the other free variables the same values: evaluation reaches the holes with the
fuel that it starts with, and nothing binds their keys. -/
theorem cut_eval_all : ∀ s : Nat, ∀ e : Expr, sizeOf e < s → ∀ (n : Int) (tys : List TypeBinding)
    (v1 v2 : List Binding), noBind (fun x => decide (x ∈ cutKeys σ)) e = true →
    (∀ z, occurs_free z e = true → z ∉ cutHs σ → lookup_var v1 z = lookup_var v2 z) →
    (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) e) = false) →
    (∀ p ∈ σ, eval_with O qa P true n (.Env tys v1) p.2.1 = eval_with O qa P true n (.Env tys v2) p.2.2) →
    eval_with O qa P true n (.Env tys v1) (cutE (cut1 σ) e) =
      eval_with O qa P true n (.Env tys v2) (cutE (cut2 σ) e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs n tys v1 v2 hnb hag hH hfill
    have hsub : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => ih a ha n tys v1 v2 hn (fun z h1 h2 => hag z (hz z h1) h2) hh hfill
    have hint : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_int_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_int_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_int_with, eval_int_with, hsub a ha hz hn hh]
    have hbool : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_bool_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_bool_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_bool_with, eval_bool_with, hsub a ha hz hn hh]
    have hrm : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_rm_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_rm_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_rm_with, eval_rm_with, hsub a ha hz hn hh]
    have hstr : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_string_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_string_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_string_with, eval_string_with, hsub a ha hz hn hh]
    have hset : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_set_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_set_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_set_with, eval_set_with, hsub a ha hz hn hh]
    have hbag : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        noBind (fun x => decide (x ∈ cutKeys σ)) a = true →
        (∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) a) = false) →
        eval_bag_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_bag_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) :=
      fun a ha hz hn hh => by rw [eval_bag_with, eval_bag_with, hsub a ha hz hn hh]
    -- the parts of a list
    have hmem : ∀ es : List Expr, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        noBindL (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_exprs x (cutEL (cut1 σ) es) = false) → ∀ a ∈ es,
        eval_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) := by
      intro es hl hz hn hh a ha
      have hsz := List.sizeOf_lt_of_mem ha
      refine hsub a (by omega) (fun z h => hz z (Inox.Local.occurs_exprs_mem ha h)) ?_ ?_
      · clear hz hh hl hsz
        induction es with
        | nil => cases ha
        | cons b es ihl =>
          simp only [noBindL, Bool.and_eq_true] at hn
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hn.1
          · exact ihl hn.2 ha
      · intro x hx
        have h := hh x hx
        rw [cutEL_map] at h
        cases h' : occurs_free x (cutE (cut1 σ) a)
        · rfl
        · exact absurd (Inox.Local.occurs_exprs_mem (List.mem_map_of_mem ha) h') (by simp [h])
    have hlist : ∀ es : List Expr, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        noBindL (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_exprs x (cutEL (cut1 σ) es) = false) →
        eval_list_with O qa P true n (.Env tys v1) (cutEL (cut1 σ) es) =
          eval_list_with O qa P true n (.Env tys v2) (cutEL (cut2 σ) es) := by
      intro es hl hz hn hh
      have hm := hmem es hl hz hn hh
      rw [cutEL_map, cutEL_map]
      clear hl hz hn hh
      induction es with
      | nil => simp only [List.map_nil, eval_list_with]
      | cons a es ihl =>
        simp only [List.map_cons]
        rw [eval_list_with, eval_list_with, hm a List.mem_cons_self,
          ihl fun b hb => hm b (List.mem_cons_of_mem _ hb)]
    have hand : ∀ es : List Expr, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        noBindL (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_exprs x (cutEL (cut1 σ) es) = false) →
        eval_and_with O qa P true n (.Env tys v1) (cutEL (cut1 σ) es) =
          eval_and_with O qa P true n (.Env tys v2) (cutEL (cut2 σ) es) := by
      intro es hl hz hn hh
      have hm := hmem es hl hz hn hh
      rw [cutEL_map, cutEL_map]
      clear hl hz hn hh
      induction es with
      | nil => simp only [List.map_nil, eval_and_with]
      | cons a es ihl =>
        simp only [List.map_cons]
        rw [eval_and_with, eval_and_with, eval_bool_with, eval_bool_with, hm a List.mem_cons_self,
          ihl fun b hb => hm b (List.mem_cons_of_mem _ hb)]
    have hor : ∀ es : List Expr, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        noBindL (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_exprs x (cutEL (cut1 σ) es) = false) →
        eval_or_with O qa P true n (.Env tys v1) (cutEL (cut1 σ) es) =
          eval_or_with O qa P true n (.Env tys v2) (cutEL (cut2 σ) es) := by
      intro es hl hz hn hh
      have hm := hmem es hl hz hn hh
      rw [cutEL_map, cutEL_map]
      clear hl hz hn hh
      induction es with
      | nil => simp only [List.map_nil, eval_or_with]
      | cons a es ihl =>
        simp only [List.map_cons]
        rw [eval_or_with, eval_or_with, eval_bool_with, eval_bool_with, hm a List.mem_cons_self,
          ihl fun b hb => hm b (List.mem_cons_of_mem _ hb)]
    -- the entries of bags and maps
    have hpair : ∀ es : List ExprPair, sizeOf es < s →
        (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
        noBindE (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_entries x (cutEE (cut1 σ) es) = false) →
        ∀ a b, ExprPair.ExprPair a b ∈ es →
        eval_with O qa P true n (.Env tys v1) (cutE (cut1 σ) a) =
          eval_with O qa P true n (.Env tys v2) (cutE (cut2 σ) a) ∧
        eval_with O qa P true n (.Env tys v1) (cutE (cut1 σ) b) =
          eval_with O qa P true n (.Env tys v2) (cutE (cut2 σ) b) := by
      intro es hl hz hn hh
      induction es with
      | nil => intro a b h; cases h
      | cons c es ihl =>
        obtain ⟨c1, c2⟩ := c
        simp only [noBindE, Bool.and_eq_true] at hn
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hl
        have hh1 : ∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) c1) = false ∧
            occurs_free x (cutE (cut1 σ) c2) = false ∧
            occurs_free_entries x (cutEE (cut1 σ) es) = false := fun x hx => by
          have h := hh x hx
          simp only [cutEE, occurs_free_entries, Bool.or_eq_false_iff] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        intro a b hab
        rcases List.mem_cons.1 hab with h | hab
        · cases h
          exact ⟨hsub _ (by omega) (fun z h => hz z (by simp [occurs_free_entries, h])) hn.1.1
              (fun x hx => (hh1 x hx).1),
            hsub _ (by omega) (fun z h => hz z (by simp [occurs_free_entries, h])) hn.1.2
              (fun x hx => (hh1 x hx).2.1)⟩
        · exact ihl (by omega) (fun z h => hz z (by simp [occurs_free_entries, h])) hn.2
            (fun x hx => (hh1 x hx).2.2) a b hab
    have hcutEE : ∀ (τ : List (Id × Expr)) (es : List ExprPair),
        cutEE τ es = es.map fun p => match p with | .ExprPair a b => .ExprPair (cutE τ a) (cutE τ b) := by
      intro τ es
      induction es with
      | nil => rfl
      | cons c es ihl => obtain ⟨a, b⟩ := c; simp only [cutEE, List.map_cons, ihl]
    have hbe : ∀ es acc, sizeOf es < s →
        (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
        noBindE (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_entries x (cutEE (cut1 σ) es) = false) →
        eval_bag_entries_with O qa P true n (.Env tys v1) acc (cutEE (cut1 σ) es) =
          eval_bag_entries_with O qa P true n (.Env tys v2) acc (cutEE (cut2 σ) es) := by
      intro es acc hl hz hn hh
      have hp := hpair es hl hz hn hh
      rw [hcutEE, hcutEE]
      clear hl hz hn hh
      induction es generalizing acc with
      | nil => simp only [List.map_nil, eval_bag_entries_with]
      | cons c es ihl =>
        obtain ⟨a, b⟩ := c
        have h1 := hp a b List.mem_cons_self
        simp only [List.map_cons]
        rw [eval_bag_entries_with, eval_bag_entries_with, h1.1, eval_int_with, eval_int_with, h1.2]
        first
          | simp only [ihl (fun c d hc => hp c d (List.mem_cons_of_mem _ hc))]
          | simp only [fun acc => ihl acc (fun c d hc => hp c d (List.mem_cons_of_mem _ hc))]
    have hme : ∀ es acc, sizeOf es < s →
        (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
        noBindE (fun x => decide (x ∈ cutKeys σ)) es = true →
        (∀ x ∈ cutHs σ, occurs_free_entries x (cutEE (cut1 σ) es) = false) →
        eval_map_entries_with O qa P true n (.Env tys v1) acc (cutEE (cut1 σ) es) =
          eval_map_entries_with O qa P true n (.Env tys v2) acc (cutEE (cut2 σ) es) := by
      intro es acc hl hz hn hh
      have hp := hpair es hl hz hn hh
      rw [hcutEE, hcutEE]
      clear hl hz hn hh
      induction es generalizing acc with
      | nil => simp only [List.map_nil, eval_map_entries_with]
      | cons c es ihl =>
        obtain ⟨a, b⟩ := c
        have h1 := hp a b List.mem_cons_self
        simp only [List.map_cons]
        rw [eval_map_entries_with, eval_map_entries_with, h1.1, h1.2]
        first
          | simp only [ihl (fun c d hc => hp c d (List.mem_cons_of_mem _ hc))]
          | simp only [fun acc => ihl acc (fun c d hc => hp c d (List.mem_cons_of_mem _ hc))]
    have hcons : ∀ c tps vs, construct_with O qa P true n (.Env tys v1) c tps vs =
        construct_with O qa P true n (.Env tys v2) c tps vs := fun c tps vs =>
      Inox.Local.construct_congr c tps vs
    -- what a part without holes captures
    have hcap : ∀ a, (∀ z, occurs_free z a = true → occurs_free z e = true) →
        (∀ x ∈ cutHs σ, occurs_free x a = false) →
        capture (.Env tys v1) a = capture (.Env tys v2) a := fun a hz hh =>
      Inox.Local.Agree.capture_eq (fun z h => hag z (hz z h) fun hm => by
        rw [hh z hm] at h; cases h) tys
    cases e
    case Variable x =>
      rcases cut_lookup x σ with ⟨h1, h2, h3⟩ | ⟨p, hp, h1, h2⟩
      · simp only [cutE, h1, h2, Option.getD_none]
        rw [eval_with, eval_with]
        simp only [env_vars]
        exact hag x (by simp [occurs_free]) h3
      · simp only [cutE, h1, h2, Option.getD_some]
        exact hfill p hp
    case Let y a b =>
      simp only [noBind, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnb
      simp only [cutE]
      rw [eval_with, eval_with]
      rw [hsub a (by simp at hs; omega) (fun z h => by simp [occurs_free, h]) hnb.1.2
        (fun x hx => by
          have h := hH x hx
          simp only [cutE, occurs_free, Bool.or_eq_false_iff] at h
          exact h.1)]
      split
      · rename_i v _
        refine ih b (by simp at hs; omega) n tys _ _ hnb.2 (fun z h1 h2 => ?_) (fun x hx => ?_)
          (fun p hp => ?_)
        · simp only [lookup_var]
          split
          · rfl
          · next hzy => exact hag z (by simp [occurs_free, h1, hzy]) h2
        · have h := hH x hx
          have hxy : x ≠ y := fun h' => hnb.1.1 (h' ▸ mem_cutKeys_hole hx)
          simp only [cutE, occurs_free, Bool.or_eq_false_iff] at h
          have := h.2
          simp [hxy] at this
          exact this
        · have hy1 : occurs_free y p.2.1 = false := by
            cases h : occurs_free y p.2.1
            · rfl
            · exact absurd (mem_cutKeys_fv hp (.inl (fvE_sound _ h))) hnb.1.1
          have hy2 : occurs_free y p.2.2 = false := by
            cases h : occurs_free y p.2.2
            · rfl
            · exact absurd (mem_cutKeys_fv hp (.inr (fvE_sound _ h))) hnb.1.1
          have a1 : Inox.Local.Agree p.2.1 (.Binding y v :: v1) v1 := fun z hz => by
            simp only [lookup_var]
            split
            · next h => subst h; rw [hy1] at hz; cases hz
            · rfl
          have a2 : Inox.Local.Agree p.2.2 (.Binding y v :: v2) v2 := fun z hz => by
            simp only [lookup_var]
            split
            · next h => subst h; rw [hy2] at hz; cases hz
            · rfl
          try simp only [env_bind]
          rw [Inox.Local.eval_with_local a1, Inox.Local.eval_with_local a2]
          exact hfill p hp
      · rfl
      · rfl
    case Lambda ps b =>
      simp only [cutE]
      rw [eval_with, eval_with]
      rw [hcap _ (fun z h => h) (fun x hx => by simpa [cutE] using hH x hx)]
    case PropAssume p b =>
      simp only [cutE]
      rw [eval_with, eval_with]
      have hp : capture (.Env tys v1) p = capture (.Env tys v2) p :=
        hcap p (fun z h => by simp [occurs_free, h]) (fun x hx => by
          have h := hH x hx
          simp only [cutE, occurs_free, Bool.or_eq_false_iff] at h
          exact h.1)
      simp only [noBind] at hnb
      rw [hp, hsub b (by simp at hs; omega) (fun z h => by simp [occurs_free, h]) hnb
        (fun x hx => by
          have h := hH x hx
          simp only [cutE, occurs_free, Bool.or_eq_false_iff] at h
          exact h.2)]
    all_goals (try simp at hs)
    all_goals simp only [cutE]
    all_goals rw [eval_with, eval_with]
    all_goals first
      | (rw [hcap _ (fun z h => h) (fun x hx => by simpa [cutE] using hH x hx)]; done)
      | (simp (disch := cut_disch) only [hsub, hint, hbool, hrm, hstr, hset, hbag, hlist,
          hand, hor, hbe, hme, hcons, env_types]; done)
      | rfl

end

end Inox.Joined
