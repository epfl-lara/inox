/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The functions that an expression calls

`callIds` lists the functions that an expression calls and the fields that it selects, those under its
binders included, but for the refinements of its types.
-/

namespace Inox.Semantics

mutual
/-- The functions that an expression calls and the fields that it selects, in each of its parts. -/
def callIds : Expr → List Id
  | .Assume p b => callIds p ++ callIds b
  | .Variable _ => []
  | .Let _ v b => callIds v ++ callIds b
  | .Application f as => callIds f ++ callsIds as
  | .Lambda _ b => callIds b
  | .Forall _ b => callIds b
  | .UninterpretedCall _ _ as => callsIds as
  | .FunctionInvocation f _ as => f :: callsIds as
  | .IfExpr c a b => callIds c ++ callIds a ++ callIds b
  | .ADT _ _ as => callsIds as
  | .IsConstructor e _ => callIds e
  | .ADTSelector e sel => sel :: callIds e
  | .Equals a b => callIds a ++ callIds b
  | .And es => callsIds es
  | .Or es => callsIds es
  | .Implies a b => callIds a ++ callIds b
  | .Not e => callIds e
  | .StringConcat a b => callIds a ++ callIds b
  | .SubString e a b => callIds e ++ callIds a ++ callIds b
  | .StringLength e => callIds e
  | .Plus a b => callIds a ++ callIds b
  | .Minus a b => callIds a ++ callIds b
  | .UMinus e => callIds e
  | .Times a b => callIds a ++ callIds b
  | .Division a b => callIds a ++ callIds b
  | .Remainder a b => callIds a ++ callIds b
  | .Modulo a b => callIds a ++ callIds b
  | .LessThan a b => callIds a ++ callIds b
  | .GreaterThan a b => callIds a ++ callIds b
  | .LessEquals a b => callIds a ++ callIds b
  | .GreaterEquals a b => callIds a ++ callIds b
  | .BVNot e => callIds e
  | .BVAnd a b => callIds a ++ callIds b
  | .BVOr a b => callIds a ++ callIds b
  | .BVXor a b => callIds a ++ callIds b
  | .BVShiftLeft a b => callIds a ++ callIds b
  | .BVAShiftRight a b => callIds a ++ callIds b
  | .BVLShiftRight a b => callIds a ++ callIds b
  | .BVNarrowingCast e _ => callIds e
  | .BVWideningCast e _ => callIds e
  | .BVUnsignedToSigned e => callIds e
  | .BVSignedToUnsigned e => callIds e
  | .BVToInt e => callIds e
  | .IntToBV _ _ e => callIds e
  | .FPEquals a b => callIds a ++ callIds b
  | .FPAdd r a b => callIds r ++ callIds a ++ callIds b
  | .FPSub r a b => callIds r ++ callIds a ++ callIds b
  | .FPUMinus e => callIds e
  | .FPFMA r a b c => callIds r ++ callIds a ++ callIds b ++ callIds c
  | .FPMul r a b => callIds r ++ callIds a ++ callIds b
  | .FPDiv r a b => callIds r ++ callIds a ++ callIds b
  | .FPAbs e => callIds e
  | .FPMax a b => callIds a ++ callIds b
  | .FPMin a b => callIds a ++ callIds b
  | .FPRound r e => callIds r ++ callIds e
  | .Sqrt r e => callIds r ++ callIds e
  | .FPCast _ _ r e => callIds r ++ callIds e
  | .FPFromBinary _ _ e => callIds e
  | .FPToBV _ _ r e => callIds r ++ callIds e
  | .FPToReal e => callIds e
  | .FPLessThan a b => callIds a ++ callIds b
  | .FPGreaterThan a b => callIds a ++ callIds b
  | .FPLessEquals a b => callIds a ++ callIds b
  | .FPGreaterEquals a b => callIds a ++ callIds b
  | .FPIsZero e => callIds e
  | .FPIsInfinite e => callIds e
  | .FPIsNaN e => callIds e
  | .FPIsNegative e => callIds e
  | .FPIsPositive e => callIds e
  | .FPIsNormal e => callIds e
  | .FPIsSubnormal e => callIds e
  | .Tuple es => callsIds es
  | .TupleSelect e _ => callIds e
  | .FiniteSet es _ => callsIds es
  | .SetAdd s e => callIds s ++ callIds e
  | .ElementOfSet e s => callIds e ++ callIds s
  | .SubsetOf a b => callIds a ++ callIds b
  | .SetIntersection a b => callIds a ++ callIds b
  | .SetUnion a b => callIds a ++ callIds b
  | .SetDifference a b => callIds a ++ callIds b
  | .FiniteBag es _ => callPairIds es
  | .BagAdd b e => callIds b ++ callIds e
  | .MultiplicityInBag e b => callIds e ++ callIds b
  | .BagIntersection a b => callIds a ++ callIds b
  | .BagUnion a b => callIds a ++ callIds b
  | .BagDifference a b => callIds a ++ callIds b
  | .FiniteMap es d _ _ => callPairIds es ++ callIds d
  | .MapApply m k => callIds m ++ callIds k
  | .MapUpdated m k v => callIds m ++ callIds k ++ callIds v
  | .MapMerge mask m1 m2 => callIds mask ++ callIds m1 ++ callIds m2
  | .PropAnd es => callsIds es
  | .PropOr es => callsIds es
  | .PropImplies a b => callIds a ++ callIds b
  | .PropNot e => callIds e
  | .PropEquals a b => callIds a ++ callIds b
  | .PropIf c a b => callIds c ++ callIds a ++ callIds b
  | .PropAssume p b => callIds p ++ callIds b
  | .ExtEquals a b => callIds a ++ callIds b
  | .ExtElementOfSet e s => callIds e ++ callIds s
  | .ExtSubsetOf a b => callIds a ++ callIds b
  | _ => []

/-- `callIds` of each expression. -/
def callsIds : List Expr → List Id
  | [] => []
  | e :: es => callIds e ++ callsIds es

/-- `callIds` of both expressions of each pair. -/
def callPairIds : List ExprPair → List Id
  | [] => []
  | .ExprPair a b :: es => callIds a ++ callIds b ++ callPairIds es
end

end Inox.Semantics
