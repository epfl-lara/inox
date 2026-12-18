/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# Inputs that assume no proposition

The semantics evaluates the assumption of a proposition (`PropAssume`) without deciding the
proposition, while the evaluator of the proofs goes through it only where it holds. On an input
with no such assumption, in its query, the bodies of its functions and the types of its
variables and fields, the two agree. `InputRead.assumesNoProp` checks this, and `certify` refuses
the inputs where it fails, so that its verdict can be stated in terms of the semantics.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Joined

mutual
/-- `e` has no assumption of a proposition (`PropAssume`), in its subexpressions and the types in it. -/
def noPropAssume : Expr → Bool
  | .Assume a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Variable _ => true
  | .Let _ a1 a2 => noPropAssume a1 && noPropAssume a2
  | .Application a0 a1 => noPropAssume a0 && noPropAssumeList a1
  | .Lambda a0 a1 => noPropAssumeParams a0 && noPropAssume a1
  | .Forall a0 a1 => noPropAssumeParams a0 && noPropAssume a1
  | .UninterpretedCall _ a1 a2 => noPropAssumeTys a1 && noPropAssumeList a2
  | .Error => true
  | .FunctionInvocation _ a1 a2 => noPropAssumeTys a1 && noPropAssumeList a2
  | .IfExpr a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ a1 a2 => noPropAssumeTys a1 && noPropAssumeList a2
  | .IsConstructor a0 _ => noPropAssume a0
  | .ADTSelector a0 _ => noPropAssume a0
  | .Equals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .And a0 => noPropAssumeList a0
  | .Or a0 => noPropAssumeList a0
  | .Implies a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Not a0 => noPropAssume a0
  | .StringConcat a0 a1 => noPropAssume a0 && noPropAssume a1
  | .SubString a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .StringLength a0 => noPropAssume a0
  | .Plus a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Minus a0 a1 => noPropAssume a0 && noPropAssume a1
  | .UMinus a0 => noPropAssume a0
  | .Times a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Division a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Remainder a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Modulo a0 a1 => noPropAssume a0 && noPropAssume a1
  | .LessThan a0 a1 => noPropAssume a0 && noPropAssume a1
  | .GreaterThan a0 a1 => noPropAssume a0 && noPropAssume a1
  | .LessEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .GreaterEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVNot a0 => noPropAssume a0
  | .BVAnd a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVOr a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVXor a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVShiftLeft a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVAShiftRight a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVLShiftRight a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BVNarrowingCast a0 _ => noPropAssume a0
  | .BVWideningCast a0 _ => noPropAssume a0
  | .BVUnsignedToSigned a0 => noPropAssume a0
  | .BVSignedToUnsigned a0 => noPropAssume a0
  | .BVToInt a0 => noPropAssume a0
  | .IntToBV _ _ a2 => noPropAssume a2
  | .FPEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPAdd a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .FPSub a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .FPUMinus a0 => noPropAssume a0
  | .FPFMA a0 a1 a2 a3 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2 && noPropAssume a3
  | .FPMul a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .FPDiv a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .FPAbs a0 => noPropAssume a0
  | .FPMax a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPMin a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPRound a0 a1 => noPropAssume a0 && noPropAssume a1
  | .Sqrt a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPCast _ _ a2 a3 => noPropAssume a2 && noPropAssume a3
  | .FPFromBinary _ _ a2 => noPropAssume a2
  | .FPToBV _ _ a2 a3 => noPropAssume a2 && noPropAssume a3
  | .FPToReal a0 => noPropAssume a0
  | .FPLessThan a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPGreaterThan a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPLessEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPGreaterEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FPIsZero a0 => noPropAssume a0
  | .FPIsInfinite a0 => noPropAssume a0
  | .FPIsNaN a0 => noPropAssume a0
  | .FPIsNegative a0 => noPropAssume a0
  | .FPIsPositive a0 => noPropAssume a0
  | .FPIsNormal a0 => noPropAssume a0
  | .FPIsSubnormal a0 => noPropAssume a0
  | .Tuple a0 => noPropAssumeList a0
  | .TupleSelect a0 _ => noPropAssume a0
  | .FiniteSet a0 a1 => noPropAssumeList a0 && noPropAssumeTy a1
  | .SetAdd a0 a1 => noPropAssume a0 && noPropAssume a1
  | .ElementOfSet a0 a1 => noPropAssume a0 && noPropAssume a1
  | .SubsetOf a0 a1 => noPropAssume a0 && noPropAssume a1
  | .SetIntersection a0 a1 => noPropAssume a0 && noPropAssume a1
  | .SetUnion a0 a1 => noPropAssume a0 && noPropAssume a1
  | .SetDifference a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FiniteBag a0 a1 => noPropAssumePairs a0 && noPropAssumeTy a1
  | .BagAdd a0 a1 => noPropAssume a0 && noPropAssume a1
  | .MultiplicityInBag a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BagIntersection a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BagUnion a0 a1 => noPropAssume a0 && noPropAssume a1
  | .BagDifference a0 a1 => noPropAssume a0 && noPropAssume a1
  | .FiniteMap a0 a1 a2 a3 => noPropAssumePairs a0 && noPropAssume a1 && noPropAssumeTy a2 && noPropAssumeTy a3
  | .MapApply a0 a1 => noPropAssume a0 && noPropAssume a1
  | .MapUpdated a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .MapMerge a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .PropAnd a0 => noPropAssumeList a0
  | .PropOr a0 => noPropAssumeList a0
  | .PropImplies a0 a1 => noPropAssume a0 && noPropAssume a1
  | .PropNot a0 => noPropAssume a0
  | .PropEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .PropIf a0 a1 a2 => noPropAssume a0 && noPropAssume a1 && noPropAssume a2
  | .PropAssume _ _ => false
  | .ExtEquals a0 a1 => noPropAssume a0 && noPropAssume a1
  | .ExtElementOfSet a0 a1 => noPropAssume a0 && noPropAssume a1
  | .ExtSubsetOf a0 a1 => noPropAssume a0 && noPropAssume a1

def noPropAssumeTy : Ty → Bool
  | .IntegerType => true
  | .BooleanType => true
  | .UnitType => true
  | .CharType => true
  | .RealType => true
  | .StringType => true
  | .BVType _ _ => true
  | .FPType _ _ => true
  | .RoundingModeType => true
  | .TypeParameter _ => true
  | .TupleType a0 => noPropAssumeTys a0
  | .SetType a0 => noPropAssumeTy a0
  | .BagType a0 => noPropAssumeTy a0
  | .MapType a0 a1 => noPropAssumeTy a0 && noPropAssumeTy a1
  | .FunctionType a0 a1 => noPropAssumeTys a0 && noPropAssumeTy a1
  | .ADTType _ a1 => noPropAssumeTys a1
  | .RefinementType _ a1 a2 => noPropAssumeTy a1 && noPropAssume a2
  | .PropType => true
  | .PiType a0 a1 => noPropAssumeParams a0 && noPropAssumeTy a1
  | .SigmaType a0 a1 => noPropAssumeParams a0 && noPropAssumeTy a1

def noPropAssumeParam : Param → Bool
  | .Param _ a1 => noPropAssumeTy a1

def noPropAssumePair : ExprPair → Bool
  | .ExprPair a0 a1 => noPropAssume a0 && noPropAssume a1

def noPropAssumeList : List Expr → Bool
  | [] => true
  | x :: xs => noPropAssume x && noPropAssumeList xs

def noPropAssumeTys : List Ty → Bool
  | [] => true
  | x :: xs => noPropAssumeTy x && noPropAssumeTys xs

def noPropAssumeParams : List Param → Bool
  | [] => true
  | x :: xs => noPropAssumeParam x && noPropAssumeParams xs

def noPropAssumePairs : List ExprPair → Bool
  | [] => true
  | x :: xs => noPropAssumePair x && noPropAssumePairs xs
end

/-- The input assumes no proposition: not in its query, the bodies of its functions, the types of
its variables and of the fields of its constructors. -/
def _root_.Inox.Joined.InputRead.assumesNoProp (R : InputRead) : Bool :=
  noPropAssumeList R.query &&
    R.funs.all (fun | .FunDef _ _ _ _ _ b => noPropAssume b) &&
    R.vars.all (fun p => noPropAssumeTy p.2) &&
    R.funTys.all (fun p => noPropAssumeTy p.2) &&
    R.ctors.all (fun | .Constructor _ _ fs => noPropAssumeParams fs)

end Inox.Certify
