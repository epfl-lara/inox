/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# The assumptions of propositions

An assumption of a proposition (`PropAssume`), such as one with a quantifier, runs out of fuel where
the body of the quantifier diverges at one instance, while the query skips the instance. The
converse of the lowering (`Inox.Lowered.lowers_back`) so needs the quantifiers of the assumptions to
have a truth, which they have where there are none: `hasPA` says whether an expression has an
assumption of a proposition.
-/

namespace Inox.Lowered

open Inox.Semantics

/-! Whether an expression, or a type in it, has an assumption of a proposition. -/
mutual
def hasPA : Expr → Bool
  | .Assume p b => hasPA p || hasPA b
  | .Variable _ => false
  | .Let _ v b => hasPA v || hasPA b
  | .Application f as => hasPA f || hasPAs as
  | .Lambda ps b => hasPAParams ps || hasPA b
  | .Forall ps b => hasPAParams ps || hasPA b
  | .UninterpretedCall _ ts as => hasPATys ts || hasPAs as
  | .FunctionInvocation _ ts as => hasPATys ts || hasPAs as
  | .IfExpr c a b => hasPA c || hasPA a || hasPA b
  | .ADT _ ts as => hasPATys ts || hasPAs as
  | .IsConstructor e _ => hasPA e
  | .ADTSelector e _ => hasPA e
  | .Equals a b => hasPA a || hasPA b
  | .And es => hasPAs es
  | .Or es => hasPAs es
  | .Implies a b => hasPA a || hasPA b
  | .Not e => hasPA e
  | .StringConcat a b => hasPA a || hasPA b
  | .SubString e a b => hasPA e || hasPA a || hasPA b
  | .StringLength e => hasPA e
  | .Plus a b => hasPA a || hasPA b
  | .Minus a b => hasPA a || hasPA b
  | .UMinus e => hasPA e
  | .Times a b => hasPA a || hasPA b
  | .Division a b => hasPA a || hasPA b
  | .Remainder a b => hasPA a || hasPA b
  | .Modulo a b => hasPA a || hasPA b
  | .LessThan a b => hasPA a || hasPA b
  | .GreaterThan a b => hasPA a || hasPA b
  | .LessEquals a b => hasPA a || hasPA b
  | .GreaterEquals a b => hasPA a || hasPA b
  | .BVNot e => hasPA e
  | .BVAnd a b => hasPA a || hasPA b
  | .BVOr a b => hasPA a || hasPA b
  | .BVXor a b => hasPA a || hasPA b
  | .BVShiftLeft a b => hasPA a || hasPA b
  | .BVAShiftRight a b => hasPA a || hasPA b
  | .BVLShiftRight a b => hasPA a || hasPA b
  | .BVNarrowingCast e _ => hasPA e
  | .BVWideningCast e _ => hasPA e
  | .BVUnsignedToSigned e => hasPA e
  | .BVSignedToUnsigned e => hasPA e
  | .BVToInt e => hasPA e
  | .IntToBV _ _ e => hasPA e
  | .FPEquals a b => hasPA a || hasPA b
  | .FPAdd r a b => hasPA r || hasPA a || hasPA b
  | .FPSub r a b => hasPA r || hasPA a || hasPA b
  | .FPUMinus e => hasPA e
  | .FPFMA r a b c => hasPA r || hasPA a || hasPA b || hasPA c
  | .FPMul r a b => hasPA r || hasPA a || hasPA b
  | .FPDiv r a b => hasPA r || hasPA a || hasPA b
  | .FPAbs e => hasPA e
  | .FPMax a b => hasPA a || hasPA b
  | .FPMin a b => hasPA a || hasPA b
  | .FPRound r e => hasPA r || hasPA e
  | .Sqrt r e => hasPA r || hasPA e
  | .FPCast _ _ r e => hasPA r || hasPA e
  | .FPFromBinary _ _ e => hasPA e
  | .FPToBV _ _ r e => hasPA r || hasPA e
  | .FPToReal e => hasPA e
  | .FPLessThan a b => hasPA a || hasPA b
  | .FPGreaterThan a b => hasPA a || hasPA b
  | .FPLessEquals a b => hasPA a || hasPA b
  | .FPGreaterEquals a b => hasPA a || hasPA b
  | .FPIsZero e => hasPA e
  | .FPIsInfinite e => hasPA e
  | .FPIsNaN e => hasPA e
  | .FPIsNegative e => hasPA e
  | .FPIsPositive e => hasPA e
  | .FPIsNormal e => hasPA e
  | .FPIsSubnormal e => hasPA e
  | .Tuple es => hasPAs es
  | .TupleSelect e _ => hasPA e
  | .FiniteSet es t => hasPAs es || hasPATy t
  | .SetAdd s e => hasPA s || hasPA e
  | .ElementOfSet e s => hasPA e || hasPA s
  | .SubsetOf a b => hasPA a || hasPA b
  | .SetIntersection a b => hasPA a || hasPA b
  | .SetUnion a b => hasPA a || hasPA b
  | .SetDifference a b => hasPA a || hasPA b
  | .FiniteBag es t => hasPAEntries es || hasPATy t
  | .BagAdd b e => hasPA b || hasPA e
  | .MultiplicityInBag e b => hasPA e || hasPA b
  | .BagIntersection a b => hasPA a || hasPA b
  | .BagUnion a b => hasPA a || hasPA b
  | .BagDifference a b => hasPA a || hasPA b
  | .FiniteMap es d k v => hasPAEntries es || hasPA d || hasPATy k || hasPATy v
  | .MapApply m k => hasPA m || hasPA k
  | .MapUpdated m k v => hasPA m || hasPA k || hasPA v
  | .MapMerge mask m1 m2 => hasPA mask || hasPA m1 || hasPA m2
  | .PropAnd es => hasPAs es
  | .PropOr es => hasPAs es
  | .PropImplies a b => hasPA a || hasPA b
  | .PropNot e => hasPA e
  | .PropEquals a b => hasPA a || hasPA b
  | .PropIf c a b => hasPA c || hasPA a || hasPA b
  | .PropAssume _ _ => true
  | .ExtEquals a b => hasPA a || hasPA b
  | .ExtElementOfSet e s => hasPA e || hasPA s
  | .ExtSubsetOf a b => hasPA a || hasPA b
  | _ => false

def hasPAs : List Expr → Bool
  | [] => false
  | e :: es => hasPA e || hasPAs es

def hasPAEntries : List ExprPair → Bool
  | [] => false
  | .ExprPair a b :: es => hasPA a || hasPA b || hasPAEntries es

def hasPATy : Ty → Bool
  | .TupleType ts => hasPATys ts
  | .SetType t => hasPATy t
  | .BagType t => hasPATy t
  | .MapType a b => hasPATy a || hasPATy b
  | .FunctionType ps r => hasPATys ps || hasPATy r
  | .ADTType _ ts => hasPATys ts
  | .RefinementType _ b p => hasPATy b || hasPA p
  | .PiType ps r => hasPAParams ps || hasPATy r
  | .SigmaType ps r => hasPAParams ps || hasPATy r
  | _ => false

def hasPATys : List Ty → Bool
  | [] => false
  | t :: ts => hasPATy t || hasPATys ts

def hasPAParams : List Param → Bool
  | [] => false
  | .Param _ t :: ps => hasPATy t || hasPAParams ps
end

end Inox.Lowered
