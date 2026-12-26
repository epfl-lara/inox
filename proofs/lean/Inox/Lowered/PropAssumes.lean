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
have a truth, which they have where there are none: `hasE` says whether an expression has an
assumption of a proposition, or a quantifier.
-/

namespace Inox.Lowered

open Inox.Semantics

/-! Whether an expression, or a type in it, has an assumption of a proposition (`asm`) or a quantifier
(`qt`). -/
mutual
def hasE (asm qt : Bool) : Expr → Bool
  | .Assume p b => hasE asm qt p || hasE asm qt b
  | .Variable _ => false
  | .Let _ v b => hasE asm qt v || hasE asm qt b
  | .Application f as => hasE asm qt f || hasEs asm qt as
  | .Lambda ps b => hasEParams asm qt ps || hasE asm qt b
  | .Forall ps b => qt || hasEParams asm qt ps || hasE asm qt b
  | .UninterpretedCall _ ts as => hasETys asm qt ts || hasEs asm qt as
  | .FunctionInvocation _ ts as => hasETys asm qt ts || hasEs asm qt as
  | .IfExpr c a b => hasE asm qt c || hasE asm qt a || hasE asm qt b
  | .ADT _ ts as => hasETys asm qt ts || hasEs asm qt as
  | .IsConstructor e _ => hasE asm qt e
  | .ADTSelector e _ => hasE asm qt e
  | .Equals a b => hasE asm qt a || hasE asm qt b
  | .And es => hasEs asm qt es
  | .Or es => hasEs asm qt es
  | .Implies a b => hasE asm qt a || hasE asm qt b
  | .Not e => hasE asm qt e
  | .StringConcat a b => hasE asm qt a || hasE asm qt b
  | .SubString e a b => hasE asm qt e || hasE asm qt a || hasE asm qt b
  | .StringLength e => hasE asm qt e
  | .Plus a b => hasE asm qt a || hasE asm qt b
  | .Minus a b => hasE asm qt a || hasE asm qt b
  | .UMinus e => hasE asm qt e
  | .Times a b => hasE asm qt a || hasE asm qt b
  | .Division a b => hasE asm qt a || hasE asm qt b
  | .Remainder a b => hasE asm qt a || hasE asm qt b
  | .Modulo a b => hasE asm qt a || hasE asm qt b
  | .LessThan a b => hasE asm qt a || hasE asm qt b
  | .GreaterThan a b => hasE asm qt a || hasE asm qt b
  | .LessEquals a b => hasE asm qt a || hasE asm qt b
  | .GreaterEquals a b => hasE asm qt a || hasE asm qt b
  | .BVNot e => hasE asm qt e
  | .BVAnd a b => hasE asm qt a || hasE asm qt b
  | .BVOr a b => hasE asm qt a || hasE asm qt b
  | .BVXor a b => hasE asm qt a || hasE asm qt b
  | .BVShiftLeft a b => hasE asm qt a || hasE asm qt b
  | .BVAShiftRight a b => hasE asm qt a || hasE asm qt b
  | .BVLShiftRight a b => hasE asm qt a || hasE asm qt b
  | .BVNarrowingCast e _ => hasE asm qt e
  | .BVWideningCast e _ => hasE asm qt e
  | .BVUnsignedToSigned e => hasE asm qt e
  | .BVSignedToUnsigned e => hasE asm qt e
  | .BVToInt e => hasE asm qt e
  | .IntToBV _ _ e => hasE asm qt e
  | .FPEquals a b => hasE asm qt a || hasE asm qt b
  | .FPAdd r a b => hasE asm qt r || hasE asm qt a || hasE asm qt b
  | .FPSub r a b => hasE asm qt r || hasE asm qt a || hasE asm qt b
  | .FPUMinus e => hasE asm qt e
  | .FPFMA r a b c => hasE asm qt r || hasE asm qt a || hasE asm qt b || hasE asm qt c
  | .FPMul r a b => hasE asm qt r || hasE asm qt a || hasE asm qt b
  | .FPDiv r a b => hasE asm qt r || hasE asm qt a || hasE asm qt b
  | .FPAbs e => hasE asm qt e
  | .FPMax a b => hasE asm qt a || hasE asm qt b
  | .FPMin a b => hasE asm qt a || hasE asm qt b
  | .FPRound r e => hasE asm qt r || hasE asm qt e
  | .Sqrt r e => hasE asm qt r || hasE asm qt e
  | .FPCast _ _ r e => hasE asm qt r || hasE asm qt e
  | .FPFromBinary _ _ e => hasE asm qt e
  | .FPToBV _ _ r e => hasE asm qt r || hasE asm qt e
  | .FPToReal e => hasE asm qt e
  | .FPLessThan a b => hasE asm qt a || hasE asm qt b
  | .FPGreaterThan a b => hasE asm qt a || hasE asm qt b
  | .FPLessEquals a b => hasE asm qt a || hasE asm qt b
  | .FPGreaterEquals a b => hasE asm qt a || hasE asm qt b
  | .FPIsZero e => hasE asm qt e
  | .FPIsInfinite e => hasE asm qt e
  | .FPIsNaN e => hasE asm qt e
  | .FPIsNegative e => hasE asm qt e
  | .FPIsPositive e => hasE asm qt e
  | .FPIsNormal e => hasE asm qt e
  | .FPIsSubnormal e => hasE asm qt e
  | .Tuple es => hasEs asm qt es
  | .TupleSelect e _ => hasE asm qt e
  | .FiniteSet es t => hasEs asm qt es || hasETy asm qt t
  | .SetAdd s e => hasE asm qt s || hasE asm qt e
  | .ElementOfSet e s => hasE asm qt e || hasE asm qt s
  | .SubsetOf a b => hasE asm qt a || hasE asm qt b
  | .SetIntersection a b => hasE asm qt a || hasE asm qt b
  | .SetUnion a b => hasE asm qt a || hasE asm qt b
  | .SetDifference a b => hasE asm qt a || hasE asm qt b
  | .FiniteBag es t => hasEEntries asm qt es || hasETy asm qt t
  | .BagAdd b e => hasE asm qt b || hasE asm qt e
  | .MultiplicityInBag e b => hasE asm qt e || hasE asm qt b
  | .BagIntersection a b => hasE asm qt a || hasE asm qt b
  | .BagUnion a b => hasE asm qt a || hasE asm qt b
  | .BagDifference a b => hasE asm qt a || hasE asm qt b
  | .FiniteMap es d k v => hasEEntries asm qt es || hasE asm qt d || hasETy asm qt k || hasETy asm qt v
  | .MapApply m k => hasE asm qt m || hasE asm qt k
  | .MapUpdated m k v => hasE asm qt m || hasE asm qt k || hasE asm qt v
  | .MapMerge mask m1 m2 => hasE asm qt mask || hasE asm qt m1 || hasE asm qt m2
  | .PropAnd es => hasEs asm qt es
  | .PropOr es => hasEs asm qt es
  | .PropImplies a b => hasE asm qt a || hasE asm qt b
  | .PropNot e => hasE asm qt e
  | .PropEquals a b => hasE asm qt a || hasE asm qt b
  | .PropIf c a b => hasE asm qt c || hasE asm qt a || hasE asm qt b
  | .PropAssume p a => asm || hasE asm qt p || hasE asm qt a
  | .ExtEquals a b => hasE asm qt a || hasE asm qt b
  | .ExtElementOfSet e s => hasE asm qt e || hasE asm qt s
  | .ExtSubsetOf a b => hasE asm qt a || hasE asm qt b
  | _ => false

def hasEs (asm qt : Bool) : List Expr → Bool
  | [] => false
  | e :: es => hasE asm qt e || hasEs asm qt es

def hasEEntries (asm qt : Bool) : List ExprPair → Bool
  | [] => false
  | .ExprPair a b :: es => hasE asm qt a || hasE asm qt b || hasEEntries asm qt es

def hasETy (asm qt : Bool) : Ty → Bool
  | .TupleType ts => hasETys asm qt ts
  | .SetType t => hasETy asm qt t
  | .BagType t => hasETy asm qt t
  | .MapType a b => hasETy asm qt a || hasETy asm qt b
  | .FunctionType ps r => hasETys asm qt ps || hasETy asm qt r
  | .ADTType _ ts => hasETys asm qt ts
  | .RefinementType _ b p => hasETy asm qt b || hasE asm qt p
  | .PiType ps r => hasEParams asm qt ps || hasETy asm qt r
  | .SigmaType ps r => hasEParams asm qt ps || hasETy asm qt r
  | _ => false

def hasETys (asm qt : Bool) : List Ty → Bool
  | [] => false
  | t :: ts => hasETy asm qt t || hasETys asm qt ts

def hasEParams (asm qt : Bool) : List Param → Bool
  | [] => false
  | .Param _ t :: ps => hasETy asm qt t || hasEParams asm qt ps
end

end Inox.Lowered
