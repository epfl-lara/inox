/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTRefl
public import Inox.InputRelTypes
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelOps
import all Inox.InputRelData
import all Inox.InputRelTr
import all Inox.InputRelCong
import all Inox.InputRelRefl
import all Inox.InputRelTruth
import all Inox.InputRelTTr
import all Inox.InputRelTRefl
import all Inox.InputNormCalls
import all Inox.InputEval

@[expose] public section

/-!
# Expressions whose quantifiers have ground parameters are translated into themselves

`QGround Gq e`: every quantifier in `e` has parameters that `Gq` admits, such as parameters of
ground types (`GroundPs`), whose types the oracle answers alike in related programs
(`typesROn_ground`); every expression meets `QGround (fun _ => True)` (`qground_true`). Where `R` relates each such
expression to itself, the assumptions of each such proposition and the truth of each such
quantifier relate to themselves, each such expression is translated into itself (`trR_reflG`), and
each such proposition too (`ttrR_reflG`): `trR_refl` and `ttrR_refl` with reflexivity only where
the quantifiers have ground parameters.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval

section
variable (Gq : List Param → Prop)

mutual
/-- Every quantifier in `e` has parameters that `Gq` admits. -/
def QGround : Expr → Prop
  | .Assume a0 a1 => QGround a0 ∧ QGround a1
  | .Variable _ => True
  | .Let _ a1 a2 => QGround a1 ∧ QGround a2
  | .Application a0 a1 => QGround a0 ∧ QGrounds a1
  | .Lambda _ a1 => QGround a1
  | .Forall ps a1 => Gq ps ∧ QGround a1
  | .UninterpretedCall _ _ a2 => QGrounds a2
  | .Error => True
  | .FunctionInvocation _ _ a2 => QGrounds a2
  | .IfExpr a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .CharLiteral _ => True
  | .BVLiteral _ _ _ => True
  | .IntegerLiteral _ => True
  | .FractionLiteral _ _ => True
  | .FPLiteral _ _ _ => True
  | .BooleanLiteral _ => True
  | .StringLiteral _ => True
  | .UnitLiteral => True
  | .RoundNearestTiesToEven => True
  | .RoundNearestTiesToAway => True
  | .RoundTowardPositive => True
  | .RoundTowardNegative => True
  | .RoundTowardZero => True
  | .ADT _ _ a2 => QGrounds a2
  | .IsConstructor a0 _ => QGround a0
  | .ADTSelector a0 _ => QGround a0
  | .Equals a0 a1 => QGround a0 ∧ QGround a1
  | .And a0 => QGrounds a0
  | .Or a0 => QGrounds a0
  | .Implies a0 a1 => QGround a0 ∧ QGround a1
  | .Not a0 => QGround a0
  | .StringConcat a0 a1 => QGround a0 ∧ QGround a1
  | .SubString a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .StringLength a0 => QGround a0
  | .Plus a0 a1 => QGround a0 ∧ QGround a1
  | .Minus a0 a1 => QGround a0 ∧ QGround a1
  | .UMinus a0 => QGround a0
  | .Times a0 a1 => QGround a0 ∧ QGround a1
  | .Division a0 a1 => QGround a0 ∧ QGround a1
  | .Remainder a0 a1 => QGround a0 ∧ QGround a1
  | .Modulo a0 a1 => QGround a0 ∧ QGround a1
  | .LessThan a0 a1 => QGround a0 ∧ QGround a1
  | .GreaterThan a0 a1 => QGround a0 ∧ QGround a1
  | .LessEquals a0 a1 => QGround a0 ∧ QGround a1
  | .GreaterEquals a0 a1 => QGround a0 ∧ QGround a1
  | .BVNot a0 => QGround a0
  | .BVAnd a0 a1 => QGround a0 ∧ QGround a1
  | .BVOr a0 a1 => QGround a0 ∧ QGround a1
  | .BVXor a0 a1 => QGround a0 ∧ QGround a1
  | .BVShiftLeft a0 a1 => QGround a0 ∧ QGround a1
  | .BVAShiftRight a0 a1 => QGround a0 ∧ QGround a1
  | .BVLShiftRight a0 a1 => QGround a0 ∧ QGround a1
  | .BVNarrowingCast a0 _ => QGround a0
  | .BVWideningCast a0 _ => QGround a0
  | .BVUnsignedToSigned a0 => QGround a0
  | .BVSignedToUnsigned a0 => QGround a0
  | .BVToInt a0 => QGround a0
  | .IntToBV _ _ a2 => QGround a2
  | .FPEquals a0 a1 => QGround a0 ∧ QGround a1
  | .FPAdd a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .FPSub a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .FPUMinus a0 => QGround a0
  | .FPFMA a0 a1 a2 a3 => QGround a0 ∧ QGround a1 ∧ QGround a2 ∧ QGround a3
  | .FPMul a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .FPDiv a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .FPAbs a0 => QGround a0
  | .FPMax a0 a1 => QGround a0 ∧ QGround a1
  | .FPMin a0 a1 => QGround a0 ∧ QGround a1
  | .FPRound a0 a1 => QGround a0 ∧ QGround a1
  | .Sqrt a0 a1 => QGround a0 ∧ QGround a1
  | .FPCast _ _ a2 a3 => QGround a2 ∧ QGround a3
  | .FPFromBinary _ _ a2 => QGround a2
  | .FPToBV _ _ a2 a3 => QGround a2 ∧ QGround a3
  | .FPToReal a0 => QGround a0
  | .FPLessThan a0 a1 => QGround a0 ∧ QGround a1
  | .FPGreaterThan a0 a1 => QGround a0 ∧ QGround a1
  | .FPLessEquals a0 a1 => QGround a0 ∧ QGround a1
  | .FPGreaterEquals a0 a1 => QGround a0 ∧ QGround a1
  | .FPIsZero a0 => QGround a0
  | .FPIsInfinite a0 => QGround a0
  | .FPIsNaN a0 => QGround a0
  | .FPIsNegative a0 => QGround a0
  | .FPIsPositive a0 => QGround a0
  | .FPIsNormal a0 => QGround a0
  | .FPIsSubnormal a0 => QGround a0
  | .Tuple a0 => QGrounds a0
  | .TupleSelect a0 _ => QGround a0
  | .FiniteSet a0 _ => QGrounds a0
  | .SetAdd a0 a1 => QGround a0 ∧ QGround a1
  | .ElementOfSet a0 a1 => QGround a0 ∧ QGround a1
  | .SubsetOf a0 a1 => QGround a0 ∧ QGround a1
  | .SetIntersection a0 a1 => QGround a0 ∧ QGround a1
  | .SetUnion a0 a1 => QGround a0 ∧ QGround a1
  | .SetDifference a0 a1 => QGround a0 ∧ QGround a1
  | .FiniteBag a0 _ => QGroundPairs a0
  | .BagAdd a0 a1 => QGround a0 ∧ QGround a1
  | .MultiplicityInBag a0 a1 => QGround a0 ∧ QGround a1
  | .BagIntersection a0 a1 => QGround a0 ∧ QGround a1
  | .BagUnion a0 a1 => QGround a0 ∧ QGround a1
  | .BagDifference a0 a1 => QGround a0 ∧ QGround a1
  | .FiniteMap a0 a1 _ _ => QGroundPairs a0 ∧ QGround a1
  | .MapApply a0 a1 => QGround a0 ∧ QGround a1
  | .MapUpdated a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .MapMerge a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .PropAnd a0 => QGrounds a0
  | .PropOr a0 => QGrounds a0
  | .PropImplies a0 a1 => QGround a0 ∧ QGround a1
  | .PropNot a0 => QGround a0
  | .PropEquals a0 a1 => QGround a0 ∧ QGround a1
  | .PropIf a0 a1 a2 => QGround a0 ∧ QGround a1 ∧ QGround a2
  | .PropAssume a0 a1 => QGround a0 ∧ QGround a1
  | .ExtEquals a0 a1 => QGround a0 ∧ QGround a1
  | .ExtElementOfSet a0 a1 => QGround a0 ∧ QGround a1
  | .ExtSubsetOf a0 a1 => QGround a0 ∧ QGround a1

def QGrounds : List Expr → Prop
  | [] => True
  | e :: es => QGround e ∧ QGrounds es

def QGroundPairs : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => QGround a ∧ QGround b ∧ QGroundPairs ps
end

end

mutual
theorem qground_true : ∀ e : Expr, QGround (fun _ => True) e
  | .Assume a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Variable _ => trivial
  | .Let _ a1 a2 => ⟨qground_true a1, qground_true a2⟩
  | .Application a0 a1 => ⟨qground_true a0, qgrounds_true a1⟩
  | .Lambda _ a1 => qground_true a1
  | .Forall _ a1 => ⟨trivial, qground_true a1⟩
  | .UninterpretedCall _ _ a2 => qgrounds_true a2
  | .Error => trivial
  | .FunctionInvocation _ _ a2 => qgrounds_true a2
  | .IfExpr a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .CharLiteral _ => trivial
  | .BVLiteral _ _ _ => trivial
  | .IntegerLiteral _ => trivial
  | .FractionLiteral _ _ => trivial
  | .FPLiteral _ _ _ => trivial
  | .BooleanLiteral _ => trivial
  | .StringLiteral _ => trivial
  | .UnitLiteral => trivial
  | .RoundNearestTiesToEven => trivial
  | .RoundNearestTiesToAway => trivial
  | .RoundTowardPositive => trivial
  | .RoundTowardNegative => trivial
  | .RoundTowardZero => trivial
  | .ADT _ _ a2 => qgrounds_true a2
  | .IsConstructor a0 _ => qground_true a0
  | .ADTSelector a0 _ => qground_true a0
  | .Equals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .And a0 => qgrounds_true a0
  | .Or a0 => qgrounds_true a0
  | .Implies a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Not a0 => qground_true a0
  | .StringConcat a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .SubString a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .StringLength a0 => qground_true a0
  | .Plus a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Minus a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .UMinus a0 => qground_true a0
  | .Times a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Division a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Remainder a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Modulo a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .LessThan a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .GreaterThan a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .LessEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .GreaterEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVNot a0 => qground_true a0
  | .BVAnd a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVOr a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVXor a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVShiftLeft a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVAShiftRight a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVLShiftRight a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BVNarrowingCast a0 _ => qground_true a0
  | .BVWideningCast a0 _ => qground_true a0
  | .BVUnsignedToSigned a0 => qground_true a0
  | .BVSignedToUnsigned a0 => qground_true a0
  | .BVToInt a0 => qground_true a0
  | .IntToBV _ _ a2 => qground_true a2
  | .FPEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPAdd a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .FPSub a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .FPUMinus a0 => qground_true a0
  | .FPFMA a0 a1 a2 a3 => ⟨qground_true a0, qground_true a1, qground_true a2, qground_true a3⟩
  | .FPMul a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .FPDiv a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .FPAbs a0 => qground_true a0
  | .FPMax a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPMin a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPRound a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .Sqrt a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPCast _ _ a2 a3 => ⟨qground_true a2, qground_true a3⟩
  | .FPFromBinary _ _ a2 => qground_true a2
  | .FPToBV _ _ a2 a3 => ⟨qground_true a2, qground_true a3⟩
  | .FPToReal a0 => qground_true a0
  | .FPLessThan a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPGreaterThan a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPLessEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPGreaterEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FPIsZero a0 => qground_true a0
  | .FPIsInfinite a0 => qground_true a0
  | .FPIsNaN a0 => qground_true a0
  | .FPIsNegative a0 => qground_true a0
  | .FPIsPositive a0 => qground_true a0
  | .FPIsNormal a0 => qground_true a0
  | .FPIsSubnormal a0 => qground_true a0
  | .Tuple a0 => qgrounds_true a0
  | .TupleSelect a0 _ => qground_true a0
  | .FiniteSet a0 _ => qgrounds_true a0
  | .SetAdd a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .ElementOfSet a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .SubsetOf a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .SetIntersection a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .SetUnion a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .SetDifference a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FiniteBag a0 _ => qgroundPairs_true a0
  | .BagAdd a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .MultiplicityInBag a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BagIntersection a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BagUnion a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .BagDifference a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .FiniteMap a0 a1 _ _ => ⟨qgroundPairs_true a0, qground_true a1⟩
  | .MapApply a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .MapUpdated a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .MapMerge a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .PropAnd a0 => qgrounds_true a0
  | .PropOr a0 => qgrounds_true a0
  | .PropImplies a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .PropNot a0 => qground_true a0
  | .PropEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .PropIf a0 a1 a2 => ⟨qground_true a0, qground_true a1, qground_true a2⟩
  | .PropAssume a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .ExtEquals a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .ExtElementOfSet a0 a1 => ⟨qground_true a0, qground_true a1⟩
  | .ExtSubsetOf a0 a1 => ⟨qground_true a0, qground_true a1⟩

theorem qgrounds_true : ∀ es : List Expr, QGrounds (fun _ => True) es
  | [] => trivial
  | e :: es => ⟨qground_true e, qgrounds_true es⟩

theorem qgroundPairs_true : ∀ ps : List ExprPair, QGroundPairs (fun _ => True) ps
  | [] => trivial
  | .ExprPair a b :: ps => ⟨qground_true a, qground_true b, qgroundPairs_true ps⟩
end

set_option linter.unusedTactic false

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}
  {Gq : List Param → Prop}

mutual
theorem trR_reflG (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, QGround Gq b → R b b)
    (hA : ∀ p, QGround Gq p → AsHoldsR R As As' p p) : ∀ e : Expr, QGround Gq e → TrR R As As' O P P' e e
  | .Assume pred body, hg => by exact rtcong_Assume (trR_reflG hN hP hR hA pred (hg.1)) (trR_reflG hN hP hR hA body (hg.2))
  | .Variable _, _ => by trR_lit
  | .Let _ value body, hg => by exact rtcong_Let (trR_reflG hN hP hR hA value (hg.1)) (trR_reflG hN hP hR hA body (hg.2))
  | .Application callee args, hg => by exact rtcong_Application (trR_reflG hN hP hR hA callee (hg.1)) (trRs_reflG hN hP hR hA args (hg.2))
  | .Lambda params body, hg => by exact trR_of_sim fun _ => rcong_Lambda params (hR body hg) (fun _ => rfl)
  | .Forall _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .UninterpretedCall _ _ args, hg => by exact rtcong_UninterpretedCall (trRs_reflG hN hP hR hA args hg)
  | .Error, _ => by trR_lit
  | .FunctionInvocation _ _ args, hg => by exact rtcong_FunctionInvocation (trRs_reflG hN hP hR hA args hg)
  | .IfExpr cond thenn elze, hg => by exact rtcong_IfExpr (trR_reflG hN hP hR hA cond (hg.1)) (trR_reflG hN hP hR hA thenn (hg.2.1)) (trR_reflG hN hP hR hA elze (hg.2.2))
  | .CharLiteral _, _ => by trR_lit
  | .BVLiteral _ _ _, _ => by trR_lit
  | .IntegerLiteral _, _ => by trR_lit
  | .FractionLiteral _ _, _ => by trR_lit
  | .FPLiteral _ _ _, _ => by trR_lit
  | .BooleanLiteral _, _ => by trR_lit
  | .StringLiteral _, _ => by trR_lit
  | .UnitLiteral, _ => by trR_lit
  | .RoundNearestTiesToEven, _ => by trR_lit
  | .RoundNearestTiesToAway, _ => by trR_lit
  | .RoundTowardPositive, _ => by trR_lit
  | .RoundTowardNegative, _ => by trR_lit
  | .RoundTowardZero, _ => by trR_lit
  | .ADT _ _ args, hg => by exact rtcong_ADT (trRs_reflG hN hP hR hA args hg)
  | .IsConstructor expr _, hg => by exact rtcong_IsConstructor (trR_reflG hN hP hR hA expr hg)
  | .ADTSelector adt _, hg => by exact rtcong_ADTSelector hP (trR_reflG hN hP hR hA adt hg)
  | .Equals lhs rhs, hg => by exact rtcong_Equals hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .And exprs, hg => by exact rtcong_And (trRs_reflG hN hP hR hA exprs hg)
  | .Or exprs, hg => by exact rtcong_Or (trRs_reflG hN hP hR hA exprs hg)
  | .Implies lhs rhs, hg => by exact rtcong_Implies (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .Not expr, hg => by exact rtcong_Not (trR_reflG hN hP hR hA expr hg)
  | .StringConcat lhs rhs, hg => by exact rtcong_StringConcat (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .SubString expr start end_, hg => by exact rtcong_SubString (trR_reflG hN hP hR hA expr (hg.1)) (trR_reflG hN hP hR hA start (hg.2.1)) (trR_reflG hN hP hR hA end_ (hg.2.2))
  | .StringLength expr, hg => by exact rtcong_StringLength (trR_reflG hN hP hR hA expr hg)
  | .Plus lhs rhs, hg => by exact rtcong_Plus (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .Minus lhs rhs, hg => by exact rtcong_Minus (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .UMinus expr, hg => by exact rtcong_UMinus (trR_reflG hN hP hR hA expr hg)
  | .Times lhs rhs, hg => by exact rtcong_Times (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .Division lhs rhs, hg => by exact rtcong_Division (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .Remainder lhs rhs, hg => by exact rtcong_Remainder (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .Modulo lhs rhs, hg => by exact rtcong_Modulo (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .LessThan lhs rhs, hg => by exact rtcong_LessThan (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .GreaterThan lhs rhs, hg => by exact rtcong_GreaterThan (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .LessEquals lhs rhs, hg => by exact rtcong_LessEquals (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .GreaterEquals lhs rhs, hg => by exact rtcong_GreaterEquals (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVNot expr, hg => by exact rtcong_BVNot (trR_reflG hN hP hR hA expr hg)
  | .BVAnd lhs rhs, hg => by exact rtcong_BVAnd (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVOr lhs rhs, hg => by exact rtcong_BVOr (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVXor lhs rhs, hg => by exact rtcong_BVXor (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVShiftLeft lhs rhs, hg => by exact rtcong_BVShiftLeft (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVAShiftRight lhs rhs, hg => by exact rtcong_BVAShiftRight (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVLShiftRight lhs rhs, hg => by exact rtcong_BVLShiftRight (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BVNarrowingCast expr _, hg => by exact rtcong_BVNarrowingCast (trR_reflG hN hP hR hA expr hg)
  | .BVWideningCast expr _, hg => by exact rtcong_BVWideningCast (trR_reflG hN hP hR hA expr hg)
  | .BVUnsignedToSigned expr, hg => by exact rtcong_BVUnsignedToSigned (trR_reflG hN hP hR hA expr hg)
  | .BVSignedToUnsigned expr, hg => by exact rtcong_BVSignedToUnsigned (trR_reflG hN hP hR hA expr hg)
  | .BVToInt expr, hg => by exact rtcong_BVToInt (trR_reflG hN hP hR hA expr hg)
  | .IntToBV _ _ expr, hg => by exact rtcong_IntToBV (trR_reflG hN hP hR hA expr hg)
  | .FPEquals lhs rhs, hg => by exact rtcong_FPEquals (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPAdd rm lhs rhs, hg => by exact rtcong_FPAdd (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA lhs (hg.2.1)) (trR_reflG hN hP hR hA rhs (hg.2.2))
  | .FPSub rm lhs rhs, hg => by exact rtcong_FPSub (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA lhs (hg.2.1)) (trR_reflG hN hP hR hA rhs (hg.2.2))
  | .FPUMinus expr, hg => by exact rtcong_FPUMinus (trR_reflG hN hP hR hA expr hg)
  | .FPFMA rm e1 e2 e3, hg => by exact rtcong_FPFMA (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA e1 (hg.2.1)) (trR_reflG hN hP hR hA e2 (hg.2.2.1)) (trR_reflG hN hP hR hA e3 (hg.2.2.2))
  | .FPMul rm lhs rhs, hg => by exact rtcong_FPMul (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA lhs (hg.2.1)) (trR_reflG hN hP hR hA rhs (hg.2.2))
  | .FPDiv rm lhs rhs, hg => by exact rtcong_FPDiv (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA lhs (hg.2.1)) (trR_reflG hN hP hR hA rhs (hg.2.2))
  | .FPAbs expr, hg => by exact rtcong_FPAbs (trR_reflG hN hP hR hA expr hg)
  | .FPMax lhs rhs, hg => by exact rtcong_FPMax (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPMin lhs rhs, hg => by exact rtcong_FPMin (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPRound rm expr, hg => by exact rtcong_FPRound (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA expr (hg.2))
  | .Sqrt rm expr, hg => by exact rtcong_Sqrt (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA expr (hg.2))
  | .FPCast _ _ rm expr, hg => by exact rtcong_FPCast (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA expr (hg.2))
  | .FPFromBinary _ _ expr, hg => by exact rtcong_FPFromBinary (trR_reflG hN hP hR hA expr hg)
  | .FPToBV _ _ rm expr, hg => by exact rtcong_FPToBV (trR_reflG hN hP hR hA rm (hg.1)) (trR_reflG hN hP hR hA expr (hg.2))
  | .FPToReal expr, hg => by exact rtcong_FPToReal (trR_reflG hN hP hR hA expr hg)
  | .FPLessThan lhs rhs, hg => by exact rtcong_FPLessThan (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPGreaterThan lhs rhs, hg => by exact rtcong_FPGreaterThan (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPLessEquals lhs rhs, hg => by exact rtcong_FPLessEquals (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPGreaterEquals lhs rhs, hg => by exact rtcong_FPGreaterEquals (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FPIsZero expr, hg => by exact rtcong_FPIsZero (trR_reflG hN hP hR hA expr hg)
  | .FPIsInfinite expr, hg => by exact rtcong_FPIsInfinite (trR_reflG hN hP hR hA expr hg)
  | .FPIsNaN expr, hg => by exact rtcong_FPIsNaN (trR_reflG hN hP hR hA expr hg)
  | .FPIsNegative expr, hg => by exact rtcong_FPIsNegative (trR_reflG hN hP hR hA expr hg)
  | .FPIsPositive expr, hg => by exact rtcong_FPIsPositive (trR_reflG hN hP hR hA expr hg)
  | .FPIsNormal expr, hg => by exact rtcong_FPIsNormal (trR_reflG hN hP hR hA expr hg)
  | .FPIsSubnormal expr, hg => by exact rtcong_FPIsSubnormal (trR_reflG hN hP hR hA expr hg)
  | .Tuple exprs, hg => by exact rtcong_Tuple (trRs_reflG hN hP hR hA exprs hg)
  | .TupleSelect tuple _, hg => by exact rtcong_TupleSelect (trR_reflG hN hP hR hA tuple hg)
  | .FiniteSet elems _, hg => by exact rtcong_FiniteSet hN (trRs_reflG hN hP hR hA elems hg)
  | .SetAdd set elem, hg => by exact rtcong_SetAdd hN (trR_reflG hN hP hR hA set (hg.1)) (trR_reflG hN hP hR hA elem (hg.2))
  | .ElementOfSet elem set, hg => by exact rtcong_ElementOfSet hN (trR_reflG hN hP hR hA elem (hg.1)) (trR_reflG hN hP hR hA set (hg.2))
  | .SubsetOf lhs rhs, hg => by exact rtcong_SubsetOf hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .SetIntersection lhs rhs, hg => by exact rtcong_SetIntersection hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .SetUnion lhs rhs, hg => by exact rtcong_SetUnion hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .SetDifference lhs rhs, hg => by exact rtcong_SetDifference hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FiniteBag elems _, hg => by exact rtcong_FiniteBag hN (trRPairs_reflG hN hP hR hA elems hg)
  | .BagAdd bag elem, hg => by exact rtcong_BagAdd hN (trR_reflG hN hP hR hA bag (hg.1)) (trR_reflG hN hP hR hA elem (hg.2))
  | .MultiplicityInBag elem bag, hg => by exact rtcong_MultiplicityInBag hN (trR_reflG hN hP hR hA elem (hg.1)) (trR_reflG hN hP hR hA bag (hg.2))
  | .BagIntersection lhs rhs, hg => by exact rtcong_BagIntersection hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BagUnion lhs rhs, hg => by exact rtcong_BagUnion hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .BagDifference lhs rhs, hg => by exact rtcong_BagDifference hN (trR_reflG hN hP hR hA lhs (hg.1)) (trR_reflG hN hP hR hA rhs (hg.2))
  | .FiniteMap pairs default _ _, hg => by exact rtcong_FiniteMap hN (trRPairs_reflG hN hP hR hA pairs (hg.1)) (trR_reflG hN hP hR hA default (hg.2))
  | .MapApply map key, hg => by exact rtcong_MapApply hN (trR_reflG hN hP hR hA map (hg.1)) (trR_reflG hN hP hR hA key (hg.2))
  | .MapUpdated map key value, hg => by exact rtcong_MapUpdated hN (trR_reflG hN hP hR hA map (hg.1)) (trR_reflG hN hP hR hA key (hg.2.1)) (trR_reflG hN hP hR hA value (hg.2.2))
  | .MapMerge mask map1 map2, hg => by exact rtcong_MapMerge hN (trR_reflG hN hP hR hA mask (hg.1)) (trR_reflG hN hP hR hA map1 (hg.2.1)) (trR_reflG hN hP hR hA map2 (hg.2.2))
  | .PropAnd _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropOr _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropImplies _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropNot _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropEquals _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropIf _ _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .PropAssume pred body, hg => by exact rtcong_PropAssume (hA pred hg.1) (trR_reflG hN hP hR hA body (hg.2))
  | .ExtEquals _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .ExtElementOfSet _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)
  | .ExtSubsetOf _ _, hg => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _ hg) (fun _ => rfl)

theorem trRs_reflG (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, QGround Gq b → R b b)
    (hA : ∀ p, QGround Gq p → AsHoldsR R As As' p p) :
    ∀ es : List Expr, QGrounds Gq es → Trs (TrR R As As' O P P') es es
  | [], _ => .nil
  | e :: es, hg => .cons (trR_reflG hN hP hR hA e hg.1) (trRs_reflG hN hP hR hA es hg.2)

theorem trRPairs_reflG (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, QGround Gq b → R b b)
    (hA : ∀ p, QGround Gq p → AsHoldsR R As As' p p) :
    ∀ ps : List ExprPair, QGroundPairs Gq ps → TrPairs (TrR R As As' O P P') ps ps
  | [], _ => .nil
  | .ExprPair a b :: ps, hg =>
    .cons (trR_reflG hN hP hR hA a hg.1) (trR_reflG hN hP hR hA b hg.2.1)
      (trRPairs_reflG hN hP hR hA ps hg.2.2)
end

mutual
theorem ttrR_reflG (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, QGround Gq b → R b b)
    (hA : ∀ p, QGround Gq p → AsHoldsR R As As' p p) (hX : ExtR R O P P')
    (hF : ∀ ps b, QGround Gq (.Forall ps b) → FaR R As As' ps b b) :
    ∀ e : Expr, QGround Gq e → TTrR R As As' O P P' e e
  | .Assume _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Variable _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Let _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Application _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Lambda _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Forall ps b, hg => .forall_ (hF ps b hg)
  | .UninterpretedCall _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Error, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FunctionInvocation _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .IfExpr _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .CharLiteral _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVLiteral _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .IntegerLiteral _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FractionLiteral _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPLiteral _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BooleanLiteral _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .StringLiteral _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .UnitLiteral, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .RoundNearestTiesToEven, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .RoundNearestTiesToAway, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .RoundTowardPositive, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .RoundTowardNegative, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .RoundTowardZero, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .ADT _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .IsConstructor _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .ADTSelector _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Equals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .And _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Or _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Implies _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Not _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .StringConcat _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SubString _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .StringLength _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Plus _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Minus _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .UMinus _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Times _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Division _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Remainder _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Modulo _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .LessThan _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .GreaterThan _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .LessEquals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .GreaterEquals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVNot _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVAnd _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVOr _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVXor _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVShiftLeft _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVAShiftRight _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVLShiftRight _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVNarrowingCast _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVWideningCast _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVUnsignedToSigned _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVSignedToUnsigned _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BVToInt _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .IntToBV _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPEquals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPAdd _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPSub _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPUMinus _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPFMA _ _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPMul _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPDiv _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPAbs _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPMax _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPMin _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPRound _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Sqrt _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPCast _ _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPFromBinary _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPToBV _ _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPToReal _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPLessThan _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPGreaterThan _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPLessEquals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPGreaterEquals _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsZero _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsInfinite _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsNaN _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsNegative _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsPositive _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsNormal _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FPIsSubnormal _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .Tuple _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .TupleSelect _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FiniteSet _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SetAdd _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .ElementOfSet _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SubsetOf _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SetIntersection _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SetUnion _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .SetDifference _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FiniteBag _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BagAdd _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .MultiplicityInBag _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BagIntersection _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BagUnion _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .BagDifference _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .FiniteMap _ _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .MapApply _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .MapUpdated _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .MapMerge _ _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .PropAnd es, hg => ttcongR_PropAnd (ttrRs_reflG hN hP hR hA hX hF es hg)
  | .PropOr es, hg => ttcongR_PropOr (ttrRs_reflG hN hP hR hA hX hF es hg)
  | .PropImplies a b, hg => .implies (ttrR_reflG hN hP hR hA hX hF a (hg.1)) (ttrR_reflG hN hP hR hA hX hF b (hg.2))
  | .PropNot a, hg => .not_ (ttrR_reflG hN hP hR hA hX hF a hg)
  | .PropEquals a b, hg => .equals (ttrR_reflG hN hP hR hA hX hF a (hg.1)) (ttrR_reflG hN hP hR hA hX hF b (hg.2))
  | .PropIf i a b, hg => .if_ (ttrR_reflG hN hP hR hA hX hF i (hg.1)) (ttrR_reflG hN hP hR hA hX hF a (hg.2.1)) (ttrR_reflG hN hP hR hA hX hF b (hg.2.2))
  | .PropAssume _ _, hg => .leaf rfl rfl (trR_reflG hN hP hR hA _ hg)
  | .ExtEquals a b, hg => .extEqualsSelf hX (trR_reflG hN hP hR hA a (hg.1)) (trR_reflG hN hP hR hA b (hg.2))
  | .ExtElementOfSet a b, hg => .extMemberSelf hX (trR_reflG hN hP hR hA a (hg.1)) (trR_reflG hN hP hR hA b (hg.2))
  | .ExtSubsetOf a b, hg => .extSubsetSelf hX (trR_reflG hN hP hR hA a (hg.1)) (trR_reflG hN hP hR hA b (hg.2))

theorem ttrRs_reflG (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, QGround Gq b → R b b)
    (hA : ∀ p, QGround Gq p → AsHoldsR R As As' p p) (hX : ExtR R O P P')
    (hF : ∀ ps b, QGround Gq (.Forall ps b) → FaR R As As' ps b b) :
    ∀ es : List Expr, QGrounds Gq es → Trs (TTrR R As As' O P P') es es
  | [], _ => .nil
  | e :: es, hg => .cons (ttrR_reflG hN hP hR hA hX hF e hg.1) (ttrRs_reflG hN hP hR hA hX hF es hg.2)
end

end
end Inox.InputNorm
