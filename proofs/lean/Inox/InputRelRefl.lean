/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelCong
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelOps
import all Inox.InputRelData
import all Inox.InputRelTr
import all Inox.InputRelCong
import all Inox.InputNormCalls

@[expose] public section

/-!
# Every expression is translated into itself

Where `R` is reflexive, so that every value is related to itself, and the assumptions of each
proposition relate to themselves, every expression is translated into itself up to the relation
of values (`trR_refl`). The read-back of an expression and an expression that a value of a
quantifier holds are then simulated alike.
-/

namespace Inox.InputNorm
open Inox.Semantics

set_option linter.unusedTactic false

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}

mutual
theorem trR_refl (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hA : ∀ p, AsHoldsR R As As' p p) : ∀ e : Expr, TrR R As As' O P P' e e
  | .Assume pred body => by exact rtcong_Assume (trR_refl hN hP hR hA pred) (trR_refl hN hP hR hA body)
  | .Variable _ => by trR_lit
  | .Let _ value body => by exact rtcong_Let (trR_refl hN hP hR hA value) (trR_refl hN hP hR hA body)
  | .Application callee args => by exact rtcong_Application (trR_refl hN hP hR hA callee) (trRs_refl hN hP hR hA args)
  | .Lambda params body => by exact trR_of_sim fun _ => rcong_Lambda params (hR body) (fun _ => rfl)
  | .Forall _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .UninterpretedCall _ _ args => by exact rtcong_UninterpretedCall (trRs_refl hN hP hR hA args)
  | .Error => by trR_lit
  | .FunctionInvocation _ _ args => by exact rtcong_FunctionInvocation (trRs_refl hN hP hR hA args)
  | .IfExpr cond thenn elze => by exact rtcong_IfExpr (trR_refl hN hP hR hA cond) (trR_refl hN hP hR hA thenn) (trR_refl hN hP hR hA elze)
  | .CharLiteral _ => by trR_lit
  | .BVLiteral _ _ _ => by trR_lit
  | .IntegerLiteral _ => by trR_lit
  | .FractionLiteral _ _ => by trR_lit
  | .FPLiteral _ _ _ => by trR_lit
  | .BooleanLiteral _ => by trR_lit
  | .StringLiteral _ => by trR_lit
  | .UnitLiteral => by trR_lit
  | .RoundNearestTiesToEven => by trR_lit
  | .RoundNearestTiesToAway => by trR_lit
  | .RoundTowardPositive => by trR_lit
  | .RoundTowardNegative => by trR_lit
  | .RoundTowardZero => by trR_lit
  | .ADT _ _ args => by exact rtcong_ADT (trRs_refl hN hP hR hA args)
  | .IsConstructor expr _ => by exact rtcong_IsConstructor (trR_refl hN hP hR hA expr)
  | .ADTSelector adt _ => by exact rtcong_ADTSelector hP (trR_refl hN hP hR hA adt)
  | .Equals lhs rhs => by exact rtcong_Equals hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .And exprs => by exact rtcong_And (trRs_refl hN hP hR hA exprs)
  | .Or exprs => by exact rtcong_Or (trRs_refl hN hP hR hA exprs)
  | .Implies lhs rhs => by exact rtcong_Implies (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .Not expr => by exact rtcong_Not (trR_refl hN hP hR hA expr)
  | .StringConcat lhs rhs => by exact rtcong_StringConcat (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .SubString expr start end_ => by exact rtcong_SubString (trR_refl hN hP hR hA expr) (trR_refl hN hP hR hA start) (trR_refl hN hP hR hA end_)
  | .StringLength expr => by exact rtcong_StringLength (trR_refl hN hP hR hA expr)
  | .Plus lhs rhs => by exact rtcong_Plus (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .Minus lhs rhs => by exact rtcong_Minus (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .UMinus expr => by exact rtcong_UMinus (trR_refl hN hP hR hA expr)
  | .Times lhs rhs => by exact rtcong_Times (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .Division lhs rhs => by exact rtcong_Division (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .Remainder lhs rhs => by exact rtcong_Remainder (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .Modulo lhs rhs => by exact rtcong_Modulo (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .LessThan lhs rhs => by exact rtcong_LessThan (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .GreaterThan lhs rhs => by exact rtcong_GreaterThan (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .LessEquals lhs rhs => by exact rtcong_LessEquals (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .GreaterEquals lhs rhs => by exact rtcong_GreaterEquals (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVNot expr => by exact rtcong_BVNot (trR_refl hN hP hR hA expr)
  | .BVAnd lhs rhs => by exact rtcong_BVAnd (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVOr lhs rhs => by exact rtcong_BVOr (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVXor lhs rhs => by exact rtcong_BVXor (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVShiftLeft lhs rhs => by exact rtcong_BVShiftLeft (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVAShiftRight lhs rhs => by exact rtcong_BVAShiftRight (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVLShiftRight lhs rhs => by exact rtcong_BVLShiftRight (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BVNarrowingCast expr _ => by exact rtcong_BVNarrowingCast (trR_refl hN hP hR hA expr)
  | .BVWideningCast expr _ => by exact rtcong_BVWideningCast (trR_refl hN hP hR hA expr)
  | .BVUnsignedToSigned expr => by exact rtcong_BVUnsignedToSigned (trR_refl hN hP hR hA expr)
  | .BVSignedToUnsigned expr => by exact rtcong_BVSignedToUnsigned (trR_refl hN hP hR hA expr)
  | .BVToInt expr => by exact rtcong_BVToInt (trR_refl hN hP hR hA expr)
  | .IntToBV _ _ expr => by exact rtcong_IntToBV (trR_refl hN hP hR hA expr)
  | .FPEquals lhs rhs => by exact rtcong_FPEquals (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPAdd rm lhs rhs => by exact rtcong_FPAdd (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPSub rm lhs rhs => by exact rtcong_FPSub (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPUMinus expr => by exact rtcong_FPUMinus (trR_refl hN hP hR hA expr)
  | .FPFMA rm e1 e2 e3 => by exact rtcong_FPFMA (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA e1) (trR_refl hN hP hR hA e2) (trR_refl hN hP hR hA e3)
  | .FPMul rm lhs rhs => by exact rtcong_FPMul (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPDiv rm lhs rhs => by exact rtcong_FPDiv (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPAbs expr => by exact rtcong_FPAbs (trR_refl hN hP hR hA expr)
  | .FPMax lhs rhs => by exact rtcong_FPMax (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPMin lhs rhs => by exact rtcong_FPMin (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPRound rm expr => by exact rtcong_FPRound (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA expr)
  | .Sqrt rm expr => by exact rtcong_Sqrt (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA expr)
  | .FPCast _ _ rm expr => by exact rtcong_FPCast (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA expr)
  | .FPFromBinary _ _ expr => by exact rtcong_FPFromBinary (trR_refl hN hP hR hA expr)
  | .FPToBV _ _ rm expr => by exact rtcong_FPToBV (trR_refl hN hP hR hA rm) (trR_refl hN hP hR hA expr)
  | .FPToReal expr => by exact rtcong_FPToReal (trR_refl hN hP hR hA expr)
  | .FPLessThan lhs rhs => by exact rtcong_FPLessThan (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPGreaterThan lhs rhs => by exact rtcong_FPGreaterThan (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPLessEquals lhs rhs => by exact rtcong_FPLessEquals (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPGreaterEquals lhs rhs => by exact rtcong_FPGreaterEquals (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FPIsZero expr => by exact rtcong_FPIsZero (trR_refl hN hP hR hA expr)
  | .FPIsInfinite expr => by exact rtcong_FPIsInfinite (trR_refl hN hP hR hA expr)
  | .FPIsNaN expr => by exact rtcong_FPIsNaN (trR_refl hN hP hR hA expr)
  | .FPIsNegative expr => by exact rtcong_FPIsNegative (trR_refl hN hP hR hA expr)
  | .FPIsPositive expr => by exact rtcong_FPIsPositive (trR_refl hN hP hR hA expr)
  | .FPIsNormal expr => by exact rtcong_FPIsNormal (trR_refl hN hP hR hA expr)
  | .FPIsSubnormal expr => by exact rtcong_FPIsSubnormal (trR_refl hN hP hR hA expr)
  | .Tuple exprs => by exact rtcong_Tuple (trRs_refl hN hP hR hA exprs)
  | .TupleSelect tuple _ => by exact rtcong_TupleSelect (trR_refl hN hP hR hA tuple)
  | .FiniteSet elems _ => by exact rtcong_FiniteSet hN (trRs_refl hN hP hR hA elems)
  | .SetAdd set elem => by exact rtcong_SetAdd hN (trR_refl hN hP hR hA set) (trR_refl hN hP hR hA elem)
  | .ElementOfSet elem set => by exact rtcong_ElementOfSet hN (trR_refl hN hP hR hA elem) (trR_refl hN hP hR hA set)
  | .SubsetOf lhs rhs => by exact rtcong_SubsetOf hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .SetIntersection lhs rhs => by exact rtcong_SetIntersection hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .SetUnion lhs rhs => by exact rtcong_SetUnion hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .SetDifference lhs rhs => by exact rtcong_SetDifference hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FiniteBag elems _ => by exact rtcong_FiniteBag hN (trRPairs_refl hN hP hR hA elems)
  | .BagAdd bag elem => by exact rtcong_BagAdd hN (trR_refl hN hP hR hA bag) (trR_refl hN hP hR hA elem)
  | .MultiplicityInBag elem bag => by exact rtcong_MultiplicityInBag hN (trR_refl hN hP hR hA elem) (trR_refl hN hP hR hA bag)
  | .BagIntersection lhs rhs => by exact rtcong_BagIntersection hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BagUnion lhs rhs => by exact rtcong_BagUnion hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .BagDifference lhs rhs => by exact rtcong_BagDifference hN (trR_refl hN hP hR hA lhs) (trR_refl hN hP hR hA rhs)
  | .FiniteMap pairs default _ _ => by exact rtcong_FiniteMap hN (trRPairs_refl hN hP hR hA pairs) (trR_refl hN hP hR hA default)
  | .MapApply map key => by exact rtcong_MapApply hN (trR_refl hN hP hR hA map) (trR_refl hN hP hR hA key)
  | .MapUpdated map key value => by exact rtcong_MapUpdated hN (trR_refl hN hP hR hA map) (trR_refl hN hP hR hA key) (trR_refl hN hP hR hA value)
  | .MapMerge mask map1 map2 => by exact rtcong_MapMerge hN (trR_refl hN hP hR hA mask) (trR_refl hN hP hR hA map1) (trR_refl hN hP hR hA map2)
  | .PropAnd _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropOr _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropImplies _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropNot _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropEquals _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropIf _ _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .PropAssume pred body => by exact rtcong_PropAssume (hA pred) (trR_refl hN hP hR hA body)
  | .ExtEquals _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .ExtElementOfSet _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)
  | .ExtSubsetOf _ _ => by exact trR_of_sim fun _ => rcong_propForm (by simp [PropForm]) (by simp [PropForm]) (hR _) (fun _ => rfl)

theorem trRs_refl (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hA : ∀ p, AsHoldsR R As As' p p) : ∀ es : List Expr, Trs (TrR R As As' O P P') es es
  | [] => .nil
  | e :: es => .cons (trR_refl hN hP hR hA e) (trRs_refl hN hP hR hA es)

theorem trRPairs_refl (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hA : ∀ p, AsHoldsR R As As' p p) : ∀ ps : List ExprPair, TrPairs (TrR R As As' O P P') ps ps
  | [] => .nil
  | .ExprPair a b :: ps =>
    .cons (trR_refl hN hP hR hA a) (trR_refl hN hP hR hA b) (trRPairs_refl hN hP hR hA ps)
end

end
end Inox.InputNorm
