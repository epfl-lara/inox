/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTTr
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelTr
import all Inox.InputRelRefl
import all Inox.InputRelTruth
import all Inox.InputRelTTr
import all Inox.InputEval

@[expose] public section

/-!
# Every proposition is translated into itself

Where `R` is reflexive, the assumptions of each proposition and the truth of each quantifier relate
to themselves, and the oracle decides the extensional comparisons of related values alike
(`ExtR`), every proposition is translated into itself up to the relation of values.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}

mutual
theorem ttrR_refl (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hA : ∀ p, AsHoldsR R As As' p p) (hX : ExtR R O P P') (hF : ∀ ps b, FaR R As As' ps b b) :
    ∀ e : Expr, TTrR R As As' O P P' e e
  | .Assume _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Variable _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Let _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Application _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Lambda _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Forall ps b => .forall_ (hF ps b)
  | .UninterpretedCall _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Error => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FunctionInvocation _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .IfExpr _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .CharLiteral _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVLiteral _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .IntegerLiteral _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FractionLiteral _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPLiteral _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BooleanLiteral _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .StringLiteral _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .UnitLiteral => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .RoundNearestTiesToEven => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .RoundNearestTiesToAway => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .RoundTowardPositive => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .RoundTowardNegative => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .RoundTowardZero => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .ADT _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .IsConstructor _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .ADTSelector _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Equals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .And _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Or _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Implies _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Not _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .StringConcat _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SubString _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .StringLength _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Plus _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Minus _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .UMinus _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Times _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Division _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Remainder _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Modulo _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .LessThan _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .GreaterThan _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .LessEquals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .GreaterEquals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVNot _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVAnd _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVOr _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVXor _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVShiftLeft _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVAShiftRight _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVLShiftRight _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVNarrowingCast _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVWideningCast _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVUnsignedToSigned _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVSignedToUnsigned _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BVToInt _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .IntToBV _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPEquals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPAdd _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPSub _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPUMinus _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPFMA _ _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPMul _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPDiv _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPAbs _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPMax _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPMin _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPRound _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Sqrt _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPCast _ _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPFromBinary _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPToBV _ _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPToReal _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPLessThan _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPGreaterThan _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPLessEquals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPGreaterEquals _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsZero _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsInfinite _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsNaN _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsNegative _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsPositive _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsNormal _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FPIsSubnormal _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .Tuple _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .TupleSelect _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FiniteSet _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SetAdd _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .ElementOfSet _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SubsetOf _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SetIntersection _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SetUnion _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .SetDifference _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FiniteBag _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BagAdd _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .MultiplicityInBag _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BagIntersection _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BagUnion _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .BagDifference _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .FiniteMap _ _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .MapApply _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .MapUpdated _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .MapMerge _ _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .PropAnd es => ttcongR_PropAnd (ttrRs_refl hN hP hR hA hX hF es)
  | .PropOr es => ttcongR_PropOr (ttrRs_refl hN hP hR hA hX hF es)
  | .PropImplies a b => .implies (ttrR_refl hN hP hR hA hX hF a) (ttrR_refl hN hP hR hA hX hF b)
  | .PropNot a => .not_ (ttrR_refl hN hP hR hA hX hF a)
  | .PropEquals a b => .equals (ttrR_refl hN hP hR hA hX hF a) (ttrR_refl hN hP hR hA hX hF b)
  | .PropIf i a b => .if_ (ttrR_refl hN hP hR hA hX hF i) (ttrR_refl hN hP hR hA hX hF a) (ttrR_refl hN hP hR hA hX hF b)
  | .PropAssume _ _ => .leaf rfl rfl (trR_refl hN hP hR hA _)
  | .ExtEquals a b => .extEqualsSelf hX (trR_refl hN hP hR hA a) (trR_refl hN hP hR hA b)
  | .ExtElementOfSet a b => .extMemberSelf hX (trR_refl hN hP hR hA a) (trR_refl hN hP hR hA b)
  | .ExtSubsetOf a b => .extSubsetSelf hX (trR_refl hN hP hR hA a) (trR_refl hN hP hR hA b)

theorem ttrRs_refl (hN : RespR R O P P') (hP : ProgR R P P') (hR : ∀ b, R b b)
    (hA : ∀ p, AsHoldsR R As As' p p) (hX : ExtR R O P P') (hF : ∀ ps b, FaR R As As' ps b b) :
    ∀ es : List Expr, Trs (TTrR R As As' O P P') es es
  | [] => .nil
  | e :: es => .cons (ttrR_refl hN hP hR hA hX hF e) (ttrRs_refl hN hP hR hA hX hF es)
end

end
end Inox.InputNorm
