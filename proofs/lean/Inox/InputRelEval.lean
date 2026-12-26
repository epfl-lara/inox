/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelRefl
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelOps
import all Inox.InputRelData
import all Inox.InputRelTr
import all Inox.InputRelCong
import all Inox.InputNormEval
import all Inox.InputEval
import all Inox.InputPrint
import all Inox.InputReadFree

@[expose] public section

/-!
# The read-back form of an expression, up to the relation of values

`InputNormEval` for `TrR`. The conditions (`EvalOk4`) are those of `EvalOk3` with, in place of
the semantic conditions on quantifiers and assumptions (`AsFaAll`, `AsHoldsAll`), the syntactic
ones on their bodies: the body of a quantifier meets the conditions of its truth, and so does an
assumed proposition. Where related bodies include the expressions that meet the conditions and
their read-back forms (`hRB`), and the assumptions of the propositions that meet them relate to
those of their read-back forms (`hQa`), an expression that meets the conditions is translated
into its read-back form.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputPrint Inox.InputEval

section
variable (As' : Asm) (O : Oracle) (P P' : Program) (Gq : List Param → Prop)

mutual
/-- The conditions under which the read-back form of an expression is simulated by it, up to the
rewriting of the expressions that values hold by `readBack`. -/
def EvalOk4 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the reader reads the condition as a Boolean, not as a proposition
  | .Assume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .Assume (readBack N c p) (readBack N c b) ∧ EvalOk4 N c p ∧ EvalOk4 N c b
  | .Variable _ => True
  | .Let _ value body => EvalOk4 N c value ∧ EvalOk4 N c body
  | .Application f as => EvalOk4 N c f ∧ EvalOks4 N c as
  -- the body of a lambda, which its value holds, has bags of one pair of the context's type
  | .Lambda _ b => EvalOk4 N c b ∧ BagTysOk N c b
  -- a quantifier in value position, which a value holds: its body has bags of one pair of the
  -- context's type, and its truth is the same on the read-back side
  | .Forall ps b => BagTysOk N c b ∧ TruthOk4 N c b ∧ Gq ps
  | .UninterpretedCall _ _ as => EvalOks4 N c as
  | .Error => True
  | .FunctionInvocation _ _ as => EvalOks4 N c as
  -- the reader reads the condition as a Boolean, not as a proposition
  | .IfExpr i a b => NoChain N (.IfExpr i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .IfExpr (readBack N c i) (readBack N c a) (readBack N c b) ∧
      EvalOk4 N c i ∧ EvalOk4 N c a ∧ EvalOk4 N c b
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
  | .ADT _ _ as => EvalOks4 N c as
  | .IsConstructor expr _ => EvalOk4 N c expr
  | .ADTSelector adt _ => EvalOk4 N c adt
  -- the reader reads the operands as Booleans or other values, not as propositions
  | .Equals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk4 N c a ∧ EvalOk4 N c b
  | .And es => Inox.Input.mkAnd (readBacks N c es) = .And (readBacks N c es) ∧ EvalOks4 N c es
  | .Or es => Inox.Input.mkOr (readBacks N c es) = .Or (readBacks N c es) ∧ EvalOks4 N c es
  | .Implies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .Implies (readBack N c a) (readBack N c b) ∧ EvalOk4 N c a ∧ EvalOk4 N c b
  | .Not a => Inox.Input.mkNot (readBack N c a) = .Not (readBack N c a) ∧ EvalOk4 N c a
  | .StringConcat lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SubString expr start end_ => EvalOk4 N c expr ∧ EvalOk4 N c start ∧ EvalOk4 N c end_
  | .StringLength expr => EvalOk4 N c expr
  | .Plus a b => EvalOk4 N c a ∧ EvalOk4 N c b
  | .Minus lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .UMinus expr => EvalOk4 N c expr
  | .Times a b => EvalOk4 N c a ∧ EvalOk4 N c b
  | .Division lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  -- the remainder of integers, which the reader reads as their modulo, is their modulo
  | .Remainder a b => EvalOk4 N c a ∧ EvalOk4 N c b ∧
      (N.ty a = .IntegerType → RemIsMod As' O (P') (readBack N c a) (readBack N c b))
  -- the modulo of unsigned bit-vectors, which the reader reads as their remainder, is their
  -- remainder
  | .Modulo a b => EvalOk4 N c a ∧ EvalOk4 N c b ∧
      (∀ w, N.ty a = .BVType false w → RemIsMod As' O (P') (readBack N c a) (readBack N c b))
  | .LessThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .GreaterThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .LessEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .GreaterEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVNot expr => EvalOk4 N c expr
  | .BVAnd lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVOr lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVXor lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVShiftLeft lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVAShiftRight lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVLShiftRight lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVNarrowingCast expr _ => EvalOk4 N c expr
  | .BVWideningCast expr _ => EvalOk4 N c expr
  | .BVUnsignedToSigned expr => EvalOk4 N c expr
  | .BVSignedToUnsigned expr => EvalOk4 N c expr
  | .BVToInt expr => EvalOk4 N c expr
  | .IntToBV _ _ a => EvalOk4 N c a
  | .FPEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPAdd rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPSub rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPUMinus expr => EvalOk4 N c expr
  | .FPFMA rm e1 e2 e3 => EvalOk4 N c rm ∧ EvalOk4 N c e1 ∧ EvalOk4 N c e2 ∧ EvalOk4 N c e3
  | .FPMul rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPDiv rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPAbs expr => EvalOk4 N c expr
  | .FPMax lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPMin lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPRound rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .Sqrt rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPCast _ _ rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPFromBinary _ _ expr => EvalOk4 N c expr
  | .FPToBV _ _ rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPToReal expr => EvalOk4 N c expr
  | .FPLessThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPGreaterThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPLessEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPGreaterEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPIsZero expr => EvalOk4 N c expr
  | .FPIsInfinite expr => EvalOk4 N c expr
  | .FPIsNaN expr => EvalOk4 N c expr
  | .FPIsNegative expr => EvalOk4 N c expr
  | .FPIsPositive expr => EvalOk4 N c expr
  | .FPIsNormal expr => EvalOk4 N c expr
  | .FPIsSubnormal expr => EvalOk4 N c expr
  | .Tuple es => EvalOks4 N c es
  | .TupleSelect tuple _ => EvalOk4 N c tuple
  | .FiniteSet es _ => EvalOks4 N c es
  | .SetAdd set elem => EvalOk4 N c set ∧ EvalOk4 N c elem
  | .ElementOfSet elem set => EvalOk4 N c elem ∧ EvalOk4 N c set
  | .SubsetOf lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetIntersection lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetUnion lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetDifference lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  -- a bag of one element, which the reader reads of the type of the elements that the context
  -- gives (`bagElemTy`), is of that type
  | .FiniteBag ps t => EvalOkPairs4 N c ps ∧ (ps.length = 1 → bagElemTy c = t)
  | .BagAdd bag elem => EvalOk4 N c bag ∧ EvalOk4 N c elem
  | .MultiplicityInBag elem bag => EvalOk4 N c elem ∧ EvalOk4 N c bag
  | .BagIntersection lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BagUnion lhs rhs => NoChain N (.BagUnion lhs rhs) ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BagDifference lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FiniteMap ps d _ _ => EvalOkPairs4 N c ps ∧ EvalOk4 N c d
  | .MapApply map key => EvalOk4 N c map ∧ EvalOk4 N c key
  | .MapUpdated map key value => EvalOk4 N c map ∧ EvalOk4 N c key ∧ EvalOk4 N c value
  | .MapMerge mask map1 map2 => EvalOk4 N c mask ∧ EvalOk4 N c map1 ∧ EvalOk4 N c map2
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropAnd es => BagTysOk N c (.PropAnd es) ∧ Inox.Input.mkAnd (readBacks N c es) = .PropAnd (readBacks N c es) ∧ TruthOks4 N c es
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropOr es => BagTysOk N c (.PropOr es) ∧ Inox.Input.mkOr (readBacks N c es) = .PropOr (readBacks N c es) ∧ TruthOks4 N c es
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropImplies a b => BagTysOk N c (.PropImplies a b) ∧ Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .PropImplies (readBack N c a) (readBack N c b) ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropNot a => BagTysOk N c (.PropNot a) ∧ Inox.Input.mkNot (readBack N c a) = .PropNot (readBack N c a) ∧ TruthOk4 N c a
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropEquals a b => BagTysOk N c (.PropEquals a b) ∧ Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .PropEquals (readBack N c a) (readBack N c b) ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  -- a proposition in value position: read back as a proposition, with the conditions of its
  -- truth, since a value holds it
  | .PropIf i a b => BagTysOk N c (.PropIf i a b) ∧ Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
      .PropIf (readBack N c i) (readBack N c a) (readBack N c b) ∧
      TruthOk4 N c i ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  -- the reader reads the condition as a proposition, which is the one that it is
  | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .PropAssume (readBack N c p) (readBack N c b) ∧ (TruthOk4 N c p ∧ BagTysOk N c p) ∧
      EvalOk4 N c b
  -- the reader reads an extensional relation as a Boolean one
  | .ExtEquals _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtElementOfSet _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtSubsetOf _ _ => False

/-- The conditions under which the read-back form of a proposition is simulated by it, as a
proposition; those of `EvalOk4` where it isn't a proposition of its own. -/
def TruthOk4 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the reader reads the condition as a Boolean, not as a proposition
  | .Assume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .Assume (readBack N c p) (readBack N c b) ∧ EvalOk4 N c p ∧ EvalOk4 N c b
  | .Variable _ => True
  | .Let _ value body => EvalOk4 N c value ∧ EvalOk4 N c body
  | .Application f as => EvalOk4 N c f ∧ EvalOks4 N c as
  -- the body of a lambda, which its value holds, has bags of one pair of the context's type
  | .Lambda _ b => EvalOk4 N c b ∧ BagTysOk N c b
  -- the truth of a quantifier, which the assumptions give, is the same on the read-back side
  | .Forall ps b => BagTysOk N c b ∧ TruthOk4 N c b ∧ Gq ps
  | .UninterpretedCall _ _ as => EvalOks4 N c as
  | .Error => True
  | .FunctionInvocation _ _ as => EvalOks4 N c as
  -- the reader reads the condition as a Boolean, not as a proposition
  | .IfExpr i a b => NoChain N (.IfExpr i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .IfExpr (readBack N c i) (readBack N c a) (readBack N c b) ∧
      EvalOk4 N c i ∧ EvalOk4 N c a ∧ EvalOk4 N c b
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
  | .ADT _ _ as => EvalOks4 N c as
  | .IsConstructor expr _ => EvalOk4 N c expr
  | .ADTSelector adt _ => EvalOk4 N c adt
  -- the reader reads the operands as Booleans or other values, not as propositions
  | .Equals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk4 N c a ∧ EvalOk4 N c b
  | .And es => Inox.Input.mkAnd (readBacks N c es) = .And (readBacks N c es) ∧ EvalOks4 N c es
  | .Or es => Inox.Input.mkOr (readBacks N c es) = .Or (readBacks N c es) ∧ EvalOks4 N c es
  | .Implies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .Implies (readBack N c a) (readBack N c b) ∧ EvalOk4 N c a ∧ EvalOk4 N c b
  | .Not a => Inox.Input.mkNot (readBack N c a) = .Not (readBack N c a) ∧ EvalOk4 N c a
  | .StringConcat lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SubString expr start end_ => EvalOk4 N c expr ∧ EvalOk4 N c start ∧ EvalOk4 N c end_
  | .StringLength expr => EvalOk4 N c expr
  | .Plus a b => EvalOk4 N c a ∧ EvalOk4 N c b
  | .Minus lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .UMinus expr => EvalOk4 N c expr
  | .Times a b => EvalOk4 N c a ∧ EvalOk4 N c b
  | .Division lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  -- the remainder of integers, which the reader reads as their modulo, is their modulo
  | .Remainder a b => EvalOk4 N c a ∧ EvalOk4 N c b ∧
      (N.ty a = .IntegerType → RemIsMod As' O (P') (readBack N c a) (readBack N c b))
  -- the modulo of unsigned bit-vectors, which the reader reads as their remainder, is their
  -- remainder
  | .Modulo a b => EvalOk4 N c a ∧ EvalOk4 N c b ∧
      (∀ w, N.ty a = .BVType false w → RemIsMod As' O (P') (readBack N c a) (readBack N c b))
  | .LessThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .GreaterThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .LessEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .GreaterEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVNot expr => EvalOk4 N c expr
  | .BVAnd lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVOr lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVXor lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVShiftLeft lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVAShiftRight lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVLShiftRight lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BVNarrowingCast expr _ => EvalOk4 N c expr
  | .BVWideningCast expr _ => EvalOk4 N c expr
  | .BVUnsignedToSigned expr => EvalOk4 N c expr
  | .BVSignedToUnsigned expr => EvalOk4 N c expr
  | .BVToInt expr => EvalOk4 N c expr
  | .IntToBV _ _ a => EvalOk4 N c a
  | .FPEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPAdd rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPSub rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPUMinus expr => EvalOk4 N c expr
  | .FPFMA rm e1 e2 e3 => EvalOk4 N c rm ∧ EvalOk4 N c e1 ∧ EvalOk4 N c e2 ∧ EvalOk4 N c e3
  | .FPMul rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPDiv rm lhs rhs => EvalOk4 N c rm ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPAbs expr => EvalOk4 N c expr
  | .FPMax lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPMin lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPRound rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .Sqrt rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPCast _ _ rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPFromBinary _ _ expr => EvalOk4 N c expr
  | .FPToBV _ _ rm expr => EvalOk4 N c rm ∧ EvalOk4 N c expr
  | .FPToReal expr => EvalOk4 N c expr
  | .FPLessThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPGreaterThan lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPLessEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPGreaterEquals lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FPIsZero expr => EvalOk4 N c expr
  | .FPIsInfinite expr => EvalOk4 N c expr
  | .FPIsNaN expr => EvalOk4 N c expr
  | .FPIsNegative expr => EvalOk4 N c expr
  | .FPIsPositive expr => EvalOk4 N c expr
  | .FPIsNormal expr => EvalOk4 N c expr
  | .FPIsSubnormal expr => EvalOk4 N c expr
  | .Tuple es => EvalOks4 N c es
  | .TupleSelect tuple _ => EvalOk4 N c tuple
  | .FiniteSet es _ => EvalOks4 N c es
  | .SetAdd set elem => EvalOk4 N c set ∧ EvalOk4 N c elem
  | .ElementOfSet elem set => EvalOk4 N c elem ∧ EvalOk4 N c set
  | .SubsetOf lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetIntersection lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetUnion lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .SetDifference lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  -- a bag of one element, which the reader reads of the type of the elements that the context
  -- gives (`bagElemTy`), is of that type
  | .FiniteBag ps t => EvalOkPairs4 N c ps ∧ (ps.length = 1 → bagElemTy c = t)
  | .BagAdd bag elem => EvalOk4 N c bag ∧ EvalOk4 N c elem
  | .MultiplicityInBag elem bag => EvalOk4 N c elem ∧ EvalOk4 N c bag
  | .BagIntersection lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BagUnion lhs rhs => NoChain N (.BagUnion lhs rhs) ∧ EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .BagDifference lhs rhs => EvalOk4 N c lhs ∧ EvalOk4 N c rhs
  | .FiniteMap ps d _ _ => EvalOkPairs4 N c ps ∧ EvalOk4 N c d
  | .MapApply map key => EvalOk4 N c map ∧ EvalOk4 N c key
  | .MapUpdated map key value => EvalOk4 N c map ∧ EvalOk4 N c key ∧ EvalOk4 N c value
  | .MapMerge mask map1 map2 => EvalOk4 N c mask ∧ EvalOk4 N c map1 ∧ EvalOk4 N c map2
  -- the reader reads a connective of propositions as one of propositions
  | .PropAnd es => Inox.Input.mkAnd (readBacks N c es) = .PropAnd (readBacks N c es) ∧ TruthOks4 N c es
  | .PropOr es => Inox.Input.mkOr (readBacks N c es) = .PropOr (readBacks N c es) ∧ TruthOks4 N c es
  | .PropImplies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .PropImplies (readBack N c a) (readBack N c b) ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  | .PropNot a => Inox.Input.mkNot (readBack N c a) = .PropNot (readBack N c a) ∧ TruthOk4 N c a
  | .PropEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .PropEquals (readBack N c a) (readBack N c b) ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  | .PropIf i a b => NoChain N (.PropIf i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .PropIf (readBack N c i) (readBack N c a) (readBack N c b) ∧
      TruthOk4 N c i ∧ TruthOk4 N c a ∧ TruthOk4 N c b
  -- the reader reads the condition as a proposition, which is the one that it is
  | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .PropAssume (readBack N c p) (readBack N c b) ∧ (TruthOk4 N c p ∧ BagTysOk N c p) ∧
      EvalOk4 N c b
  -- the reader reads an extensional equality as a Boolean one, which is the same where
  -- `value_eq` agrees with it (`ExtAgree`)
  | .ExtEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk4 N c a ∧ EvalOk4 N c b ∧
      (∀ A, ExtAgree A O P a b)
  | .ExtElementOfSet e t => EvalOk4 N c e ∧ EvalOk4 N c t ∧ (∀ A, ExtMemAgree A O P e t)
  | .ExtSubsetOf a b => EvalOk4 N c a ∧ EvalOk4 N c b ∧ (∀ A, ExtSubAgree A O P a b)

def EvalOks4 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => EvalOk4 N c e ∧ EvalOks4 N c es

def EvalOkPairs4 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => EvalOk4 N c a ∧ EvalOk4 N c b ∧ EvalOkPairs4 N c ps
def TruthOks4 (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => TruthOk4 N c e ∧ TruthOks4 N c es
end
end

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}
  {Gq : List Param → Prop}

mutual
/-- An expression that meets the conditions is translated into its read-back form. -/
theorem trR_readBack (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p)) :
    ∀ (e : Expr), EvalOk4 As' O P P' Gq N c e → TrR R As As' O P P' e (readBack N c e)
  | .Assume p b, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_Assume (trR_readBack N c hN hP hRB hQa p h.2.1) (trR_readBack N c hN hP hRB hQa b h.2.2)
  | .Variable _, _ => by simp only [readBack]; trR_lit
  | .Let _ value body, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Let (trR_readBack N c hN hP hRB hQa value h.1) (trR_readBack N c hN hP hRB hQa body h.2)
  | .Application f as, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Application (trR_readBack N c hN hP hRB hQa f h.1) (trRs_readBacks N c hN hP hRB hQa as h.2)
  | .Lambda ps b, h => by
    simp only [EvalOk4] at h
    have hfv := fun x => fv_readBack N c x (.Lambda ps b) (by simpa only [BagTysOk] using h.2)
    simp only [readBack] at hfv ⊢
    exact trR_of_sim fun _ => rcong_Lambda ps (hRB _ h.1) hfv
  | .Forall ps b, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ (by simpa only [BagTysOk] using h.1))
  | .UninterpretedCall f tps as, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_UninterpretedCall (trRs_readBacks N c hN hP hRB hQa as h)
  | .Error , _ => by simp only [readBack]; trR_lit
  | .FunctionInvocation f tps as, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FunctionInvocation (trRs_readBacks N c hN hP hRB hQa as h)
  | .IfExpr i a b, h => by
    simp only [EvalOk4] at h
    have e : readBack N c (.IfExpr i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    exact rtcong_IfExpr (trR_readBack N c hN hP hRB hQa i h.2.2.1) (trR_readBack N c hN hP hRB hQa a h.2.2.2.1)
      (trR_readBack N c hN hP hRB hQa b h.2.2.2.2)
  | .CharLiteral _, _ => by simp only [readBack]; trR_lit
  | .BVLiteral s w x, _ => by
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact TrR.ref (by trR_lit) ref_unsigned_lit
    · simp only [readBack, ite_true]; trR_lit
  | .IntegerLiteral i, _ => by
    by_cases hi : 0 ≤ i
    · simp only [readBack, hi, ite_true]; trR_lit
    · simp only [readBack, hi, ite_false]; exact TrR.ref (by trR_lit) ref_neg_lit
  | .FractionLiteral _ _, _ => by simp only [readBack]; trR_lit
  | .FPLiteral _ _ _, _ => by simp only [readBack]; trR_lit
  | .BooleanLiteral _, _ => by simp only [readBack]; trR_lit
  | .StringLiteral cs, _ => by simp only [readBack]; trR_lit
  | .UnitLiteral , _ => by simp only [readBack]; trR_lit
  | .RoundNearestTiesToEven , _ => by simp only [readBack]; trR_lit
  | .RoundNearestTiesToAway , _ => by simp only [readBack]; trR_lit
  | .RoundTowardPositive , _ => by simp only [readBack]; trR_lit
  | .RoundTowardNegative , _ => by simp only [readBack]; trR_lit
  | .RoundTowardZero , _ => by simp only [readBack]; trR_lit
  | .ADT f tps as, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_ADT (trRs_readBacks N c hN hP hRB hQa as h)
  | .IsConstructor expr _, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_IsConstructor (trR_readBack N c hN hP hRB hQa expr h)
  | .ADTSelector adt _, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_ADTSelector hP (trR_readBack N c hN hP hRB hQa adt h)
  | .Equals a b, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_Equals hN (trR_readBack N c hN hP hRB hQa a h.2.1) (trR_readBack N c hN hP hRB hQa b h.2.2)
  | .And es, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_And (trRs_readBacks N c hN hP hRB hQa es h.2)
  | .Or es, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_Or (trRs_readBacks N c hN hP hRB hQa es h.2)
  | .Implies a b, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_Implies (trR_readBack N c hN hP hRB hQa a h.2.1) (trR_readBack N c hN hP hRB hQa b h.2.2)
  | .Not a, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_Not (trR_readBack N c hN hP hRB hQa a h.2)
  | .StringConcat lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_StringConcat (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .SubString expr start end_, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SubString (trR_readBack N c hN hP hRB hQa expr h.1) (trR_readBack N c hN hP hRB hQa start h.2.1) (trR_readBack N c hN hP hRB hQa end_ h.2.2)
  | .StringLength expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_StringLength (trR_readBack N c hN hP hRB hQa expr h)
  | .Plus a b, h => by
    simp only [EvalOk4] at h
    have ha := trR_readBack N c hN hP hRB hQa a h.1
    have hb := trR_readBack N c hN hP hRB hQa b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), plusNest (if q then plusSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact plusNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then plusSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact plusSpine_ne_nil x
      refine TrR.ref (rtcong_Plus ?_ ?_) (ref_plusNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact rtcong_Plus ha hb
  | .Minus lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Minus (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .UMinus expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_UMinus (trR_readBack N c hN hP hRB hQa expr h)
  | .Times a b, h => by
    simp only [EvalOk4] at h
    have ha := trR_readBack N c hN hP hRB hQa a h.1
    have hb := trR_readBack N c hN hP hRB hQa b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), timesNest (if q then timesSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact timesNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then timesSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact timesSpine_ne_nil x
      refine TrR.ref (rtcong_Times ?_ ?_) (ref_timesNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact rtcong_Times ha hb
  | .Division lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Division (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .Remainder a b, h => by
    simp only [EvalOk4] at h
    have ha := trR_readBack N c hN hP hRB hQa a h.1
    have hb := trR_readBack N c hN hP hRB hQa b h.2.1
    simp only [readBack]
    split
    · next e => exact TrR.ref (rtcong_Remainder ha hb) (ref_rem_mod (h.2.2 e) ref_refl ref_refl)
    · exact rtcong_Remainder ha hb
  | .Modulo a b, h => by
    simp only [EvalOk4] at h
    have ha := trR_readBack N c hN hP hRB hQa a h.1
    have hb := trR_readBack N c hN hP hRB hQa b h.2.1
    simp only [readBack]
    split
    · next w e => exact TrR.ref (rtcong_Modulo ha hb) (ref_mod_rem (h.2.2 w e) ref_refl ref_refl)
    · exact rtcong_Modulo ha hb
  | .LessThan lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_LessThan (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .GreaterThan lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_GreaterThan (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .LessEquals lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_LessEquals (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .GreaterEquals lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_GreaterEquals (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVNot expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVNot (trR_readBack N c hN hP hRB hQa expr h)
  | .BVAnd lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVAnd (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVOr lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVOr (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVXor lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVXor (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVShiftLeft lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVShiftLeft (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVAShiftRight lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVAShiftRight (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVLShiftRight lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVLShiftRight (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BVNarrowingCast expr _, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVNarrowingCast (trR_readBack N c hN hP hRB hQa expr h)
  | .BVWideningCast expr _, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVWideningCast (trR_readBack N c hN hP hRB hQa expr h)
  | .BVUnsignedToSigned expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVUnsignedToSigned (trR_readBack N c hN hP hRB hQa expr h)
  | .BVSignedToUnsigned expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVSignedToUnsigned (trR_readBack N c hN hP hRB hQa expr h)
  | .BVToInt expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BVToInt (trR_readBack N c hN hP hRB hQa expr h)
  | .IntToBV w s a, h => by
    simp only [EvalOk4] at h
    have ha := trR_readBack N c hN hP hRB hQa a h
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact TrR.ref (rtcong_IntToBV ha) (ref_unsigned_intToBV ref_refl)
    · simp only [readBack, ite_true]; exact rtcong_IntToBV ha
  | .FPEquals lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPEquals (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPAdd rm lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPAdd (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa lhs h.2.1) (trR_readBack N c hN hP hRB hQa rhs h.2.2)
  | .FPSub rm lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPSub (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa lhs h.2.1) (trR_readBack N c hN hP hRB hQa rhs h.2.2)
  | .FPUMinus expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPUMinus (trR_readBack N c hN hP hRB hQa expr h)
  | .FPFMA rm e1 e2 e3, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPFMA (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa e1 h.2.1) (trR_readBack N c hN hP hRB hQa e2 h.2.2.1) (trR_readBack N c hN hP hRB hQa e3 h.2.2.2)
  | .FPMul rm lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPMul (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa lhs h.2.1) (trR_readBack N c hN hP hRB hQa rhs h.2.2)
  | .FPDiv rm lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPDiv (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa lhs h.2.1) (trR_readBack N c hN hP hRB hQa rhs h.2.2)
  | .FPAbs expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPAbs (trR_readBack N c hN hP hRB hQa expr h)
  | .FPMax lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPMax (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPMin lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPMin (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPRound rm expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPRound (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa expr h.2)
  | .Sqrt rm expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Sqrt (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa expr h.2)
  | .FPCast _ _ rm expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPCast (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa expr h.2)
  | .FPFromBinary _ _ expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPFromBinary (trR_readBack N c hN hP hRB hQa expr h)
  | .FPToBV _ _ rm expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPToBV (trR_readBack N c hN hP hRB hQa rm h.1) (trR_readBack N c hN hP hRB hQa expr h.2)
  | .FPToReal expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPToReal (trR_readBack N c hN hP hRB hQa expr h)
  | .FPLessThan lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPLessThan (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPGreaterThan lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPGreaterThan (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPLessEquals lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPLessEquals (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPGreaterEquals lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPGreaterEquals (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FPIsZero expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsZero (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsInfinite expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsInfinite (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsNaN expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsNaN (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsNegative expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsNegative (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsPositive expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsPositive (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsNormal expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsNormal (trR_readBack N c hN hP hRB hQa expr h)
  | .FPIsSubnormal expr, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_FPIsSubnormal (trR_readBack N c hN hP hRB hQa expr h)
  | .Tuple es, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_Tuple (trRs_readBacks N c hN hP hRB hQa es h)
  | .TupleSelect tuple _, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_TupleSelect (trR_readBack N c hN hP hRB hQa tuple h)
  | .FiniteSet es t, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact TrR.ref (rtcong_FiniteSet hN (trRs_readBacks N c hN hP hRB hQa es h)) (ref_finiteSet refs_refl)
  | .SetAdd set elem, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SetAdd hN (trR_readBack N c hN hP hRB hQa set h.1) (trR_readBack N c hN hP hRB hQa elem h.2)
  | .ElementOfSet elem set, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_ElementOfSet hN (trR_readBack N c hN hP hRB hQa elem h.1) (trR_readBack N c hN hP hRB hQa set h.2)
  | .SubsetOf lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SubsetOf hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .SetIntersection lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SetIntersection hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .SetUnion lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SetUnion hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .SetDifference lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_SetDifference hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FiniteBag ps t, h => by
    simp only [EvalOk4] at h
    have hp := trRPairs_readBackPairs N c hN hP hRB hQa ps h.1
    have hl := readBackPairs_length N c ps
    rcases hq : readBackPairs N c ps with _ | ⟨p, _ | ⟨p2, qs⟩⟩
    · simp only [readBack, hq]; rw [hq] at hp; exact rtcong_FiniteBag hN hp
    · have h1 : ps.length = 1 := by rw [← hl, hq]; rfl
      simp only [readBack, hq]
      rw [hq] at hp
      rw [h.2 h1]
      exact rtcong_FiniteBag hN hp
    · simp only [readBack, hq]; rw [hq] at hp; exact rtcong_FiniteBag hN hp
  | .BagAdd bag elem, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BagAdd hN (trR_readBack N c hN hP hRB hQa bag h.1) (trR_readBack N c hN hP hRB hQa elem h.2)
  | .MultiplicityInBag elem bag, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_MultiplicityInBag hN (trR_readBack N c hN hP hRB hQa elem h.1) (trR_readBack N c hN hP hRB hQa bag h.2)
  | .BagIntersection lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BagIntersection hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .BagUnion lhs rhs, h => by
    simp only [EvalOk4] at h
    have e : readBack N c (.BagUnion lhs rhs) = .BagUnion (readBack N c lhs) (readBack N c rhs) :=
      flatBag_of_noChain _ h.1
    rw [e]
    exact rtcong_BagUnion hN (trR_readBack N c hN hP hRB hQa lhs h.2.1) (trR_readBack N c hN hP hRB hQa rhs h.2.2)
  | .BagDifference lhs rhs, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_BagDifference hN (trR_readBack N c hN hP hRB hQa lhs h.1) (trR_readBack N c hN hP hRB hQa rhs h.2)
  | .FiniteMap ps d k v, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact TrR.ref (rtcong_FiniteMap hN (trRPairs_readBackPairs N c hN hP hRB hQa ps h.1) (trR_readBack N c hN hP hRB hQa d h.2))
      (ref_finiteMap refPairs_refl ref_refl)
  | .MapApply map key, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_MapApply hN (trR_readBack N c hN hP hRB hQa map h.1) (trR_readBack N c hN hP hRB hQa key h.2)
  | .MapUpdated map key value, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_MapUpdated hN (trR_readBack N c hN hP hRB hQa map h.1) (trR_readBack N c hN hP hRB hQa key h.2.1) (trR_readBack N c hN hP hRB hQa value h.2.2)
  | .MapMerge mask map1 map2, h => by
    simp only [EvalOk4] at h
    simp only [readBack]
    exact rtcong_MapMerge hN (trR_readBack N c hN hP hRB hQa mask h.1) (trR_readBack N c hN hP hRB hQa map1 h.2.1) (trR_readBack N c hN hP hRB hQa map2 h.2.2)
  | .PropAnd es, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropOr es, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropImplies a b, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropNot a, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropEquals a b, h => by
    have h0 := h
    simp only [EvalOk4] at h
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [readBack, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropIf i a b, h => by
    have h0 := h
    simp only [EvalOk4] at h
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ (by simp only [BagTysOk] at h; exact h.1.1)
    exact trR_of_sim fun _ => rcong_propForm trivial (by simp only [e, h.2.1, PropForm]) (hRB _ h0)
      (fun x => fv_readBack N c x _ h.1)
  | .PropAssume p b, h => by
    simp only [EvalOk4] at h
    simp only [readBack, h.1]
    exact rtcong_PropAssume (hQa _ h.2.1.1 h.2.1.2) (trR_readBack N c hN hP hRB hQa b h.2.2)
  | .ExtEquals _ _, h => by simp only [EvalOk4] at h
  | .ExtElementOfSet _ _, h => by simp only [EvalOk4] at h
  | .ExtSubsetOf _ _, h => by simp only [EvalOk4] at h

theorem trRs_readBacks (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p)) :
    ∀ (es : List Expr), EvalOks4 As' O P P' Gq N c es → Trs (TrR R As As' O P P') es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [EvalOks4] at h
    simp only [readBacks]
    exact .cons (trR_readBack N c hN hP hRB hQa e h.1) (trRs_readBacks N c hN hP hRB hQa es h.2)

theorem trRPairs_readBackPairs (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p)) :
    ∀ (ps : List ExprPair), EvalOkPairs4 As' O P P' Gq N c ps →
      TrPairs (TrR R As As' O P P') ps (readBackPairs N c ps)
  | [], _ => by simp only [readBackPairs]; exact .nil
  | .ExprPair a b :: ps, h => by
    simp only [EvalOkPairs4] at h
    simp only [readBackPairs]
    exact .cons (trR_readBack N c hN hP hRB hQa a h.1) (trR_readBack N c hN hP hRB hQa b h.2.1)
      (trRPairs_readBackPairs N c hN hP hRB hQa ps h.2.2)
end

end
end Inox.InputNorm
