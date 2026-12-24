/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
public import Batteries.Data.List.Basic
import all Inox.Semantics

@[expose] public section

/-!
# Typing at types with their type parameters replaced

A type whose type parameters are bound in its environment, and the type where these are replaced
by the types they stand for (`dsubst`, which also replaces them in refinements, dependent types and
the expressions these contain), match up to instantiation exactly as the type matches itself
(`pair_dsubst`), where the bound types read no variables (`ERc`). A typing at the one and the
typing at the other are then equivalent questions, which an oracle whose typing is well-founded
answers alike (`has_type_dsubst`).
-/

namespace Inox.TypeSubst

open Inox.Semantics Inox.Equivalent Inox.QEquiv Inox.Classes

/-! ## Substitutions of types for type parameters, everywhere -/

mutual
/-- The type with the type parameters that `σ` binds replaced by their types, including in
refinements and dependent types. -/
def dsubst (σ : Id → Option Ty) : Ty → Ty
  | .TypeParameter x => match σ x with
    | some u => u
    | none => .TypeParameter x
  | .TupleType ts => .TupleType (dsubsts σ ts)
  | .SetType u => .SetType (dsubst σ u)
  | .BagType u => .BagType (dsubst σ u)
  | .MapType u w => .MapType (dsubst σ u) (dsubst σ w)
  | .FunctionType ts u => .FunctionType (dsubsts σ ts) (dsubst σ u)
  | .ADTType s ts => .ADTType s (dsubsts σ ts)
  | .RefinementType x b p => .RefinementType x (dsubst σ b) (esubst σ p)
  | .PiType ps u => .PiType (psubst σ ps) (dsubst σ u)
  | .SigmaType ps u => .SigmaType (psubst σ ps) (dsubst σ u)
  | .IntegerType => .IntegerType
  | .BooleanType => .BooleanType
  | .UnitType => .UnitType
  | .CharType => .CharType
  | .RealType => .RealType
  | .StringType => .StringType
  | .BVType s w => .BVType s w
  | .FPType e s => .FPType e s
  | .RoundingModeType => .RoundingModeType
  | .PropType => .PropType
/-- `dsubst` of each type. -/
def dsubsts (σ : Id → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => dsubst σ t :: dsubsts σ ts
/-- `dsubst` of the type of each parameter. -/
def psubst (σ : Id → Option Ty) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (dsubst σ t) :: psubst σ ps
/-- `dsubst` of the types in each pair of expressions. -/
def epsubst (σ : Id → Option Ty) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (esubst σ a) (esubst σ b) :: epsubst σ es
/-- `esubst` of each expression. -/
def esubsts (σ : Id → Option Ty) : List Expr → List Expr
  | [] => []
  | e :: es => esubst σ e :: esubsts σ es
/-- The expression with the type parameters that `σ` binds replaced by their types in each of
the types it contains. -/
def esubst (σ : Id → Option Ty) : Expr → Expr
  | .Assume x0 x1 => .Assume (esubst σ x0) (esubst σ x1)
  | .Variable x0 => .Variable x0
  | .Let x0 x1 x2 => .Let x0 (esubst σ x1) (esubst σ x2)
  | .Application x0 x1 => .Application (esubst σ x0) (esubsts σ x1)
  | .Lambda x0 x1 => .Lambda (psubst σ x0) (esubst σ x1)
  | .Forall x0 x1 => .Forall (psubst σ x0) (esubst σ x1)
  | .UninterpretedCall x0 x1 x2 => .UninterpretedCall x0 (dsubsts σ x1) (esubsts σ x2)
  | .Error => .Error
  | .FunctionInvocation x0 x1 x2 => .FunctionInvocation x0 (dsubsts σ x1) (esubsts σ x2)
  | .IfExpr x0 x1 x2 => .IfExpr (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .CharLiteral x0 => .CharLiteral x0
  | .BVLiteral x0 x1 x2 => .BVLiteral x0 x1 x2
  | .IntegerLiteral x0 => .IntegerLiteral x0
  | .FractionLiteral x0 x1 => .FractionLiteral x0 x1
  | .FPLiteral x0 x1 x2 => .FPLiteral x0 x1 x2
  | .BooleanLiteral x0 => .BooleanLiteral x0
  | .StringLiteral x0 => .StringLiteral x0
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT x0 x1 x2 => .ADT x0 (dsubsts σ x1) (esubsts σ x2)
  | .IsConstructor x0 x1 => .IsConstructor (esubst σ x0) x1
  | .ADTSelector x0 x1 => .ADTSelector (esubst σ x0) x1
  | .Equals x0 x1 => .Equals (esubst σ x0) (esubst σ x1)
  | .And x0 => .And (esubsts σ x0)
  | .Or x0 => .Or (esubsts σ x0)
  | .Implies x0 x1 => .Implies (esubst σ x0) (esubst σ x1)
  | .Not x0 => .Not (esubst σ x0)
  | .StringConcat x0 x1 => .StringConcat (esubst σ x0) (esubst σ x1)
  | .SubString x0 x1 x2 => .SubString (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .StringLength x0 => .StringLength (esubst σ x0)
  | .Plus x0 x1 => .Plus (esubst σ x0) (esubst σ x1)
  | .Minus x0 x1 => .Minus (esubst σ x0) (esubst σ x1)
  | .UMinus x0 => .UMinus (esubst σ x0)
  | .Times x0 x1 => .Times (esubst σ x0) (esubst σ x1)
  | .Division x0 x1 => .Division (esubst σ x0) (esubst σ x1)
  | .Remainder x0 x1 => .Remainder (esubst σ x0) (esubst σ x1)
  | .Modulo x0 x1 => .Modulo (esubst σ x0) (esubst σ x1)
  | .LessThan x0 x1 => .LessThan (esubst σ x0) (esubst σ x1)
  | .GreaterThan x0 x1 => .GreaterThan (esubst σ x0) (esubst σ x1)
  | .LessEquals x0 x1 => .LessEquals (esubst σ x0) (esubst σ x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (esubst σ x0) (esubst σ x1)
  | .BVNot x0 => .BVNot (esubst σ x0)
  | .BVAnd x0 x1 => .BVAnd (esubst σ x0) (esubst σ x1)
  | .BVOr x0 x1 => .BVOr (esubst σ x0) (esubst σ x1)
  | .BVXor x0 x1 => .BVXor (esubst σ x0) (esubst σ x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (esubst σ x0) (esubst σ x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (esubst σ x0) (esubst σ x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (esubst σ x0) (esubst σ x1)
  | .BVNarrowingCast x0 x1 => .BVNarrowingCast (esubst σ x0) x1
  | .BVWideningCast x0 x1 => .BVWideningCast (esubst σ x0) x1
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (esubst σ x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (esubst σ x0)
  | .BVToInt x0 => .BVToInt (esubst σ x0)
  | .IntToBV x0 x1 x2 => .IntToBV x0 x1 (esubst σ x2)
  | .FPEquals x0 x1 => .FPEquals (esubst σ x0) (esubst σ x1)
  | .FPAdd x0 x1 x2 => .FPAdd (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .FPSub x0 x1 x2 => .FPSub (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .FPUMinus x0 => .FPUMinus (esubst σ x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (esubst σ x0) (esubst σ x1) (esubst σ x2) (esubst σ x3)
  | .FPMul x0 x1 x2 => .FPMul (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .FPDiv x0 x1 x2 => .FPDiv (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .FPAbs x0 => .FPAbs (esubst σ x0)
  | .FPMax x0 x1 => .FPMax (esubst σ x0) (esubst σ x1)
  | .FPMin x0 x1 => .FPMin (esubst σ x0) (esubst σ x1)
  | .FPRound x0 x1 => .FPRound (esubst σ x0) (esubst σ x1)
  | .Sqrt x0 x1 => .Sqrt (esubst σ x0) (esubst σ x1)
  | .FPCast x0 x1 x2 x3 => .FPCast x0 x1 (esubst σ x2) (esubst σ x3)
  | .FPFromBinary x0 x1 x2 => .FPFromBinary x0 x1 (esubst σ x2)
  | .FPToBV x0 x1 x2 x3 => .FPToBV x0 x1 (esubst σ x2) (esubst σ x3)
  | .FPToReal x0 => .FPToReal (esubst σ x0)
  | .FPLessThan x0 x1 => .FPLessThan (esubst σ x0) (esubst σ x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (esubst σ x0) (esubst σ x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (esubst σ x0) (esubst σ x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (esubst σ x0) (esubst σ x1)
  | .FPIsZero x0 => .FPIsZero (esubst σ x0)
  | .FPIsInfinite x0 => .FPIsInfinite (esubst σ x0)
  | .FPIsNaN x0 => .FPIsNaN (esubst σ x0)
  | .FPIsNegative x0 => .FPIsNegative (esubst σ x0)
  | .FPIsPositive x0 => .FPIsPositive (esubst σ x0)
  | .FPIsNormal x0 => .FPIsNormal (esubst σ x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (esubst σ x0)
  | .Tuple x0 => .Tuple (esubsts σ x0)
  | .TupleSelect x0 x1 => .TupleSelect (esubst σ x0) x1
  | .FiniteSet x0 x1 => .FiniteSet (esubsts σ x0) (dsubst σ x1)
  | .SetAdd x0 x1 => .SetAdd (esubst σ x0) (esubst σ x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (esubst σ x0) (esubst σ x1)
  | .SubsetOf x0 x1 => .SubsetOf (esubst σ x0) (esubst σ x1)
  | .SetIntersection x0 x1 => .SetIntersection (esubst σ x0) (esubst σ x1)
  | .SetUnion x0 x1 => .SetUnion (esubst σ x0) (esubst σ x1)
  | .SetDifference x0 x1 => .SetDifference (esubst σ x0) (esubst σ x1)
  | .FiniteBag x0 x1 => .FiniteBag (epsubst σ x0) (dsubst σ x1)
  | .BagAdd x0 x1 => .BagAdd (esubst σ x0) (esubst σ x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (esubst σ x0) (esubst σ x1)
  | .BagIntersection x0 x1 => .BagIntersection (esubst σ x0) (esubst σ x1)
  | .BagUnion x0 x1 => .BagUnion (esubst σ x0) (esubst σ x1)
  | .BagDifference x0 x1 => .BagDifference (esubst σ x0) (esubst σ x1)
  | .FiniteMap x0 x1 x2 x3 => .FiniteMap (epsubst σ x0) (esubst σ x1) (dsubst σ x2) (dsubst σ x3)
  | .MapApply x0 x1 => .MapApply (esubst σ x0) (esubst σ x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .MapMerge x0 x1 x2 => .MapMerge (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .PropAnd x0 => .PropAnd (esubsts σ x0)
  | .PropOr x0 => .PropOr (esubsts σ x0)
  | .PropImplies x0 x1 => .PropImplies (esubst σ x0) (esubst σ x1)
  | .PropNot x0 => .PropNot (esubst σ x0)
  | .PropEquals x0 x1 => .PropEquals (esubst σ x0) (esubst σ x1)
  | .PropIf x0 x1 x2 => .PropIf (esubst σ x0) (esubst σ x1) (esubst σ x2)
  | .PropAssume x0 x1 => .PropAssume (esubst σ x0) (esubst σ x1)
  | .ExtEquals x0 x1 => .ExtEquals (esubst σ x0) (esubst σ x1)
  | .ExtElementOfSet x0 x1 => .ExtElementOfSet (esubst σ x0) (esubst σ x1)
  | .ExtSubsetOf x0 x1 => .ExtSubsetOf (esubst σ x0) (esubst σ x1)
end

/-- No type parameter bound. -/
def noS : Id → Option Ty := fun _ => none

mutual
theorem dsubst_noS : ∀ t : Ty, dsubst noS t = t
  | .TypeParameter x => by simp [dsubst, noS]
  | .TupleType ts => by simp only [dsubst, dsubsts_noS ts]
  | .SetType u => by simp only [dsubst, dsubst_noS u]
  | .BagType u => by simp only [dsubst, dsubst_noS u]
  | .MapType u w => by simp only [dsubst, dsubst_noS u, dsubst_noS w]
  | .FunctionType ts u => by simp only [dsubst, dsubsts_noS ts, dsubst_noS u]
  | .ADTType s ts => by simp only [dsubst, dsubsts_noS ts]
  | .RefinementType x b p => by simp only [dsubst, dsubst_noS b, esubst_noS p]
  | .PiType ps u => by simp only [dsubst, psubst_noS ps, dsubst_noS u]
  | .SigmaType ps u => by simp only [dsubst, psubst_noS ps, dsubst_noS u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by simp only [dsubst]
theorem dsubsts_noS : ∀ ts : List Ty, dsubsts noS ts = ts
  | [] => rfl
  | t :: ts => by simp only [dsubsts, dsubst_noS t, dsubsts_noS ts]
theorem psubst_noS : ∀ ps : List Param, psubst noS ps = ps
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, dsubst_noS t, psubst_noS ps]
theorem epsubst_noS : ∀ es : List ExprPair, epsubst noS es = es
  | [] => rfl
  | .ExprPair a b :: es => by simp only [epsubst, esubst_noS a, esubst_noS b, epsubst_noS es]
theorem esubsts_noS : ∀ es : List Expr, esubsts noS es = es
  | [] => rfl
  | e :: es => by simp only [esubsts, esubst_noS e, esubsts_noS es]
theorem esubst_noS : ∀ e : Expr, esubst noS e = e
  | .Assume x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Variable x0 => by simp only [esubst]
  | .Let x0 x1 x2 => by simp only [esubst, esubst_noS x1, esubst_noS x2]
  | .Application x0 x1 => by simp only [esubst, esubst_noS x0, esubsts_noS x1]
  | .Lambda x0 x1 => by simp only [esubst, psubst_noS x0, esubst_noS x1]
  | .Forall x0 x1 => by simp only [esubst, psubst_noS x0, esubst_noS x1]
  | .UninterpretedCall x0 x1 x2 => by simp only [esubst, dsubsts_noS x1, esubsts_noS x2]
  | .Error => by simp only [esubst]
  | .FunctionInvocation x0 x1 x2 => by simp only [esubst, dsubsts_noS x1, esubsts_noS x2]
  | .IfExpr x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .CharLiteral x0 => by simp only [esubst]
  | .BVLiteral x0 x1 x2 => by simp only [esubst]
  | .IntegerLiteral x0 => by simp only [esubst]
  | .FractionLiteral x0 x1 => by simp only [esubst]
  | .FPLiteral x0 x1 x2 => by simp only [esubst]
  | .BooleanLiteral x0 => by simp only [esubst]
  | .StringLiteral x0 => by simp only [esubst]
  | .UnitLiteral => by simp only [esubst]
  | .RoundNearestTiesToEven => by simp only [esubst]
  | .RoundNearestTiesToAway => by simp only [esubst]
  | .RoundTowardPositive => by simp only [esubst]
  | .RoundTowardNegative => by simp only [esubst]
  | .RoundTowardZero => by simp only [esubst]
  | .ADT x0 x1 x2 => by simp only [esubst, dsubsts_noS x1, esubsts_noS x2]
  | .IsConstructor x0 x1 => by simp only [esubst, esubst_noS x0]
  | .ADTSelector x0 x1 => by simp only [esubst, esubst_noS x0]
  | .Equals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .And x0 => by simp only [esubst, esubsts_noS x0]
  | .Or x0 => by simp only [esubst, esubsts_noS x0]
  | .Implies x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Not x0 => by simp only [esubst, esubst_noS x0]
  | .StringConcat x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .SubString x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .StringLength x0 => by simp only [esubst, esubst_noS x0]
  | .Plus x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Minus x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .UMinus x0 => by simp only [esubst, esubst_noS x0]
  | .Times x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Division x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Remainder x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Modulo x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .LessThan x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .GreaterThan x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .LessEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .GreaterEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVNot x0 => by simp only [esubst, esubst_noS x0]
  | .BVAnd x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVOr x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVXor x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVShiftLeft x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVAShiftRight x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVLShiftRight x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BVNarrowingCast x0 x1 => by simp only [esubst, esubst_noS x0]
  | .BVWideningCast x0 x1 => by simp only [esubst, esubst_noS x0]
  | .BVUnsignedToSigned x0 => by simp only [esubst, esubst_noS x0]
  | .BVSignedToUnsigned x0 => by simp only [esubst, esubst_noS x0]
  | .BVToInt x0 => by simp only [esubst, esubst_noS x0]
  | .IntToBV x0 x1 x2 => by simp only [esubst, esubst_noS x2]
  | .FPEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPAdd x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .FPSub x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .FPUMinus x0 => by simp only [esubst, esubst_noS x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2, esubst_noS x3]
  | .FPMul x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .FPDiv x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .FPAbs x0 => by simp only [esubst, esubst_noS x0]
  | .FPMax x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPMin x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPRound x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .Sqrt x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPCast x0 x1 x2 x3 => by simp only [esubst, esubst_noS x2, esubst_noS x3]
  | .FPFromBinary x0 x1 x2 => by simp only [esubst, esubst_noS x2]
  | .FPToBV x0 x1 x2 x3 => by simp only [esubst, esubst_noS x2, esubst_noS x3]
  | .FPToReal x0 => by simp only [esubst, esubst_noS x0]
  | .FPLessThan x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPGreaterThan x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPLessEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPGreaterEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FPIsZero x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsInfinite x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsNaN x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsNegative x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsPositive x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsNormal x0 => by simp only [esubst, esubst_noS x0]
  | .FPIsSubnormal x0 => by simp only [esubst, esubst_noS x0]
  | .Tuple x0 => by simp only [esubst, esubsts_noS x0]
  | .TupleSelect x0 x1 => by simp only [esubst, esubst_noS x0]
  | .FiniteSet x0 x1 => by simp only [esubst, esubsts_noS x0, dsubst_noS x1]
  | .SetAdd x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .ElementOfSet x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .SubsetOf x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .SetIntersection x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .SetUnion x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .SetDifference x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FiniteBag x0 x1 => by simp only [esubst, epsubst_noS x0, dsubst_noS x1]
  | .BagAdd x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .MultiplicityInBag x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BagIntersection x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BagUnion x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .BagDifference x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .FiniteMap x0 x1 x2 x3 => by simp only [esubst, epsubst_noS x0, esubst_noS x1, dsubst_noS x2, dsubst_noS x3]
  | .MapApply x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .MapUpdated x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .MapMerge x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .PropAnd x0 => by simp only [esubst, esubsts_noS x0]
  | .PropOr x0 => by simp only [esubst, esubsts_noS x0]
  | .PropImplies x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .PropNot x0 => by simp only [esubst, esubst_noS x0]
  | .PropEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .PropIf x0 x1 x2 => by simp only [esubst, esubst_noS x0, esubst_noS x1, esubst_noS x2]
  | .PropAssume x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .ExtEquals x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .ExtElementOfSet x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
  | .ExtSubsetOf x0 x1 => by simp only [esubst, esubst_noS x0, esubst_noS x1]
end

/-! ## A substituted type matches as the type matches itself -/

theorem dsubst_not_tp {σ : Id → Option Ty} {t : Ty} (ht : ∀ x, t ≠ .TypeParameter x) :
    ∀ y, dsubst σ t ≠ .TypeParameter y := by
  cases t <;> first | exact absurd rfl (ht _) | simp [dsubst]

theorem bind_pairs_psubst (σ : Id → Option Ty) : ∀ (ps : List Param) (rho : List IdPair),
    bind_pairs ps (psubst σ ps) rho = bind_pairs ps ps rho
  | [], rho => by simp [bind_pairs]
  | .Param x t :: ps, rho => by simp only [psubst, bind_pairs, bind_pairs_psubst σ ps rho]

theorem bind_pairs_seq_psubst (σ : Id → Option Ty) : ∀ (ps : List Param) (rho : List IdPair),
    bind_pairs_seq ps (psubst σ ps) rho = bind_pairs_seq ps ps rho
  | [], rho => by simp [bind_pairs_seq]
  | .Param x t :: ps, rho => by simp only [psubst, bind_pairs_seq]; exact bind_pairs_seq_psubst σ ps _

section
variable {σ : Id → Option Ty} {tys1 tys2 : List TypeBinding}

theorem sub_exprs : ∀ (es : List Expr) (rho : List IdPair),
    (∀ e ∈ es, ∀ rho, pair_expr tys1 tys2 rho e (esubst σ e) = pair_expr tys1 tys1 rho e e) →
    pair_exprs tys1 tys2 rho es (esubsts σ es) = pair_exprs tys1 tys1 rho es es
  | [], _, _ => by simp only [esubsts, pair_exprs]
  | e :: es, rho, h => by
    simp only [esubsts, pair_exprs]
    rw [h e List.mem_cons_self rho, sub_exprs es rho fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem sub_types : ∀ (ts : List Ty) (rho : List IdPair),
    (∀ t ∈ ts, ∀ rho, pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) →
    pair_types tys1 tys2 rho ts (dsubsts σ ts) = pair_types tys1 tys1 rho ts ts
  | [], _, _ => by simp only [dsubsts, pair_types]
  | t :: ts, rho, h => by
    simp only [dsubsts, pair_types]
    rw [h t List.mem_cons_self rho, sub_types ts rho fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem sub_params : ∀ (ps : List Param) (rho : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho,
      pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) →
    pair_params tys1 tys2 rho ps (psubst σ ps) = pair_params tys1 tys1 rho ps ps
  | [], _, _ => by simp only [psubst, pair_params]
  | .Param x t :: ps, rho, h => by
    simp only [psubst, pair_params]
    rw [h x t List.mem_cons_self rho,
      sub_params ps _ fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem sub_entries : ∀ (es : List ExprPair) (rho : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho, pair_expr tys1 tys2 rho a (esubst σ a) = pair_expr tys1 tys1 rho a a) ∧
      (∀ rho, pair_expr tys1 tys2 rho b (esubst σ b) = pair_expr tys1 tys1 rho b b)) →
    pair_entries tys1 tys2 rho es (epsubst σ es) = pair_entries tys1 tys1 rho es es
  | [], _, _ => by simp only [epsubst, pair_entries]
  | .ExprPair a b :: es, rho, h => by
    simp only [epsubst, pair_entries]
    have h1 := h a b List.mem_cons_self
    rw [h1.1 rho, h1.2 rho, sub_entries es rho fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

/-- Each type parameter, replaced by what `σ` gives it, matches as it matches itself. -/
def TSub (σ : Id → Option Ty) (tys1 tys2 : List TypeBinding) : Prop :=
  ∀ x, pair_type tys1 tys2 [] (.TypeParameter x) (dsubst σ (.TypeParameter x)) =
    pair_type tys1 tys1 [] (.TypeParameter x) (.TypeParameter x)

theorem join_congr {a a' b b' : Option (List IdPair)} (h1 : a = a') (h2 : b = b') :
    join_pairs a b = join_pairs a' b' := by rw [h1, h2]

set_option hygiene false in
/-- One step of `sub_all`: the subterms are smaller than `s`. -/
macro "sub_auto" : tactic => `(tactic| repeat' (first
  | exact ih.1 _ (by omega) _
  | exact ih.2 _ (by omega) _
  | exact sub_exprs _ _ fun a ha _ => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact sub_types _ _ fun a ha _ => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact sub_params _ _ fun x t ha _ => ih.2 t (by have := Equivalent.param_size ha; omega) _
  | exact sub_entries _ _ fun a b ha =>
      ⟨fun _ => ih.1 a (by have := Equivalent.pair_size_left ha; omega) _,
       fun _ => ih.1 b (by have := Equivalent.pair_size_left ha; omega) _⟩
  | apply join_congr
  | rfl))

theorem sub_all (hS : TSub σ tys1 tys2) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho,
      pair_expr tys1 tys2 rho e (esubst σ e) = pair_expr tys1 tys1 rho e e) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho,
      pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs rho
      cases e <;> simp at hs <;> simp only [esubst] <;> unfold pair_expr <;>
        simp only [bind_pairs_psubst] <;> sub_auto
    · intro t hs rho
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht
        rw [Equivalent.pair_type_tp_left tys1 tys2 rho [], hS x]
        exact Equivalent.pair_type_tp_left _ _ _ _ _ _
      have ht' : ∀ x, t ≠ .TypeParameter x := fun x h => ht ⟨x, h⟩
      rw [Equivalent.pair_type_shape ht' (Equivalent.not_bound (dsubst_not_tp ht')),
        Equivalent.pair_type_shape ht' (Equivalent.not_bound ht')]
      cases t <;> simp at hs <;> (try exact absurd ⟨_, rfl⟩ ht) <;> simp only [dsubst] <;>
        unfold pair_shape <;> simp only [bind_pairs_psubst, bind_pairs_seq_psubst] <;> sub_auto

/-- A type with its type parameters replaced matches as the type matches itself. -/
theorem pair_dsubst (hS : TSub σ tys1 tys2) (rho : List IdPair) (t : Ty) :
    pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t :=
  (sub_all hS _).2 t (Nat.lt_succ_self _) rho

theorem pair_esubst (hS : TSub σ tys1 tys2) (rho : List IdPair) (e : Expr) :
    pair_expr tys1 tys2 rho e (esubst σ e) = pair_expr tys1 tys1 rho e e :=
  (sub_all hS _).1 e (Nat.lt_succ_self _) rho


/-! ## Expressions without type parameters -/

/-- The substitution that replaces each type parameter by the unit type: an expression that it
leaves alone has no type parameter. -/
def unitS : Id → Option Ty := fun _ => some .UnitType

theorem free_exprs : ∀ (es : List Expr) (rho : List IdPair), esubsts unitS es = es →
    (∀ e ∈ es, esubst unitS e = e → ∀ rho,
      pair_expr tys1 tys2 rho e e = pair_expr tys1 tys1 rho e e) →
    pair_exprs tys1 tys2 rho es es = pair_exprs tys1 tys1 rho es es
  | [], _, _, _ => by simp only [pair_exprs]
  | e :: es, rho, hs, h => by
    simp only [esubsts, List.cons.injEq] at hs
    simp only [pair_exprs]
    rw [h e List.mem_cons_self hs.1 rho,
      free_exprs es rho hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem free_types : ∀ (ts : List Ty) (rho : List IdPair), dsubsts unitS ts = ts →
    (∀ t ∈ ts, dsubst unitS t = t → ∀ rho,
      pair_type tys1 tys2 rho t t = pair_type tys1 tys1 rho t t) →
    pair_types tys1 tys2 rho ts ts = pair_types tys1 tys1 rho ts ts
  | [], _, _, _ => by simp only [pair_types]
  | t :: ts, rho, hs, h => by
    simp only [dsubsts, List.cons.injEq] at hs
    simp only [pair_types]
    rw [h t List.mem_cons_self hs.1 rho,
      free_types ts rho hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem free_params : ∀ (ps : List Param) (rho : List IdPair), psubst unitS ps = ps →
    (∀ x t, Param.Param x t ∈ ps → dsubst unitS t = t → ∀ rho,
      pair_type tys1 tys2 rho t t = pair_type tys1 tys1 rho t t) →
    pair_params tys1 tys2 rho ps ps = pair_params tys1 tys1 rho ps ps
  | [], _, _, _ => by simp only [pair_params]
  | .Param x t :: ps, rho, hs, h => by
    simp only [psubst, List.cons.injEq, Param.Param.injEq, true_and] at hs
    simp only [pair_params]
    rw [h x t List.mem_cons_self hs.1 rho,
      free_params ps _ hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem free_entries : ∀ (es : List ExprPair) (rho : List IdPair), epsubst unitS es = es →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (esubst unitS a = a → ∀ rho, pair_expr tys1 tys2 rho a a = pair_expr tys1 tys1 rho a a) ∧
      (esubst unitS b = b → ∀ rho, pair_expr tys1 tys2 rho b b = pair_expr tys1 tys1 rho b b)) →
    pair_entries tys1 tys2 rho es es = pair_entries tys1 tys1 rho es es
  | [], _, _, _ => by simp only [pair_entries]
  | .ExprPair a b :: es, rho, hs, h => by
    simp only [epsubst, List.cons.injEq, ExprPair.ExprPair.injEq] at hs
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    rw [h1.1 hs.1.1 rho, h1.2 hs.1.2 rho,
      free_entries es rho hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

set_option hygiene false in
/-- One step of `free_all`: the subterms are smaller than `s`. -/
macro "free_auto" : tactic => `(tactic| repeat' (first
  | exact ih.1 _ (by omega) (by assumption) _
  | exact ih.2 _ (by omega) (by assumption) _
  | exact free_exprs _ _ (by assumption)
      fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact free_types _ _ (by assumption)
      fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact free_params _ _ (by assumption)
      fun x t ha => ih.2 t (by have := Equivalent.param_size ha; omega)
  | exact free_entries _ _ (by assumption) fun a b ha =>
      ⟨ih.1 a (by have := Equivalent.pair_size_left ha; omega),
       ih.1 b (by have := Equivalent.pair_size_left ha; omega)⟩
  | apply join_congr
  | rfl))

theorem free_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → esubst unitS e = e → ∀ rho,
      pair_expr tys1 tys2 rho e e = pair_expr tys1 tys1 rho e e) ∧
    (∀ t : Ty, sizeOf t < s → dsubst unitS t = t → ∀ rho,
      pair_type tys1 tys2 rho t t = pair_type tys1 tys1 rho t t) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs he rho
      cases e <;> simp at hs <;> simp only [esubst] at he <;> (try injections) <;>
        unfold pair_expr <;> free_auto
    · intro t hs ht rho
      by_cases htp : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := htp
        simp [dsubst, unitS] at ht
      have ht' : ∀ x, t ≠ .TypeParameter x := fun x h => htp ⟨x, h⟩
      rw [Equivalent.pair_type_shape ht' (Equivalent.not_bound ht'),
        Equivalent.pair_type_shape ht' (Equivalent.not_bound ht')]
      cases t <;> simp at hs <;> (try exact absurd ⟨_, rfl⟩ htp) <;>
        simp only [dsubst] at ht <;> (try injections) <;>
        unfold pair_shape <;> dsimp only <;> free_auto

/-- An expression without type parameters matches itself in any type environments as in one. -/
theorem pair_free {e : Expr} (he : esubst unitS e = e) (rho : List IdPair) :
    pair_expr tys1 tys2 rho e e = pair_expr tys1 tys1 rho e e :=
  (free_all _).1 e (Nat.lt_succ_self _) he rho

theorem pair_free_params {ps : List Param} (hp : psubst unitS ps = ps) (rho : List IdPair) :
    pair_params tys1 tys2 rho ps ps = pair_params tys1 tys1 rho ps ps :=
  free_params ps rho hp fun _ t _ ht rho => (free_all _).2 t (Nat.lt_succ_self _) ht rho

end

/-! ## Substitutions of the types that an environment binds -/

/-- `σ` gives each type parameter that `tenv` binds its type, with the type parameters of the
environment of that type replaced in turn (to depth `n`), and leaves the others alone. The bound
types read no variable: they match themselves pairing none. -/
def ERcN : Nat → (Id → Option Ty) → List TypeBinding → Prop
  | 0, _, _ => False
  | n + 1, σ, tenv => (∀ x, lookup_type tenv x = none → σ x = none) ∧
      ∀ x a t uenv, lookup_type tenv x = some (.TypeBinding a t uenv) →
        ∃ σ', ERcN n σ' uenv ∧ σ x = some (dsubst σ' t) ∧ pair_type uenv uenv [] t t = some []

/-- `σ` replaces the type parameters of `tenv` by the closed types they are bound to. -/
def ERc (σ : Id → Option Ty) (tenv : List TypeBinding) : Prop := ∃ n, ERcN n σ tenv

theorem bound_nil (t : Ty) : bound [] t = false := by
  cases t <;> simp [bound, lookup_type]

theorem tsub_of_ercN : ∀ (n : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding),
    ERcN n σ tenv → TSub σ tenv []
  | 0, _, _, h => h.elim
  | n + 1, σ, tenv, ⟨hN, hB⟩ => by
    intro x
    cases hl : lookup_type tenv x with
    | none =>
      simp only [dsubst, hN x hl]
      rw [Equivalent.pair_type_unbound _ hl (by simp [lookup_type]),
        Equivalent.pair_type_unbound _ hl hl]
    | some bnd =>
      rcases bnd with ⟨a, t1, uenv⟩
      obtain ⟨σ', hE, hσ, hc⟩ := hB x a t1 uenv hl
      rw [Equivalent.pair_type_bound _ hl hl, hc]
      simp only [dsubst, hσ]
      rw [Equivalent.pair_type_unfold, ite_eq_left (Equivalent.bound_iff.2 ⟨_, _, _, hl⟩), bound_nil]
      simp only [Bool.false_eq_true, ite_false]
      rw [Equivalent.unfold_left_eq, hl]
      dsimp only
      rw [pair_dsubst (tsub_of_ercN n σ' uenv hE), hc]
      rfl

theorem tsub_of_erc {σ : Id → Option Ty} {tenv : List TypeBinding} (h : ERc σ tenv) :
    TSub σ tenv [] :=
  let ⟨n, h⟩ := h; tsub_of_ercN n σ tenv h

/-- No type parameter is bound in the empty environment. -/
theorem erc_nil : ERc noS [] :=
  ⟨1, fun _ _ => rfl, fun x a t uenv h => by simp [lookup_type] at h⟩

/-- What `σ0` makes of the type that `tenv` binds a type parameter to. -/
def bindS (σ0 : Id → Option Ty) (tenv : List TypeBinding) (x : Id) : Option Ty :=
  match lookup_type tenv x with
  | some (.TypeBinding _ t _) => some (dsubst σ0 t)
  | none => none

theorem lookup_bind_types {env : List TypeBinding} :
    ∀ (ids : List Id) (Us : List Ty) {x a : Id} {t : Ty} {uenv : List TypeBinding},
    lookup_type (bind_types ids Us env) x = some (.TypeBinding a t uenv) → uenv = env ∧ t ∈ Us
  | [], _, _, _, _, _, h => by simp [bind_types, lookup_type] at h
  | _ :: _, [], _, _, _, _, h => by simp [bind_types, lookup_type] at h
  | y :: ids, U :: Us, x, a, t, uenv, h => by
    simp only [bind_types, lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := lookup_bind_types ids Us h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- The type parameters `ids`, bound to the types `Us` in the environment `env`. -/
theorem erc_bind_types {σ0 : Id → Option Ty} {env : List TypeBinding} (h0 : ERc σ0 env)
    (ids : List Id) (Us : List Ty) (hc : ∀ U ∈ Us, pair_type env env [] U U = some []) :
    ERc (bindS σ0 (bind_types ids Us env)) (bind_types ids Us env) := by
  obtain ⟨n, h0⟩ := h0
  refine ⟨n + 1, fun x hx => by simp [bindS, hx], fun x a t uenv hl => ?_⟩
  obtain ⟨rfl, ht⟩ := lookup_bind_types ids Us hl
  exact ⟨σ0, h0, by simp [bindS, hl], hc t ht⟩

/-! ## Typing at a substituted type -/

section
variable {O : Oracle} {P : Program}

/-- Values have a type in an environment that binds its type parameters exactly when they have the
type with these replaced by the (closed) types they are bound to, in the empty type environment,
with the same variables. -/
theorem has_type_dsubst (hT : O.TypingWF P) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : ERc σ tenv) (w : List Binding) (v : Value) (T : Ty) :
    O.answer (.has_type P (.Env tenv w) v T) = O.answer (.has_type P (.Env [] w) v (dsubst σ T)) := by
  obtain ⟨ps, hps, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self tenv) Equivalent.Diag.nil T
  refine hT.respecting _ _ (.inr (Gen.step (QE.has_type (Equivalent.eqv_refl v)
    ⟨tenv, [], w, w, [], rfl, rfl, ps, ?_, ?_⟩)))
  · show pair_type tenv [] [] T (dsubst σ T) = some ps
    rw [pair_dsubst (tsub_of_erc hE)]; exact hps
  · exact Equivalent.Rel.same hd fun x => Equivalent.lookup_refl w x fun v _ => Equivalent.eqv_refl v

/-- Where the type reads no variable, the variables of the two environments may differ. -/
theorem has_type_dsubst_closed (hT : O.TypingWF P) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : ERc σ tenv) (w1 w2 : List Binding) (v : Value) (T : Ty)
    (hc : pair_type tenv tenv [] T T = some []) :
    O.answer (.has_type P (.Env tenv w1) v T) = O.answer (.has_type P (.Env [] w2) v (dsubst σ T)) := by
  refine hT.respecting _ _ (.inr (Gen.step (QE.has_type (Equivalent.eqv_refl v)
    ⟨tenv, [], w1, w2, [], rfl, rfl, [], ?_, ?_⟩)))
  · show pair_type tenv [] [] T (dsubst σ T) = some []
    rw [pair_dsubst (tsub_of_erc hE)]; exact hc
  · intro x y qs hq hm
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    exact absurd (hm _ List.mem_cons_self) (by simp)

/-- The type parameters `tparams` bound to closed types `Us`: a typing at `T` is one at `T` with
these replaced. -/
theorem has_type_bind_types (hT : O.TypingWF P) (tparams : List Id) (Us : List Ty)
    (hU : ∀ U ∈ Us, pair_type [] [] [] U U = some []) (w : List Binding) (v : Value) (T : Ty) :
    O.answer (.has_type P (.Env (bind_types tparams Us []) w) v T) =
      O.answer (.has_type P (.Env [] w) v
        (dsubst (bindS noS (bind_types tparams Us [])) T)) :=
  has_type_dsubst hT (erc_bind_types erc_nil tparams Us hU) w v T

/-- The fields of a value of a datatype that Inox gives the datatype are of the types of the
fields of its constructor, in the environment binding the type parameters of its sort to the
type arguments, each in the variables binding the fields before it. -/
theorem adt_fields (hT : O.TypingWF P) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eq ft) {env : Env} {c : Id} {tps : List Ty}
    {vs : List Value} {s : Id} {Us : List Ty} {fs : List Param} {tparams : List Id}
    {inv : Option Id} {eq0 : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s tparams inv eq0))
    (h : O.answer (.has_type P env (.ADTV c tps vs) (.ADTType s Us)) = true) :
    O.answer (.params_have_types P (.Env (bind_types tparams Us (env_types env)) []) vs fs) =
      true := by
  have h' := h
  rw [hT.answer (hT.wf h)] at h'
  subst hP
  simp only [Oracle.rhsWith, hc, hs, Bool.and_eq_true] at h'
  exact h'.2.1

/-- Values of parameters that Inox gives their types in a type environment are of the deeply
substituted types without it, each in some variables. -/
theorem params_dsubst (hT : O.TypingWF P) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : ERc σ tenv) : ∀ (fs : List Param) (vs : List Value) (w : List Binding),
    O.answer (.params_have_types P (.Env tenv w) vs fs) = true →
    List.Forall₂ (fun p v => match p with
      | .Param _ T0 => ∃ w', O.answer (.has_type P (.Env [] w') v (dsubst σ T0)) = true) fs vs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by
    rw [hT.answer (hT.wf h)] at h; simp [Oracle.rhsWith] at h
  | _ :: _, [], _, h => by
    rw [hT.answer (hT.wf h)] at h; simp [Oracle.rhsWith] at h
  | .Param x T0 :: fs, v :: vs, w, h => by
    rw [hT.answer (hT.wf h)] at h
    simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at h
    exact .cons ⟨w, by rw [← has_type_dsubst hT hE]; exact h.1⟩
      (params_dsubst hT hE fs vs _ h.2)

/-- The fields of a value of a datatype of closed type arguments that Inox gives the datatype
without type environment are of the types of the fields of its constructor, where the type
parameters of its sort are deeply substituted by the type arguments. -/
theorem adt_fields_dsubst (hT : O.TypingWF P) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eq ft) {E : List Binding} {c : Id} {tps : List Ty}
    {vs : List Value} {s : Id} {Us : List Ty} {fs : List Param} {tparams : List Id}
    {inv : Option Id} {eq0 : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s tparams inv eq0))
    (hU : ∀ U ∈ Us, pair_type [] [] [] U U = some [])
    (h : O.has_type P (.Env [] E) (.ADTV c tps vs) (.ADTType s Us) = true) :
    List.Forall₂ (fun p v => match p with
      | .Param _ T0 => ∃ w', O.has_type P (.Env [] w') v
          (dsubst (bindS noS (bind_types tparams Us [])) T0) = true) fs vs :=
  params_dsubst hT (erc_bind_types erc_nil tparams Us hU) fs vs []
    (adt_fields hT hP hc hs h)

end


/-! ## Erasure of substituted types -/

section
variable {σ1 σ2 : Id → Option Ty}

mutual
/-- Substitutions that bind the type parameters to types of the same erasure give types of the
same erasure. -/
theorem erase_dsubst_congr (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ t : Ty, erase (dsubst σ1 t) = erase (dsubst σ2 t)
  | .TypeParameter x => by
    have hx := h x
    simp only [dsubst]
    cases h1 : σ1 x <;> cases h2 : σ2 x <;> simp_all [erase]
  | .TupleType ts => by simp only [dsubst, erase, erase_dsubsts_congr h ts]
  | .SetType u => by simp only [dsubst, erase, erase_dsubst_congr h u]
  | .BagType u => by simp only [dsubst, erase, erase_dsubst_congr h u]
  | .MapType u w => by simp only [dsubst, erase, erase_dsubst_congr h u, erase_dsubst_congr h w]
  | .FunctionType ts u => by
    simp only [dsubst, erase, erase_dsubsts_congr h ts, erase_dsubst_congr h u]
  | .ADTType s ts => by simp only [dsubst, erase, erase_dsubsts_congr h ts]
  | .RefinementType x b p => by simp only [dsubst, erase, erase_dsubst_congr h b]
  | .PiType ps u => by simp only [dsubst, erase, erase_psubst_congr h ps, erase_dsubst_congr h u]
  | .SigmaType ps u => by
    simp only [dsubst, erase, erase_psubst_congr h ps, erase_dsubst_congr h u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by simp only [dsubst]
theorem erase_dsubsts_congr (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ts : List Ty, erase_all (dsubsts σ1 ts) = erase_all (dsubsts σ2 ts)
  | [] => rfl
  | t :: ts => by simp only [dsubsts, erase_all, erase_dsubst_congr h t, erase_dsubsts_congr h ts]
theorem erase_psubst_congr (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ps : List Param, erase_params (psubst σ1 ps) = erase_params (psubst σ2 ps)
  | [] => rfl
  | .Param x t :: ps => by
    simp only [psubst, erase_params, erase_dsubst_congr h t, erase_psubst_congr h ps]
end
end

/-- The substitution of `bind_types` with closed types gives each type parameter the first of its
types, as the lookup of the type parameters zipped with the types does. -/
theorem bindS_bind_types_lookup : ∀ (tparams : List Id) (Us : List Ty) (x : Id),
    bindS noS (bind_types tparams Us []) x = (tparams.zip Us).lookup x
  | [], _, x => by simp [bindS, bind_types, lookup_type]
  | _ :: _, [], x => by simp [bindS, bind_types, lookup_type]
  | y :: ids, U :: Us, x => by
    have ih := bindS_bind_types_lookup ids Us x
    simp only [bindS] at ih ⊢
    simp only [bind_types, lookup_type, List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp [dsubst_noS]
    · rw [dite_eq_right hxy, ← ih]
      have : (x == y) = false := by simpa using hxy
      rw [this]

/-! ## Closures up to instantiation -/

end Inox.TypeSubst
