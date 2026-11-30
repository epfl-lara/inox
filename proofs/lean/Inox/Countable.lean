/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.MonoAll
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.List

/-!
# The values of Inox are countable

The types of the semantics are nested inductive types, which the `Countable` deriving handler
doesn't take. Each group of them is mirrored by a mutual inductive type without nesting, where a
list is a type of the group, so the handler derives that it is countable, and a type of the
semantics is sent to its mirror injectively, as the mirror is sent back to it (`back_to`). So
there is an injection of the values into the integers (`valueCode`), the codes that the query of
the solver gives to closures.
-/

namespace Inox.Countable
open Inox.Semantics

instance : Countable Char :=
  Function.Injective.countable (f := Char.toNat) fun _ _ h => Char.toNat_inj.mp h
instance : Countable String :=
  Function.Injective.countable (f := String.toList) fun _ _ h => String.toList_inj.mp h
deriving instance Countable for RoundingMode

mutual
inductive MTy : Type where
  | IntegerType : MTy
  | BooleanType : MTy
  | UnitType : MTy
  | CharType : MTy
  | RealType : MTy
  | StringType : MTy
  | BVType : Bool → Int → MTy
  | FPType : Int → Int → MTy
  | RoundingModeType : MTy
  | TypeParameter : Id → MTy
  | TupleType : MLTy → MTy
  | SetType : MTy → MTy
  | BagType : MTy → MTy
  | MapType : MTy → MTy → MTy
  | FunctionType : MLTy → MTy → MTy
  | ADTType : Id → MLTy → MTy
  | RefinementType : Id → MTy → MExpr → MTy
  | PropType : MTy
  | PiType : MLParam → MTy → MTy
  | SigmaType : MLParam → MTy → MTy
inductive MParam : Type where
  | Param : Id → MTy → MParam
inductive MExpr : Type where
  | Assume : MExpr → MExpr → MExpr
  | Variable : Id → MExpr
  | Let : Id → MExpr → MExpr → MExpr
  | Application : MExpr → MLExpr → MExpr
  | Lambda : MLParam → MExpr → MExpr
  | Forall : MLParam → MExpr → MExpr
  | UninterpretedCall : Id → MLTy → MLExpr → MExpr
  | Error : MExpr
  | FunctionInvocation : Id → MLTy → MLExpr → MExpr
  | IfExpr : MExpr → MExpr → MExpr → MExpr
  | CharLiteral : Int → MExpr
  | BVLiteral : Bool → Int → Int → MExpr
  | IntegerLiteral : Int → MExpr
  | FractionLiteral : Int → Int → MExpr
  | FPLiteral : Int → Int → Int → MExpr
  | BooleanLiteral : Bool → MExpr
  | StringLiteral : List Int → MExpr
  | UnitLiteral : MExpr
  | RoundNearestTiesToEven : MExpr
  | RoundNearestTiesToAway : MExpr
  | RoundTowardPositive : MExpr
  | RoundTowardNegative : MExpr
  | RoundTowardZero : MExpr
  | ADT : Id → MLTy → MLExpr → MExpr
  | IsConstructor : MExpr → Id → MExpr
  | ADTSelector : MExpr → Id → MExpr
  | Equals : MExpr → MExpr → MExpr
  | And : MLExpr → MExpr
  | Or : MLExpr → MExpr
  | Implies : MExpr → MExpr → MExpr
  | Not : MExpr → MExpr
  | StringConcat : MExpr → MExpr → MExpr
  | SubString : MExpr → MExpr → MExpr → MExpr
  | StringLength : MExpr → MExpr
  | Plus : MExpr → MExpr → MExpr
  | Minus : MExpr → MExpr → MExpr
  | UMinus : MExpr → MExpr
  | Times : MExpr → MExpr → MExpr
  | Division : MExpr → MExpr → MExpr
  | Remainder : MExpr → MExpr → MExpr
  | Modulo : MExpr → MExpr → MExpr
  | LessThan : MExpr → MExpr → MExpr
  | GreaterThan : MExpr → MExpr → MExpr
  | LessEquals : MExpr → MExpr → MExpr
  | GreaterEquals : MExpr → MExpr → MExpr
  | BVNot : MExpr → MExpr
  | BVAnd : MExpr → MExpr → MExpr
  | BVOr : MExpr → MExpr → MExpr
  | BVXor : MExpr → MExpr → MExpr
  | BVShiftLeft : MExpr → MExpr → MExpr
  | BVAShiftRight : MExpr → MExpr → MExpr
  | BVLShiftRight : MExpr → MExpr → MExpr
  | BVNarrowingCast : MExpr → Int → MExpr
  | BVWideningCast : MExpr → Int → MExpr
  | BVUnsignedToSigned : MExpr → MExpr
  | BVSignedToUnsigned : MExpr → MExpr
  | BVToInt : MExpr → MExpr
  | IntToBV : Int → Bool → MExpr → MExpr
  | FPEquals : MExpr → MExpr → MExpr
  | FPAdd : MExpr → MExpr → MExpr → MExpr
  | FPSub : MExpr → MExpr → MExpr → MExpr
  | FPUMinus : MExpr → MExpr
  | FPFMA : MExpr → MExpr → MExpr → MExpr → MExpr
  | FPMul : MExpr → MExpr → MExpr → MExpr
  | FPDiv : MExpr → MExpr → MExpr → MExpr
  | FPAbs : MExpr → MExpr
  | FPMax : MExpr → MExpr → MExpr
  | FPMin : MExpr → MExpr → MExpr
  | FPRound : MExpr → MExpr → MExpr
  | Sqrt : MExpr → MExpr → MExpr
  | FPCast : Int → Int → MExpr → MExpr → MExpr
  | FPFromBinary : Int → Int → MExpr → MExpr
  | FPToBV : Int → Bool → MExpr → MExpr → MExpr
  | FPToReal : MExpr → MExpr
  | FPLessThan : MExpr → MExpr → MExpr
  | FPGreaterThan : MExpr → MExpr → MExpr
  | FPLessEquals : MExpr → MExpr → MExpr
  | FPGreaterEquals : MExpr → MExpr → MExpr
  | FPIsZero : MExpr → MExpr
  | FPIsInfinite : MExpr → MExpr
  | FPIsNaN : MExpr → MExpr
  | FPIsNegative : MExpr → MExpr
  | FPIsPositive : MExpr → MExpr
  | FPIsNormal : MExpr → MExpr
  | FPIsSubnormal : MExpr → MExpr
  | Tuple : MLExpr → MExpr
  | TupleSelect : MExpr → Int → MExpr
  | FiniteSet : MLExpr → MTy → MExpr
  | SetAdd : MExpr → MExpr → MExpr
  | ElementOfSet : MExpr → MExpr → MExpr
  | SubsetOf : MExpr → MExpr → MExpr
  | SetIntersection : MExpr → MExpr → MExpr
  | SetUnion : MExpr → MExpr → MExpr
  | SetDifference : MExpr → MExpr → MExpr
  | FiniteBag : MLExprPair → MTy → MExpr
  | BagAdd : MExpr → MExpr → MExpr
  | MultiplicityInBag : MExpr → MExpr → MExpr
  | BagIntersection : MExpr → MExpr → MExpr
  | BagUnion : MExpr → MExpr → MExpr
  | BagDifference : MExpr → MExpr → MExpr
  | FiniteMap : MLExprPair → MExpr → MTy → MTy → MExpr
  | MapApply : MExpr → MExpr → MExpr
  | MapUpdated : MExpr → MExpr → MExpr → MExpr
  | MapMerge : MExpr → MExpr → MExpr → MExpr
inductive MExprPair : Type where
  | ExprPair : MExpr → MExpr → MExprPair
inductive MLTy : Type where
  | nil : MLTy
  | cons : MTy → MLTy → MLTy
inductive MLParam : Type where
  | nil : MLParam
  | cons : MParam → MLParam → MLParam
inductive MLExpr : Type where
  | nil : MLExpr
  | cons : MExpr → MLExpr → MLExpr
inductive MLExprPair : Type where
  | nil : MLExprPair
  | cons : MExprPair → MLExprPair → MLExprPair
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
deriving instance Countable for MTy, MParam, MExpr, MExprPair, MLTy, MLParam, MLExpr, MLExprPair

mutual
def toTy : Ty → MTy
  | .IntegerType => .IntegerType
  | .BooleanType => .BooleanType
  | .UnitType => .UnitType
  | .CharType => .CharType
  | .RealType => .RealType
  | .StringType => .StringType
  | .BVType x0 x1 => .BVType (x0) (x1)
  | .FPType x0 x1 => .FPType (x0) (x1)
  | .RoundingModeType => .RoundingModeType
  | .TypeParameter x0 => .TypeParameter (x0)
  | .TupleType x0 => .TupleType (toLTy x0)
  | .SetType x0 => .SetType (toTy x0)
  | .BagType x0 => .BagType (toTy x0)
  | .MapType x0 x1 => .MapType (toTy x0) (toTy x1)
  | .FunctionType x0 x1 => .FunctionType (toLTy x0) (toTy x1)
  | .ADTType x0 x1 => .ADTType (x0) (toLTy x1)
  | .RefinementType x0 x1 x2 => .RefinementType (x0) (toTy x1) (toExpr x2)
  | .PropType => .PropType
  | .PiType x0 x1 => .PiType (toLParam x0) (toTy x1)
  | .SigmaType x0 x1 => .SigmaType (toLParam x0) (toTy x1)
def toParam : Param → MParam
  | .Param x0 x1 => .Param (x0) (toTy x1)
def toExpr : Expr → MExpr
  | .Assume x0 x1 => .Assume (toExpr x0) (toExpr x1)
  | .Variable x0 => .Variable (x0)
  | .Let x0 x1 x2 => .Let (x0) (toExpr x1) (toExpr x2)
  | .Application x0 x1 => .Application (toExpr x0) (toLExpr x1)
  | .Lambda x0 x1 => .Lambda (toLParam x0) (toExpr x1)
  | .Forall x0 x1 => .Forall (toLParam x0) (toExpr x1)
  | .UninterpretedCall x0 x1 x2 => .UninterpretedCall (x0) (toLTy x1) (toLExpr x2)
  | .Error => .Error
  | .FunctionInvocation x0 x1 x2 => .FunctionInvocation (x0) (toLTy x1) (toLExpr x2)
  | .IfExpr x0 x1 x2 => .IfExpr (toExpr x0) (toExpr x1) (toExpr x2)
  | .CharLiteral x0 => .CharLiteral (x0)
  | .BVLiteral x0 x1 x2 => .BVLiteral (x0) (x1) (x2)
  | .IntegerLiteral x0 => .IntegerLiteral (x0)
  | .FractionLiteral x0 x1 => .FractionLiteral (x0) (x1)
  | .FPLiteral x0 x1 x2 => .FPLiteral (x0) (x1) (x2)
  | .BooleanLiteral x0 => .BooleanLiteral (x0)
  | .StringLiteral x0 => .StringLiteral (x0)
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT x0 x1 x2 => .ADT (x0) (toLTy x1) (toLExpr x2)
  | .IsConstructor x0 x1 => .IsConstructor (toExpr x0) (x1)
  | .ADTSelector x0 x1 => .ADTSelector (toExpr x0) (x1)
  | .Equals x0 x1 => .Equals (toExpr x0) (toExpr x1)
  | .And x0 => .And (toLExpr x0)
  | .Or x0 => .Or (toLExpr x0)
  | .Implies x0 x1 => .Implies (toExpr x0) (toExpr x1)
  | .Not x0 => .Not (toExpr x0)
  | .StringConcat x0 x1 => .StringConcat (toExpr x0) (toExpr x1)
  | .SubString x0 x1 x2 => .SubString (toExpr x0) (toExpr x1) (toExpr x2)
  | .StringLength x0 => .StringLength (toExpr x0)
  | .Plus x0 x1 => .Plus (toExpr x0) (toExpr x1)
  | .Minus x0 x1 => .Minus (toExpr x0) (toExpr x1)
  | .UMinus x0 => .UMinus (toExpr x0)
  | .Times x0 x1 => .Times (toExpr x0) (toExpr x1)
  | .Division x0 x1 => .Division (toExpr x0) (toExpr x1)
  | .Remainder x0 x1 => .Remainder (toExpr x0) (toExpr x1)
  | .Modulo x0 x1 => .Modulo (toExpr x0) (toExpr x1)
  | .LessThan x0 x1 => .LessThan (toExpr x0) (toExpr x1)
  | .GreaterThan x0 x1 => .GreaterThan (toExpr x0) (toExpr x1)
  | .LessEquals x0 x1 => .LessEquals (toExpr x0) (toExpr x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (toExpr x0) (toExpr x1)
  | .BVNot x0 => .BVNot (toExpr x0)
  | .BVAnd x0 x1 => .BVAnd (toExpr x0) (toExpr x1)
  | .BVOr x0 x1 => .BVOr (toExpr x0) (toExpr x1)
  | .BVXor x0 x1 => .BVXor (toExpr x0) (toExpr x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (toExpr x0) (toExpr x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (toExpr x0) (toExpr x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (toExpr x0) (toExpr x1)
  | .BVNarrowingCast x0 x1 => .BVNarrowingCast (toExpr x0) (x1)
  | .BVWideningCast x0 x1 => .BVWideningCast (toExpr x0) (x1)
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (toExpr x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (toExpr x0)
  | .BVToInt x0 => .BVToInt (toExpr x0)
  | .IntToBV x0 x1 x2 => .IntToBV (x0) (x1) (toExpr x2)
  | .FPEquals x0 x1 => .FPEquals (toExpr x0) (toExpr x1)
  | .FPAdd x0 x1 x2 => .FPAdd (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPSub x0 x1 x2 => .FPSub (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPUMinus x0 => .FPUMinus (toExpr x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (toExpr x0) (toExpr x1) (toExpr x2) (toExpr x3)
  | .FPMul x0 x1 x2 => .FPMul (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPDiv x0 x1 x2 => .FPDiv (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPAbs x0 => .FPAbs (toExpr x0)
  | .FPMax x0 x1 => .FPMax (toExpr x0) (toExpr x1)
  | .FPMin x0 x1 => .FPMin (toExpr x0) (toExpr x1)
  | .FPRound x0 x1 => .FPRound (toExpr x0) (toExpr x1)
  | .Sqrt x0 x1 => .Sqrt (toExpr x0) (toExpr x1)
  | .FPCast x0 x1 x2 x3 => .FPCast (x0) (x1) (toExpr x2) (toExpr x3)
  | .FPFromBinary x0 x1 x2 => .FPFromBinary (x0) (x1) (toExpr x2)
  | .FPToBV x0 x1 x2 x3 => .FPToBV (x0) (x1) (toExpr x2) (toExpr x3)
  | .FPToReal x0 => .FPToReal (toExpr x0)
  | .FPLessThan x0 x1 => .FPLessThan (toExpr x0) (toExpr x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (toExpr x0) (toExpr x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (toExpr x0) (toExpr x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (toExpr x0) (toExpr x1)
  | .FPIsZero x0 => .FPIsZero (toExpr x0)
  | .FPIsInfinite x0 => .FPIsInfinite (toExpr x0)
  | .FPIsNaN x0 => .FPIsNaN (toExpr x0)
  | .FPIsNegative x0 => .FPIsNegative (toExpr x0)
  | .FPIsPositive x0 => .FPIsPositive (toExpr x0)
  | .FPIsNormal x0 => .FPIsNormal (toExpr x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (toExpr x0)
  | .Tuple x0 => .Tuple (toLExpr x0)
  | .TupleSelect x0 x1 => .TupleSelect (toExpr x0) (x1)
  | .FiniteSet x0 x1 => .FiniteSet (toLExpr x0) (toTy x1)
  | .SetAdd x0 x1 => .SetAdd (toExpr x0) (toExpr x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (toExpr x0) (toExpr x1)
  | .SubsetOf x0 x1 => .SubsetOf (toExpr x0) (toExpr x1)
  | .SetIntersection x0 x1 => .SetIntersection (toExpr x0) (toExpr x1)
  | .SetUnion x0 x1 => .SetUnion (toExpr x0) (toExpr x1)
  | .SetDifference x0 x1 => .SetDifference (toExpr x0) (toExpr x1)
  | .FiniteBag x0 x1 => .FiniteBag (toLExprPair x0) (toTy x1)
  | .BagAdd x0 x1 => .BagAdd (toExpr x0) (toExpr x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (toExpr x0) (toExpr x1)
  | .BagIntersection x0 x1 => .BagIntersection (toExpr x0) (toExpr x1)
  | .BagUnion x0 x1 => .BagUnion (toExpr x0) (toExpr x1)
  | .BagDifference x0 x1 => .BagDifference (toExpr x0) (toExpr x1)
  | .FiniteMap x0 x1 x2 x3 => .FiniteMap (toLExprPair x0) (toExpr x1) (toTy x2) (toTy x3)
  | .MapApply x0 x1 => .MapApply (toExpr x0) (toExpr x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (toExpr x0) (toExpr x1) (toExpr x2)
  | .MapMerge x0 x1 x2 => .MapMerge (toExpr x0) (toExpr x1) (toExpr x2)
def toExprPair : ExprPair → MExprPair
  | .ExprPair x0 x1 => .ExprPair (toExpr x0) (toExpr x1)
def toLTy : List Ty → MLTy
  | [] => .nil
  | x :: xs => .cons (toTy x) (toLTy xs)
def toLParam : List Param → MLParam
  | [] => .nil
  | x :: xs => .cons (toParam x) (toLParam xs)
def toLExpr : List Expr → MLExpr
  | [] => .nil
  | x :: xs => .cons (toExpr x) (toLExpr xs)
def toLExprPair : List ExprPair → MLExprPair
  | [] => .nil
  | x :: xs => .cons (toExprPair x) (toLExprPair xs)
end

mutual
def ofTy : MTy → Ty
  | .IntegerType => .IntegerType
  | .BooleanType => .BooleanType
  | .UnitType => .UnitType
  | .CharType => .CharType
  | .RealType => .RealType
  | .StringType => .StringType
  | .BVType x0 x1 => .BVType (x0) (x1)
  | .FPType x0 x1 => .FPType (x0) (x1)
  | .RoundingModeType => .RoundingModeType
  | .TypeParameter x0 => .TypeParameter (x0)
  | .TupleType x0 => .TupleType (ofLTy x0)
  | .SetType x0 => .SetType (ofTy x0)
  | .BagType x0 => .BagType (ofTy x0)
  | .MapType x0 x1 => .MapType (ofTy x0) (ofTy x1)
  | .FunctionType x0 x1 => .FunctionType (ofLTy x0) (ofTy x1)
  | .ADTType x0 x1 => .ADTType (x0) (ofLTy x1)
  | .RefinementType x0 x1 x2 => .RefinementType (x0) (ofTy x1) (ofExpr x2)
  | .PropType => .PropType
  | .PiType x0 x1 => .PiType (ofLParam x0) (ofTy x1)
  | .SigmaType x0 x1 => .SigmaType (ofLParam x0) (ofTy x1)
def ofParam : MParam → Param
  | .Param x0 x1 => .Param (x0) (ofTy x1)
def ofExpr : MExpr → Expr
  | .Assume x0 x1 => .Assume (ofExpr x0) (ofExpr x1)
  | .Variable x0 => .Variable (x0)
  | .Let x0 x1 x2 => .Let (x0) (ofExpr x1) (ofExpr x2)
  | .Application x0 x1 => .Application (ofExpr x0) (ofLExpr x1)
  | .Lambda x0 x1 => .Lambda (ofLParam x0) (ofExpr x1)
  | .Forall x0 x1 => .Forall (ofLParam x0) (ofExpr x1)
  | .UninterpretedCall x0 x1 x2 => .UninterpretedCall (x0) (ofLTy x1) (ofLExpr x2)
  | .Error => .Error
  | .FunctionInvocation x0 x1 x2 => .FunctionInvocation (x0) (ofLTy x1) (ofLExpr x2)
  | .IfExpr x0 x1 x2 => .IfExpr (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .CharLiteral x0 => .CharLiteral (x0)
  | .BVLiteral x0 x1 x2 => .BVLiteral (x0) (x1) (x2)
  | .IntegerLiteral x0 => .IntegerLiteral (x0)
  | .FractionLiteral x0 x1 => .FractionLiteral (x0) (x1)
  | .FPLiteral x0 x1 x2 => .FPLiteral (x0) (x1) (x2)
  | .BooleanLiteral x0 => .BooleanLiteral (x0)
  | .StringLiteral x0 => .StringLiteral (x0)
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT x0 x1 x2 => .ADT (x0) (ofLTy x1) (ofLExpr x2)
  | .IsConstructor x0 x1 => .IsConstructor (ofExpr x0) (x1)
  | .ADTSelector x0 x1 => .ADTSelector (ofExpr x0) (x1)
  | .Equals x0 x1 => .Equals (ofExpr x0) (ofExpr x1)
  | .And x0 => .And (ofLExpr x0)
  | .Or x0 => .Or (ofLExpr x0)
  | .Implies x0 x1 => .Implies (ofExpr x0) (ofExpr x1)
  | .Not x0 => .Not (ofExpr x0)
  | .StringConcat x0 x1 => .StringConcat (ofExpr x0) (ofExpr x1)
  | .SubString x0 x1 x2 => .SubString (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .StringLength x0 => .StringLength (ofExpr x0)
  | .Plus x0 x1 => .Plus (ofExpr x0) (ofExpr x1)
  | .Minus x0 x1 => .Minus (ofExpr x0) (ofExpr x1)
  | .UMinus x0 => .UMinus (ofExpr x0)
  | .Times x0 x1 => .Times (ofExpr x0) (ofExpr x1)
  | .Division x0 x1 => .Division (ofExpr x0) (ofExpr x1)
  | .Remainder x0 x1 => .Remainder (ofExpr x0) (ofExpr x1)
  | .Modulo x0 x1 => .Modulo (ofExpr x0) (ofExpr x1)
  | .LessThan x0 x1 => .LessThan (ofExpr x0) (ofExpr x1)
  | .GreaterThan x0 x1 => .GreaterThan (ofExpr x0) (ofExpr x1)
  | .LessEquals x0 x1 => .LessEquals (ofExpr x0) (ofExpr x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (ofExpr x0) (ofExpr x1)
  | .BVNot x0 => .BVNot (ofExpr x0)
  | .BVAnd x0 x1 => .BVAnd (ofExpr x0) (ofExpr x1)
  | .BVOr x0 x1 => .BVOr (ofExpr x0) (ofExpr x1)
  | .BVXor x0 x1 => .BVXor (ofExpr x0) (ofExpr x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (ofExpr x0) (ofExpr x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (ofExpr x0) (ofExpr x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (ofExpr x0) (ofExpr x1)
  | .BVNarrowingCast x0 x1 => .BVNarrowingCast (ofExpr x0) (x1)
  | .BVWideningCast x0 x1 => .BVWideningCast (ofExpr x0) (x1)
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (ofExpr x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (ofExpr x0)
  | .BVToInt x0 => .BVToInt (ofExpr x0)
  | .IntToBV x0 x1 x2 => .IntToBV (x0) (x1) (ofExpr x2)
  | .FPEquals x0 x1 => .FPEquals (ofExpr x0) (ofExpr x1)
  | .FPAdd x0 x1 x2 => .FPAdd (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .FPSub x0 x1 x2 => .FPSub (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .FPUMinus x0 => .FPUMinus (ofExpr x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (ofExpr x0) (ofExpr x1) (ofExpr x2) (ofExpr x3)
  | .FPMul x0 x1 x2 => .FPMul (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .FPDiv x0 x1 x2 => .FPDiv (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .FPAbs x0 => .FPAbs (ofExpr x0)
  | .FPMax x0 x1 => .FPMax (ofExpr x0) (ofExpr x1)
  | .FPMin x0 x1 => .FPMin (ofExpr x0) (ofExpr x1)
  | .FPRound x0 x1 => .FPRound (ofExpr x0) (ofExpr x1)
  | .Sqrt x0 x1 => .Sqrt (ofExpr x0) (ofExpr x1)
  | .FPCast x0 x1 x2 x3 => .FPCast (x0) (x1) (ofExpr x2) (ofExpr x3)
  | .FPFromBinary x0 x1 x2 => .FPFromBinary (x0) (x1) (ofExpr x2)
  | .FPToBV x0 x1 x2 x3 => .FPToBV (x0) (x1) (ofExpr x2) (ofExpr x3)
  | .FPToReal x0 => .FPToReal (ofExpr x0)
  | .FPLessThan x0 x1 => .FPLessThan (ofExpr x0) (ofExpr x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (ofExpr x0) (ofExpr x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (ofExpr x0) (ofExpr x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (ofExpr x0) (ofExpr x1)
  | .FPIsZero x0 => .FPIsZero (ofExpr x0)
  | .FPIsInfinite x0 => .FPIsInfinite (ofExpr x0)
  | .FPIsNaN x0 => .FPIsNaN (ofExpr x0)
  | .FPIsNegative x0 => .FPIsNegative (ofExpr x0)
  | .FPIsPositive x0 => .FPIsPositive (ofExpr x0)
  | .FPIsNormal x0 => .FPIsNormal (ofExpr x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (ofExpr x0)
  | .Tuple x0 => .Tuple (ofLExpr x0)
  | .TupleSelect x0 x1 => .TupleSelect (ofExpr x0) (x1)
  | .FiniteSet x0 x1 => .FiniteSet (ofLExpr x0) (ofTy x1)
  | .SetAdd x0 x1 => .SetAdd (ofExpr x0) (ofExpr x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (ofExpr x0) (ofExpr x1)
  | .SubsetOf x0 x1 => .SubsetOf (ofExpr x0) (ofExpr x1)
  | .SetIntersection x0 x1 => .SetIntersection (ofExpr x0) (ofExpr x1)
  | .SetUnion x0 x1 => .SetUnion (ofExpr x0) (ofExpr x1)
  | .SetDifference x0 x1 => .SetDifference (ofExpr x0) (ofExpr x1)
  | .FiniteBag x0 x1 => .FiniteBag (ofLExprPair x0) (ofTy x1)
  | .BagAdd x0 x1 => .BagAdd (ofExpr x0) (ofExpr x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (ofExpr x0) (ofExpr x1)
  | .BagIntersection x0 x1 => .BagIntersection (ofExpr x0) (ofExpr x1)
  | .BagUnion x0 x1 => .BagUnion (ofExpr x0) (ofExpr x1)
  | .BagDifference x0 x1 => .BagDifference (ofExpr x0) (ofExpr x1)
  | .FiniteMap x0 x1 x2 x3 => .FiniteMap (ofLExprPair x0) (ofExpr x1) (ofTy x2) (ofTy x3)
  | .MapApply x0 x1 => .MapApply (ofExpr x0) (ofExpr x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .MapMerge x0 x1 x2 => .MapMerge (ofExpr x0) (ofExpr x1) (ofExpr x2)
def ofExprPair : MExprPair → ExprPair
  | .ExprPair x0 x1 => .ExprPair (ofExpr x0) (ofExpr x1)
def ofLTy : MLTy → List Ty
  | .nil => []
  | .cons x xs => ofTy x :: ofLTy xs
def ofLParam : MLParam → List Param
  | .nil => []
  | .cons x xs => ofParam x :: ofLParam xs
def ofLExpr : MLExpr → List Expr
  | .nil => []
  | .cons x xs => ofExpr x :: ofLExpr xs
def ofLExprPair : MLExprPair → List ExprPair
  | .nil => []
  | .cons x xs => ofExprPair x :: ofLExprPair xs
end

mutual
theorem back_toTy : ∀ x : Ty, ofTy (toTy x) = x
  | .IntegerType => by simp only [toTy, ofTy]
  | .BooleanType => by simp only [toTy, ofTy]
  | .UnitType => by simp only [toTy, ofTy]
  | .CharType => by simp only [toTy, ofTy]
  | .RealType => by simp only [toTy, ofTy]
  | .StringType => by simp only [toTy, ofTy]
  | .BVType x0 x1 => by simp only [toTy, ofTy]
  | .FPType x0 x1 => by simp only [toTy, ofTy]
  | .RoundingModeType => by simp only [toTy, ofTy]
  | .TypeParameter x0 => by simp only [toTy, ofTy]
  | .TupleType x0 => by simp only [toTy, ofTy, back_toLTy x0]
  | .SetType x0 => by simp only [toTy, ofTy, back_toTy x0]
  | .BagType x0 => by simp only [toTy, ofTy, back_toTy x0]
  | .MapType x0 x1 => by simp only [toTy, ofTy, back_toTy x0, back_toTy x1]
  | .FunctionType x0 x1 => by simp only [toTy, ofTy, back_toLTy x0, back_toTy x1]
  | .ADTType x0 x1 => by simp only [toTy, ofTy, back_toLTy x1]
  | .RefinementType x0 x1 x2 => by simp only [toTy, ofTy, back_toTy x1, back_toExpr x2]
  | .PropType => by simp only [toTy, ofTy]
  | .PiType x0 x1 => by simp only [toTy, ofTy, back_toLParam x0, back_toTy x1]
  | .SigmaType x0 x1 => by simp only [toTy, ofTy, back_toLParam x0, back_toTy x1]
theorem back_toParam : ∀ x : Param, ofParam (toParam x) = x
  | .Param x0 x1 => by simp only [toParam, ofParam, back_toTy x1]
theorem back_toExpr : ∀ x : Expr, ofExpr (toExpr x) = x
  | .Assume x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Variable x0 => by simp only [toExpr, ofExpr]
  | .Let x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x1, back_toExpr x2]
  | .Application x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toLExpr x1]
  | .Lambda x0 x1 => by simp only [toExpr, ofExpr, back_toLParam x0, back_toExpr x1]
  | .Forall x0 x1 => by simp only [toExpr, ofExpr, back_toLParam x0, back_toExpr x1]
  | .UninterpretedCall x0 x1 x2 => by simp only [toExpr, ofExpr, back_toLTy x1, back_toLExpr x2]
  | .Error => by simp only [toExpr, ofExpr]
  | .FunctionInvocation x0 x1 x2 => by simp only [toExpr, ofExpr, back_toLTy x1, back_toLExpr x2]
  | .IfExpr x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .CharLiteral x0 => by simp only [toExpr, ofExpr]
  | .BVLiteral x0 x1 x2 => by simp only [toExpr, ofExpr]
  | .IntegerLiteral x0 => by simp only [toExpr, ofExpr]
  | .FractionLiteral x0 x1 => by simp only [toExpr, ofExpr]
  | .FPLiteral x0 x1 x2 => by simp only [toExpr, ofExpr]
  | .BooleanLiteral x0 => by simp only [toExpr, ofExpr]
  | .StringLiteral x0 => by simp only [toExpr, ofExpr]
  | .UnitLiteral => by simp only [toExpr, ofExpr]
  | .RoundNearestTiesToEven => by simp only [toExpr, ofExpr]
  | .RoundNearestTiesToAway => by simp only [toExpr, ofExpr]
  | .RoundTowardPositive => by simp only [toExpr, ofExpr]
  | .RoundTowardNegative => by simp only [toExpr, ofExpr]
  | .RoundTowardZero => by simp only [toExpr, ofExpr]
  | .ADT x0 x1 x2 => by simp only [toExpr, ofExpr, back_toLTy x1, back_toLExpr x2]
  | .IsConstructor x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .ADTSelector x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .Equals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .And x0 => by simp only [toExpr, ofExpr, back_toLExpr x0]
  | .Or x0 => by simp only [toExpr, ofExpr, back_toLExpr x0]
  | .Implies x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Not x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .StringConcat x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .SubString x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .StringLength x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .Plus x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Minus x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .UMinus x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .Times x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Division x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Remainder x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Modulo x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .LessThan x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .GreaterThan x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .LessEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .GreaterEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVNot x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .BVAnd x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVOr x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVXor x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVShiftLeft x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVAShiftRight x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVLShiftRight x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BVNarrowingCast x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .BVWideningCast x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .BVUnsignedToSigned x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .BVSignedToUnsigned x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .BVToInt x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .IntToBV x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x2]
  | .FPEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPAdd x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .FPSub x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .FPUMinus x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2, back_toExpr x3]
  | .FPMul x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .FPDiv x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .FPAbs x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPMax x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPMin x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPRound x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .Sqrt x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPCast x0 x1 x2 x3 => by simp only [toExpr, ofExpr, back_toExpr x2, back_toExpr x3]
  | .FPFromBinary x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x2]
  | .FPToBV x0 x1 x2 x3 => by simp only [toExpr, ofExpr, back_toExpr x2, back_toExpr x3]
  | .FPToReal x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPLessThan x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPGreaterThan x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPLessEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPGreaterEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FPIsZero x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsInfinite x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsNaN x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsNegative x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsPositive x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsNormal x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FPIsSubnormal x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .Tuple x0 => by simp only [toExpr, ofExpr, back_toLExpr x0]
  | .TupleSelect x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .FiniteSet x0 x1 => by simp only [toExpr, ofExpr, back_toLExpr x0, back_toTy x1]
  | .SetAdd x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .ElementOfSet x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .SubsetOf x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .SetIntersection x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .SetUnion x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .SetDifference x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FiniteBag x0 x1 => by simp only [toExpr, ofExpr, back_toLExprPair x0, back_toTy x1]
  | .BagAdd x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .MultiplicityInBag x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BagIntersection x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BagUnion x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .BagDifference x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .FiniteMap x0 x1 x2 x3 => by simp only [toExpr, ofExpr, back_toLExprPair x0, back_toExpr x1, back_toTy x2, back_toTy x3]
  | .MapApply x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .MapUpdated x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .MapMerge x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
theorem back_toExprPair : ∀ x : ExprPair, ofExprPair (toExprPair x) = x
  | .ExprPair x0 x1 => by simp only [toExprPair, ofExprPair, back_toExpr x0, back_toExpr x1]
theorem back_toLTy : ∀ x : List Ty, ofLTy (toLTy x) = x
  | [] => by simp only [toLTy, ofLTy]
  | x :: xs => by simp only [toLTy, ofLTy, back_toTy x, back_toLTy xs]
theorem back_toLParam : ∀ x : List Param, ofLParam (toLParam x) = x
  | [] => by simp only [toLParam, ofLParam]
  | x :: xs => by simp only [toLParam, ofLParam, back_toParam x, back_toLParam xs]
theorem back_toLExpr : ∀ x : List Expr, ofLExpr (toLExpr x) = x
  | [] => by simp only [toLExpr, ofLExpr]
  | x :: xs => by simp only [toLExpr, ofLExpr, back_toExpr x, back_toLExpr xs]
theorem back_toLExprPair : ∀ x : List ExprPair, ofLExprPair (toLExprPair x) = x
  | [] => by simp only [toLExprPair, ofLExprPair]
  | x :: xs => by simp only [toLExprPair, ofLExprPair, back_toExprPair x, back_toLExprPair xs]
end

instance : Countable Ty :=
  Function.Injective.countable (f := toTy) (Function.LeftInverse.injective back_toTy)
instance : Countable Param :=
  Function.Injective.countable (f := toParam) (Function.LeftInverse.injective back_toParam)
instance : Countable Expr :=
  Function.Injective.countable (f := toExpr) (Function.LeftInverse.injective back_toExpr)
instance : Countable ExprPair :=
  Function.Injective.countable (f := toExprPair) (Function.LeftInverse.injective back_toExprPair)

mutual
inductive MTypeBinding : Type where
  | TypeBinding : Id → Ty → MLTypeBinding → MTypeBinding
inductive MLTypeBinding : Type where
  | nil : MLTypeBinding
  | cons : MTypeBinding → MLTypeBinding → MLTypeBinding
end

set_option maxHeartbeats 0 in
deriving instance Countable for MTypeBinding, MLTypeBinding

mutual
def toTypeBinding : TypeBinding → MTypeBinding
  | .TypeBinding x0 x1 x2 => .TypeBinding (x0) (x1) (toLTypeBinding x2)
def toLTypeBinding : List TypeBinding → MLTypeBinding
  | [] => .nil
  | x :: xs => .cons (toTypeBinding x) (toLTypeBinding xs)
end

mutual
def ofTypeBinding : MTypeBinding → TypeBinding
  | .TypeBinding x0 x1 x2 => .TypeBinding (x0) (x1) (ofLTypeBinding x2)
def ofLTypeBinding : MLTypeBinding → List TypeBinding
  | .nil => []
  | .cons x xs => ofTypeBinding x :: ofLTypeBinding xs
end

mutual
theorem back_toTypeBinding : ∀ x : TypeBinding, ofTypeBinding (toTypeBinding x) = x
  | .TypeBinding x0 x1 x2 => by simp only [toTypeBinding, ofTypeBinding, back_toLTypeBinding x2]
theorem back_toLTypeBinding : ∀ x : List TypeBinding, ofLTypeBinding (toLTypeBinding x) = x
  | [] => by simp only [toLTypeBinding, ofLTypeBinding]
  | x :: xs => by simp only [toLTypeBinding, ofLTypeBinding, back_toTypeBinding x, back_toLTypeBinding xs]
end

instance : Countable TypeBinding :=
  Function.Injective.countable (f := toTypeBinding) (Function.LeftInverse.injective back_toTypeBinding)

mutual
inductive MValue : Type where
  | IntV : Int → MValue
  | BoolV : Bool → MValue
  | UnitV : MValue
  | CharV : Int → MValue
  | RealV : Int → Int → MValue
  | StringV : List Int → MValue
  | BVV : Bool → Int → Int → MValue
  | FPV : Int → Int → Int → MValue
  | RoundingModeV : RoundingMode → MValue
  | TupleV : MLValue → MValue
  | ClosureV : List Param → Expr → MEnv → MValue
  | SetV : Ty → MLValue → MValue
  | BagV : Ty → MLBagEntry → MValue
  | MapV : Ty → Ty → MLMapEntry → MValue → MValue
  | ADTV : Id → List Ty → MLValue → MValue
inductive MBagEntry : Type where
  | BagEntry : MValue → Int → MBagEntry
inductive MMapEntry : Type where
  | MapEntry : MValue → MValue → MMapEntry
inductive MBinding : Type where
  | Binding : Id → MValue → MBinding
inductive MEnv : Type where
  | Env : List TypeBinding → MLBinding → MEnv
inductive MLValue : Type where
  | nil : MLValue
  | cons : MValue → MLValue → MLValue
inductive MLBagEntry : Type where
  | nil : MLBagEntry
  | cons : MBagEntry → MLBagEntry → MLBagEntry
inductive MLMapEntry : Type where
  | nil : MLMapEntry
  | cons : MMapEntry → MLMapEntry → MLMapEntry
inductive MLBinding : Type where
  | nil : MLBinding
  | cons : MBinding → MLBinding → MLBinding
end

set_option maxHeartbeats 0 in
deriving instance Countable for MValue, MBagEntry, MMapEntry, MBinding, MEnv, MLValue, MLBagEntry, MLMapEntry, MLBinding

mutual
def toValue : Value → MValue
  | .IntV x0 => .IntV (x0)
  | .BoolV x0 => .BoolV (x0)
  | .UnitV => .UnitV
  | .CharV x0 => .CharV (x0)
  | .RealV x0 x1 => .RealV (x0) (x1)
  | .StringV x0 => .StringV (x0)
  | .BVV x0 x1 x2 => .BVV (x0) (x1) (x2)
  | .FPV x0 x1 x2 => .FPV (x0) (x1) (x2)
  | .RoundingModeV x0 => .RoundingModeV (x0)
  | .TupleV x0 => .TupleV (toLValue x0)
  | .ClosureV x0 x1 x2 => .ClosureV (x0) (x1) (toEnv x2)
  | .SetV x0 x1 => .SetV (x0) (toLValue x1)
  | .BagV x0 x1 => .BagV (x0) (toLBagEntry x1)
  | .MapV x0 x1 x2 x3 => .MapV (x0) (x1) (toLMapEntry x2) (toValue x3)
  | .ADTV x0 x1 x2 => .ADTV (x0) (x1) (toLValue x2)
def toBagEntry : BagEntry → MBagEntry
  | .BagEntry x0 x1 => .BagEntry (toValue x0) (x1)
def toMapEntry : MapEntry → MMapEntry
  | .MapEntry x0 x1 => .MapEntry (toValue x0) (toValue x1)
def toBinding : Binding → MBinding
  | .Binding x0 x1 => .Binding (x0) (toValue x1)
def toEnv : Env → MEnv
  | .Env x0 x1 => .Env (x0) (toLBinding x1)
def toLValue : List Value → MLValue
  | [] => .nil
  | x :: xs => .cons (toValue x) (toLValue xs)
def toLBagEntry : List BagEntry → MLBagEntry
  | [] => .nil
  | x :: xs => .cons (toBagEntry x) (toLBagEntry xs)
def toLMapEntry : List MapEntry → MLMapEntry
  | [] => .nil
  | x :: xs => .cons (toMapEntry x) (toLMapEntry xs)
def toLBinding : List Binding → MLBinding
  | [] => .nil
  | x :: xs => .cons (toBinding x) (toLBinding xs)
end

mutual
def ofValue : MValue → Value
  | .IntV x0 => .IntV (x0)
  | .BoolV x0 => .BoolV (x0)
  | .UnitV => .UnitV
  | .CharV x0 => .CharV (x0)
  | .RealV x0 x1 => .RealV (x0) (x1)
  | .StringV x0 => .StringV (x0)
  | .BVV x0 x1 x2 => .BVV (x0) (x1) (x2)
  | .FPV x0 x1 x2 => .FPV (x0) (x1) (x2)
  | .RoundingModeV x0 => .RoundingModeV (x0)
  | .TupleV x0 => .TupleV (ofLValue x0)
  | .ClosureV x0 x1 x2 => .ClosureV (x0) (x1) (ofEnv x2)
  | .SetV x0 x1 => .SetV (x0) (ofLValue x1)
  | .BagV x0 x1 => .BagV (x0) (ofLBagEntry x1)
  | .MapV x0 x1 x2 x3 => .MapV (x0) (x1) (ofLMapEntry x2) (ofValue x3)
  | .ADTV x0 x1 x2 => .ADTV (x0) (x1) (ofLValue x2)
def ofBagEntry : MBagEntry → BagEntry
  | .BagEntry x0 x1 => .BagEntry (ofValue x0) (x1)
def ofMapEntry : MMapEntry → MapEntry
  | .MapEntry x0 x1 => .MapEntry (ofValue x0) (ofValue x1)
def ofBinding : MBinding → Binding
  | .Binding x0 x1 => .Binding (x0) (ofValue x1)
def ofEnv : MEnv → Env
  | .Env x0 x1 => .Env (x0) (ofLBinding x1)
def ofLValue : MLValue → List Value
  | .nil => []
  | .cons x xs => ofValue x :: ofLValue xs
def ofLBagEntry : MLBagEntry → List BagEntry
  | .nil => []
  | .cons x xs => ofBagEntry x :: ofLBagEntry xs
def ofLMapEntry : MLMapEntry → List MapEntry
  | .nil => []
  | .cons x xs => ofMapEntry x :: ofLMapEntry xs
def ofLBinding : MLBinding → List Binding
  | .nil => []
  | .cons x xs => ofBinding x :: ofLBinding xs
end

mutual
theorem back_toValue : ∀ x : Value, ofValue (toValue x) = x
  | .IntV x0 => by simp only [toValue, ofValue]
  | .BoolV x0 => by simp only [toValue, ofValue]
  | .UnitV => by simp only [toValue, ofValue]
  | .CharV x0 => by simp only [toValue, ofValue]
  | .RealV x0 x1 => by simp only [toValue, ofValue]
  | .StringV x0 => by simp only [toValue, ofValue]
  | .BVV x0 x1 x2 => by simp only [toValue, ofValue]
  | .FPV x0 x1 x2 => by simp only [toValue, ofValue]
  | .RoundingModeV x0 => by simp only [toValue, ofValue]
  | .TupleV x0 => by simp only [toValue, ofValue, back_toLValue x0]
  | .ClosureV x0 x1 x2 => by simp only [toValue, ofValue, back_toEnv x2]
  | .SetV x0 x1 => by simp only [toValue, ofValue, back_toLValue x1]
  | .BagV x0 x1 => by simp only [toValue, ofValue, back_toLBagEntry x1]
  | .MapV x0 x1 x2 x3 => by simp only [toValue, ofValue, back_toLMapEntry x2, back_toValue x3]
  | .ADTV x0 x1 x2 => by simp only [toValue, ofValue, back_toLValue x2]
theorem back_toBagEntry : ∀ x : BagEntry, ofBagEntry (toBagEntry x) = x
  | .BagEntry x0 x1 => by simp only [toBagEntry, ofBagEntry, back_toValue x0]
theorem back_toMapEntry : ∀ x : MapEntry, ofMapEntry (toMapEntry x) = x
  | .MapEntry x0 x1 => by simp only [toMapEntry, ofMapEntry, back_toValue x0, back_toValue x1]
theorem back_toBinding : ∀ x : Binding, ofBinding (toBinding x) = x
  | .Binding x0 x1 => by simp only [toBinding, ofBinding, back_toValue x1]
theorem back_toEnv : ∀ x : Env, ofEnv (toEnv x) = x
  | .Env x0 x1 => by simp only [toEnv, ofEnv, back_toLBinding x1]
theorem back_toLValue : ∀ x : List Value, ofLValue (toLValue x) = x
  | [] => by simp only [toLValue, ofLValue]
  | x :: xs => by simp only [toLValue, ofLValue, back_toValue x, back_toLValue xs]
theorem back_toLBagEntry : ∀ x : List BagEntry, ofLBagEntry (toLBagEntry x) = x
  | [] => by simp only [toLBagEntry, ofLBagEntry]
  | x :: xs => by simp only [toLBagEntry, ofLBagEntry, back_toBagEntry x, back_toLBagEntry xs]
theorem back_toLMapEntry : ∀ x : List MapEntry, ofLMapEntry (toLMapEntry x) = x
  | [] => by simp only [toLMapEntry, ofLMapEntry]
  | x :: xs => by simp only [toLMapEntry, ofLMapEntry, back_toMapEntry x, back_toLMapEntry xs]
theorem back_toLBinding : ∀ x : List Binding, ofLBinding (toLBinding x) = x
  | [] => by simp only [toLBinding, ofLBinding]
  | x :: xs => by simp only [toLBinding, ofLBinding, back_toBinding x, back_toLBinding xs]
end

instance : Countable Value :=
  Function.Injective.countable (f := toValue) (Function.LeftInverse.injective back_toValue)
instance : Countable BagEntry :=
  Function.Injective.countable (f := toBagEntry) (Function.LeftInverse.injective back_toBagEntry)
instance : Countable MapEntry :=
  Function.Injective.countable (f := toMapEntry) (Function.LeftInverse.injective back_toMapEntry)
instance : Countable Binding :=
  Function.Injective.countable (f := toBinding) (Function.LeftInverse.injective back_toBinding)
instance : Countable Env :=
  Function.Injective.countable (f := toEnv) (Function.LeftInverse.injective back_toEnv)

/-- An injection of the values into the integers. -/
noncomputable def valueCode : Value → Int :=
  fun v => (Classical.choose (Countable.exists_injective_nat Value) v : Int)

theorem valueCode_inj : Function.Injective valueCode := fun _ _ h =>
  Classical.choose_spec (Countable.exists_injective_nat Value) (Int.ofNat_inj.mp h)

end Inox.Countable
