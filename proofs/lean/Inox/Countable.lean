/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MonoAll
public import Inox.Mathlib.Countable
import all Inox.Semantics

@[expose] public section


/-!
# The values of Inox are countable

The types of the semantics are nested inductive types, which the `Countable` deriving handler
doesn't take. Each group of them is mirrored by a mutual inductive type without nesting, where a
list is a type of the group, so the handler derives that it is countable, and a type of the
semantics is sent to its mirror injectively, as the mirror is sent back to it (`back_to`). The
mirror of `Expr` has one constructor per shape of fields, whose first field is the index of the
constructor of `Expr` among those of that shape, so the handler has fewer constructors to tell
apart. So there is an injection of the values into the integers (`valueCode`), the codes that
the query of the solver gives to closures.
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
  | node_ee : ℕ → MExpr → MExpr → MExpr
  | node_d : ℕ → Id → MExpr
  | node_dee : ℕ → Id → MExpr → MExpr → MExpr
  | node_ex : ℕ → MExpr → MLExpr → MExpr
  | node_pe : ℕ → MLParam → MExpr → MExpr
  | node_dux : ℕ → Id → MLTy → MLExpr → MExpr
  | leaf : ℕ → MExpr
  | node_eee : ℕ → MExpr → MExpr → MExpr → MExpr
  | node_i : ℕ → Int → MExpr
  | node_bii : ℕ → Bool → Int → Int → MExpr
  | node_ii : ℕ → Int → Int → MExpr
  | node_iii : ℕ → Int → Int → Int → MExpr
  | node_b : ℕ → Bool → MExpr
  | node_s : ℕ → List Int → MExpr
  | node_ed : ℕ → MExpr → Id → MExpr
  | node_x : ℕ → MLExpr → MExpr
  | node_e : ℕ → MExpr → MExpr
  | node_ei : ℕ → MExpr → Int → MExpr
  | node_ibe : ℕ → Int → Bool → MExpr → MExpr
  | node_eeee : ℕ → MExpr → MExpr → MExpr → MExpr → MExpr
  | node_iiee : ℕ → Int → Int → MExpr → MExpr → MExpr
  | node_iie : ℕ → Int → Int → MExpr → MExpr
  | node_ibee : ℕ → Int → Bool → MExpr → MExpr → MExpr
  | node_xt : ℕ → MLExpr → MTy → MExpr
  | node_yt : ℕ → MLExprPair → MTy → MExpr
  | node_yett : ℕ → MLExprPair → MExpr → MTy → MTy → MExpr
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
  | .Assume x0 x1 => .node_ee 0 (toExpr x0) (toExpr x1)
  | .Variable x0 => .node_d 0 (x0)
  | .Let x0 x1 x2 => .node_dee 0 (x0) (toExpr x1) (toExpr x2)
  | .Application x0 x1 => .node_ex 0 (toExpr x0) (toLExpr x1)
  | .Lambda x0 x1 => .node_pe 0 (toLParam x0) (toExpr x1)
  | .Forall x0 x1 => .node_pe 1 (toLParam x0) (toExpr x1)
  | .UninterpretedCall x0 x1 x2 => .node_dux 0 (x0) (toLTy x1) (toLExpr x2)
  | .Error => .leaf 0
  | .FunctionInvocation x0 x1 x2 => .node_dux 1 (x0) (toLTy x1) (toLExpr x2)
  | .IfExpr x0 x1 x2 => .node_eee 0 (toExpr x0) (toExpr x1) (toExpr x2)
  | .CharLiteral x0 => .node_i 0 (x0)
  | .BVLiteral x0 x1 x2 => .node_bii 0 (x0) (x1) (x2)
  | .IntegerLiteral x0 => .node_i 1 (x0)
  | .FractionLiteral x0 x1 => .node_ii 0 (x0) (x1)
  | .FPLiteral x0 x1 x2 => .node_iii 0 (x0) (x1) (x2)
  | .BooleanLiteral x0 => .node_b 0 (x0)
  | .StringLiteral x0 => .node_s 0 (x0)
  | .UnitLiteral => .leaf 1
  | .RoundNearestTiesToEven => .leaf 2
  | .RoundNearestTiesToAway => .leaf 3
  | .RoundTowardPositive => .leaf 4
  | .RoundTowardNegative => .leaf 5
  | .RoundTowardZero => .leaf 6
  | .ADT x0 x1 x2 => .node_dux 2 (x0) (toLTy x1) (toLExpr x2)
  | .IsConstructor x0 x1 => .node_ed 0 (toExpr x0) (x1)
  | .ADTSelector x0 x1 => .node_ed 1 (toExpr x0) (x1)
  | .Equals x0 x1 => .node_ee 1 (toExpr x0) (toExpr x1)
  | .And x0 => .node_x 0 (toLExpr x0)
  | .Or x0 => .node_x 1 (toLExpr x0)
  | .Implies x0 x1 => .node_ee 2 (toExpr x0) (toExpr x1)
  | .Not x0 => .node_e 0 (toExpr x0)
  | .StringConcat x0 x1 => .node_ee 3 (toExpr x0) (toExpr x1)
  | .SubString x0 x1 x2 => .node_eee 1 (toExpr x0) (toExpr x1) (toExpr x2)
  | .StringLength x0 => .node_e 1 (toExpr x0)
  | .Plus x0 x1 => .node_ee 4 (toExpr x0) (toExpr x1)
  | .Minus x0 x1 => .node_ee 5 (toExpr x0) (toExpr x1)
  | .UMinus x0 => .node_e 2 (toExpr x0)
  | .Times x0 x1 => .node_ee 6 (toExpr x0) (toExpr x1)
  | .Division x0 x1 => .node_ee 7 (toExpr x0) (toExpr x1)
  | .Remainder x0 x1 => .node_ee 8 (toExpr x0) (toExpr x1)
  | .Modulo x0 x1 => .node_ee 9 (toExpr x0) (toExpr x1)
  | .LessThan x0 x1 => .node_ee 10 (toExpr x0) (toExpr x1)
  | .GreaterThan x0 x1 => .node_ee 11 (toExpr x0) (toExpr x1)
  | .LessEquals x0 x1 => .node_ee 12 (toExpr x0) (toExpr x1)
  | .GreaterEquals x0 x1 => .node_ee 13 (toExpr x0) (toExpr x1)
  | .BVNot x0 => .node_e 3 (toExpr x0)
  | .BVAnd x0 x1 => .node_ee 14 (toExpr x0) (toExpr x1)
  | .BVOr x0 x1 => .node_ee 15 (toExpr x0) (toExpr x1)
  | .BVXor x0 x1 => .node_ee 16 (toExpr x0) (toExpr x1)
  | .BVShiftLeft x0 x1 => .node_ee 17 (toExpr x0) (toExpr x1)
  | .BVAShiftRight x0 x1 => .node_ee 18 (toExpr x0) (toExpr x1)
  | .BVLShiftRight x0 x1 => .node_ee 19 (toExpr x0) (toExpr x1)
  | .BVNarrowingCast x0 x1 => .node_ei 0 (toExpr x0) (x1)
  | .BVWideningCast x0 x1 => .node_ei 1 (toExpr x0) (x1)
  | .BVUnsignedToSigned x0 => .node_e 4 (toExpr x0)
  | .BVSignedToUnsigned x0 => .node_e 5 (toExpr x0)
  | .BVToInt x0 => .node_e 6 (toExpr x0)
  | .IntToBV x0 x1 x2 => .node_ibe 0 (x0) (x1) (toExpr x2)
  | .FPEquals x0 x1 => .node_ee 20 (toExpr x0) (toExpr x1)
  | .FPAdd x0 x1 x2 => .node_eee 2 (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPSub x0 x1 x2 => .node_eee 3 (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPUMinus x0 => .node_e 7 (toExpr x0)
  | .FPFMA x0 x1 x2 x3 => .node_eeee 0 (toExpr x0) (toExpr x1) (toExpr x2) (toExpr x3)
  | .FPMul x0 x1 x2 => .node_eee 4 (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPDiv x0 x1 x2 => .node_eee 5 (toExpr x0) (toExpr x1) (toExpr x2)
  | .FPAbs x0 => .node_e 8 (toExpr x0)
  | .FPMax x0 x1 => .node_ee 21 (toExpr x0) (toExpr x1)
  | .FPMin x0 x1 => .node_ee 22 (toExpr x0) (toExpr x1)
  | .FPRound x0 x1 => .node_ee 23 (toExpr x0) (toExpr x1)
  | .Sqrt x0 x1 => .node_ee 24 (toExpr x0) (toExpr x1)
  | .FPCast x0 x1 x2 x3 => .node_iiee 0 (x0) (x1) (toExpr x2) (toExpr x3)
  | .FPFromBinary x0 x1 x2 => .node_iie 0 (x0) (x1) (toExpr x2)
  | .FPToBV x0 x1 x2 x3 => .node_ibee 0 (x0) (x1) (toExpr x2) (toExpr x3)
  | .FPToReal x0 => .node_e 9 (toExpr x0)
  | .FPLessThan x0 x1 => .node_ee 25 (toExpr x0) (toExpr x1)
  | .FPGreaterThan x0 x1 => .node_ee 26 (toExpr x0) (toExpr x1)
  | .FPLessEquals x0 x1 => .node_ee 27 (toExpr x0) (toExpr x1)
  | .FPGreaterEquals x0 x1 => .node_ee 28 (toExpr x0) (toExpr x1)
  | .FPIsZero x0 => .node_e 10 (toExpr x0)
  | .FPIsInfinite x0 => .node_e 11 (toExpr x0)
  | .FPIsNaN x0 => .node_e 12 (toExpr x0)
  | .FPIsNegative x0 => .node_e 13 (toExpr x0)
  | .FPIsPositive x0 => .node_e 14 (toExpr x0)
  | .FPIsNormal x0 => .node_e 15 (toExpr x0)
  | .FPIsSubnormal x0 => .node_e 16 (toExpr x0)
  | .Tuple x0 => .node_x 2 (toLExpr x0)
  | .TupleSelect x0 x1 => .node_ei 2 (toExpr x0) (x1)
  | .FiniteSet x0 x1 => .node_xt 0 (toLExpr x0) (toTy x1)
  | .SetAdd x0 x1 => .node_ee 29 (toExpr x0) (toExpr x1)
  | .ElementOfSet x0 x1 => .node_ee 30 (toExpr x0) (toExpr x1)
  | .SubsetOf x0 x1 => .node_ee 31 (toExpr x0) (toExpr x1)
  | .SetIntersection x0 x1 => .node_ee 32 (toExpr x0) (toExpr x1)
  | .SetUnion x0 x1 => .node_ee 33 (toExpr x0) (toExpr x1)
  | .SetDifference x0 x1 => .node_ee 34 (toExpr x0) (toExpr x1)
  | .FiniteBag x0 x1 => .node_yt 0 (toLExprPair x0) (toTy x1)
  | .BagAdd x0 x1 => .node_ee 35 (toExpr x0) (toExpr x1)
  | .MultiplicityInBag x0 x1 => .node_ee 36 (toExpr x0) (toExpr x1)
  | .BagIntersection x0 x1 => .node_ee 37 (toExpr x0) (toExpr x1)
  | .BagUnion x0 x1 => .node_ee 38 (toExpr x0) (toExpr x1)
  | .BagDifference x0 x1 => .node_ee 39 (toExpr x0) (toExpr x1)
  | .FiniteMap x0 x1 x2 x3 => .node_yett 0 (toLExprPair x0) (toExpr x1) (toTy x2) (toTy x3)
  | .MapApply x0 x1 => .node_ee 40 (toExpr x0) (toExpr x1)
  | .MapUpdated x0 x1 x2 => .node_eee 6 (toExpr x0) (toExpr x1) (toExpr x2)
  | .MapMerge x0 x1 x2 => .node_eee 7 (toExpr x0) (toExpr x1) (toExpr x2)
  | .PropAnd x0 => .node_x 3 (toLExpr x0)
  | .PropOr x0 => .node_x 4 (toLExpr x0)
  | .PropImplies x0 x1 => .node_ee 41 (toExpr x0) (toExpr x1)
  | .PropNot x0 => .node_e 17 (toExpr x0)
  | .PropEquals x0 x1 => .node_ee 42 (toExpr x0) (toExpr x1)
  | .PropIf x0 x1 x2 => .node_eee 8 (toExpr x0) (toExpr x1) (toExpr x2)
  | .PropAssume x0 x1 => .node_ee 43 (toExpr x0) (toExpr x1)
  | .ExtEquals x0 x1 => .node_ee 44 (toExpr x0) (toExpr x1)
  | .ExtElementOfSet x0 x1 => .node_ee 45 (toExpr x0) (toExpr x1)
  | .ExtSubsetOf x0 x1 => .node_ee 46 (toExpr x0) (toExpr x1)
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
  | .node_ee 0 x0 x1 => .Assume (ofExpr x0) (ofExpr x1)
  | .node_d 0 x0 => .Variable (x0)
  | .node_dee 0 x0 x1 x2 => .Let (x0) (ofExpr x1) (ofExpr x2)
  | .node_ex 0 x0 x1 => .Application (ofExpr x0) (ofLExpr x1)
  | .node_pe 0 x0 x1 => .Lambda (ofLParam x0) (ofExpr x1)
  | .node_pe 1 x0 x1 => .Forall (ofLParam x0) (ofExpr x1)
  | .node_dux 0 x0 x1 x2 => .UninterpretedCall (x0) (ofLTy x1) (ofLExpr x2)
  | .leaf 0 => .Error
  | .node_dux 1 x0 x1 x2 => .FunctionInvocation (x0) (ofLTy x1) (ofLExpr x2)
  | .node_eee 0 x0 x1 x2 => .IfExpr (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_i 0 x0 => .CharLiteral (x0)
  | .node_bii 0 x0 x1 x2 => .BVLiteral (x0) (x1) (x2)
  | .node_i 1 x0 => .IntegerLiteral (x0)
  | .node_ii 0 x0 x1 => .FractionLiteral (x0) (x1)
  | .node_iii 0 x0 x1 x2 => .FPLiteral (x0) (x1) (x2)
  | .node_b 0 x0 => .BooleanLiteral (x0)
  | .node_s 0 x0 => .StringLiteral (x0)
  | .leaf 1 => .UnitLiteral
  | .leaf 2 => .RoundNearestTiesToEven
  | .leaf 3 => .RoundNearestTiesToAway
  | .leaf 4 => .RoundTowardPositive
  | .leaf 5 => .RoundTowardNegative
  | .leaf 6 => .RoundTowardZero
  | .node_dux 2 x0 x1 x2 => .ADT (x0) (ofLTy x1) (ofLExpr x2)
  | .node_ed 0 x0 x1 => .IsConstructor (ofExpr x0) (x1)
  | .node_ed 1 x0 x1 => .ADTSelector (ofExpr x0) (x1)
  | .node_ee 1 x0 x1 => .Equals (ofExpr x0) (ofExpr x1)
  | .node_x 0 x0 => .And (ofLExpr x0)
  | .node_x 1 x0 => .Or (ofLExpr x0)
  | .node_ee 2 x0 x1 => .Implies (ofExpr x0) (ofExpr x1)
  | .node_e 0 x0 => .Not (ofExpr x0)
  | .node_ee 3 x0 x1 => .StringConcat (ofExpr x0) (ofExpr x1)
  | .node_eee 1 x0 x1 x2 => .SubString (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_e 1 x0 => .StringLength (ofExpr x0)
  | .node_ee 4 x0 x1 => .Plus (ofExpr x0) (ofExpr x1)
  | .node_ee 5 x0 x1 => .Minus (ofExpr x0) (ofExpr x1)
  | .node_e 2 x0 => .UMinus (ofExpr x0)
  | .node_ee 6 x0 x1 => .Times (ofExpr x0) (ofExpr x1)
  | .node_ee 7 x0 x1 => .Division (ofExpr x0) (ofExpr x1)
  | .node_ee 8 x0 x1 => .Remainder (ofExpr x0) (ofExpr x1)
  | .node_ee 9 x0 x1 => .Modulo (ofExpr x0) (ofExpr x1)
  | .node_ee 10 x0 x1 => .LessThan (ofExpr x0) (ofExpr x1)
  | .node_ee 11 x0 x1 => .GreaterThan (ofExpr x0) (ofExpr x1)
  | .node_ee 12 x0 x1 => .LessEquals (ofExpr x0) (ofExpr x1)
  | .node_ee 13 x0 x1 => .GreaterEquals (ofExpr x0) (ofExpr x1)
  | .node_e 3 x0 => .BVNot (ofExpr x0)
  | .node_ee 14 x0 x1 => .BVAnd (ofExpr x0) (ofExpr x1)
  | .node_ee 15 x0 x1 => .BVOr (ofExpr x0) (ofExpr x1)
  | .node_ee 16 x0 x1 => .BVXor (ofExpr x0) (ofExpr x1)
  | .node_ee 17 x0 x1 => .BVShiftLeft (ofExpr x0) (ofExpr x1)
  | .node_ee 18 x0 x1 => .BVAShiftRight (ofExpr x0) (ofExpr x1)
  | .node_ee 19 x0 x1 => .BVLShiftRight (ofExpr x0) (ofExpr x1)
  | .node_ei 0 x0 x1 => .BVNarrowingCast (ofExpr x0) (x1)
  | .node_ei 1 x0 x1 => .BVWideningCast (ofExpr x0) (x1)
  | .node_e 4 x0 => .BVUnsignedToSigned (ofExpr x0)
  | .node_e 5 x0 => .BVSignedToUnsigned (ofExpr x0)
  | .node_e 6 x0 => .BVToInt (ofExpr x0)
  | .node_ibe 0 x0 x1 x2 => .IntToBV (x0) (x1) (ofExpr x2)
  | .node_ee 20 x0 x1 => .FPEquals (ofExpr x0) (ofExpr x1)
  | .node_eee 2 x0 x1 x2 => .FPAdd (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_eee 3 x0 x1 x2 => .FPSub (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_e 7 x0 => .FPUMinus (ofExpr x0)
  | .node_eeee 0 x0 x1 x2 x3 => .FPFMA (ofExpr x0) (ofExpr x1) (ofExpr x2) (ofExpr x3)
  | .node_eee 4 x0 x1 x2 => .FPMul (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_eee 5 x0 x1 x2 => .FPDiv (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_e 8 x0 => .FPAbs (ofExpr x0)
  | .node_ee 21 x0 x1 => .FPMax (ofExpr x0) (ofExpr x1)
  | .node_ee 22 x0 x1 => .FPMin (ofExpr x0) (ofExpr x1)
  | .node_ee 23 x0 x1 => .FPRound (ofExpr x0) (ofExpr x1)
  | .node_ee 24 x0 x1 => .Sqrt (ofExpr x0) (ofExpr x1)
  | .node_iiee 0 x0 x1 x2 x3 => .FPCast (x0) (x1) (ofExpr x2) (ofExpr x3)
  | .node_iie 0 x0 x1 x2 => .FPFromBinary (x0) (x1) (ofExpr x2)
  | .node_ibee 0 x0 x1 x2 x3 => .FPToBV (x0) (x1) (ofExpr x2) (ofExpr x3)
  | .node_e 9 x0 => .FPToReal (ofExpr x0)
  | .node_ee 25 x0 x1 => .FPLessThan (ofExpr x0) (ofExpr x1)
  | .node_ee 26 x0 x1 => .FPGreaterThan (ofExpr x0) (ofExpr x1)
  | .node_ee 27 x0 x1 => .FPLessEquals (ofExpr x0) (ofExpr x1)
  | .node_ee 28 x0 x1 => .FPGreaterEquals (ofExpr x0) (ofExpr x1)
  | .node_e 10 x0 => .FPIsZero (ofExpr x0)
  | .node_e 11 x0 => .FPIsInfinite (ofExpr x0)
  | .node_e 12 x0 => .FPIsNaN (ofExpr x0)
  | .node_e 13 x0 => .FPIsNegative (ofExpr x0)
  | .node_e 14 x0 => .FPIsPositive (ofExpr x0)
  | .node_e 15 x0 => .FPIsNormal (ofExpr x0)
  | .node_e 16 x0 => .FPIsSubnormal (ofExpr x0)
  | .node_x 2 x0 => .Tuple (ofLExpr x0)
  | .node_ei 2 x0 x1 => .TupleSelect (ofExpr x0) (x1)
  | .node_xt 0 x0 x1 => .FiniteSet (ofLExpr x0) (ofTy x1)
  | .node_ee 29 x0 x1 => .SetAdd (ofExpr x0) (ofExpr x1)
  | .node_ee 30 x0 x1 => .ElementOfSet (ofExpr x0) (ofExpr x1)
  | .node_ee 31 x0 x1 => .SubsetOf (ofExpr x0) (ofExpr x1)
  | .node_ee 32 x0 x1 => .SetIntersection (ofExpr x0) (ofExpr x1)
  | .node_ee 33 x0 x1 => .SetUnion (ofExpr x0) (ofExpr x1)
  | .node_ee 34 x0 x1 => .SetDifference (ofExpr x0) (ofExpr x1)
  | .node_yt 0 x0 x1 => .FiniteBag (ofLExprPair x0) (ofTy x1)
  | .node_ee 35 x0 x1 => .BagAdd (ofExpr x0) (ofExpr x1)
  | .node_ee 36 x0 x1 => .MultiplicityInBag (ofExpr x0) (ofExpr x1)
  | .node_ee 37 x0 x1 => .BagIntersection (ofExpr x0) (ofExpr x1)
  | .node_ee 38 x0 x1 => .BagUnion (ofExpr x0) (ofExpr x1)
  | .node_ee 39 x0 x1 => .BagDifference (ofExpr x0) (ofExpr x1)
  | .node_yett 0 x0 x1 x2 x3 => .FiniteMap (ofLExprPair x0) (ofExpr x1) (ofTy x2) (ofTy x3)
  | .node_ee 40 x0 x1 => .MapApply (ofExpr x0) (ofExpr x1)
  | .node_eee 6 x0 x1 x2 => .MapUpdated (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_eee 7 x0 x1 x2 => .MapMerge (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_x 3 x0 => .PropAnd (ofLExpr x0)
  | .node_x 4 x0 => .PropOr (ofLExpr x0)
  | .node_ee 41 x0 x1 => .PropImplies (ofExpr x0) (ofExpr x1)
  | .node_e 17 x0 => .PropNot (ofExpr x0)
  | .node_ee 42 x0 x1 => .PropEquals (ofExpr x0) (ofExpr x1)
  | .node_eee 8 x0 x1 x2 => .PropIf (ofExpr x0) (ofExpr x1) (ofExpr x2)
  | .node_ee 43 x0 x1 => .PropAssume (ofExpr x0) (ofExpr x1)
  | .node_ee 44 x0 x1 => .ExtEquals (ofExpr x0) (ofExpr x1)
  | .node_ee 45 x0 x1 => .ExtElementOfSet (ofExpr x0) (ofExpr x1)
  | .node_ee 46 x0 x1 => .ExtSubsetOf (ofExpr x0) (ofExpr x1)
  | .node_ee (_ + 47) _ _ => .Error
  | .node_d (_ + 1) _ => .Error
  | .node_dee (_ + 1) _ _ _ => .Error
  | .node_ex (_ + 1) _ _ => .Error
  | .node_pe (_ + 2) _ _ => .Error
  | .node_dux (_ + 3) _ _ _ => .Error
  | .leaf (_ + 7) => .Error
  | .node_eee (_ + 9) _ _ _ => .Error
  | .node_i (_ + 2) _ => .Error
  | .node_bii (_ + 1) _ _ _ => .Error
  | .node_ii (_ + 1) _ _ => .Error
  | .node_iii (_ + 1) _ _ _ => .Error
  | .node_b (_ + 1) _ => .Error
  | .node_s (_ + 1) _ => .Error
  | .node_ed (_ + 2) _ _ => .Error
  | .node_x (_ + 5) _ => .Error
  | .node_e (_ + 18) _ => .Error
  | .node_ei (_ + 3) _ _ => .Error
  | .node_ibe (_ + 1) _ _ _ => .Error
  | .node_eeee (_ + 1) _ _ _ _ => .Error
  | .node_iiee (_ + 1) _ _ _ _ => .Error
  | .node_iie (_ + 1) _ _ _ => .Error
  | .node_ibee (_ + 1) _ _ _ _ => .Error
  | .node_xt (_ + 1) _ _ => .Error
  | .node_yt (_ + 1) _ _ => .Error
  | .node_yett (_ + 1) _ _ _ _ => .Error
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
  | .PropAnd x0 => by simp only [toExpr, ofExpr, back_toLExpr x0]
  | .PropOr x0 => by simp only [toExpr, ofExpr, back_toLExpr x0]
  | .PropImplies x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .PropNot x0 => by simp only [toExpr, ofExpr, back_toExpr x0]
  | .PropEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .PropIf x0 x1 x2 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1, back_toExpr x2]
  | .PropAssume x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .ExtEquals x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .ExtElementOfSet x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
  | .ExtSubsetOf x0 x1 => by simp only [toExpr, ofExpr, back_toExpr x0, back_toExpr x1]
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
  | GenericV : Id → Int → MValue
  | TupleV : MLValue → MValue
  | ClosureV : List Param → Expr → MEnv → MValue
  | PropV : Expr → MEnv → MValue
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
  | .GenericV x0 x1 => .GenericV (x0) (x1)
  | .TupleV x0 => .TupleV (toLValue x0)
  | .ClosureV x0 x1 x2 => .ClosureV (x0) (x1) (toEnv x2)
  | .PropV x0 x1 => .PropV (x0) (toEnv x1)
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
  | .GenericV x0 x1 => .GenericV (x0) (x1)
  | .TupleV x0 => .TupleV (ofLValue x0)
  | .ClosureV x0 x1 x2 => .ClosureV (x0) (x1) (ofEnv x2)
  | .PropV x0 x1 => .PropV (x0) (ofEnv x1)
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
  | .GenericV x0 x1 => by simp only [toValue, ofValue]
  | .TupleV x0 => by simp only [toValue, ofValue, back_toLValue x0]
  | .ClosureV x0 x1 x2 => by simp only [toValue, ofValue, back_toEnv x2]
  | .PropV x0 x1 => by simp only [toValue, ofValue, back_toEnv x1]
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
