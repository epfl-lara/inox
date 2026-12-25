/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The lambdas of a program, in their scopes

The lambdas `Lambda ps b` that occur in types, expressions and definitions, at any depth (`exprLams`,
`funLams`, …), each with the types of the variables of its scope (`ctx`), innermost first, so that
`ctx_type ctx x` gives the type of the binder of `x` that the lambda sees: the parameters of
lambdas, quantifiers, dependent types and functions with their declared types, the variable of a
refinement with its base type, and a `let` with the type of its value, which `tyOf` gives
(`type_of` in the users of the collector). A `let` whose value has no type hides the variables of
its name instead. The closures of these lambdas are those that a program can build, and a lambda
that occurs in several scopes has several entries. The lists are closed under the lambdas of the
parameters and bodies of their lambdas, in the scopes of their bodies (`exprLams_closed`).
-/

namespace Inox.Lams

open Inox.Semantics

/-- A lambda `Lambda ps b` with the types of the variables of its scope: `(ps, b, ctx)`. -/
abbrev Entry := List Param × Expr × List Param

/-- `ctx` without the variables named `x`. -/
def dropVar (x : Id) : List Param → List Param
  | [] => []
  | .Param y t :: ctx => if x = y then dropVar x ctx else .Param y t :: dropVar x ctx

/-- The scope of the body of `let x = v`, where `t` is the type of `v`, if it has one. -/
def letCtx (ctx : List Param) (x : Id) : Option Ty → List Param
  | some t => .Param x t :: ctx
  | none => dropVar x ctx

theorem ctx_type_dropVar (x : Id) : ∀ ctx, ctx_type (dropVar x ctx) x = none
  | [] => rfl
  | .Param y t :: ctx => by
    unfold dropVar
    split
    · exact ctx_type_dropVar x ctx
    · next h => simp only [ctx_type, h, dite_false]; exact ctx_type_dropVar x ctx

section
-- the type of the value of a `let` in a scope
variable (tyOf : List Param → Expr → Option Ty)

mutual
/-- The lambdas of a type, at any depth. -/
def tyLams (ctx : List Param) : Ty → List Entry
  | .IntegerType => []
  | .BooleanType => []
  | .UnitType => []
  | .CharType => []
  | .RealType => []
  | .StringType => []
  | .BVType _ _ => []
  | .FPType _ _ => []
  | .RoundingModeType => []
  | .TypeParameter _ => []
  | .TupleType x0 => tysLams ctx x0
  | .SetType x0 => tyLams ctx x0
  | .BagType x0 => tyLams ctx x0
  | .MapType x0 x1 => tyLams ctx x0 ++ tyLams ctx x1
  | .FunctionType x0 x1 => tysLams ctx x0 ++ tyLams ctx x1
  | .ADTType _ x1 => tysLams ctx x1
  | .RefinementType x0 x1 x2 => tyLams ctx x1 ++ exprLams (.Param x0 x1 :: ctx) x2
  | .PropType => []
  | .PiType x0 x1 => paramsLams ctx x0 ++ tyLams (append_params x0 ctx) x1
  | .SigmaType x0 x1 => paramsLams ctx x0 ++ tyLams (append_params x0 ctx) x1
  termination_by structural x => x
/-- The lambdas of a list of them. -/
def tysLams (ctx : List Param) : List Ty → List Entry
  | [] => []
  | x :: xs => tyLams ctx x ++ tysLams ctx xs
  termination_by structural x => x
/-- The lambdas of a parameter, at any depth. -/
def paramLams (ctx : List Param) : Param → List Entry
  | .Param _ x1 => tyLams ctx x1
  termination_by structural x => x
/-- The lambdas of a list of them. -/
def paramsLams (ctx : List Param) : List Param → List Entry
  | [] => []
  | x :: xs => paramLams ctx x ++ paramsLams ctx xs
  termination_by structural x => x
/-- The lambdas of an expression, at any depth. -/
def exprLams (ctx : List Param) : Expr → List Entry
  | .Assume x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Variable _ => []
  | .Let x0 x1 x2 => exprLams ctx x1 ++ exprLams (letCtx ctx x0 (tyOf ctx x1)) x2
  | .Application x0 x1 => exprLams ctx x0 ++ exprsLams ctx x1
  | .Lambda x0 x1 => (x0, x1, ctx) :: (paramsLams ctx x0 ++ exprLams (append_params x0 ctx) x1)
  | .Forall x0 x1 => paramsLams ctx x0 ++ exprLams (append_params x0 ctx) x1
  | .UninterpretedCall _ x1 x2 => tysLams ctx x1 ++ exprsLams ctx x2
  | .Error => []
  | .FunctionInvocation _ x1 x2 => tysLams ctx x1 ++ exprsLams ctx x2
  | .IfExpr x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .CharLiteral _ => []
  | .BVLiteral _ _ _ => []
  | .IntegerLiteral _ => []
  | .FractionLiteral _ _ => []
  | .FPLiteral _ _ _ => []
  | .BooleanLiteral _ => []
  | .StringLiteral _ => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT _ x1 x2 => tysLams ctx x1 ++ exprsLams ctx x2
  | .IsConstructor x0 _ => exprLams ctx x0
  | .ADTSelector x0 _ => exprLams ctx x0
  | .Equals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .And x0 => exprsLams ctx x0
  | .Or x0 => exprsLams ctx x0
  | .Implies x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Not x0 => exprLams ctx x0
  | .StringConcat x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .SubString x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .StringLength x0 => exprLams ctx x0
  | .Plus x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Minus x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .UMinus x0 => exprLams ctx x0
  | .Times x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Division x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Remainder x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Modulo x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .LessThan x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .GreaterThan x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .LessEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .GreaterEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVNot x0 => exprLams ctx x0
  | .BVAnd x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVOr x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVXor x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVShiftLeft x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVAShiftRight x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVLShiftRight x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BVNarrowingCast x0 _ => exprLams ctx x0
  | .BVWideningCast x0 _ => exprLams ctx x0
  | .BVUnsignedToSigned x0 => exprLams ctx x0
  | .BVSignedToUnsigned x0 => exprLams ctx x0
  | .BVToInt x0 => exprLams ctx x0
  | .IntToBV _ _ x2 => exprLams ctx x2
  | .FPEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPAdd x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .FPSub x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .FPUMinus x0 => exprLams ctx x0
  | .FPFMA x0 x1 x2 x3 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2 ++ exprLams ctx x3
  | .FPMul x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .FPDiv x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .FPAbs x0 => exprLams ctx x0
  | .FPMax x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPMin x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPRound x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .Sqrt x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPCast _ _ x2 x3 => exprLams ctx x2 ++ exprLams ctx x3
  | .FPFromBinary _ _ x2 => exprLams ctx x2
  | .FPToBV _ _ x2 x3 => exprLams ctx x2 ++ exprLams ctx x3
  | .FPToReal x0 => exprLams ctx x0
  | .FPLessThan x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPGreaterThan x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPLessEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPGreaterEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FPIsZero x0 => exprLams ctx x0
  | .FPIsInfinite x0 => exprLams ctx x0
  | .FPIsNaN x0 => exprLams ctx x0
  | .FPIsNegative x0 => exprLams ctx x0
  | .FPIsPositive x0 => exprLams ctx x0
  | .FPIsNormal x0 => exprLams ctx x0
  | .FPIsSubnormal x0 => exprLams ctx x0
  | .Tuple x0 => exprsLams ctx x0
  | .TupleSelect x0 _ => exprLams ctx x0
  | .FiniteSet x0 x1 => exprsLams ctx x0 ++ tyLams ctx x1
  | .SetAdd x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .ElementOfSet x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .SubsetOf x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .SetIntersection x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .SetUnion x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .SetDifference x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FiniteBag x0 x1 => pairsLams ctx x0 ++ tyLams ctx x1
  | .BagAdd x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .MultiplicityInBag x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BagIntersection x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BagUnion x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .BagDifference x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .FiniteMap x0 x1 x2 x3 => pairsLams ctx x0 ++ exprLams ctx x1 ++ tyLams ctx x2 ++ tyLams ctx x3
  | .MapApply x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .MapUpdated x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .MapMerge x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .PropAnd x0 => exprsLams ctx x0
  | .PropOr x0 => exprsLams ctx x0
  | .PropImplies x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .PropNot x0 => exprLams ctx x0
  | .PropEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .PropIf x0 x1 x2 => exprLams ctx x0 ++ exprLams ctx x1 ++ exprLams ctx x2
  | .PropAssume x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .ExtEquals x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .ExtElementOfSet x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  | .ExtSubsetOf x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  termination_by structural x => x
/-- The lambdas of a list of them. -/
def exprsLams (ctx : List Param) : List Expr → List Entry
  | [] => []
  | x :: xs => exprLams ctx x ++ exprsLams ctx xs
  termination_by structural x => x
/-- The lambdas of a pair of expressions, at any depth. -/
def pairLams (ctx : List Param) : ExprPair → List Entry
  | .ExprPair x0 x1 => exprLams ctx x0 ++ exprLams ctx x1
  termination_by structural x => x
/-- The lambdas of a list of them. -/
def pairsLams (ctx : List Param) : List ExprPair → List Entry
  | [] => []
  | x :: xs => pairLams ctx x ++ pairsLams ctx xs
  termination_by structural x => x
end

/-- A list of lambdas that holds the lambdas of the parameters of each of its lambdas, in its
scope, and those of its body, in the scope of its body. -/
def LamsClosed (l : List Entry) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ l →
    ∀ x ∈ paramsLams tyOf ctx ps ++ exprLams tyOf (append_params ps ctx) b, x ∈ l

theorem lamsClosed_nil : LamsClosed tyOf [] := fun _ _ _ h => by cases h

theorem lamsClosed_append {l l' : List Entry} (h : LamsClosed tyOf l)
    (h' : LamsClosed tyOf l') : LamsClosed tyOf (l ++ l') := by
  intro ps b ctx hm x hx
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ (h ps b ctx hm x hx)
  · exact List.mem_append_right _ (h' ps b ctx hm x hx)

theorem lamsClosed_lam {ctx ps : List Param} {b : Expr}
    (h : LamsClosed tyOf (paramsLams tyOf ctx ps ++ exprLams tyOf (append_params ps ctx) b)) :
    LamsClosed tyOf ((ps, b, ctx) :: (paramsLams tyOf ctx ps ++
      exprLams tyOf (append_params ps ctx) b)) := by
  intro qs c d hm x hx
  rcases List.mem_cons.mp hm with he | hm
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact List.mem_cons_of_mem _ hx
  · exact List.mem_cons_of_mem _ (h qs c d hm x hx)

mutual
theorem tyLams_closed : ∀ (ctx : List Param) (x : Ty), LamsClosed tyOf (tyLams tyOf ctx x)
  | _, .IntegerType => lamsClosed_nil tyOf
  | _, .BooleanType => lamsClosed_nil tyOf
  | _, .UnitType => lamsClosed_nil tyOf
  | _, .CharType => lamsClosed_nil tyOf
  | _, .RealType => lamsClosed_nil tyOf
  | _, .StringType => lamsClosed_nil tyOf
  | _, .BVType _ _ => lamsClosed_nil tyOf
  | _, .FPType _ _ => lamsClosed_nil tyOf
  | _, .RoundingModeType => lamsClosed_nil tyOf
  | _, .TypeParameter _ => lamsClosed_nil tyOf
  | ctx, .TupleType x0 => (tysLams_closed ctx x0)
  | ctx, .SetType x0 => (tyLams_closed ctx x0)
  | ctx, .BagType x0 => (tyLams_closed ctx x0)
  | ctx, .MapType x0 x1 => (lamsClosed_append tyOf (tyLams_closed ctx x0) (tyLams_closed ctx x1))
  | ctx, .FunctionType x0 x1 => (lamsClosed_append tyOf (tysLams_closed ctx x0) (tyLams_closed ctx x1))
  | ctx, .ADTType _ x1 => (tysLams_closed ctx x1)
  | ctx, .RefinementType x0 x1 x2 => (lamsClosed_append tyOf (tyLams_closed ctx x1) (exprLams_closed (.Param x0 x1 :: ctx) x2))
  | _, .PropType => lamsClosed_nil tyOf
  | ctx, .PiType x0 x1 => (lamsClosed_append tyOf (paramsLams_closed ctx x0) (tyLams_closed (append_params x0 ctx) x1))
  | ctx, .SigmaType x0 x1 => (lamsClosed_append tyOf (paramsLams_closed ctx x0) (tyLams_closed (append_params x0 ctx) x1))
theorem tysLams_closed : ∀ (ctx : List Param) (xs : List Ty), LamsClosed tyOf (tysLams tyOf ctx xs)
  | _, [] => lamsClosed_nil tyOf
  | ctx, x :: xs => lamsClosed_append tyOf (tyLams_closed ctx x) (tysLams_closed ctx xs)
theorem paramLams_closed : ∀ (ctx : List Param) (x : Param), LamsClosed tyOf (paramLams tyOf ctx x)
  | ctx, .Param _ x1 => (tyLams_closed ctx x1)
theorem paramsLams_closed : ∀ (ctx : List Param) (xs : List Param), LamsClosed tyOf (paramsLams tyOf ctx xs)
  | _, [] => lamsClosed_nil tyOf
  | ctx, x :: xs => lamsClosed_append tyOf (paramLams_closed ctx x) (paramsLams_closed ctx xs)
theorem exprLams_closed : ∀ (ctx : List Param) (x : Expr), LamsClosed tyOf (exprLams tyOf ctx x)
  | ctx, .Assume x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | _, .Variable _ => lamsClosed_nil tyOf
  | ctx, .Let x0 x1 x2 => (lamsClosed_append tyOf (exprLams_closed ctx x1) (exprLams_closed (letCtx ctx x0 (tyOf ctx x1)) x2))
  | ctx, .Application x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprsLams_closed ctx x1))
  | ctx, .Lambda x0 x1 => lamsClosed_lam tyOf (lamsClosed_append tyOf (paramsLams_closed ctx x0) (exprLams_closed (append_params x0 ctx) x1))
  | ctx, .Forall x0 x1 => (lamsClosed_append tyOf (paramsLams_closed ctx x0) (exprLams_closed (append_params x0 ctx) x1))
  | ctx, .UninterpretedCall _ x1 x2 => (lamsClosed_append tyOf (tysLams_closed ctx x1) (exprsLams_closed ctx x2))
  | _, .Error => lamsClosed_nil tyOf
  | ctx, .FunctionInvocation _ x1 x2 => (lamsClosed_append tyOf (tysLams_closed ctx x1) (exprsLams_closed ctx x2))
  | ctx, .IfExpr x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | _, .CharLiteral _ => lamsClosed_nil tyOf
  | _, .BVLiteral _ _ _ => lamsClosed_nil tyOf
  | _, .IntegerLiteral _ => lamsClosed_nil tyOf
  | _, .FractionLiteral _ _ => lamsClosed_nil tyOf
  | _, .FPLiteral _ _ _ => lamsClosed_nil tyOf
  | _, .BooleanLiteral _ => lamsClosed_nil tyOf
  | _, .StringLiteral _ => lamsClosed_nil tyOf
  | _, .UnitLiteral => lamsClosed_nil tyOf
  | _, .RoundNearestTiesToEven => lamsClosed_nil tyOf
  | _, .RoundNearestTiesToAway => lamsClosed_nil tyOf
  | _, .RoundTowardPositive => lamsClosed_nil tyOf
  | _, .RoundTowardNegative => lamsClosed_nil tyOf
  | _, .RoundTowardZero => lamsClosed_nil tyOf
  | ctx, .ADT _ x1 x2 => (lamsClosed_append tyOf (tysLams_closed ctx x1) (exprsLams_closed ctx x2))
  | ctx, .IsConstructor x0 _ => (exprLams_closed ctx x0)
  | ctx, .ADTSelector x0 _ => (exprLams_closed ctx x0)
  | ctx, .Equals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .And x0 => (exprsLams_closed ctx x0)
  | ctx, .Or x0 => (exprsLams_closed ctx x0)
  | ctx, .Implies x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Not x0 => (exprLams_closed ctx x0)
  | ctx, .StringConcat x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .SubString x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .StringLength x0 => (exprLams_closed ctx x0)
  | ctx, .Plus x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Minus x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .UMinus x0 => (exprLams_closed ctx x0)
  | ctx, .Times x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Division x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Remainder x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Modulo x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .LessThan x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .GreaterThan x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .LessEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .GreaterEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVNot x0 => (exprLams_closed ctx x0)
  | ctx, .BVAnd x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVOr x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVXor x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVShiftLeft x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVAShiftRight x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVLShiftRight x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BVNarrowingCast x0 _ => (exprLams_closed ctx x0)
  | ctx, .BVWideningCast x0 _ => (exprLams_closed ctx x0)
  | ctx, .BVUnsignedToSigned x0 => (exprLams_closed ctx x0)
  | ctx, .BVSignedToUnsigned x0 => (exprLams_closed ctx x0)
  | ctx, .BVToInt x0 => (exprLams_closed ctx x0)
  | ctx, .IntToBV _ _ x2 => (exprLams_closed ctx x2)
  | ctx, .FPEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPAdd x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .FPSub x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .FPUMinus x0 => (exprLams_closed ctx x0)
  | ctx, .FPFMA x0 x1 x2 x3 => (lamsClosed_append tyOf (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2)) (exprLams_closed ctx x3))
  | ctx, .FPMul x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .FPDiv x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .FPAbs x0 => (exprLams_closed ctx x0)
  | ctx, .FPMax x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPMin x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPRound x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .Sqrt x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPCast _ _ x2 x3 => (lamsClosed_append tyOf (exprLams_closed ctx x2) (exprLams_closed ctx x3))
  | ctx, .FPFromBinary _ _ x2 => (exprLams_closed ctx x2)
  | ctx, .FPToBV _ _ x2 x3 => (lamsClosed_append tyOf (exprLams_closed ctx x2) (exprLams_closed ctx x3))
  | ctx, .FPToReal x0 => (exprLams_closed ctx x0)
  | ctx, .FPLessThan x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPGreaterThan x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPLessEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPGreaterEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FPIsZero x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsInfinite x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsNaN x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsNegative x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsPositive x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsNormal x0 => (exprLams_closed ctx x0)
  | ctx, .FPIsSubnormal x0 => (exprLams_closed ctx x0)
  | ctx, .Tuple x0 => (exprsLams_closed ctx x0)
  | ctx, .TupleSelect x0 _ => (exprLams_closed ctx x0)
  | ctx, .FiniteSet x0 x1 => (lamsClosed_append tyOf (exprsLams_closed ctx x0) (tyLams_closed ctx x1))
  | ctx, .SetAdd x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .ElementOfSet x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .SubsetOf x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .SetIntersection x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .SetUnion x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .SetDifference x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FiniteBag x0 x1 => (lamsClosed_append tyOf (pairsLams_closed ctx x0) (tyLams_closed ctx x1))
  | ctx, .BagAdd x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .MultiplicityInBag x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BagIntersection x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BagUnion x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .BagDifference x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .FiniteMap x0 x1 x2 x3 => (lamsClosed_append tyOf (lamsClosed_append tyOf (lamsClosed_append tyOf (pairsLams_closed ctx x0) (exprLams_closed ctx x1)) (tyLams_closed ctx x2)) (tyLams_closed ctx x3))
  | ctx, .MapApply x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .MapUpdated x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .MapMerge x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .PropAnd x0 => (exprsLams_closed ctx x0)
  | ctx, .PropOr x0 => (exprsLams_closed ctx x0)
  | ctx, .PropImplies x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .PropNot x0 => (exprLams_closed ctx x0)
  | ctx, .PropEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .PropIf x0 x1 x2 => (lamsClosed_append tyOf (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1)) (exprLams_closed ctx x2))
  | ctx, .PropAssume x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .ExtEquals x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .ExtElementOfSet x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
  | ctx, .ExtSubsetOf x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
theorem exprsLams_closed : ∀ (ctx : List Param) (xs : List Expr), LamsClosed tyOf (exprsLams tyOf ctx xs)
  | _, [] => lamsClosed_nil tyOf
  | ctx, x :: xs => lamsClosed_append tyOf (exprLams_closed ctx x) (exprsLams_closed ctx xs)
theorem pairLams_closed : ∀ (ctx : List Param) (x : ExprPair), LamsClosed tyOf (pairLams tyOf ctx x)
  | ctx, .ExprPair x0 x1 => (lamsClosed_append tyOf (exprLams_closed ctx x0) (exprLams_closed ctx x1))
theorem pairsLams_closed : ∀ (ctx : List Param) (xs : List ExprPair), LamsClosed tyOf (pairsLams tyOf ctx xs)
  | _, [] => lamsClosed_nil tyOf
  | ctx, x :: xs => lamsClosed_append tyOf (pairLams_closed ctx x) (pairsLams_closed ctx xs)
end

/-- The lambdas of the body of a lambda of a list of lambdas that is closed are of the list. -/
theorem LamsClosed.sub {l : List Entry} (h : LamsClosed tyOf l) {ps : List Param}
    {b : Expr} {ctx : List Param} (hm : (ps, b, ctx) ∈ l) :
    ∀ x ∈ exprLams tyOf (append_params ps ctx) b, x ∈ l :=
  fun x hx => h ps b ctx hm x (List.mem_append_right _ hx)

theorem lamsClosed_flatMap {α : Type} {f : α → List Entry}
    (h : ∀ a, LamsClosed tyOf (f a)) : ∀ l : List α, LamsClosed tyOf (l.flatMap f)
  | [] => lamsClosed_nil tyOf
  | a :: l => by
    rw [List.flatMap_cons]; exact lamsClosed_append tyOf (h a) (lamsClosed_flatMap h l)

/-- The lambdas of a definition of a function: those of the types of its parameters, and those of
its result and of its body, in the scope of its parameters. -/
def funLams : FunDef → List Entry
  | .FunDef _ _ xs pts r b =>
    tysLams tyOf [] pts ++ tyLams tyOf (zip_params xs pts) r ++ exprLams tyOf (zip_params xs pts) b

/-- The lambdas of an interpretation of an uninterpreted function, whose parameters the
interpretation doesn't type. -/
def interpLams : Interpretation → List Entry
  | .Interpretation _ tps _ _ _ b => tysLams tyOf [] tps ++ exprLams tyOf [] b

/-- The lambdas of the types of the fields of a constructor. -/
def ctorLams : Constructor → List Entry
  | .Constructor _ _ fs => paramsLams tyOf [] fs

theorem funLams_closed : ∀ f, LamsClosed tyOf (funLams tyOf f)
  | .FunDef _ _ xs pts r b =>
    lamsClosed_append tyOf (lamsClosed_append tyOf (tysLams_closed tyOf [] pts)
      (tyLams_closed tyOf (zip_params xs pts) r)) (exprLams_closed tyOf (zip_params xs pts) b)

theorem interpLams_closed : ∀ i, LamsClosed tyOf (interpLams tyOf i)
  | .Interpretation _ tps _ _ _ b =>
    lamsClosed_append tyOf (tysLams_closed tyOf [] tps) (exprLams_closed tyOf [] b)

theorem ctorLams_closed : ∀ c, LamsClosed tyOf (ctorLams tyOf c)
  | .Constructor _ _ fs => paramsLams_closed tyOf [] fs

end

end Inox.Lams
