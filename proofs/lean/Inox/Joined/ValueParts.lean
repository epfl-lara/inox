/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEq
import all Inox.Semantics

@[expose] public section


/-!
# What the evaluation of an expression comes to

The evaluation of an expression comes to its operands, but not to the bodies of its lambdas and of
the functions that it calls, nor to the parts of its propositions, which it captures. `partsOk Q`
says that the calls, constructions, lambdas and propositions that it comes to are of `Q`. The typed
relation asks this where it doesn't relate every call or lambda.
-/

namespace Inox.Joined
open Inox.Semantics

/-- Which calls, constructions, lambdas and propositions an evaluation may come to. -/
structure Parts where
  call : Id → Bool
  ctor : Id → Bool
  /-- the lambdas, given the types of the variables where they are -/
  lam : List (Id × Ty) → List Param → Expr → Bool
  prop : Bool
  /-- the assumptions of propositions, given the types of the variables where they are: where propositions are, by
  default -/
  asm : List (Id × Ty) → Expr → Bool := fun _ _ => prop
  /-- what `tcE` doesn't type: uninterpreted calls, whose interpretations nothing checks, and
  anything after a `let` of an expression that it doesn't type. None by default -/
  unint : Bool := false

/-- All of them. -/
def Parts.all : Parts :=
  { call := fun _ => true, ctor := fun _ => true, lam := fun _ _ _ => true, prop := true, unint := true }

mutual
/-- The calls, constructions, lambdas and propositions that the evaluation of `e` may come to
without entering a lambda, a proposition or a function are of `Q`; `tc` gives the types of the
variables that `Let` binds. -/
def partsOk (Q : Parts) (tc : List (Id × Ty) → Expr → Option Ty) (Γ : List (Id × Ty)) : Expr → Bool
  | .Assume p b => partsOk Q tc Γ p && partsOk Q tc Γ b
  | .Variable _ => true
  | .Let y v b => partsOk Q tc Γ v && match tc Γ v with
    | some U => partsOk Q tc ((y, U) :: Γ) b
    | none => Q.unint || partsOk Q tc Γ b
  | .Application f as => partsOk Q tc Γ f && partsOkL Q tc Γ as
  | .Lambda ps b => Q.lam Γ ps b
  | .Forall _ _ => Q.prop
  | .UninterpretedCall f _ as => Q.unint && Q.call f && partsOkL Q tc Γ as
  | .FunctionInvocation f _ as => Q.call f && partsOkL Q tc Γ as
  | .IfExpr c a b => partsOk Q tc Γ c && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .ADT c _ as => Q.ctor c && partsOkL Q tc Γ as
  | .IsConstructor e _ => partsOk Q tc Γ e
  | .ADTSelector e _ => partsOk Q tc Γ e
  | .Equals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .And es => partsOkL Q tc Γ es
  | .Or es => partsOkL Q tc Γ es
  | .Implies a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .Not e => partsOk Q tc Γ e
  | .StringConcat a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .SubString e a b => partsOk Q tc Γ e && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .StringLength e => partsOk Q tc Γ e
  | .Plus a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .Minus a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .UMinus e => partsOk Q tc Γ e
  | .Times a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .Division a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .Remainder a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .Modulo a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .LessThan a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .GreaterThan a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .LessEquals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .GreaterEquals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVNot e => partsOk Q tc Γ e
  | .BVAnd a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVOr a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVXor a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVShiftLeft a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVAShiftRight a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVLShiftRight a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BVNarrowingCast e _ => partsOk Q tc Γ e
  | .BVWideningCast e _ => partsOk Q tc Γ e
  | .BVUnsignedToSigned e => partsOk Q tc Γ e
  | .BVSignedToUnsigned e => partsOk Q tc Γ e
  | .BVToInt e => partsOk Q tc Γ e
  | .IntToBV _ _ e => partsOk Q tc Γ e
  | .FPEquals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPAdd r a b => partsOk Q tc Γ r && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPSub r a b => partsOk Q tc Γ r && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPUMinus e => partsOk Q tc Γ e
  | .FPFMA r a b c => partsOk Q tc Γ r && partsOk Q tc Γ a && partsOk Q tc Γ b && partsOk Q tc Γ c
  | .FPMul r a b => partsOk Q tc Γ r && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPDiv r a b => partsOk Q tc Γ r && partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPAbs e => partsOk Q tc Γ e
  | .FPMax a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPMin a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPRound r e => partsOk Q tc Γ r && partsOk Q tc Γ e
  | .Sqrt r e => partsOk Q tc Γ r && partsOk Q tc Γ e
  | .FPCast _ _ r e => partsOk Q tc Γ r && partsOk Q tc Γ e
  | .FPFromBinary _ _ e => partsOk Q tc Γ e
  | .FPToBV _ _ r e => partsOk Q tc Γ r && partsOk Q tc Γ e
  | .FPToReal e => partsOk Q tc Γ e
  | .FPLessThan a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPGreaterThan a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPLessEquals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPGreaterEquals a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FPIsZero e => partsOk Q tc Γ e
  | .FPIsInfinite e => partsOk Q tc Γ e
  | .FPIsNaN e => partsOk Q tc Γ e
  | .FPIsNegative e => partsOk Q tc Γ e
  | .FPIsPositive e => partsOk Q tc Γ e
  | .FPIsNormal e => partsOk Q tc Γ e
  | .FPIsSubnormal e => partsOk Q tc Γ e
  | .Tuple es => partsOkL Q tc Γ es
  | .TupleSelect e _ => partsOk Q tc Γ e
  | .FiniteSet es _ => partsOkL Q tc Γ es
  | .SetAdd s e => partsOk Q tc Γ s && partsOk Q tc Γ e
  | .ElementOfSet e s => partsOk Q tc Γ e && partsOk Q tc Γ s
  | .SubsetOf a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .SetIntersection a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .SetUnion a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .SetDifference a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FiniteBag es _ => partsOkE Q tc Γ es
  | .BagAdd b e => partsOk Q tc Γ b && partsOk Q tc Γ e
  | .MultiplicityInBag e b => partsOk Q tc Γ e && partsOk Q tc Γ b
  | .BagIntersection a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BagUnion a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .BagDifference a b => partsOk Q tc Γ a && partsOk Q tc Γ b
  | .FiniteMap es d _ _ => partsOkE Q tc Γ es && partsOk Q tc Γ d
  | .MapApply m k => partsOk Q tc Γ m && partsOk Q tc Γ k
  | .MapUpdated m k v => partsOk Q tc Γ m && partsOk Q tc Γ k && partsOk Q tc Γ v
  | .MapMerge mask m1 m2 => partsOk Q tc Γ mask && partsOk Q tc Γ m1 && partsOk Q tc Γ m2
  | .PropAnd _ => Q.prop
  | .PropOr _ => Q.prop
  | .PropImplies _ _ => Q.prop
  | .PropNot _ => Q.prop
  | .PropEquals _ _ => Q.prop
  | .PropIf _ _ _ => Q.prop
  -- Evaluation reads the oracle's answers at a `PropAssume`: a lambda that comes to one may make
  -- its own typing undetermined (`not_all_admits_typesDet`), so only parts with these assumptions
  -- allow it.
  | .PropAssume p b => Q.asm Γ p && partsOk Q tc Γ b
  | .ExtEquals _ _ => Q.prop
  | .ExtElementOfSet _ _ => Q.prop
  | .ExtSubsetOf _ _ => Q.prop
  | _ => true

/-- `partsOk` of each expression. -/
def partsOkL (Q : Parts) (tc : List (Id × Ty) → Expr → Option Ty) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => partsOk Q tc Γ e && partsOkL Q tc Γ es

/-- `partsOk` of the expressions of each pair. -/
def partsOkE (Q : Parts) (tc : List (Id × Ty) → Expr → Option Ty) (Γ : List (Id × Ty)) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => partsOk Q tc Γ a && partsOk Q tc Γ b && partsOkE Q tc Γ es
end


/-- Every expression is of all parts. -/
theorem partsOk_all_aux {tc : List (Id × Ty) → Expr → Option Ty} : ∀ (s : Nat) (e : Expr),
    sizeOf e < s → ∀ Γ, partsOk .all tc Γ e = true
  | 0, _, h, _ => by omega
  | s + 1, e, hs, Γ => by
    have ih : ∀ a : Expr, sizeOf a < s → ∀ Γ, partsOk .all tc Γ a = true := partsOk_all_aux s
    have ihL : ∀ es : List Expr, sizeOf es < s → ∀ Γ, partsOkL .all tc Γ es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Γ
        simp only [List.cons.sizeOf_spec] at hs
        simp only [partsOkL, ih a (by omega), h (by omega), Bool.and_self]
    have ihE : ∀ es : List ExprPair, sizeOf es < s → ∀ Γ, partsOkE .all tc Γ es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Γ
        obtain ⟨c, d⟩ := a
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        simp only [partsOkE, ih c (by omega), ih d (by omega), h (by omega), Bool.and_self]
    have h1 : ∀ x, Parts.all.call x = true := fun _ => rfl
    have h2 : ∀ x, Parts.all.ctor x = true := fun _ => rfl
    have h3 : ∀ x y z, Parts.all.lam x y z = true := fun _ _ _ => rfl
    have h4 : Parts.all.prop = true := rfl
    have h5 : Parts.all.unint = true := rfl
    have h6 : ∀ x y, Parts.all.asm x y = true := fun _ _ => rfl
    cases e <;> simp at hs <;>
      simp (disch := omega) only [partsOk, h1, h2, h3, h4, h5, h6, ih, ihL, ihE, Bool.true_or, Bool.and_self]
    split <;> simp (disch := omega) only [Bool.and_self]

theorem partsOk_all {tc : List (Id × Ty) → Expr → Option Ty} (e : Expr) (Γ : List (Id × Ty)) :
    partsOk .all tc Γ e = true := partsOk_all_aux _ e (Nat.lt_succ_self _) Γ

theorem partsOkL_mem {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} :
    ∀ {es : List Expr} {a : Expr}, partsOkL Q tc Γ es = true → a ∈ es → partsOk Q tc Γ a = true
  | _ :: _, a, h, hm => by
    simp only [partsOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact partsOkL_mem h.2 hm

theorem partsOkE_mem {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} :
    ∀ {es : List ExprPair} {a b : Expr}, partsOkE Q tc Γ es = true → ExprPair.ExprPair a b ∈ es →
      partsOk Q tc Γ a = true ∧ partsOk Q tc Γ b = true
  | .ExprPair c d :: es, a, b, h, hm => by
    simp only [partsOkE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact partsOkE_mem h.2 hm

end Inox.Joined
