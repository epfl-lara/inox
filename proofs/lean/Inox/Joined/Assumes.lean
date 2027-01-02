/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section

/-!
# The propositions that expressions assume

`assumesE q e` says that `e` assumes the proposition `q`, computed (`assumes` of `semantics.md`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- `e` has an assumption of the proposition `q`, at any depth, but for the predicates in types. -/
def assumesE (q : Expr) : Expr → Bool
  | .Assume a b => assumesE q a || assumesE q b
  | .Let _ a b => assumesE q a || assumesE q b
  | .Application a es => assumesE q a || assumesL q es
  | .Lambda _ a => assumesE q a
  | .Forall _ a => assumesE q a
  | .UninterpretedCall _ _ es => assumesL q es
  | .FunctionInvocation _ _ es => assumesL q es
  | .IfExpr a b c => assumesE q a || assumesE q b || assumesE q c
  | .ADT _ _ es => assumesL q es
  | .IsConstructor a _ => assumesE q a
  | .ADTSelector a _ => assumesE q a
  | .Equals a b => assumesE q a || assumesE q b
  | .And es => assumesL q es
  | .Or es => assumesL q es
  | .Implies a b => assumesE q a || assumesE q b
  | .Not a => assumesE q a
  | .StringConcat a b => assumesE q a || assumesE q b
  | .SubString a b c => assumesE q a || assumesE q b || assumesE q c
  | .StringLength a => assumesE q a
  | .Plus a b => assumesE q a || assumesE q b
  | .Minus a b => assumesE q a || assumesE q b
  | .UMinus a => assumesE q a
  | .Times a b => assumesE q a || assumesE q b
  | .Division a b => assumesE q a || assumesE q b
  | .Remainder a b => assumesE q a || assumesE q b
  | .Modulo a b => assumesE q a || assumesE q b
  | .LessThan a b => assumesE q a || assumesE q b
  | .GreaterThan a b => assumesE q a || assumesE q b
  | .LessEquals a b => assumesE q a || assumesE q b
  | .GreaterEquals a b => assumesE q a || assumesE q b
  | .BVNot a => assumesE q a
  | .BVAnd a b => assumesE q a || assumesE q b
  | .BVOr a b => assumesE q a || assumesE q b
  | .BVXor a b => assumesE q a || assumesE q b
  | .BVShiftLeft a b => assumesE q a || assumesE q b
  | .BVAShiftRight a b => assumesE q a || assumesE q b
  | .BVLShiftRight a b => assumesE q a || assumesE q b
  | .BVNarrowingCast a _ => assumesE q a
  | .BVWideningCast a _ => assumesE q a
  | .BVUnsignedToSigned a => assumesE q a
  | .BVSignedToUnsigned a => assumesE q a
  | .BVToInt a => assumesE q a
  | .IntToBV _ _ a => assumesE q a
  | .FPEquals a b => assumesE q a || assumesE q b
  | .FPAdd a b c => assumesE q a || assumesE q b || assumesE q c
  | .FPSub a b c => assumesE q a || assumesE q b || assumesE q c
  | .FPUMinus a => assumesE q a
  | .FPFMA a b c d => assumesE q a || assumesE q b || assumesE q c || assumesE q d
  | .FPMul a b c => assumesE q a || assumesE q b || assumesE q c
  | .FPDiv a b c => assumesE q a || assumesE q b || assumesE q c
  | .FPAbs a => assumesE q a
  | .FPMax a b => assumesE q a || assumesE q b
  | .FPMin a b => assumesE q a || assumesE q b
  | .FPRound a b => assumesE q a || assumesE q b
  | .Sqrt a b => assumesE q a || assumesE q b
  | .FPCast _ _ a b => assumesE q a || assumesE q b
  | .FPFromBinary _ _ a => assumesE q a
  | .FPToBV _ _ a b => assumesE q a || assumesE q b
  | .FPToReal a => assumesE q a
  | .FPLessThan a b => assumesE q a || assumesE q b
  | .FPGreaterThan a b => assumesE q a || assumesE q b
  | .FPLessEquals a b => assumesE q a || assumesE q b
  | .FPGreaterEquals a b => assumesE q a || assumesE q b
  | .FPIsZero a => assumesE q a
  | .FPIsInfinite a => assumesE q a
  | .FPIsNaN a => assumesE q a
  | .FPIsNegative a => assumesE q a
  | .FPIsPositive a => assumesE q a
  | .FPIsNormal a => assumesE q a
  | .FPIsSubnormal a => assumesE q a
  | .Tuple es => assumesL q es
  | .TupleSelect a _ => assumesE q a
  | .FiniteSet es _ => assumesL q es
  | .SetAdd a b => assumesE q a || assumesE q b
  | .ElementOfSet a b => assumesE q a || assumesE q b
  | .SubsetOf a b => assumesE q a || assumesE q b
  | .SetIntersection a b => assumesE q a || assumesE q b
  | .SetUnion a b => assumesE q a || assumesE q b
  | .SetDifference a b => assumesE q a || assumesE q b
  | .FiniteBag es _ => assumesP q es
  | .BagAdd a b => assumesE q a || assumesE q b
  | .MultiplicityInBag a b => assumesE q a || assumesE q b
  | .BagIntersection a b => assumesE q a || assumesE q b
  | .BagUnion a b => assumesE q a || assumesE q b
  | .BagDifference a b => assumesE q a || assumesE q b
  | .FiniteMap es a _ _ => assumesP q es || assumesE q a
  | .MapApply a b => assumesE q a || assumesE q b
  | .MapUpdated a b c => assumesE q a || assumesE q b || assumesE q c
  | .MapMerge a b c => assumesE q a || assumesE q b || assumesE q c
  | .PropAnd es => assumesL q es
  | .PropOr es => assumesL q es
  | .PropImplies a b => assumesE q a || assumesE q b
  | .PropNot a => assumesE q a
  | .PropEquals a b => assumesE q a || assumesE q b
  | .PropIf a b c => assumesE q a || assumesE q b || assumesE q c
  | .PropAssume a b => exprBeq a q || assumesE q a || assumesE q b
  | .ExtEquals a b => assumesE q a || assumesE q b
  | .ExtElementOfSet a b => assumesE q a || assumesE q b
  | .ExtSubsetOf a b => assumesE q a || assumesE q b
  | _ => false

/-- `assumesE` of some of the expressions. -/
def assumesL (q : Expr) : List Expr → Bool
  | [] => false
  | e :: es => assumesE q e || assumesL q es

/-- `assumesE` of some of the pairs. -/
def assumesP (q : Expr) : List ExprPair → Bool
  | [] => false
  | .ExprPair a b :: es => assumesE q a || assumesE q b || assumesP q es
end

/-- The body of one of the functions `fs` assumes `q`. -/
def fnsAssume (fs : List FunDef) (q : Expr) : Bool :=
  fs.any fun | .FunDef _ _ _ _ _ b => assumesE q b

theorem exprBeq_iff {a b : Expr} : exprBeq a b = true ↔ a = b :=
  ⟨exprBeq_eq a b, fun h => h ▸ exprBeq_refl a⟩

/-- `assumes` of the semantics is `assumesE`, for expressions below a size. -/
theorem assumes_eq_lt (q : Expr) : ∀ n : Nat,
    (∀ e, sizeOf e < n → assumes q e = assumesE q e) ∧
    (∀ es, sizeOf es < n → list_assumes q es = assumesL q es) ∧
    ∀ es, sizeOf es < n → pairs_assume q es = assumesP q es
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := assumes_eq_lt q n
    refine ⟨fun e h => ?_, fun es h => ?_, fun es h => ?_⟩
    · cases e
      case PropAssume a b =>
        simp at h
        simp (disch := omega) only [assumes, assumesE, he]
        refine congrArg (· || _) (congrArg (· || _) ?_)
        exact Bool.eq_iff_iff.mpr ((@decide_eq_true_iff _ (_)).trans exprBeq_iff.symm)
      all_goals (try simp at h)
      all_goals simp (disch := omega) only [assumes, assumesE, he, hl, hp]
    · cases es <;> (try simp at h) <;> simp (disch := omega) only [list_assumes, assumesL, he, hl]
    · rcases es with _ | ⟨⟨a, b⟩, es⟩ <;> (try simp at h) <;>
        simp (disch := omega) only [pairs_assume, assumesP, he, hp]

theorem assumes_eq (q e : Expr) : assumes q e = assumesE q e :=
  (assumes_eq_lt q _).1 e (Nat.lt_succ_self _)

theorem functions_assume_eq (q : Expr) : ∀ fs : List FunDef, functions_assume q fs = fnsAssume fs q
  | [] => rfl
  | .FunDef _ _ _ _ _ b :: fs => by
    simp only [functions_assume, assumes_eq, functions_assume_eq q fs, fnsAssume, List.any_cons]

end Inox.Joined
