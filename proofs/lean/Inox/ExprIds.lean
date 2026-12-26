/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.Bridge.Translation
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The variables that occur in an expression

`exprIds` lists every variable that an expression mentions, its binders and the refinements of its
types included. Each free variable is one of them.
-/

namespace Inox.Rules

open Inox.Semantics

open Inox.Bridge

-- All variable identifiers occurring anywhere in an expression, type, or parameter list.
mutual
def exprIds : Expr → List Id
  | .Assume p b => exprIds p ++ exprIds b
  | .Variable x => [x]
  | .Let _ v b => exprIds v ++ exprIds b
  | .Application f as => exprIds f ++ exprsIds as
  | .Lambda ps b => paramsIds ps ++ exprIds b
  | .Forall ps b => paramsIds ps ++ exprIds b
  | .UninterpretedCall _ ts as => typesIds ts ++ exprsIds as
  | .FunctionInvocation _ ts as => typesIds ts ++ exprsIds as
  | .IfExpr c a b => exprIds c ++ exprIds a ++ exprIds b
  | .ADT _ ts as => typesIds ts ++ exprsIds as
  | .IsConstructor e _ => exprIds e
  | .ADTSelector e _ => exprIds e
  | .Equals a b => exprIds a ++ exprIds b
  | .And es => exprsIds es
  | .Or es => exprsIds es
  | .Implies a b => exprIds a ++ exprIds b
  | .Not e => exprIds e
  | .StringConcat a b => exprIds a ++ exprIds b
  | .SubString e a b => exprIds e ++ exprIds a ++ exprIds b
  | .StringLength e => exprIds e
  | .Plus a b => exprIds a ++ exprIds b
  | .Minus a b => exprIds a ++ exprIds b
  | .UMinus e => exprIds e
  | .Times a b => exprIds a ++ exprIds b
  | .Division a b => exprIds a ++ exprIds b
  | .Remainder a b => exprIds a ++ exprIds b
  | .Modulo a b => exprIds a ++ exprIds b
  | .LessThan a b => exprIds a ++ exprIds b
  | .GreaterThan a b => exprIds a ++ exprIds b
  | .LessEquals a b => exprIds a ++ exprIds b
  | .GreaterEquals a b => exprIds a ++ exprIds b
  | .BVNot e => exprIds e
  | .BVAnd a b => exprIds a ++ exprIds b
  | .BVOr a b => exprIds a ++ exprIds b
  | .BVXor a b => exprIds a ++ exprIds b
  | .BVShiftLeft a b => exprIds a ++ exprIds b
  | .BVAShiftRight a b => exprIds a ++ exprIds b
  | .BVLShiftRight a b => exprIds a ++ exprIds b
  | .BVNarrowingCast e _ => exprIds e
  | .BVWideningCast e _ => exprIds e
  | .BVUnsignedToSigned e => exprIds e
  | .BVSignedToUnsigned e => exprIds e
  | .BVToInt e => exprIds e
  | .IntToBV _ _ e => exprIds e
  | .FPEquals a b => exprIds a ++ exprIds b
  | .FPAdd r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPSub r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPUMinus e => exprIds e
  | .FPFMA r a b c => exprIds r ++ exprIds a ++ exprIds b ++ exprIds c
  | .FPMul r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPDiv r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPAbs e => exprIds e
  | .FPMax a b => exprIds a ++ exprIds b
  | .FPMin a b => exprIds a ++ exprIds b
  | .FPRound r e => exprIds r ++ exprIds e
  | .Sqrt r e => exprIds r ++ exprIds e
  | .FPCast _ _ r e => exprIds r ++ exprIds e
  | .FPFromBinary _ _ e => exprIds e
  | .FPToBV _ _ r e => exprIds r ++ exprIds e
  | .FPToReal e => exprIds e
  | .FPLessThan a b => exprIds a ++ exprIds b
  | .FPGreaterThan a b => exprIds a ++ exprIds b
  | .FPLessEquals a b => exprIds a ++ exprIds b
  | .FPGreaterEquals a b => exprIds a ++ exprIds b
  | .FPIsZero e => exprIds e
  | .FPIsInfinite e => exprIds e
  | .FPIsNaN e => exprIds e
  | .FPIsNegative e => exprIds e
  | .FPIsPositive e => exprIds e
  | .FPIsNormal e => exprIds e
  | .FPIsSubnormal e => exprIds e
  | .Tuple es => exprsIds es
  | .TupleSelect e _ => exprIds e
  | .FiniteSet es t => exprsIds es ++ typeIds t
  | .SetAdd s e => exprIds s ++ exprIds e
  | .ElementOfSet e s => exprIds e ++ exprIds s
  | .SubsetOf a b => exprIds a ++ exprIds b
  | .SetIntersection a b => exprIds a ++ exprIds b
  | .SetUnion a b => exprIds a ++ exprIds b
  | .SetDifference a b => exprIds a ++ exprIds b
  | .FiniteBag es t => entriesIds es ++ typeIds t
  | .BagAdd b e => exprIds b ++ exprIds e
  | .MultiplicityInBag e b => exprIds e ++ exprIds b
  | .BagIntersection a b => exprIds a ++ exprIds b
  | .BagUnion a b => exprIds a ++ exprIds b
  | .BagDifference a b => exprIds a ++ exprIds b
  | .FiniteMap es d k v => entriesIds es ++ exprIds d ++ typeIds k ++ typeIds v
  | .MapApply m k => exprIds m ++ exprIds k
  | .MapUpdated m k v => exprIds m ++ exprIds k ++ exprIds v
  | .MapMerge mask m1 m2 => exprIds mask ++ exprIds m1 ++ exprIds m2
  | .PropAnd es => exprsIds es
  | .PropOr es => exprsIds es
  | .PropImplies a b => exprIds a ++ exprIds b
  | .PropNot e => exprIds e
  | .PropEquals a b => exprIds a ++ exprIds b
  | .PropIf c a b => exprIds c ++ exprIds a ++ exprIds b
  | .PropAssume p b => exprIds p ++ exprIds b
  | .ExtEquals a b => exprIds a ++ exprIds b
  | .ExtElementOfSet e s => exprIds e ++ exprIds s
  | .ExtSubsetOf a b => exprIds a ++ exprIds b
  | _ => []

def exprsIds : List Expr → List Id
  | [] => []
  | e :: es => exprIds e ++ exprsIds es

def entriesIds : List ExprPair → List Id
  | [] => []
  | .ExprPair a b :: es => exprIds a ++ exprIds b ++ entriesIds es

def typeIds : Ty → List Id
  | .TupleType ts => typesIds ts
  | .SetType t => typeIds t
  | .BagType t => typeIds t
  | .MapType a b => typeIds a ++ typeIds b
  | .FunctionType ps r => typesIds ps ++ typeIds r
  | .ADTType _ ts => typesIds ts
  | .RefinementType _ b p => typeIds b ++ exprIds p
  | .PiType ps r => paramsIds ps ++ typeIds r
  | .SigmaType ps r => paramsIds ps ++ typeIds r
  | _ => []

def typesIds : List Ty → List Id
  | [] => []
  | t :: ts => typeIds t ++ typesIds ts

def paramsIds : List Param → List Id
  | [] => []
  | .Param _ t :: ps => typeIds t ++ paramsIds ps
end

mutual
theorem occurs_free_mem_exprIds (z : Id) : ∀ (e : Expr),
    occurs_free z e = true → z ∈ exprIds e
  | .Variable x, h => by
    simp only [occurs_free, decide_eq_true_eq] at h
    subst h
    simp [exprIds]
  | .Assume p b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Let _ v b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩ <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Application f as, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_mem_exprIds z f h]
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z as h]
  | .Lambda ps b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [exprIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [exprIds, occurs_free_mem_exprIds z b h]
  | .Forall ps b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [exprIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [exprIds, occurs_free_mem_exprIds z b h]
  | .UninterpretedCall _ ts as, h | .FunctionInvocation _ ts as, h | .ADT _ ts as, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_types_mem_typesIds z ts h]
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z as h]
  | .IfExpr c a b, h | .PropIf c a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FPAdd r a b, h | .FPSub r a b, h | .FPMul r a b, h | .FPDiv r a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FPFMA r a b c, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .SubString e a b, h | .MapUpdated e a b, h | .MapMerge e a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FiniteSet es t, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z es h]
    · simp [exprIds, occurs_free_type_mem_typeIds z t h]
  | .FiniteBag es t, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_entries_mem_entriesIds z es h]
    · simp [exprIds, occurs_free_type_mem_typeIds z t h]
  | .FiniteMap es d k v, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h | h
    · simp [exprIds, occurs_free_entries_mem_entriesIds z es h]
    · simp [exprIds, occurs_free_mem_exprIds z d h]
    · simp [exprIds, occurs_free_type_mem_typeIds z k h]
    · simp [exprIds, occurs_free_type_mem_typeIds z v h]
  | .And es, h | .Or es, h | .Tuple es, h | .PropAnd es, h | .PropOr es, h => by
    simp only [occurs_free] at h
    exact occurs_free_exprs_mem_exprsIds z es h
  | .IsConstructor e _, h | .ADTSelector e _, h | .Not e, h | .StringLength e, h
  | .UMinus e, h | .BVNot e, h | .BVNarrowingCast e _, h | .BVWideningCast e _, h
  | .BVUnsignedToSigned e, h | .BVSignedToUnsigned e, h | .BVToInt e, h
  | .IntToBV _ _ e, h | .FPUMinus e, h | .FPAbs e, h | .FPFromBinary _ _ e, h
  | .FPToReal e, h | .FPIsZero e, h | .FPIsInfinite e, h | .FPIsNaN e, h
  | .FPIsNegative e, h | .FPIsPositive e, h | .FPIsNormal e, h | .FPIsSubnormal e, h
  | .TupleSelect e _, h | .PropNot e, h => by
    simp only [occurs_free] at h
    exact occurs_free_mem_exprIds z e h
  | .FPRound r e, h | .Sqrt r e, h | .FPCast _ _ r e, h | .FPToBV _ _ r e, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Equals a b, h | .Implies a b, h | .StringConcat a b, h | .Plus a b, h | .Minus a b, h
  | .Times a b, h | .Division a b, h | .Remainder a b, h | .Modulo a b, h
  | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h | .GreaterEquals a b, h
  | .BVAnd a b, h | .BVOr a b, h | .BVXor a b, h | .BVShiftLeft a b, h
  | .BVAShiftRight a b, h | .BVLShiftRight a b, h | .FPEquals a b, h | .FPMax a b, h
  | .FPMin a b, h | .FPLessThan a b, h | .FPGreaterThan a b, h | .FPLessEquals a b, h
  | .FPGreaterEquals a b, h | .SetAdd a b, h | .ElementOfSet a b, h | .SubsetOf a b, h
  | .SetIntersection a b, h | .SetUnion a b, h | .SetDifference a b, h | .BagAdd a b, h
  | .MultiplicityInBag a b, h | .BagIntersection a b, h | .BagUnion a b, h
  | .BagDifference a b, h | .MapApply a b, h | .PropImplies a b, h | .PropEquals a b, h
  | .PropAssume a b, h | .ExtEquals a b, h | .ExtElementOfSet a b, h | .ExtSubsetOf a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Error, h | .CharLiteral _, h | .BVLiteral _ _ _, h | .IntegerLiteral _, h
  | .FractionLiteral _ _, h | .FPLiteral _ _ _, h | .BooleanLiteral _, h | .StringLiteral _, h
  | .UnitLiteral, h | .RoundNearestTiesToEven, h | .RoundNearestTiesToAway, h
  | .RoundTowardPositive, h | .RoundTowardNegative, h | .RoundTowardZero, h => by
    simp [occurs_free] at h

theorem occurs_free_exprs_mem_exprsIds (z : Id) : ∀ (es : List Expr),
    occurs_free_exprs z es = true → z ∈ exprsIds es
  | [], h => by simp [occurs_free_exprs] at h
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprsIds, occurs_free_mem_exprIds z e h]
    · simp [exprsIds, occurs_free_exprs_mem_exprsIds z es h]

theorem occurs_free_entries_mem_entriesIds (z : Id) : ∀ (es : List ExprPair),
    occurs_free_entries z es = true → z ∈ entriesIds es
  | [], h => by simp [occurs_free_entries] at h
  | .ExprPair a b :: es, h => by
    simp only [occurs_free_entries, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp [entriesIds, occurs_free_mem_exprIds z a h]
    · simp [entriesIds, occurs_free_mem_exprIds z b h]
    · simp [entriesIds, occurs_free_entries_mem_entriesIds z es h]

theorem occurs_free_type_mem_typeIds (z : Id) : ∀ (t : Ty),
    occurs_free_type z t = true → z ∈ typeIds t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [occurs_free_type] at h
    exact occurs_free_types_mem_typesIds z ts h
  | .SetType t, h | .BagType t, h => by
    simp only [occurs_free_type] at h
    exact occurs_free_type_mem_typeIds z t h
  | .MapType a b, h => by
    simp only [occurs_free_type, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [typeIds, occurs_free_type_mem_typeIds z _ h]
  | .FunctionType ps r, h => by
    simp only [occurs_free_type, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [typeIds, occurs_free_types_mem_typesIds z ps h]
    · simp [typeIds, occurs_free_type_mem_typeIds z r h]
  | .RefinementType _ b p, h => by
    simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [typeIds, occurs_free_type_mem_typeIds z b h]
    · simp [typeIds, occurs_free_mem_exprIds z p h]
  | .PiType ps r, h | .SigmaType ps r, h => by
    simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [typeIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [typeIds, occurs_free_type_mem_typeIds z r h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .PropType, h => by
    simp [occurs_free_type] at h

theorem occurs_free_types_mem_typesIds (z : Id) : ∀ (ts : List Ty),
    occurs_free_types z ts = true → z ∈ typesIds ts
  | [], h => by simp [occurs_free_types] at h
  | t :: ts, h => by
    simp only [occurs_free_types, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [typesIds, occurs_free_type_mem_typeIds z t h]
    · simp [typesIds, occurs_free_types_mem_typesIds z ts h]

theorem occurs_free_params_mem_paramsIds (z : Id) : ∀ (ps : List Param),
    occurs_free_params z ps = true → z ∈ paramsIds ps
  | [], h => by simp [occurs_free_params] at h
  | .Param _ t :: ps, h => by
    simp only [occurs_free_params, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [paramsIds, occurs_free_type_mem_typeIds z t h]
    · simp [paramsIds, occurs_free_params_mem_paramsIds z ps h]
end

end Inox.Rules
