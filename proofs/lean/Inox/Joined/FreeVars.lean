/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# The free variables of an expression

`fvE e` lists the variables that occur free in `e` (`occurs_free`), possibly with repetitions:
every variable that occurs free in `e` is in `fvE e` (`fvE_sound`). Generated from
`occurs_free`, binder by binder.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The free variables of an expression. -/
def fvE (e : Expr) : List Id :=
  match e with
  | .Assume pred1 body1 => ((fvE pred1) ++ (fvE body1))
  | .Variable id1 => [id1]
  | .Let id1 value1 body1 => ((fvE value1) ++ ((fvE body1).filter (· != id1)))
  | .Application callee1 args1 => ((fvE callee1) ++ (fvL args1))
  | .Lambda params1 body1 => ((fvPs params1) ++ ((fvE body1).filter (fun y => !mem_id y (param_ids params1))))
  | .Forall params1 body1 => ((fvPs params1) ++ ((fvE body1).filter (fun y => !mem_id y (param_ids params1))))
  | .UninterpretedCall id1 tps1 args1 => ((fvTs tps1) ++ (fvL args1))
  | .Error => []
  | .FunctionInvocation id1 tps1 args1 => ((fvTs tps1) ++ (fvL args1))
  | .IfExpr cond1 thenn1 elze1 => ((fvE cond1) ++ ((fvE thenn1) ++ (fvE elze1)))
  | .CharLiteral code1 => []
  | .BVLiteral signed1 width1 bits1 => []
  | .IntegerLiteral value1 => []
  | .FractionLiteral num1 den1 => []
  | .FPLiteral exponent1 significand1 bits1 => []
  | .BooleanLiteral value1 => []
  | .StringLiteral chars1 => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT id1 tps1 args1 => ((fvTs tps1) ++ (fvL args1))
  | .IsConstructor expr1 id1 => (fvE expr1)
  | .ADTSelector adt1 selector1 => (fvE adt1)
  | .Equals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .And exprs1 => (fvL exprs1)
  | .Or exprs1 => (fvL exprs1)
  | .Implies lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .Not expr1 => (fvE expr1)
  | .StringConcat lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .SubString expr1 start1 end1 => ((fvE expr1) ++ ((fvE start1) ++ (fvE end1)))
  | .StringLength expr1 => (fvE expr1)
  | .Plus lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .Minus lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .UMinus expr1 => (fvE expr1)
  | .Times lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .Division lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .Remainder lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .Modulo lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .LessThan lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .GreaterThan lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .LessEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .GreaterEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVNot expr1 => (fvE expr1)
  | .BVAnd lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVOr lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVXor lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVShiftLeft lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVAShiftRight lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVLShiftRight lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BVNarrowingCast expr1 width1 => (fvE expr1)
  | .BVWideningCast expr1 width1 => (fvE expr1)
  | .BVUnsignedToSigned expr1 => (fvE expr1)
  | .BVSignedToUnsigned expr1 => (fvE expr1)
  | .BVToInt expr1 => (fvE expr1)
  | .IntToBV width1 signed1 expr1 => (fvE expr1)
  | .FPEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPAdd rm1 lhs1 rhs1 => ((fvE rm1) ++ ((fvE lhs1) ++ (fvE rhs1)))
  | .FPSub rm1 lhs1 rhs1 => ((fvE rm1) ++ ((fvE lhs1) ++ (fvE rhs1)))
  | .FPUMinus expr1 => (fvE expr1)
  | .FPFMA rm1 e11 e21 e31 => ((fvE rm1) ++ ((fvE e11) ++ ((fvE e21) ++ (fvE e31))))
  | .FPMul rm1 lhs1 rhs1 => ((fvE rm1) ++ ((fvE lhs1) ++ (fvE rhs1)))
  | .FPDiv rm1 lhs1 rhs1 => ((fvE rm1) ++ ((fvE lhs1) ++ (fvE rhs1)))
  | .FPAbs expr1 => (fvE expr1)
  | .FPMax lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPMin lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPRound rm1 expr1 => ((fvE rm1) ++ (fvE expr1))
  | .Sqrt rm1 expr1 => ((fvE rm1) ++ (fvE expr1))
  | .FPCast exponent1 significand1 rm1 expr1 => ((fvE rm1) ++ (fvE expr1))
  | .FPFromBinary exponent1 significand1 expr1 => (fvE expr1)
  | .FPToBV width1 signed1 rm1 expr1 => ((fvE rm1) ++ (fvE expr1))
  | .FPToReal expr1 => (fvE expr1)
  | .FPLessThan lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPGreaterThan lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPLessEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPGreaterEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FPIsZero expr1 => (fvE expr1)
  | .FPIsInfinite expr1 => (fvE expr1)
  | .FPIsNaN expr1 => (fvE expr1)
  | .FPIsNegative expr1 => (fvE expr1)
  | .FPIsPositive expr1 => (fvE expr1)
  | .FPIsNormal expr1 => (fvE expr1)
  | .FPIsSubnormal expr1 => (fvE expr1)
  | .Tuple exprs1 => (fvL exprs1)
  | .TupleSelect tuple1 index1 => (fvE tuple1)
  | .FiniteSet elems1 base1 => ((fvL elems1) ++ (fvT base1))
  | .SetAdd set1 elem1 => ((fvE set1) ++ (fvE elem1))
  | .ElementOfSet elem1 set1 => ((fvE elem1) ++ (fvE set1))
  | .SubsetOf lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .SetIntersection lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .SetUnion lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .SetDifference lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FiniteBag elems1 base1 => ((fvP elems1) ++ (fvT base1))
  | .BagAdd bag1 elem1 => ((fvE bag1) ++ (fvE elem1))
  | .MultiplicityInBag elem1 bag1 => ((fvE elem1) ++ (fvE bag1))
  | .BagIntersection lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BagUnion lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .BagDifference lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .FiniteMap pairs1 default1 keys1 values1 => ((fvP pairs1) ++ ((fvE default1) ++ ((fvT keys1) ++ (fvT values1))))
  | .MapApply map1 key1 => ((fvE map1) ++ (fvE key1))
  | .MapUpdated map1 key1 value1 => ((fvE map1) ++ ((fvE key1) ++ (fvE value1)))
  | .MapMerge mask1 map11 map21 => ((fvE mask1) ++ ((fvE map11) ++ (fvE map21)))
  | .PropAnd exprs1 => (fvL exprs1)
  | .PropOr exprs1 => (fvL exprs1)
  | .PropImplies lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .PropNot expr1 => (fvE expr1)
  | .PropEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .PropIf cond1 thenn1 elze1 => ((fvE cond1) ++ ((fvE thenn1) ++ (fvE elze1)))
  | .PropAssume pred1 body1 => ((fvE pred1) ++ (fvE body1))
  | .ExtEquals lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
  | .ExtElementOfSet elem1 set1 => ((fvE elem1) ++ (fvE set1))
  | .ExtSubsetOf lhs1 rhs1 => ((fvE lhs1) ++ (fvE rhs1))
/-- The free variables of a list of expressions. -/
def fvL (es : List Expr) : List Id :=
  match es with
  | [] => []
  | e :: rest => fvE e ++ fvL rest
/-- The free variables of a list of pairs of expressions. -/
def fvP (es : List ExprPair) : List Id :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => fvE a ++ fvE b ++ fvP rest
/-- The free variables of a type: those of its refinements. -/
def fvT (t : Ty) : List Id :=
  match t with
  | .IntegerType => []
  | .BooleanType => []
  | .UnitType => []
  | .CharType => []
  | .RealType => []
  | .StringType => []
  | .BVType signed1 width1 => []
  | .FPType exponent1 significand1 => []
  | .RoundingModeType => []
  | .TypeParameter id1 => []
  | .TupleType elems1 => (fvTs elems1)
  | .SetType elem1 => (fvT elem1)
  | .BagType elem1 => (fvT elem1)
  | .MapType from1 to1 => ((fvT from1) ++ (fvT to1))
  | .FunctionType from1 to1 => ((fvTs from1) ++ (fvT to1))
  | .ADTType sort1 args1 => (fvTs args1)
  | .RefinementType id1 base1 prop1 => ((fvT base1) ++ ((fvE prop1).filter (· != id1)))
  | .PropType => []
  | .PiType params1 to1 => ((fvPs params1) ++ ((fvT to1).filter (fun y => !mem_id y (param_ids params1))))
  | .SigmaType params1 to1 => ((fvPs params1) ++ ((fvT to1).filter (fun y => !mem_id y (param_ids params1))))
/-- The free variables of a list of types. -/
def fvTs (ts : List Ty) : List Id :=
  match ts with
  | [] => []
  | t :: rest => fvT t ++ fvTs rest
/-- The free variables of the types of parameters, each parameter binding the next ones. -/
def fvPs (ps : List Param) : List Id :=
  match ps with
  | [] => []
  | .Param y t :: rest => fvT t ++ (fvPs rest).filter (· != y)
end

mutual
theorem fvE_sound {z : Id} : ∀ e : Expr, occurs_free z e = true → z ∈ fvE e
  | .Assume pred1 body1, h => by
    have ih_pred1 := fvE_sound (z := z) pred1
    have ih_body1 := fvE_sound (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Variable id1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Let id1 value1 body1, h => by
    have ih_value1 := fvE_sound (z := z) value1
    have ih_body1 := fvE_sound (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Application callee1 args1, h => by
    have ih_callee1 := fvE_sound (z := z) callee1
    have ih_args1 := fvL_sound (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Lambda params1 body1, h => by
    have ih_params1 := fvPs_sound (z := z) params1
    have ih_body1 := fvE_sound (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Forall params1 body1, h => by
    have ih_params1 := fvPs_sound (z := z) params1
    have ih_body1 := fvE_sound (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UninterpretedCall id1 tps1 args1, h => by
    have ih_tps1 := fvTs_sound (z := z) tps1
    have ih_args1 := fvL_sound (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Error, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FunctionInvocation id1 tps1 args1, h => by
    have ih_tps1 := fvTs_sound (z := z) tps1
    have ih_args1 := fvL_sound (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IfExpr cond1 thenn1 elze1, h => by
    have ih_cond1 := fvE_sound (z := z) cond1
    have ih_thenn1 := fvE_sound (z := z) thenn1
    have ih_elze1 := fvE_sound (z := z) elze1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .CharLiteral code1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVLiteral signed1 width1 bits1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IntegerLiteral value1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FractionLiteral num1 den1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPLiteral exponent1 significand1 bits1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BooleanLiteral value1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringLiteral chars1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UnitLiteral, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundNearestTiesToEven, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundNearestTiesToAway, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundTowardPositive, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundTowardNegative, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundTowardZero, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ADT id1 tps1 args1, h => by
    have ih_tps1 := fvTs_sound (z := z) tps1
    have ih_args1 := fvL_sound (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IsConstructor expr1 id1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ADTSelector adt1 selector1, h => by
    have ih_adt1 := fvE_sound (z := z) adt1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Equals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .And exprs1, h => by
    have ih_exprs1 := fvL_sound (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Or exprs1, h => by
    have ih_exprs1 := fvL_sound (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Implies lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Not expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringConcat lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SubString expr1 start1 end1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    have ih_start1 := fvE_sound (z := z) start1
    have ih_end1 := fvE_sound (z := z) end1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringLength expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Plus lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Minus lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UMinus expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Times lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Division lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Remainder lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Modulo lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .LessThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .GreaterThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .LessEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .GreaterEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVNot expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVAnd lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVOr lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVXor lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVShiftLeft lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVAShiftRight lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVLShiftRight lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVNarrowingCast expr1 width1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVWideningCast expr1 width1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVUnsignedToSigned expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVSignedToUnsigned expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVToInt expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IntToBV width1 signed1 expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPAdd rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPSub rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPUMinus expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPFMA rm1 e11 e21 e31, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_e11 := fvE_sound (z := z) e11
    have ih_e21 := fvE_sound (z := z) e21
    have ih_e31 := fvE_sound (z := z) e31
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMul rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPDiv rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPAbs expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMax lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMin lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPRound rm1 expr1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Sqrt rm1 expr1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPCast exponent1 significand1 rm1 expr1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPFromBinary exponent1 significand1 expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPToBV width1 signed1 rm1 expr1, h => by
    have ih_rm1 := fvE_sound (z := z) rm1
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPToReal expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPLessThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPGreaterThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPLessEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPGreaterEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsZero expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsInfinite expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNaN expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNegative expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsPositive expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNormal expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsSubnormal expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Tuple exprs1, h => by
    have ih_exprs1 := fvL_sound (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .TupleSelect tuple1 index1, h => by
    have ih_tuple1 := fvE_sound (z := z) tuple1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteSet elems1 base1, h => by
    have ih_elems1 := fvL_sound (z := z) elems1
    have ih_base1 := fvT_sound (z := z) base1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetAdd set1 elem1, h => by
    have ih_set1 := fvE_sound (z := z) set1
    have ih_elem1 := fvE_sound (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ElementOfSet elem1 set1, h => by
    have ih_elem1 := fvE_sound (z := z) elem1
    have ih_set1 := fvE_sound (z := z) set1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SubsetOf lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetIntersection lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetUnion lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetDifference lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteBag elems1 base1, h => by
    have ih_elems1 := fvP_sound (z := z) elems1
    have ih_base1 := fvT_sound (z := z) base1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagAdd bag1 elem1, h => by
    have ih_bag1 := fvE_sound (z := z) bag1
    have ih_elem1 := fvE_sound (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MultiplicityInBag elem1 bag1, h => by
    have ih_elem1 := fvE_sound (z := z) elem1
    have ih_bag1 := fvE_sound (z := z) bag1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagIntersection lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagUnion lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagDifference lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteMap pairs1 default1 keys1 values1, h => by
    have ih_pairs1 := fvP_sound (z := z) pairs1
    have ih_default1 := fvE_sound (z := z) default1
    have ih_keys1 := fvT_sound (z := z) keys1
    have ih_values1 := fvT_sound (z := z) values1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapApply map1 key1, h => by
    have ih_map1 := fvE_sound (z := z) map1
    have ih_key1 := fvE_sound (z := z) key1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapUpdated map1 key1 value1, h => by
    have ih_map1 := fvE_sound (z := z) map1
    have ih_key1 := fvE_sound (z := z) key1
    have ih_value1 := fvE_sound (z := z) value1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapMerge mask1 map11 map21, h => by
    have ih_mask1 := fvE_sound (z := z) mask1
    have ih_map11 := fvE_sound (z := z) map11
    have ih_map21 := fvE_sound (z := z) map21
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropAnd exprs1, h => by
    have ih_exprs1 := fvL_sound (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropOr exprs1, h => by
    have ih_exprs1 := fvL_sound (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropImplies lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropNot expr1, h => by
    have ih_expr1 := fvE_sound (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropIf cond1 thenn1 elze1, h => by
    have ih_cond1 := fvE_sound (z := z) cond1
    have ih_thenn1 := fvE_sound (z := z) thenn1
    have ih_elze1 := fvE_sound (z := z) elze1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropAssume pred1 body1, h => by
    have ih_pred1 := fvE_sound (z := z) pred1
    have ih_body1 := fvE_sound (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtElementOfSet elem1 set1, h => by
    have ih_elem1 := fvE_sound (z := z) elem1
    have ih_set1 := fvE_sound (z := z) set1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtSubsetOf lhs1 rhs1, h => by
    have ih_lhs1 := fvE_sound (z := z) lhs1
    have ih_rhs1 := fvE_sound (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
theorem fvL_sound {z : Id} : ∀ es : List Expr, occurs_free_exprs z es = true → z ∈ fvL es
  | [], h => by simp [occurs_free_exprs] at h
  | e :: rest, h => by
    have ih1 := fvE_sound (z := z) e
    have ih2 := fvL_sound (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvP_sound {z : Id} : ∀ es : List ExprPair, occurs_free_entries z es = true → z ∈ fvP es
  | [], h => by simp [occurs_free_entries] at h
  | .ExprPair a b :: rest, h => by
    have ih1 := fvE_sound (z := z) a
    have ih2 := fvE_sound (z := z) b
    have ih3 := fvP_sound (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvT_sound {z : Id} : ∀ t : Ty, occurs_free_type z t = true → z ∈ fvT t
  | .IntegerType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BooleanType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UnitType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .CharType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RealType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVType signed1 width1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPType exponent1 significand1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RoundingModeType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .TypeParameter id1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .TupleType elems1, h => by
    have ih_elems1 := fvTs_sound (z := z) elems1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetType elem1, h => by
    have ih_elem1 := fvT_sound (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagType elem1, h => by
    have ih_elem1 := fvT_sound (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapType from1 to1, h => by
    have ih_from1 := fvT_sound (z := z) from1
    have ih_to1 := fvT_sound (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FunctionType from1 to1, h => by
    have ih_from1 := fvTs_sound (z := z) from1
    have ih_to1 := fvT_sound (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ADTType sort1 args1, h => by
    have ih_args1 := fvTs_sound (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RefinementType id1 base1 prop1, h => by
    have ih_base1 := fvT_sound (z := z) base1
    have ih_prop1 := fvE_sound (z := z) prop1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PiType params1 to1, h => by
    have ih_params1 := fvPs_sound (z := z) params1
    have ih_to1 := fvT_sound (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SigmaType params1 to1, h => by
    have ih_params1 := fvPs_sound (z := z) params1
    have ih_to1 := fvT_sound (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
theorem fvTs_sound {z : Id} : ∀ ts : List Ty, occurs_free_types z ts = true → z ∈ fvTs ts
  | [], h => by simp [occurs_free_types] at h
  | t :: rest, h => by
    have ih1 := fvT_sound (z := z) t
    have ih2 := fvTs_sound (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvPs_sound {z : Id} : ∀ ps : List Param, occurs_free_params z ps = true → z ∈ fvPs ps
  | [], h => by simp [occurs_free_params] at h
  | .Param y t :: rest, h => by
    have ih1 := fvT_sound (z := z) t
    have ih2 := fvPs_sound (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
end

end Inox.Joined
