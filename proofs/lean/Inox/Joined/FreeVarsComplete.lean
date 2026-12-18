/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FreeVars

/-!
# The free variables of an expression, exactly

Every variable of `fvE e` occurs free in `e` (`fvE_complete`), so that `fvE e` lists exactly the
variables that occur free in `e`, with `fvE_sound`. Generated from `fvE_sound`.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
theorem fvE_complete {z : Id} : ∀ e : Expr, z ∈ fvE e → occurs_free z e = true
  | .Assume pred1 body1, h => by
    have ih_pred1 := fvE_complete (z := z) pred1
    have ih_body1 := fvE_complete (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Variable id1, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Let id1 value1 body1, h => by
    have ih_value1 := fvE_complete (z := z) value1
    have ih_body1 := fvE_complete (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Application callee1 args1, h => by
    have ih_callee1 := fvE_complete (z := z) callee1
    have ih_args1 := fvL_complete (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Lambda params1 body1, h => by
    have ih_params1 := fvPs_complete (z := z) params1
    have ih_body1 := fvE_complete (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Forall params1 body1, h => by
    have ih_params1 := fvPs_complete (z := z) params1
    have ih_body1 := fvE_complete (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UninterpretedCall id1 tps1 args1, h => by
    have ih_tps1 := fvTs_complete (z := z) tps1
    have ih_args1 := fvL_complete (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Error, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FunctionInvocation id1 tps1 args1, h => by
    have ih_tps1 := fvTs_complete (z := z) tps1
    have ih_args1 := fvL_complete (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IfExpr cond1 thenn1 elze1, h => by
    have ih_cond1 := fvE_complete (z := z) cond1
    have ih_thenn1 := fvE_complete (z := z) thenn1
    have ih_elze1 := fvE_complete (z := z) elze1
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
    have ih_tps1 := fvTs_complete (z := z) tps1
    have ih_args1 := fvL_complete (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IsConstructor expr1 id1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ADTSelector adt1 selector1, h => by
    have ih_adt1 := fvE_complete (z := z) adt1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Equals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .And exprs1, h => by
    have ih_exprs1 := fvL_complete (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Or exprs1, h => by
    have ih_exprs1 := fvL_complete (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Implies lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Not expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringConcat lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SubString expr1 start1 end1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    have ih_start1 := fvE_complete (z := z) start1
    have ih_end1 := fvE_complete (z := z) end1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .StringLength expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Plus lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Minus lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .UMinus expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Times lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Division lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Remainder lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Modulo lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .LessThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .GreaterThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .LessEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .GreaterEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVNot expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVAnd lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVOr lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVXor lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVShiftLeft lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVAShiftRight lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVLShiftRight lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVNarrowingCast expr1 width1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVWideningCast expr1 width1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVUnsignedToSigned expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVSignedToUnsigned expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BVToInt expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .IntToBV width1 signed1 expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPAdd rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPSub rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPUMinus expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPFMA rm1 e11 e21 e31, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_e11 := fvE_complete (z := z) e11
    have ih_e21 := fvE_complete (z := z) e21
    have ih_e31 := fvE_complete (z := z) e31
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMul rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPDiv rm1 lhs1 rhs1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPAbs expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMax lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPMin lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPRound rm1 expr1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Sqrt rm1 expr1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPCast exponent1 significand1 rm1 expr1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPFromBinary exponent1 significand1 expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPToBV width1 signed1 rm1 expr1, h => by
    have ih_rm1 := fvE_complete (z := z) rm1
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPToReal expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPLessThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPGreaterThan lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPLessEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPGreaterEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsZero expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsInfinite expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNaN expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNegative expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsPositive expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsNormal expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FPIsSubnormal expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .Tuple exprs1, h => by
    have ih_exprs1 := fvL_complete (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .TupleSelect tuple1 index1, h => by
    have ih_tuple1 := fvE_complete (z := z) tuple1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteSet elems1 base1, h => by
    have ih_elems1 := fvL_complete (z := z) elems1
    have ih_base1 := fvT_complete (z := z) base1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetAdd set1 elem1, h => by
    have ih_set1 := fvE_complete (z := z) set1
    have ih_elem1 := fvE_complete (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ElementOfSet elem1 set1, h => by
    have ih_elem1 := fvE_complete (z := z) elem1
    have ih_set1 := fvE_complete (z := z) set1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SubsetOf lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetIntersection lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetUnion lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetDifference lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteBag elems1 base1, h => by
    have ih_elems1 := fvP_complete (z := z) elems1
    have ih_base1 := fvT_complete (z := z) base1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagAdd bag1 elem1, h => by
    have ih_bag1 := fvE_complete (z := z) bag1
    have ih_elem1 := fvE_complete (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MultiplicityInBag elem1 bag1, h => by
    have ih_elem1 := fvE_complete (z := z) elem1
    have ih_bag1 := fvE_complete (z := z) bag1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagIntersection lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagUnion lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagDifference lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FiniteMap pairs1 default1 keys1 values1, h => by
    have ih_pairs1 := fvP_complete (z := z) pairs1
    have ih_default1 := fvE_complete (z := z) default1
    have ih_keys1 := fvT_complete (z := z) keys1
    have ih_values1 := fvT_complete (z := z) values1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapApply map1 key1, h => by
    have ih_map1 := fvE_complete (z := z) map1
    have ih_key1 := fvE_complete (z := z) key1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapUpdated map1 key1 value1, h => by
    have ih_map1 := fvE_complete (z := z) map1
    have ih_key1 := fvE_complete (z := z) key1
    have ih_value1 := fvE_complete (z := z) value1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapMerge mask1 map11 map21, h => by
    have ih_mask1 := fvE_complete (z := z) mask1
    have ih_map11 := fvE_complete (z := z) map11
    have ih_map21 := fvE_complete (z := z) map21
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropAnd exprs1, h => by
    have ih_exprs1 := fvL_complete (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropOr exprs1, h => by
    have ih_exprs1 := fvL_complete (z := z) exprs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropImplies lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropNot expr1, h => by
    have ih_expr1 := fvE_complete (z := z) expr1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropIf cond1 thenn1 elze1, h => by
    have ih_cond1 := fvE_complete (z := z) cond1
    have ih_thenn1 := fvE_complete (z := z) thenn1
    have ih_elze1 := fvE_complete (z := z) elze1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropAssume pred1 body1, h => by
    have ih_pred1 := fvE_complete (z := z) pred1
    have ih_body1 := fvE_complete (z := z) body1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtEquals lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtElementOfSet elem1 set1, h => by
    have ih_elem1 := fvE_complete (z := z) elem1
    have ih_set1 := fvE_complete (z := z) set1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ExtSubsetOf lhs1 rhs1, h => by
    have ih_lhs1 := fvE_complete (z := z) lhs1
    have ih_rhs1 := fvE_complete (z := z) rhs1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
theorem fvL_complete {z : Id} : ∀ es : List Expr, z ∈ fvL es → occurs_free_exprs z es = true
  | [], h => by simp [fvL] at h
  | e :: rest, h => by
    have ih1 := fvE_complete (z := z) e
    have ih2 := fvL_complete (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvP_complete {z : Id} : ∀ es : List ExprPair, z ∈ fvP es → occurs_free_entries z es = true
  | [], h => by simp [fvP] at h
  | .ExprPair a b :: rest, h => by
    have ih1 := fvE_complete (z := z) a
    have ih2 := fvE_complete (z := z) b
    have ih3 := fvP_complete (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvT_complete {z : Id} : ∀ t : Ty, z ∈ fvT t → occurs_free_type z t = true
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
    have ih_elems1 := fvTs_complete (z := z) elems1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SetType elem1, h => by
    have ih_elem1 := fvT_complete (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .BagType elem1, h => by
    have ih_elem1 := fvT_complete (z := z) elem1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .MapType from1 to1, h => by
    have ih_from1 := fvT_complete (z := z) from1
    have ih_to1 := fvT_complete (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .FunctionType from1 to1, h => by
    have ih_from1 := fvTs_complete (z := z) from1
    have ih_to1 := fvT_complete (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .ADTType sort1 args1, h => by
    have ih_args1 := fvTs_complete (z := z) args1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .RefinementType id1 base1 prop1, h => by
    have ih_base1 := fvT_complete (z := z) base1
    have ih_prop1 := fvE_complete (z := z) prop1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PropType, h => by
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .PiType params1 to1, h => by
    have ih_params1 := fvPs_complete (z := z) params1
    have ih_to1 := fvT_complete (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
  | .SigmaType params1 to1, h => by
    have ih_params1 := fvPs_complete (z := z) params1
    have ih_to1 := fvT_complete (z := z) to1
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    first | done | grind
theorem fvTs_complete {z : Id} : ∀ ts : List Ty, z ∈ fvTs ts → occurs_free_types z ts = true
  | [], h => by simp [fvTs] at h
  | t :: rest, h => by
    have ih1 := fvT_complete (z := z) t
    have ih2 := fvTs_complete (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
theorem fvPs_complete {z : Id} : ∀ ps : List Param, z ∈ fvPs ps → occurs_free_params z ps = true
  | [], h => by simp [fvPs] at h
  | .Param y t :: rest, h => by
    have ih1 := fvT_complete (z := z) t
    have ih2 := fvPs_complete (z := z) rest
    simp only [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, fvE, fvL, fvP, fvT, fvTs, fvPs, Bool.or_eq_true, Bool.and_eq_true, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.mem_singleton, Bool.false_eq_true, List.not_mem_nil] at h ⊢
    grind
end

end Inox.Joined
