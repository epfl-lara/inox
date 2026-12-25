module

public import Inox.Semantics
public import Cpc.SmtModel
import all Inox.Semantics
import all Cpc.SmtEval

/-!
# Scalar predicates in SMT terms

`scalarSmt y t p` lowers a predicate `p` over the variable `y` of a scalar type to an SMT term in
which `t` stands for `y`: literals, the variable, sums, differences, comparisons of integers, and
Boolean `not`, binary `and` and `or` (as conditionals, which read their second operand only where the evaluator does). Anything else is refused. `scalarSmt_eval` is its soundness:
where `t` is the value of `y`, in the SMT model, the term is the value that the evaluator of the
proofs gives to the predicate.
-/

@[expose] public section

namespace Inox.Joined
open Smtm SmtEval Inox.Semantics

/-- The lowering of the scalar predicate `p` of the variable `y` at the term `t`. -/
def scalarSmt (y : Id) (t : SmtTerm) : Expr → Option SmtTerm
  | .Variable x => if x = y then some t else none
  | .IntegerLiteral n => some (.Numeral n)
  | .BooleanLiteral b => some (.Boolean b)
  | .Plus a b => do return .plus (← scalarSmt y t a) (← scalarSmt y t b)
  | .Minus a b => do return .neg (← scalarSmt y t a) (← scalarSmt y t b)
  | .LessThan a b => do return .lt (← scalarSmt y t a) (← scalarSmt y t b)
  | .GreaterThan a b => do return .gt (← scalarSmt y t a) (← scalarSmt y t b)
  | .LessEquals a b => do return .leq (← scalarSmt y t a) (← scalarSmt y t b)
  | .GreaterEquals a b => do return .geq (← scalarSmt y t a) (← scalarSmt y t b)
  | .Not a => do return .not (← scalarSmt y t a)
  | .And [a, b] => do return .ite (← scalarSmt y t a) (← scalarSmt y t b) (.Boolean false)
  | .Or [a, b] => do return .ite (← scalarSmt y t a) (.Boolean true) (← scalarSmt y t b)
  | _ => none

/-- The values that the lowering gives SMT values to: integers and Booleans. -/
def ScalarV : Value → Prop
  | .IntV _ => True
  | .BoolV _ => True
  | _ => False

/-- The SMT values of scalar values. -/
def scalarVal : Value → SmtValue
  | .IntV i => .Numeral i
  | .BoolV b => .Boolean b
  | _ => .NotValue

theorem eval_bool_okV {O : Oracle} {P : Program} {gd : Bool} {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : eval_bool O P gd n env e = .Ok b) : eval O P gd n env e = .Ok (.BoolV b) := by
  unfold eval_bool at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

/-- **The lowering of a scalar predicate is sound**: where the term `t` is the SMT value of the scalar
value `u` of `y`, the lowering of a predicate is the SMT value of what it evaluates to. -/
theorem scalarSmt_eval {O : Oracle} {P : Program} {gd : Bool} {n : Int} {tps : List TypeBinding}
    {y : Id} {u : Value} {rest : List Binding} {t : SmtTerm} {M : SmtModel} (hu : ScalarV u)
    (ht : __smtx_model_eval M t = scalarVal u) (e : Expr) :
    ∀ {s : SmtTerm} {w : Value}, scalarSmt y t e = some s →
      eval O P gd n (.Env tps (.Binding y u :: rest)) e = .Ok w →
        ScalarV w ∧ __smtx_model_eval M s = scalarVal w := by
  cases e
  case Variable x =>
    intro s w hs he
    simp only [scalarSmt] at hs
    split at hs
    · cases hs
      subst x
      rw [eval] at he
      simp [env_vars, lookup_var] at he
      subst he
      exact ⟨hu, ht⟩
    · cases hs
  case IntegerLiteral i =>
    intro s w hs he
    simp only [scalarSmt, Option.some.injEq] at hs; subst hs
    rw [eval] at he; cases he
    exact ⟨trivial, by simp [__smtx_model_eval, scalarVal]⟩
  case BooleanLiteral b =>
    intro s w hs he
    simp only [scalarSmt, Option.some.injEq] at hs; subst hs
    rw [eval] at he; cases he
    exact ⟨trivial, by simp [__smtx_model_eval, scalarVal]⟩
  case Plus a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_plus] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_plus, native_zplus]
  case Minus a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_minus] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval__, native_zplus, native_zneg, Int.sub_eq_add_neg]
  case LessThan a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_lt] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_lt, native_zlt]
  case GreaterThan a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_lt] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt]
  case LessEquals a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_lt, arith_le] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_leq, native_zleq, ← decide_not]
  case GreaterEquals a b =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
    rw [eval] at he
    split at he <;> try cases he
    rename_i va hva
    split at he <;> try cases he
    rename_i vb hvb
    obtain ⟨hua, hma⟩ := scalarSmt_eval hu ht a ha hva
    obtain ⟨hub, hmb⟩ := scalarSmt_eval hu ht b hb hvb
    cases va <;> cases vb <;> simp [arith_lt, arith_le] at he <;> subst_vars <;>
      simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_geq, __smtx_model_eval_leq, native_zleq, ← decide_not]
  case Not a =>
    intro s w hs he
    simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sa, ha, rfl⟩ := hs
    rw [eval] at he
    split at he <;> cases he
    rename_i b hb
    obtain ⟨-, hma⟩ := scalarSmt_eval hu ht a ha (eval_bool_okV hb)
    simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_not, native_not]
  case And l =>
    intro s w hs he
    match l, hs, he with
    | [a, b], hs, he =>
      simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
      obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
      rw [eval, eval_and] at he
      split at he <;> try cases he
      rename_i ba hba
      obtain ⟨-, hma⟩ := scalarSmt_eval hu ht a ha (eval_bool_okV hba)
      split at he
      · subst ba
        rw [eval_and] at he
        split at he <;> try cases he
        rename_i bb hbb
        obtain ⟨-, hmb⟩ := scalarSmt_eval hu ht b hb (eval_bool_okV hbb)
        split at he
        · rw [eval_and] at he; cases he
          simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
        · cases he
          simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
      · cases he
        simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
    | [], hs, _ | [_], hs, _ | _ :: _ :: _ :: _, hs, _ => simp [scalarSmt] at hs
  case Or l =>
    intro s w hs he
    match l, hs, he with
    | [a, b], hs, he =>
      simp only [scalarSmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
      obtain ⟨sa, ha, sb, hb, rfl⟩ := hs
      rw [eval, eval_or] at he
      split at he <;> try cases he
      rename_i ba hba
      obtain ⟨-, hma⟩ := scalarSmt_eval hu ht a ha (eval_bool_okV hba)
      split at he
      · cases he
        simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
      · rw [eval_or] at he
        split at he <;> try cases he
        rename_i bb hbb
        obtain ⟨-, hmb⟩ := scalarSmt_eval hu ht b hb (eval_bool_okV hbb)
        split at he
        · cases he
          simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
        · rw [eval_or] at he; cases he
          simp_all [ScalarV, scalarVal, __smtx_model_eval, __smtx_model_eval_ite]
    | [], hs, _ | [_], hs, _ | _ :: _ :: _ :: _, hs, _ => simp [scalarSmt] at hs
  all_goals intro s w hs _; simp [scalarSmt] at hs
termination_by sizeOf e

end Inox.Joined
