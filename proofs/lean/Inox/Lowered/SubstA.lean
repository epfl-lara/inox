/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval

/-!
# Substituting an expression for a variable

`subst x w n e` is `e` where the variable `x` is `w`, for the expressions without binders. Where
`w` has the value of `x`, the substituted expression has the value of `e`, for any assignment of
the truth of quantifiers and any graph (`subst_evalA`): the simplifications inline lets with it,
and the lowering inlines the lambdas of lets.
-/

namespace Inox.Simplified

open Inox.Semantics

/-- `e` where the variable `x` is the expression `w`, for the expressions without binders, `n`
deep, or nothing. -/
def subst (x : Id) (w : Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .Variable y => some (if y = x then w else .Variable y)
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .BVLiteral s k v => some (.BVLiteral s k v)
    | .CharLiteral c => some (.CharLiteral c)
    | .StringLiteral t => some (.StringLiteral t)
    | .UnitLiteral => some .UnitLiteral
    | .Error => some .Error
    | .Not a => (subst x w n a).map .Not
    | .UMinus a => (subst x w n a).map .UMinus
    | .IsConstructor a c => (subst x w n a).map (.IsConstructor · c)
    | .ADTSelector a f => (subst x w n a).map (.ADTSelector · f)
    | .Plus a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Plus a' b')
      | _, _ => none
    | .Minus a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Minus a' b')
      | _, _ => none
    | .Times a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Times a' b')
      | _, _ => none
    | .Division a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Division a' b')
      | _, _ => none
    | .Remainder a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Remainder a' b')
      | _, _ => none
    | .Modulo a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Modulo a' b')
      | _, _ => none
    | .LessThan a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.LessThan a' b')
      | _, _ => none
    | .GreaterThan a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.GreaterThan a' b')
      | _, _ => none
    | .LessEquals a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.LessEquals a' b')
      | _, _ => none
    | .GreaterEquals a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.GreaterEquals a' b')
      | _, _ => none
    | .Equals a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Equals a' b')
      | _, _ => none
    | .Implies a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Implies a' b')
      | _, _ => none
    | .Assume a b =>
      match subst x w n a, subst x w n b with
      | some a', some b' => some (.Assume a' b')
      | _, _ => none
    | .IfExpr c a b =>
      match subst x w n c, subst x w n a, subst x w n b with
      | some c', some a', some b' => some (.IfExpr c' a' b')
      | _, _, _ => none
    | .And es => (es.mapM (subst x w n)).map .And
    | .Or es => (es.mapM (subst x w n)).map .Or
    | .FunctionInvocation f tps es => (es.mapM (subst x w n)).map (.FunctionInvocation f tps)
    | .ADT c tps es => (es.mapM (subst x w n)).map (.ADT c tps)
    | .Application f es =>
      match subst x w n f, es.mapM (subst x w n) with
      | some f', some es' => some (.Application f' es')
      | _, _ => none
    | _ => none

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem subst_listA {x : Id} {w : Expr} {n : Nat} {fuel : Int} {env env' : Env}
    (ih : ∀ e e', subst x w n e = some e' → fevalA A G O P fuel env' e = fevalA A G O P fuel env e') :
    ∀ (es es' : List Expr), es.mapM (subst x w n) = some es' →
      feval_listA A G O P fuel env' es = feval_listA A G O P fuel env es' ∧
      feval_andA A G O P fuel env' es = feval_andA A G O P fuel env es' ∧
      feval_orA A G O P fuel env' es = feval_orA A G O P fuel env es'
  | [], es', h => by
    simp at h; subst h
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA]
    · rw [feval_andA, feval_andA]
    · rw [feval_orA, feval_orA]
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := subst_listA ih as as' has
    have hae := ih a a' ha
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA, hae, h1]
    · rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hae, h2]
    · rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hae, h3]

theorem construct_typesA (fuel : Int) {env env' : Env} (h : env_types env' = env_types env)
    (c : Id) (tps : List Ty) (vs : List Value) :
    fconstructA A G O P fuel env' c tps vs = fconstructA A G O P fuel env c tps vs := by
  rw [fconstructA, fconstructA, h]

/-- Where the variables of `env'` are those of `env`, other than `x`, which is the value of `w`
in `env`, an expression has in `env'` the value of the expression where `x` is `w` in `env`. -/
theorem subst_eval_genA {x : Id} {w : Expr} {fuel : Int} {env env' : Env}
    (htys : env_types env' = env_types env)
    (hvar : ∀ y, fevalA A G O P fuel env' (.Variable y) =
      fevalA A G O P fuel env (if y = x then w else .Variable y)) :
    ∀ n e e', subst x w n e = some e' → fevalA A G O P fuel env' e = fevalA A G O P fuel env e'
  | 0, _, _, h => by simp [subst] at h
  | n + 1, e, e', h => by
    have ih := subst_eval_genA (x := x) htys hvar n
    unfold subst at h
    split at h
    · next y =>
      cases h
      exact hvar y
    all_goals first
      | (cases h; simp only [fevalA]; done)
      | skip
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next c' a' b' hc ha hb =>
        cases h; simp only [fevalA, feval_boolA, ih _ _ hc, ih _ _ ha, ih _ _ hb]
      · cases h
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA]
      exact (subst_listA ih _ _ hes).2.1
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA]
      exact (subst_listA ih _ _ hes).2.2
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, (subst_listA ih _ _ hes).1, htys]
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, (subst_listA ih _ _ hes).1, construct_typesA fuel htys]
    · split at h
      · next f' es' hf hes =>
        cases h; simp only [fevalA, ih _ _ hf, (subst_listA ih _ _ hes).1]
      · cases h
    · cases h

/-- Where `w` has the value `vw`, an expression where the variable `x` is `vw` has the value of
the expression where `x` is `w`. -/
theorem subst_evalA {x : Id} {w : Expr} {fuel : Int} {env : Env} {vw : Value}
    (hw : fevalA A G O P fuel env w = .Ok vw) :
    ∀ n e e', subst x w n e = some e' →
      fevalA A G O P fuel (env_bind env x vw) e = fevalA A G O P fuel env e' :=
  subst_eval_genA (by cases env; rfl) fun y => by
    by_cases hy : y = x
    · subst hy
      cases env
      simp [fevalA, env_bind, env_vars, lookup_var, hw]
    · cases env
      simp [fevalA, env_bind, env_vars, lookup_var, hy]

end

end Inox.Simplified
