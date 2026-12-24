/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PiDepSound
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

namespace Inox.Joined

/-!
# Selections of the components of tuples in refinements

A refinement of a dependent type of function values may select the components of a parameter
that is a tuple, `(_ tuple.select i) p`. `rwT` puts variables in place of these selections, one
for each component (`selNm`), so that the predicate is of integer variables: the evaluation of
the predicate in an environment where the tuple has its value is that of the rewritten predicate
in an environment where the variables of the components have theirs (`eval_rwT`).
-/

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge
open Inox.Simplified (OfTy OfTys)

/-- The name of the variable of the component `i` (from 1) of the tuple parameter `z`. -/
def selNm (z : Id) (i : Nat) : Id := "$" ++ z ++ "." ++ toString i

mutual
/-- The predicate `e` where the selections of the components of the tuple variables `zs`, of
their numbers of components, are the variables of their components (`selNm`); none where `e`
mentions a variable of `zs` other than in such a selection, or a variable of `sn`. -/
def rwT (zs : List (Id × Nat)) (sn : List Id) : Expr → Option Expr
  | .TupleSelect (.Variable z) i => match zs.lookup z with
    | some k => if decide (1 ≤ i) && decide (i ≤ k) then some (.Variable (selNm z i.toNat))
      else none
    | none => none
  | .Variable x =>
    if (zs.lookup x).isSome || decide (x ∈ sn) then none else some (.Variable x)
  | .IntegerLiteral i => some (.IntegerLiteral i)
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .LessThan a b => return .LessThan (← rwT zs sn a) (← rwT zs sn b)
  | .GreaterThan a b => return .GreaterThan (← rwT zs sn a) (← rwT zs sn b)
  | .LessEquals a b => return .LessEquals (← rwT zs sn a) (← rwT zs sn b)
  | .GreaterEquals a b => return .GreaterEquals (← rwT zs sn a) (← rwT zs sn b)
  | .Not a => return .Not (← rwT zs sn a)
  | .And es => return .And (← rwTs zs sn es)
  | .FunctionInvocation f tps args => return .FunctionInvocation f tps (← rwTs zs sn args)
  | _ => none

/-- `rwT` of each predicate. -/
def rwTs (zs : List (Id × Nat)) (sn : List Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => return (← rwT zs sn e) :: (← rwTs zs sn es)
end

mutual
/-- `pShape`, and conjunctions of such predicates. -/
def pShapeA : Expr → Bool
  | .And es => pShapeAs es
  | e => pShape e

/-- `pShapeA` of each predicate. -/
def pShapeAs : List Expr → Bool
  | [] => true
  | e :: es => pShapeA e && pShapeAs es
end

mutual
/-- The variables of a predicate of `pShapeA`. -/
def pVarsA : Expr → List Id
  | .And es => pVarsAs es
  | e => pVars e

/-- The variables of predicates of `pShapeA`. -/
def pVarsAs : List Expr → List Id
  | [] => []
  | e :: es => pVarsA e ++ pVarsAs es
end

section
variable {O : Oracle} {P : Program} {fuel : Int} {zs : List (Id × Nat)} {sn : List Id}
  {env1 env2 : Env}

mutual
/-- The evaluation of a predicate of `rwT` where the variables of the components have the values
of the components of the tuples, and the other variables those that they have. -/
theorem eval_rwT (ht : env_types env2 = env_types env1)
    (hag : ∀ x, x ∉ sn → lookup_var (env_vars env2) x = lookup_var (env_vars env1) x)
    (hz : ∀ z k, zs.lookup z = some k → ∃ ws, lookup_var (env_vars env1) z = .Ok (.TupleV ws) ∧
      ∀ i : Int, 1 ≤ i → i ≤ k → lookup_var (env_vars env2) (selNm z i.toNat) = nth ws i) :
    ∀ (e e' : Expr), rwT zs sn e = some e' → eval O P true fuel env2 e' = eval O P true fuel env1 e
  | e, e', h => by
    cases e with
    | TupleSelect t i =>
      cases t with
      | Variable z =>
        simp only [rwT] at h
        split at h
        · next k hk =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            cases h
            obtain ⟨ws, hw, hs⟩ := hz z k hk
            simp only [eval, hw]
            exact hs i hc.1 hc.2
          · cases h
        · cases h
      | _ => simp [rwT] at h
    | Variable x =>
      simp only [rwT] at h
      split at h
      · cases h
      · next hc =>
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        simp only [eval]
        exact hag x hc.2
    | IntegerLiteral _ => simp only [rwT, Option.some.injEq] at h; subst h; simp [eval]
    | BooleanLiteral _ => simp only [rwT, Option.some.injEq] at h; subst h; simp [eval]
    | LessThan a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | GreaterThan a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | LessEquals a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | GreaterEquals a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | Not a =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [eval, eval_bool, eval_rwT ht hag hz a a' ha]
    | And es =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨es', hes, rfl⟩ := h
      simp only [eval]
      exact (evals_rwT ht hag hz es es' hes).2
    | FunctionInvocation f tps args =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨args', ha, rfl⟩ := h
      simp only [eval, (evals_rwT ht hag hz args args' ha).1, ht]
    | _ => simp [rwT] at h

/-- `eval_rwT` of each predicate, of their list and of their conjunction. -/
theorem evals_rwT (ht : env_types env2 = env_types env1)
    (hag : ∀ x, x ∉ sn → lookup_var (env_vars env2) x = lookup_var (env_vars env1) x)
    (hz : ∀ z k, zs.lookup z = some k → ∃ ws, lookup_var (env_vars env1) z = .Ok (.TupleV ws) ∧
      ∀ i : Int, 1 ≤ i → i ≤ k → lookup_var (env_vars env2) (selNm z i.toNat) = nth ws i) :
    ∀ (es es' : List Expr), rwTs zs sn es = some es' →
      eval_list O P true fuel env2 es' = eval_list O P true fuel env1 es ∧
      eval_and O P true fuel env2 es' = eval_and O P true fuel env1 es
  | [], es', h => by
    simp only [rwTs, Option.some.injEq] at h
    subst h
    simp [eval_list, eval_and]
  | e :: es, es', h => by
    simp only [rwTs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have h1 := eval_rwT ht hag hz e e' he
    have h2 := evals_rwT ht hag hz es es'' hes
    refine ⟨?_, ?_⟩
    · rw [eval_list, eval_list, h1, h2.1]
    · rw [eval_and, eval_and, eval_bool, eval_bool, h1, h2.2]
end

end

/-- The integers and the tuples of integers. -/
def isIntTup : Ty → Bool
  | .IntegerType => true
  | .TupleType Ts => Ts.all (· matches .IntegerType)
  | _ => false

/-- The types of the parameters of `piNamesT` whose values have no function values in them, and
that Inox types as `OfTy` does: the integers and tuples of integers, and the integers, the
Booleans, the type parameters, the datatypes of `fieldPlain`, and tuples of these, where the
constructors are of `ctorsPlain`. -/
def argOk0 (ss : List ADTSort) (T : Ty) : Bool :=
  fieldPlain ss T || T matches .TypeParameter _

def argOk (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  isIntTup T || ctorsPlain cs ss && (argOk0 ss T || match T with
    | .TupleType Ts => Ts.all (argOk0 ss)
    | _ => false)

section
variable {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
include hO hTW


end

section
variable {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}

mutual
/-- `eval_pevalV_holds` of the conjunctions of `pShapeA`: where the evaluation of a predicate of
`pShapeA` holds, `pevalE` makes it true. -/
theorem eval_pevalA_holds : ∀ (p : Expr), pShapeA p = true →
    (∀ x ∈ pVarsA p, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)) →
    ∀ {w : Value}, eval O P true fuel env p = .Ok w → value_holds O P w = true →
      pevalE ρ p = some (.BoolV true)
  | p, hp, hρ, w, hev, hw => by
    cases p with
    | And es =>
      simp only [pShapeA] at hp
      simp only [pVarsA] at hρ
      simp only [eval] at hev
      simp only [pevalE]
      exact evals_pevalA_holds es hp hρ hev hw
    | _ =>
      have hp' := hp
      have hρ' := hρ
      simp only [pShapeA] at hp'
      simp only [pVarsA] at hρ'
      exact eval_pevalVB_holds _ hp' hρ' hev hw

theorem evals_pevalA_holds : ∀ (es : List Expr), pShapeAs es = true →
    (∀ x ∈ pVarsAs es, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)) →
    ∀ {w : Value}, eval_and O P true fuel env es = .Ok w → value_holds O P w = true →
      pevalAnd ρ es = some (.BoolV true)
  | [], _, _, _, _, _ => by simp [pevalAnd]
  | e :: es, hp, hρ, w, hev, hw => by
    simp only [pShapeAs, Bool.and_eq_true] at hp
    have hρ1 : ∀ x ∈ pVarsA e, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b) := fun x hx =>
      hρ x (by simp only [pVarsAs, List.mem_append]; exact .inl hx)
    have hρ2 : ∀ x ∈ pVarsAs es, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b) := fun x hx =>
      hρ x (by simp only [pVarsAs, List.mem_append]; exact .inr hx)
    rw [eval_and] at hev
    cases he : eval_bool O P true fuel env e with
    | Ok b =>
      rw [he] at hev
      simp only at hev
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at hev
        subst hev
        simp [value_holds] at hw
      | true =>
        simp only [↓reduceDIte] at hev
        have he' : eval O P true fuel env e = .Ok (.BoolV true) := by
          unfold eval_bool at he
          split at he
          · next v hv =>
            split at he
            · cases he; exact hv
            · cases he
          · cases he
          · cases he
        have h1 := eval_pevalA_holds e hp.1 hρ1 he' (by simp [value_holds])
        have h2 := evals_pevalA_holds es hp.2 hρ2 hev hw
        simp [pevalAnd, h1, h2]
    | Stuck => rw [he] at hev; cases hev
    | OutOfFuel => rw [he] at hev; cases hev
end

end

end Inox.Joined
