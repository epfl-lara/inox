/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.Joined
import all Inox.FEval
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
# The outcomes of the bodies of lambdas

The outcome of the body of a lambda of one integer parameter (`outOf`): a comparison of linear
functions of its parameter where it gives a value, and a linear function that is that value,
possibly through a `let` or a call of a function whose body is an assumption.
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-! ## Linear bodies and their outcomes -/

/-- The coefficients `(p, q)` of the linear function `p * i + q` of the value `i` of the parameter
of a lambda that `e` is, where the variables of `env` are the linear functions they map to. -/
def linE (env : List (Id × (Int × Int))) : Expr → Option (Int × Int)
  | .Variable y => env.lookup y
  | .IntegerLiteral k => some (0, k)
  | .Plus a b => match linE env a, linE env b with
    | some (p, q), some (p', q') => some (p + p', q + q')
    | _, _ => none
  | .Minus a b => match linE env a, linE env b with
    | some (p, q), some (p', q') => some (p - p', q - q')
    | _, _ => none
  | .UMinus a => (linE env a).map fun L => (-L.1, -L.2)
  | _ => none

/-- The value of the linear function `L` at `i`. -/
def at_ (L : Int × Int) (i : Int) : Int := L.1 * i + L.2

/-- A comparison of linear functions of the parameter. -/
inductive LP where
  | lit (b : Bool)
  | eq (L L' : Int × Int)
  | lt (L L' : Int × Int)
  | le (L L' : Int × Int)
  | not (p : LP)
  | ite (c a b : LP)
  deriving DecidableEq

/-- The value of the comparison `p` at `i`. -/
def evalLP (i : Int) : LP → Bool
  | .lit b => b
  | .eq L L' => decide (at_ L i = at_ L' i)
  | .lt L L' => decide (at_ L i < at_ L' i)
  | .le L L' => decide (at_ L i ≤ at_ L' i)
  | .not p => !evalLP i p
  | .ite c a b => if evalLP i c then evalLP i a else evalLP i b

/-- A piecewise linear function of the parameter: linear functions under comparisons. -/
inductive PV where
  | lin (L : Int × Int)
  | ite (c : LP) (a b : PV)
  deriving DecidableEq

/-- The value of the piecewise linear function `V` at `i`. -/
def evalPV (i : Int) : PV → Int
  | .lin L => at_ L i
  | .ite c a b => if evalLP i c then evalPV i a else evalPV i b

mutual
/-- The comparison of linear functions that the predicate `e` is. -/
def linP (env : List (Id × (Int × Int))) : Expr → Option LP
  | .BooleanLiteral b => some (.lit b)
  | .Equals a b => match linE env a, linE env b with
    | some L, some L' => some (.eq L L')
    | _, _ => none
  | .LessThan a b => match linE env a, linE env b with
    | some L, some L' => some (.lt L L')
    | _, _ => none
  | .LessEquals a b => match linE env a, linE env b with
    | some L, some L' => some (.le L L')
    | _, _ => none
  | .GreaterThan a b => match linE env a, linE env b with
    | some L, some L' => some (.lt L' L)
    | _, _ => none
  | .GreaterEquals a b => match linE env a, linE env b with
    | some L, some L' => some (.le L' L)
    | _, _ => none
  | .Not a => (linP env a).map .not
  | .And es => linPAnd env es
  | .Or es => linPOr env es
  | _ => none

/-- The conjunction of the comparisons that the predicates `es` are: each holds where the
previous ones do. -/
def linPAnd (env : List (Id × (Int × Int))) : List Expr → Option LP
  | [] => some (.lit true)
  | e :: es => match linP env e, linPAnd env es with
    | some p, some q => some (.ite p q (.lit false))
    | _, _ => none

/-- The disjunction of the comparisons that the predicates `es` are. -/
def linPOr (env : List (Id × (Int × Int))) : List Expr → Option LP
  | [] => some (.lit false)
  | e :: es => match linP env e, linPOr env es with
    | some p, some q => some (.ite p (.lit true) q)
    | _, _ => none
end

/-- A function of one integer parameter whose body is an assumption of a body: the parameter,
the assumption and the body. -/
abbrev Fn := Id × Expr × Expr

/-- The outcome of the body `e` of a lambda at `i`: where a comparison holds, it gives the value
of a piecewise linear function, and it fails elsewhere. It is linear, or a `let` of a linear
value, or a call of a function of `funs` to a linear argument, with a comparison as its
assumption and a linear body, or a conditional on a comparison. -/
def outOf (funs : Id → Option Fn) (env : List (Id × (Int × Int))) (e : Expr) :
    Option (LP × PV) :=
  match linE env e with
  | some L => some (.lit true, .lin L)
  | none => match e with
    | .Let y v b => match linE env v with
      | some L => outOf funs ((y, L) :: env) b
      | none => none
    | .FunctionInvocation f [] [arg] => match linE env arg, funs f with
      | some L, some (q, c, a) => match linP [(q, L)] c, linE [(q, L)] a with
        | some p, some V => some (p, .lin V)
        | _, _ => none
      | _, _ => none
    | .IfExpr c t f => match linP env c, outOf funs env t, outOf funs env f with
      | some q, some (p1, V1), some (p2, V2) => some (.ite q p1 p2, .ite q V1 V2)
      | _, _, _ => none
    | _ => none

/-- The function `f` of the program of the input, if it has one integer parameter and its body
is an assumption. -/
def inFun (fs : List FunDef) (f : Id) : Option Fn :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ [] [q] _ _ (.Assume c a)) => some (q, c, a)
  | _ => none

section Outcomes
variable {O : Oracle} {i : Int}

theorem eval_linE {P : Program} {fuel : Int} {ev : Env} {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (e : Expr) (L : Int × Int), linE env e = some L →
      eval O P true fuel ev e = .Ok (.IntV (at_ L i)) := by
  intro e L h
  cases e <;> simp only [linE, reduceCtorEq] at h
  case Variable y => rw [eval]; exact hρ y L h
  case IntegerLiteral k => cases h; simp [eval, at_]
  case Plus a b =>
    split at h
    · next p q p' q' ha hb =>
      cases h
      rw [eval, eval_linE hρ a _ ha, eval_linE hρ b _ hb]
      simp only [arith_plus, at_, Result.Ok.injEq, Value.IntV.injEq]
      ring
    · cases h
  case Minus a b =>
    split at h
    · next p q p' q' ha hb =>
      cases h
      rw [eval, eval_linE hρ a _ ha, eval_linE hρ b _ hb]
      simp only [arith_minus, at_, Result.Ok.injEq, Value.IntV.injEq]
      ring
    · cases h
  case UMinus a =>
    obtain ⟨L', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [eval, eval_linE hρ a _ ha]
    simp only [arith_neg, at_, Result.Ok.injEq, Value.IntV.injEq]
    ring

theorem feval_linE {G : Graph} {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (e : Expr) (L : Int × Int), linE env e = some L →
      feval G O P fuel ev e = .Ok (.IntV (at_ L i)) := by
  intro e L h
  cases e <;> simp only [linE, reduceCtorEq] at h
  case Variable y => rw [fevalA]; exact hρ y L h
  case IntegerLiteral k => cases h; simp [fevalA, at_]
  case Plus a b =>
    split at h
    · next p q p' q' ha hb =>
      cases h
      rw [fevalA, feval_linE hρ a _ ha, feval_linE hρ b _ hb]
      simp only [arith_plus, at_, Result.Ok.injEq, Value.IntV.injEq]
      ring
    · cases h
  case Minus a b =>
    split at h
    · next p q p' q' ha hb =>
      cases h
      rw [fevalA, feval_linE hρ a _ ha, feval_linE hρ b _ hb]
      simp only [arith_minus, at_, Result.Ok.injEq, Value.IntV.injEq]
      ring
    · cases h
  case UMinus a =>
    obtain ⟨L', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fevalA, feval_linE hρ a _ ha]
    simp only [arith_neg, at_, Result.Ok.injEq, Value.IntV.injEq]
    ring

mutual
theorem eval_linP (hO : O.Sound) {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (c : Expr) (p : LP), linP env c = some p →
      eval O P true fuel ev c = .Ok (.BoolV (evalLP i p)) := by
  intro c p h
  cases c <;> simp only [linP, reduceCtorEq] at h
  case BooleanLiteral b => cases h; simp [eval, evalLP]
  case Not a =>
    obtain ⟨p', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [eval, eval_bool, eval_linP hO hρ a p' ha, evalLP]
  case And es => rw [eval]; exact eval_linPAnd hO hρ es p h
  case Or es => rw [eval]; exact eval_linPOr hO hρ es p h
  case Equals a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [eval, eval_linE hρ a _ ha, eval_linE hρ b _ hb]
      simp only
      rw [hO.value_eq]
      simp [evalLP]
    · cases h
  case LessThan a b | GreaterThan a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [eval, eval_linE hρ _ _ ha, eval_linE hρ _ _ hb]
      simp [arith_lt, evalLP]
    · cases h
  case LessEquals a b | GreaterEquals a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [eval, eval_linE hρ _ _ ha, eval_linE hρ _ _ hb]
      simp [arith_lt, arith_le, evalLP, ← decide_not]
    · cases h

theorem eval_linPAnd (hO : O.Sound) {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (es : List Expr) (p : LP), linPAnd env es = some p →
      eval_and O P true fuel ev es = .Ok (.BoolV (evalLP i p)) := by
  intro es p h
  cases es with
  | nil => simp only [linPAnd, Option.some.injEq] at h; subst h; simp [eval_and, evalLP]
  | cons e es =>
    simp only [linPAnd] at h
    split at h
    · next p1 q h1 h2 =>
      cases h
      have he := eval_linP hO (P := P) (fuel := fuel) hρ e p1 h1
      have hr := eval_linPAnd hO (P := P) (fuel := fuel) hρ es q h2
      rw [eval_and]
      simp only [eval_bool, he]
      cases hb : evalLP i p1 <;> simp [hr, evalLP, hb]
    · cases h

theorem eval_linPOr (hO : O.Sound) {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (es : List Expr) (p : LP), linPOr env es = some p →
      eval_or O P true fuel ev es = .Ok (.BoolV (evalLP i p)) := by
  intro es p h
  cases es with
  | nil => simp only [linPOr, Option.some.injEq] at h; subst h; simp [eval_or, evalLP]
  | cons e es =>
    simp only [linPOr] at h
    split at h
    · next p1 q h1 h2 =>
      cases h
      have he := eval_linP hO (P := P) (fuel := fuel) hρ e p1 h1
      have hr := eval_linPOr hO (P := P) (fuel := fuel) hρ es q h2
      rw [eval_or]
      simp only [eval_bool, he]
      cases hb : evalLP i p1 <;> simp [hr, evalLP, hb]
    · cases h
end

mutual
theorem feval_linP (hO : O.Sound) {G : Graph} {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (c : Expr) (p : LP), linP env c = some p →
      feval G O P fuel ev c = .Ok (.BoolV (evalLP i p)) := by
  intro c p h
  cases c <;> simp only [linP, reduceCtorEq] at h
  case BooleanLiteral b => cases h; simp [fevalA, evalLP]
  case Not a =>
    obtain ⟨p', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [fevalA, feval_boolA, feval_linP hO hρ a p' ha, evalLP]
  case And es => rw [fevalA]; exact feval_linPAnd hO hρ es p h
  case Or es => rw [fevalA]; exact feval_linPOr hO hρ es p h
  case Equals a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [fevalA, feval_linE hρ a _ ha, feval_linE hρ b _ hb]
      simp only
      rw [hO.value_eq]
      simp [evalLP]
    · cases h
  case LessThan a b | GreaterThan a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [fevalA, feval_linE hρ _ _ ha, feval_linE hρ _ _ hb]
      simp [arith_lt, evalLP]
    · cases h
  case LessEquals a b | GreaterEquals a b =>
    split at h
    · next L L' ha hb =>
      cases h
      rw [fevalA, feval_linE hρ _ _ ha, feval_linE hρ _ _ hb]
      simp [arith_lt, arith_le, evalLP, ← decide_not]
    · cases h

theorem feval_linPAnd (hO : O.Sound) {G : Graph} {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (es : List Expr) (p : LP), linPAnd env es = some p →
      feval_andA (asmC G O P) G O P fuel ev es = .Ok (.BoolV (evalLP i p)) := by
  intro es p h
  cases es with
  | nil => simp only [linPAnd, Option.some.injEq] at h; subst h; simp [feval_andA, evalLP]
  | cons e es =>
    simp only [linPAnd] at h
    split at h
    · next p1 q h1 h2 =>
      cases h
      have he := feval_linP hO (G := G) (P := P) (fuel := fuel) hρ e p1 h1
      have hr := feval_linPAnd hO (G := G) (P := P) (fuel := fuel) hρ es q h2
      rw [feval_andA]
      simp only [feval_boolA, he]
      cases hb : evalLP i p1 <;> simp [hr, evalLP, hb]
    · cases h

theorem feval_linPOr (hO : O.Sound) {G : Graph} {P : Program} {fuel : Int} {ev : Env}
    {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) :
    ∀ (es : List Expr) (p : LP), linPOr env es = some p →
      feval_orA (asmC G O P) G O P fuel ev es = .Ok (.BoolV (evalLP i p)) := by
  intro es p h
  cases es with
  | nil => simp only [linPOr, Option.some.injEq] at h; subst h; simp [feval_orA, evalLP]
  | cons e es =>
    simp only [linPOr] at h
    split at h
    · next p1 q h1 h2 =>
      cases h
      have he := feval_linP hO (G := G) (P := P) (fuel := fuel) hρ e p1 h1
      have hr := feval_linPOr hO (G := G) (P := P) (fuel := fuel) hρ es q h2
      rw [feval_orA]
      simp only [feval_boolA, he]
      cases hb : evalLP i p1 <;> simp [hr, evalLP, hb]
    · cases h
end

theorem inFun_spec {fs : List FunDef} {f q : Id} {c a : Expr}
    (h : inFun fs f = some (q, c, a)) :
    ∃ g pts r, lookup_fun fs f = .Ok (.FunDef g [] [q] pts r (.Assume c a)) := by
  unfold inFun at h
  split at h
  · next g q' pts r c' a' hl => cases h; exact ⟨g, pts, r, hl⟩
  · cases h

/-- The bindings of `env` with `y` bound to the value of `L` at `i`. -/
theorem lookups_bind {ev : Env} {env : List (Id × (Int × Int))}
    (hρ : ∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i)))
    (y : Id) (L : Int × Int) :
    ∀ y' L', ((y, L) :: env).lookup y' = some L' →
      lookup_var (env_vars (env_bind ev y (.IntV (at_ L i)))) y' = .Ok (.IntV (at_ L' i)) := by
  intro y' L' h
  cases ev with
  | Env tys vars =>
  by_cases hy : y' = y
  · subst hy
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
    subst h
    simp [env_bind, env_vars, lookup_var]
  · simp only [List.lookup, beq_false_of_ne hy] at h
    have := hρ y' L' h
    simp only [env_vars] at this
    simp [env_bind, env_vars, lookup_var, hy, this]

theorem lookups_one (T : List TypeBinding) (q : Id) (L : Int × Int) :
    ∀ y L', [(q, L)].lookup y = some L' →
      lookup_var (env_vars (.Env T [.Binding q (.IntV (at_ L i))])) y = .Ok (.IntV (at_ L' i)) := by
  intro y L' h
  by_cases hy : y = q
  · subst hy
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
    subst h
    simp [lookup_var, env_vars]
  · simp [List.lookup, beq_false_of_ne hy] at h

/-- The body of a lambda of the input that `outOf` reads gives the value of its outcome where its
comparison holds, and no value elsewhere. -/
theorem if_neg_eq {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem outOf_inv {funs : Id → Option Fn} {env : List (Id × (Int × Int))} {e : Expr} {p : LP}
    {V : PV} (h : outOf funs env e = some (p, V)) :
    (∃ L, linE env e = some L ∧ p = .lit true ∧ V = .lin L) ∨
    (∃ y v b L, e = .Let y v b ∧ linE env v = some L ∧
      outOf funs ((y, L) :: env) b = some (p, V)) ∨
    (∃ f arg L q c a W, e = .FunctionInvocation f [] [arg] ∧ linE env arg = some L ∧
      funs f = some (q, c, a) ∧ linP [(q, L)] c = some p ∧ linE [(q, L)] a = some W ∧
      V = .lin W) ∨
    (∃ c t f q p1 V1 p2 V2, e = .IfExpr c t f ∧ linP env c = some q ∧
      outOf funs env t = some (p1, V1) ∧ outOf funs env f = some (p2, V2) ∧
      p = .ite q p1 p2 ∧ V = .ite q V1 V2) := by
  unfold outOf at h
  split at h
  · cases h; exact .inl ⟨_, by assumption, rfl, rfl⟩
  · split at h
    · split at h
      · exact .inr (.inl ⟨_, _, _, _, rfl, by assumption, h⟩)
      · cases h
    · split at h
      · split at h
        · cases h
          exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, by assumption, by assumption,
            by assumption, by assumption, rfl⟩))
        · cases h
      · cases h
    · split at h
      · cases h
        exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption,
          by assumption, rfl, rfl⟩))
      · cases h
    · cases h

theorem eval_out (hO : O.Sound) {fs : List FunDef} {x1 x2 x3 x4 x5} :
    ∀ (e : Expr) {env : List (Id × (Int × Int))} {ev : Env} {p : LP} {V : PV},
      (∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) →
      outOf (inFun fs) env e = some (p, V) →
      (evalLP i p = true → ∀ fuel, ¬ fuel ≤ 0 →
        eval O (.Program fs x1 x2 x3 x4 x5) true fuel ev e = .Ok (.IntV (evalPV i V))) ∧
      (∀ fuel v, eval O (.Program fs x1 x2 x3 x4 x5) true fuel ev e = .Ok v →
        evalLP i p = true ∧ v = .IntV (evalPV i V)) := by
  intro e env ev p V hρ h
  rcases outOf_inv h with ⟨L, hl, rfl, rfl⟩ | ⟨y, v, b, L, he, hv, hb⟩ |
    ⟨f, arg, L, q, c, a, W, rfl, hL', hf, hc, ha, rfl⟩ |
    ⟨c, t, f, q, p1, V1, p2, V2, he, hq, ht, hf, rfl, rfl⟩
  · refine ⟨fun _ fuel _ => eval_linE hρ e L hl, fun fuel v hv => ?_⟩
    rw [eval_linE hρ e L hl] at hv
    cases hv
    exact ⟨rfl, rfl⟩
  · have hlt : sizeOf b < sizeOf e := by subst he; simp
    obtain ⟨h1, h2⟩ := eval_out hO b (lookups_bind hρ y L) hb
    subst he
    refine ⟨fun hp fuel hf => ?_, fun fuel w hw => ?_⟩
    · rw [eval, eval_linE hρ v L hv]; exact h1 hp fuel hf
    · rw [eval, eval_linE hρ v L hv] at hw; exact h2 fuel w hw
  · obtain ⟨g, _, _, hg⟩ := inFun_spec hf
    have hcall : ∀ fuel, eval O (.Program fs x1 x2 x3 x4 x5) true fuel ev
        (.FunctionInvocation f [] [arg]) = if fuel ≤ 0 then .OutOfFuel else
          eval O (.Program fs x1 x2 x3 x4 x5) true (fuel - 1)
            (.Env (bind_types [] [] (env_types ev)) [.Binding q (.IntV (at_ L i))])
            (.Assume c a) := by
      intro fuel
      conv_lhs => rw [eval]
      rw [eval_list.eq_def]
      simp only [eval_linE hρ arg L hL', eval_list.eq_def]
      rw [call]
      by_cases hfu : fuel ≤ 0
      · simp [hfu]
      · simp [hfu, hg, bind_all]
    refine ⟨fun hp fuel hf => ?_, fun fuel w hw => ?_⟩
    · rw [hcall, if_neg_eq hf, eval]
      simp only [eval_bool, eval_linP hO (lookups_one _ q L) c p hc, hp, dite_true]
      exact eval_linE (lookups_one _ q L) a W ha
    · rw [hcall] at hw
      split at hw
      · cases hw
      rw [eval] at hw
      simp only [eval_bool, eval_linP hO (lookups_one _ q L) c p hc] at hw
      split at hw
      · next hp =>
        rw [eval_linE (lookups_one _ q L) a W ha] at hw
        cases hw
        exact ⟨hp, rfl⟩
      · cases hw
  · have hlt1 : sizeOf t < sizeOf e := by subst he; simp; omega
    have hlt2 : sizeOf f < sizeOf e := by subst he; simp
    obtain ⟨t1, t2⟩ := eval_out hO t hρ ht
    obtain ⟨f1, f2⟩ := eval_out hO f hρ hf
    subst he
    have hcq := fun fuel => eval_linP (P := .Program fs x1 x2 x3 x4 x5) (fuel := fuel) hO hρ c q hq
    refine ⟨fun hp fuel hfu => ?_, fun fuel w hw => ?_⟩
    · rw [eval]
      simp only [eval_bool, hcq]
      cases hqv : evalLP i q
      · simp only [evalLP, evalPV, hqv, Bool.false_eq_true, ite_false, dite_false] at hp ⊢
        exact f1 hp fuel hfu
      · simp only [evalLP, evalPV, hqv, ite_true, dite_true] at hp ⊢
        exact t1 hp fuel hfu
    · rw [eval] at hw
      simp only [eval_bool, hcq] at hw
      cases hqv : evalLP i q
      · simp only [hqv, Bool.false_eq_true, dite_false] at hw
        simpa [evalLP, evalPV, hqv] using f2 fuel w hw
      · simp only [hqv, dite_true] at hw
        simpa [evalLP, evalPV, hqv] using t2 fuel w hw
termination_by e => sizeOf e
decreasing_by all_goals omega

end Outcomes

/-! ## The input -/

/-- The parameters and the bodies of the two lambdas of an input whose only constraint is that
they differ, where they have one integer parameter each. -/
def inputLams : List Expr → Option (Id × Expr × Id × Expr)
  | [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))] => some (x1, b1, x2, b2)
  | _ => none

theorem eht_int {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {vs : List Value} {x : Id}
    {T : Ty} (hT : erase T = .IntegerType)
    (h : O.have_types P env vs (erase_all (param_types [.Param x T])) = true) :
    ∃ i, vs = [.IntV i] := by
  simp only [param_types, erase_all, hT] at h
  have hl := Inox.Typing.have_types_length hO _ _ h
  match vs, hl, h with
  | [], hl, _ => simp at hl
  | _ :: _ :: _, hl, _ => simp at hl
  | [v], _, h =>
    (rw [hO.have_types] at h <;> try wf_tys)
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    (rw [hO.has_type] at h1 <;> try wf_leaf)
    cases v <;> simp at h1
    exact ⟨_, rfl⟩

/-- The outcome of the body of a lambda: where its comparison holds, the value of its linear
function. -/
abbrev Out := LP × PV

/-- The value that the dispatch function answers for the outcome `D` at `i`: that of the body
where it gives one, and `0` elsewhere. -/
def outV (D : Out) (i : Int) : Int := if evalLP i D.1 then evalPV i D.2 else 0

theorem lookups_param {T : List TypeBinding} {vars : List Binding} {x : Id} {i : Int}
    (h : lookup_var vars x = .Ok (.IntV i)) :
    ∀ y L, [(x, ((1 : Int), (0 : Int)))].lookup y = some L →
      lookup_var (env_vars (.Env T vars)) y = .Ok (.IntV (at_ L i)) := by
  intro y L hy
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    simp [env_vars, h, at_]
  · simp [List.lookup, beq_false_of_ne hyx] at hy

theorem apply_lam {O : Oracle} {P : Program} {x : Id} {b : Expr} {bs : List Binding} {i : Int}
    (fuel : Int) : apply O P true fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs)) [.IntV i] =
      if fuel ≤ 0 then .OutOfFuel else eval O P true (fuel - 1) (.Env [] (.Binding x (.IntV i) :: bs)) b
    := by
  by_cases hf : fuel ≤ 0
  · simp [apply, hf]
  · simp [apply, hf, param_ids, bind_all, append_env]

/-- The names of the query of an input whose two lambdas differ: the constants `y1` and `y2` of
the lambdas, the variable `d` of whether their applications differ at `w`, the dispatch
function `f`, and the lambdas `ya` and `yb` of its applications. -/
structure Shape where
  y1 : Id
  y2 : Id
  d : Id
  f : Id
  ya : Id
  yb : Id
  w : Id

/-! ## The graph -/

/-- The outcome of the lambda of code `c`: the first one at `0`, the second one elsewhere. -/
def gD (D1 D2 : Out) (c : Int) : Out := if c = 0 then D1 else D2

/-- The calls of the dispatch function: the value of the body of the first lambda at code `0`,
of the second one at code `1`, and `0` where the body gives none. -/
def gdyn (D1 D2 : Out) : List Value → Result Value
  | [.IntV c, .IntV i] =>
    if c = 0 ∨ c = 1 then .Ok (.IntV (outV (gD D1 D2 c) i)) else .Stuck
  | _ => .Stuck

/-- The calls of the functions of failures: whether the body of the lambda of the code fails. -/
def gfail (D1 D2 : Out) : List Value → Result Value
  | [.IntV c, .IntV i] =>
    if c = 0 ∨ c = 1 then .Ok (.BoolV (!evalLP i (gD D1 D2 c).1)) else .Stuck
  | _ => .Stuck

/-- The graph of the dispatch function `f`, and of the functions `fails` of failures. -/
def graph (f : Id) (fails : List Id) (D1 D2 : Out) : Graph := fun n =>
  if n = f then some (gdyn D1 D2)
  else if n ∈ fails then some (gfail D1 D2) else none

/-- The code of the constant `y` of a lambda. -/
def code (s : Shape) (y : Id) : Int := if y = s.y1 then 0 else 1

/-- The values of the variables of the query, where the lambdas differ at `i`, with `dv` the
value of whether their applications differ. -/
def vals (i : Int) (dv : Bool) : List Value := [.IntV 0, .IntV 1, .BoolV dv, .IntV i]

def binds (s : Shape) (i : Int) (dv : Bool) : List Binding :=
  [.Binding s.y1 (.IntV 0), .Binding s.y2 (.IntV 1), .Binding s.d (.BoolV dv),
    .Binding s.w (.IntV i)]

theorem lookups {s : Shape} (hnd : [s.y1, s.y2, s.d, s.w].Nodup) (i : Int) (dv : Bool) :
    lookup_var (binds s i dv) s.y1 = .Ok (.IntV 0) ∧
      lookup_var (binds s i dv) s.y2 = .Ok (.IntV 1) ∧
      lookup_var (binds s i dv) s.d = .Ok (.BoolV dv) ∧
      lookup_var (binds s i dv) s.w = .Ok (.IntV i) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h12, h1d, h1w⟩, ⟨h2d, h2w⟩, hdw⟩ := hnd
  simp [binds, lookup_var, Ne.symm h12, Ne.symm h1d, Ne.symm h1w, Ne.symm h2d, Ne.symm h2w,
    Ne.symm hdw]

theorem lookup_mem : ∀ (bs : List Binding) (x : Id) (v : Value), Binding.Binding x v ∈ bs →
    ∃ c, lookup_var bs x = .Ok c
  | [], _, _, h => by cases h
  | .Binding y u :: bs, x, v, h => by
    simp only [lookup_var]
    split
    · exact ⟨_, rfl⟩
    · rename_i hxy
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hxy
      · exact lookup_mem bs x v h

theorem mem_of_lookup : ∀ {Γ : List (Id × Ty)} {x : Id} {A : Ty}, Γ.lookup x = some A →
    x ∈ Γ.map Prod.fst
  | [], _, _, h => by simp [List.lookup] at h
  | (y, B) :: Γ, x, A, h => by
    cases hb : x == y
    · simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)
    · simp [beq_iff_eq.mp hb]

end Inox.LamInput
