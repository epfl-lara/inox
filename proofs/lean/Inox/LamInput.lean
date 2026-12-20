/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.Joined

/-!
# Inputs that two lambdas differ

An input whose only constraint is that two lambdas of one integer parameter differ,
`(not (= (lambda ((x Int)) b1) (lambda ((y Int)) b2)))`, is lowered to a query of two integer
constants that stand for the lambdas, a dispatch function whose equations are the bodies of the
lambdas, and a point where the applications of the lambdas differ:
`(not (= l1 l2))` and `(= d (not (= (f la w) (f lb w))))`. Where the body of each lambda has an
outcome (`outOf`): a comparison of linear functions of its parameter where it gives a value, and
a linear function that is that value, possibly through a `let` or a call of a function whose
body is an assumption, and the equations of the dispatch function have the same outcomes, a
solution of the input gives a point where one lambda gives a value and the other doesn't, or both
give different values. The graph that answers the calls of the dispatch function with the values
of the bodies, and those of the functions of failures with whether the bodies fail, then makes a
solution of the query: the theorem of `no_solution_of_reachedA` says that the input has no
solution (`no_input_solution_lamNe`).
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

/-- The function `f` of the equations, if it has one integer parameter and its body is an
assumption. -/
def eqFun (eqs : List Equation) (f : Id) : Option Fn :=
  match eqs.find? (fun e => (sigOf e).name == f) with
  | some e => match (sigOf e).params, bodyOf e with
    | [(q, .IntegerType)], .Assume c a => some (q, c, a)
    | _, _ => none
  | none => none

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

theorem eqFun_spec {eqs : List Equation} {f q : Id} {c a : Expr}
    (h : eqFun eqs f = some (q, c, a)) :
    ∃ e ∈ eqs, (sigOf e).name = f ∧ (sigOf e).params = [(q, .IntegerType)] ∧
      bodyOf e = .Assume c a := by
  unfold eqFun at h
  split at h
  · next e he =>
    split at h
    · next q' c' a' hps hb =>
      cases h
      exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, hps, hb⟩
    · cases h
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

theorem feval_out (hO : O.Sound) {G : Graph} {P : Program} {eqs : List Equation}
    (hB : ∀ e ∈ eqs, HasBody G P (sigOf e) (bodyOf e)) :
    ∀ (e : Expr) {env : List (Id × (Int × Int))} {ev : Env} {p : LP} {V : PV},
      (∀ y L, env.lookup y = some L → lookup_var (env_vars ev) y = .Ok (.IntV (at_ L i))) →
      outOf (eqFun eqs) env e = some (p, V) →
      (evalLP i p = true → ∀ fuel, ¬ fuel ≤ 0 →
        feval G O P fuel ev e = .Ok (.IntV (evalPV i V))) ∧
      (∀ fuel v, feval G O P fuel ev e = .Ok v → evalLP i p = true ∧ v = .IntV (evalPV i V))
      := by
  intro e env ev p V hρ h
  rcases outOf_inv h with ⟨L, hl, rfl, rfl⟩ | ⟨y, v, b, L, he, hv, hb⟩ |
    ⟨f, arg, L, q, c, a, W, rfl, hL', hf, hc, ha, rfl⟩ |
    ⟨c, t, f, q, p1, V1, p2, V2, he, hq, ht, hf, rfl, rfl⟩
  · refine ⟨fun _ fuel _ => feval_linE hρ e L hl, fun fuel v hv => ?_⟩
    rw [feval_linE hρ e L hl] at hv
    cases hv
    exact ⟨rfl, rfl⟩
  · have hlt : sizeOf b < sizeOf e := by subst he; simp
    obtain ⟨h1, h2⟩ := feval_out hO hB b (lookups_bind hρ y L) hb
    subst he
    refine ⟨fun hp fuel hf => ?_, fun fuel w hw => ?_⟩
    · rw [fevalA, feval_linE hρ v L hv]; exact h1 hp fuel hf
    · rw [fevalA, feval_linE hρ v L hv] at hw; exact h2 fuel w hw
  · obtain ⟨ef, hef, hname, hps, hbody⟩ := eqFun_spec hf
    have hBe := hB ef hef
    rw [hbody] at hBe
    have hcall : ∀ fuel, feval G O P fuel ev (.FunctionInvocation f [] [arg]) =
        if fuel ≤ 0 then .OutOfFuel else
          feval G O P (fuel - 1)
            (.Env (bind_types [] [] (env_types ev)) [.Binding q (.IntV (at_ L i))])
            (.Assume c a) := by
      intro fuel
      conv_lhs => rw [fevalA]
      rw [feval_listA.eq_def]
      simp only [feval_linE hρ arg L hL', feval_listA.eq_def]
      by_cases hfu : fuel ≤ 0
      · simp [hfu, fcall_zero hfu]
      · rw [← hname, fcall_body hBe hfu, hps]
        simp [hfu, bind_all]
    refine ⟨fun hp fuel hf => ?_, fun fuel w hw => ?_⟩
    · rw [hcall, if_neg_eq hf, fevalA]
      simp only [feval_boolA, feval_linP hO (lookups_one _ q L) c p hc, hp, dite_true]
      exact feval_linE (lookups_one _ q L) a W ha
    · rw [hcall] at hw
      split at hw
      · cases hw
      rw [fevalA] at hw
      simp only [feval_boolA, feval_linP hO (lookups_one _ q L) c p hc] at hw
      split at hw
      · next hp =>
        rw [feval_linE (lookups_one _ q L) a W ha] at hw
        cases hw
        exact ⟨hp, rfl⟩
      · cases hw
  · have hlt1 : sizeOf t < sizeOf e := by subst he; simp; omega
    have hlt2 : sizeOf f < sizeOf e := by subst he; simp
    obtain ⟨t1, t2⟩ := feval_out hO hB t hρ ht
    obtain ⟨f1, f2⟩ := feval_out hO hB f hρ hf
    subst he
    have hcq := fun fuel => feval_linP (G := G) (P := P) (fuel := fuel) hO hρ c q hq
    refine ⟨fun hp fuel hfu => ?_, fun fuel w hw => ?_⟩
    · rw [fevalA]
      simp only [feval_boolA, hcq]
      cases hqv : evalLP i q
      · simp only [evalLP, evalPV, hqv, Bool.false_eq_true, ite_false, dite_false] at hp ⊢
        exact f1 hp fuel hfu
      · simp only [evalLP, evalPV, hqv, ite_true, dite_true] at hp ⊢
        exact t1 hp fuel hfu
    · rw [fevalA] at hw
      simp only [feval_boolA, hcq] at hw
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

theorem inputLams_spec {qs : List Expr} {x1 x2 : Id} {b1 b2 : Expr}
    (h : inputLams qs = some (x1, b1, x2, b2)) :
    qs = [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))] := by
  unfold inputLams at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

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

theorem pht_int {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {vs : List Value} {x : Id}
    (h : O.params_have_types P env vs [.Param x .IntegerType] = true) : ∃ i, vs = [.IntV i] := by
  have hl := Inox.Typing.params_have_types_length hO _ _ h
  match vs, hl, h with
  | [], hl, _ => simp at hl
  | _ :: _ :: _, hl, _ => simp at hl
  | [v], _, h =>
    (rw [hO.params_have_types] at h <;> try wf_tys)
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

/-- A solution of an input whose only constraint is that two lambdas differ, whose bodies have
outcomes, gives a point where one gives a value and the other doesn't, or both give different
values. -/
theorem input_differ {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {R : InputRead} {x1 x2 : Id} {b1 b2 : Expr}
    (hq : R.query = [.Not (.Equals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))]) {D1 D2 : Out}
    (_h1 : outOf (inFun R.funs) [(x1, (1, 0))] b1 = some D1)
    (_h2 : outOf (inFun R.funs) [(x2, (1, 0))] b2 = some D2) (vs : List Value)
    (hsol : InputSolution O R vs) :
    ∃ i, evalLP i D1.1 ≠ evalLP i D2.1 ∨
      (evalLP i D1.1 = true ∧ evalLP i D2.1 = true ∧ evalPV i D1.2 ≠ evalPV i D2.2) := by
  obtain ⟨_, _, bs, _, hs⟩ := hsol
  obtain ⟨n, hn⟩ := hs _ (by rw [hq]; exact List.mem_singleton_self _)
  replace hn := Inox.Truth.feval_sound_guarded hO hTW (Inox.FMono.ftruth_bool hn
    (fun _ hv => by first | exact feval_not_bool hv))
  exfalso
  simp [eval, eval_bool, hO.value_eq] at hn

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

def queryShape : List Expr → Option Shape
  | [.Not (.Equals (.Variable y1) (.Variable y2)),
      .Equals (.Variable d) (.Not (.Equals (.FunctionInvocation f _ [.Variable ya, .Variable w])
        (.FunctionInvocation f' _ [.Variable yb, .Variable w'])))] =>
    if f' = f ∧ w' = w then some ⟨y1, y2, d, f, ya, yb, w⟩ else none
  | _ => none

theorem queryShape_spec {qs : List Expr} {s : Shape} (h : queryShape qs = some s) :
    ∃ ta tb, qs = [.Not (.Equals (.Variable s.y1) (.Variable s.y2)),
      .Equals (.Variable s.d) (.Not (.Equals (.FunctionInvocation s.f ta [.Variable s.ya,
        .Variable s.w]) (.FunctionInvocation s.f tb [.Variable s.yb, .Variable s.w])))] := by
  unfold queryShape at h
  split at h
  · split at h
    · rename_i hfw
      obtain ⟨rfl, rfl⟩ := hfw
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- The variables of the query are the constants of the lambdas, the variable of whether their
applications differ and the point. -/
def varsShape (s : Shape) : List (Id × Ty) → Bool
  | [(a, .IntegerType), (b, .IntegerType), (c, .BooleanType), (e, .IntegerType)] =>
    decide (a = s.y1 ∧ b = s.y2 ∧ c = s.d ∧ e = s.w)
  | _ => false

theorem varsShape_spec {s : Shape} {Γ : List (Id × Ty)} (h : varsShape s Γ = true) :
    Γ = [(s.y1, .IntegerType), (s.y2, .IntegerType), (s.d, .BooleanType),
      (s.w, .IntegerType)] := by
  unfold varsShape at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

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

theorem code_01 (s : Shape) (y : Id) : code s y = 0 ∨ code s y = 1 := by
  unfold code; split <;> simp

/-- The values of the variables of the query, where the lambdas differ at `i`, with `dv` the
value of whether their applications differ. -/
def vals (i : Int) (dv : Bool) : List Value := [.IntV 0, .IntV 1, .BoolV dv, .IntV i]

def binds (s : Shape) (i : Int) (dv : Bool) : List Binding :=
  [.Binding s.y1 (.IntV 0), .Binding s.y2 (.IntV 1), .Binding s.d (.BoolV dv),
    .Binding s.w (.IntV i)]

theorem bind_vals (s : Shape) (i : Int) (dv : Bool) :
    bind_all [s.y1, s.y2, s.d, s.w] (vals i dv) = .Ok (binds s i dv) := by
  simp [bind_all, vals, binds]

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

theorem lookup_code {s : Shape} (hnd : [s.y1, s.y2, s.d, s.w].Nodup) (i : Int) (dv : Bool)
    {y : Id} (hy : y ∈ [s.y1, s.y2]) : lookup_var (binds s i dv) y = .Ok (.IntV (code s y)) := by
  have hl := lookups hnd i dv
  have h12 : s.y2 ≠ s.y1 := by
    intro h; simp [h] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp [code, hl.1]
  · simp [code, h12, hl.2.1]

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

theorem lookup_names {s : Shape} (i : Int) (dv : Bool) {x : Id}
    (hx : x ∈ [s.y1, s.y2, s.d, s.w]) : ∃ c, lookup_var (binds s i dv) x = .Ok c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact lookup_mem _ _ (.IntV 0) (by simp [binds])
  · exact lookup_mem _ _ (.IntV 1) (by simp [binds])
  · exact lookup_mem _ _ (.BoolV dv) (by simp [binds])
  · exact lookup_mem _ _ (.IntV i) (by simp [binds])

theorem lookups_all {s : Shape} (i : Int) (dv : Bool) : ∀ (qs : List (Id × Ty)),
    (∀ q ∈ qs, q.1 ∈ [s.y1, s.y2, s.d, s.w]) → ∃ cs, List.Forall₂
      (fun q c => lookup_var (env_vars (Env.Env [] (binds s i dv))) q.1 = .Ok c) qs cs
  | [], _ => ⟨[], .nil⟩
  | q :: qs, h => by
    obtain ⟨c, hc⟩ := lookup_names i dv (h q (List.mem_cons_self ..))
    obtain ⟨cs, hcs⟩ := lookups_all i dv qs (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨c :: cs, .cons hc hcs⟩

theorem mem_of_lookup : ∀ {Γ : List (Id × Ty)} {x : Id} {A : Ty}, Γ.lookup x = some A →
    x ∈ Γ.map Prod.fst
  | [], _, _, h => by simp [List.lookup] at h
  | (y, B) :: Γ, x, A, h => by
    cases hb : x == y
    · simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)
    · simp [beq_iff_eq.mp hb]

/-! ## The check -/

/-- The equation of an application of a lambda: of the dispatch function, of the constant of
the lambda and an integer parameter, whose body has the same outcome as the body of the lambda,
reading the calls of the equations `eqs`. -/
def lamOk (D : List Data) (S : List Sig) (eqs : List Equation) (s : Shape) (D1 D2 : Out)
    (e : Equation) : Bool :=
  (sigOf e).name == s.f && eqCheck D S e &&
    S.any (fun s' => s'.name == (sigOf e).name &&
      Inox.Input.tysEq (s'.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      Inox.Input.tyEq s'.ret (sigOf e).ret && !s'.prop) &&
    match (sigOf e).params with
    | [(y, .IntegerType), (p, .IntegerType)] =>
      p != y && S.all (fun s' => s'.name != y && s'.name != p) &&
        ((y == s.y1 && decide (outOf (eqFun eqs) [(p, (1, 0))] (bodyOf e) = some D1)) ||
          (y == s.y2 && decide (outOf (eqFun eqs) [(p, (1, 0))] (bodyOf e) = some D2)))
    | _ => false

/-- Two integer parameters. -/
def intInt (sg : Sig) : Bool :=
  match sg.params.map Prod.snd with
  | [.IntegerType, .IntegerType] => true
  | _ => false

/-- The function that no equation defines is the dispatch function, from two integers to an
integer, or a function of failures, from two integers to the Booleans. -/
def freeOk (s : Shape) (sg : Sig) : Bool :=
  intInt sg && if sg.name = s.f then
    match sg.ret with
    | .IntegerType => true
    | _ => false
  else match sg.ret with
    | .BooleanType => true
    | _ => false

/-- The witness is about the constants of the lambdas at the point, with a function of failures
that the graph answers, and the variable of whether the applications differ. -/
def witOk (s : Shape) (fails : List Id) (w : Wit) : Bool :=
  w.1.name != s.f && fails.contains w.1.name &&
    [s.y1, s.y2].contains w.2.1.1 && [s.y1, s.y2].contains w.2.2.1.1 &&
    w.2.2.2.1.map Prod.fst == [s.w] && w.2.2.2.2.1 == s.d

/-- The check of an input whose only constraint is that two lambdas differ, whose bodies have
outcomes, lowered to the query of the certificate. -/
def lamNeCheck (R : InputRead) (r : TermSteps) : Bool :=
  match inputLams R.query, queryShape (queryOf r.tuples (appIds r) r.query) with
  | some (x1, b1, x2, b2), some s =>
    match outOf (inFun R.funs) [(x1, (1, 0))] b1, outOf (inFun R.funs) [(x2, (1, 0))] b2 with
    | some D1, some D2 =>
      let fails := (freeSigs r).map Sig.name
      R.vars.isEmpty && varsShape s (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) &&
        decide ([s.y1, s.y2, s.d, s.w].Nodup) && decide (s.ya ∈ [s.y1, s.y2]) &&
        decide (s.yb ∈ [s.y1, s.y2]) && s.ya != s.yb && (freeSigs r).all (freeOk s) &&
        (sigsR r).all (fun sg => !fails.contains sg.name || intInt sg) &&
        r.equations.all (fun e => (sigOf e).name != s.f && !fails.contains (sigOf e).name) &&
        r.lambdas.all (lamOk (dataOf r) (sigsR r) r.equations s D1 D2) &&
        (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).all (witOk s fails) &&
        reachedCheckU r [] [] false [] r.lambdas
    | _, _ => false
  | _, _ => false

/-! ## The theorem -/

theorem hasV_int {D : List Data} {v : Value} (h : HasV D v .IntegerType) : ∃ i, v = .IntV i := by
  cases v <;> simp [HasV] at h ⊢

theorem hasVs_int2 {D : List Data} {vs : List Value}
    (h : List.Forall₂ (HasV D) vs [.IntegerType, .IntegerType]) :
    ∃ c i, vs = [.IntV c, .IntV i] := by
  match vs, h with
  | [a, b], .cons ha (.cons hb .nil) =>
    obtain ⟨c, rfl⟩ := hasV_int ha
    obtain ⟨i, rfl⟩ := hasV_int hb
    exact ⟨c, i, rfl⟩

theorem fcall_lt {G : Graph} {O : Oracle} {P : Program} {n : Int} {f : Id} {vs : List Value}
    {v : Value} (h : fcall G O P n f [] [] vs = .Ok v) : ¬ n ≤ 0 := fun hn => by
  rw [fcall_zero hn] at h; cases h

theorem intInt_spec {sg : Sig} (h : intInt sg = true) :
    sg.params.map Prod.snd = [.IntegerType, .IntegerType] := by
  unfold intInt at h
  split at h
  · assumption
  · cases h

theorem gdyn_code (D1 D2 : Out) (s : Shape) (y : Id) (j : Int) :
    gdyn D1 D2 [.IntV (code s y), .IntV j] = .Ok (.IntV (outV (gD D1 D2 (code s y)) j)) := by
  simp [gdyn, code_01]

theorem gfail_code (D1 D2 : Out) (s : Shape) (y : Id) (j : Int) :
    gfail D1 D2 [.IntV (code s y), .IntV j] = .Ok (.BoolV (!evalLP j (gD D1 D2 (code s y)).1))
    := by
  simp [gfail, code_01]

theorem gdyn0 (D1 D2 : Out) (i : Int) : gdyn D1 D2 [.IntV 0, .IntV i] = .Ok (.IntV (outV D1 i))
    := by simp [gdyn, gD]

theorem gdyn1 (D1 D2 : Out) (i : Int) : gdyn D1 D2 [.IntV 1, .IntV i] = .Ok (.IntV (outV D2 i))
    := by simp [gdyn, gD]

theorem gD_y1 (D1 D2 : Out) (s : Shape) : gD D1 D2 (code s s.y1) = D1 := by simp [gD, code]

theorem gD_y2 (D1 D2 : Out) {s : Shape} (h12 : s.y2 ≠ s.y1) : gD D1 D2 (code s s.y2) = D2 := by
  simp [gD, code, h12]

/-- The outcome of the body of an equation of an application of a lambda is that of the lambda
of its first parameter. -/
theorem lam_out {eqs : List Equation} {s : Shape} {D1 D2 : Out} (h12 : s.y2 ≠ s.y1) {y p : Id}
    {e : Equation}
    (h : y = s.y1 ∧ outOf (eqFun eqs) [(p, (1, 0))] (bodyOf e) = some D1 ∨
      y = s.y2 ∧ outOf (eqFun eqs) [(p, (1, 0))] (bodyOf e) = some D2) :
    y ∈ [s.y1, s.y2] ∧
      outOf (eqFun eqs) [(p, (1, 0))] (bodyOf e) = some (gD D1 D2 (code s y)) := by
  rcases h with ⟨rfl, hL⟩ | ⟨rfl, hL⟩
  · exact ⟨by simp, by rw [gD_y1]; exact hL⟩
  · exact ⟨by simp, by rw [gD_y2 D1 D2 h12]; exact hL⟩

theorem lookup_snd {y p : Id} (hpy : p ≠ y) (c j : Int) :
    lookup_var [.Binding y (.IntV c), .Binding p (.IntV j)] p = .Ok (.IntV j) := by
  simp [lookup_var, hpy]

/-- The input has no solution: where the check holds of an input whose only constraint is that
two lambdas differ and of the certificate, no values of its variables make the constraint
evaluate to `true`, whatever the interpretations of its uninterpreted functions. -/
theorem no_input_solution_lamNe {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead}
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R) (h : lamNeCheck R r = true) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is vs hsol
  unfold lamNeCheck at h
  split at h
  case h_2 => cases h
  rename_i x1 b1 x2 b2 s hin hqs
  split at h
  case h_2 => cases h
  rename_i D1 D2 hl1 hl2
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_any_beq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hΓ⟩, hnd⟩, hya⟩, hyb⟩, hab⟩, hfree⟩, hfs⟩, heqs⟩, hlams⟩, hwits⟩,
    hreached⟩ := h
  have hΓ := varsShape_spec hΓ
  obtain ⟨ta, tb, hq⟩ := queryShape_spec hqs
  obtain ⟨i, hi⟩ := input_differ hO hTW (R := { R with interps := is }) (inputLams_spec hin) hl1 hl2
    vs hsol
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, _⟩ := hsrc'
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  let fails := (freeSigs r).map Sig.name
  let G := graph s.f fails D1 D2
  have hGf : G s.f = some (gdyn D1 D2) := by simp [G, graph]
  have hGfail : ∀ n, n ≠ s.f → n ∈ fails → G n = some (gfail D1 D2) :=
    fun n h1 h2 => by simp [G, graph, h1, h2]
  have h12 : s.y2 ≠ s.y1 := by intro h; simp [h] at hnd
  obtain ⟨dv, hdv⟩ : ∃ dv, dv = decide (outV D1 i ≠ outV D2 i) := ⟨_, rfl⟩
  have hl := lookups hnd i dv
  let P := programWithR (dataOf r) [] r.equations [] R.funEq
  have hGe : ∀ e ∈ r.equations, G (sigOf e).name = none := fun e he => by
    obtain ⟨h1, h2⟩ := heqs e he
    simp only [G, graph, h1, ite_false]
    split
    · rename_i hm
      rw [List.any_eq_true.mpr ⟨_, hm, beq_self_eq_true _⟩] at h2
      cases h2
    · rfl
  have hB : ∀ e ∈ r.equations, HasBody G P (sigOf e) (bodyOf e) := fun e he =>
    hasBody_of_eq [] (U := freeSigs r) (extra := []) (fe := R.funEq) hD hF hS' he (hGe e he)
  have hns := no_solution_of_reachedA (G := G) (extra := []) (fe := R.funEq) sound hO hTW hty hAccept hr hcheck htrust
    hsrc hreached hGe
    ⟨(fun sg hsg => by
      refine Or.inl ⟨freeSigs_app (by rw [Inox.termSteps_fns hr]) sg hsg, Or.inr (Or.inl ?_)⟩
      have hok := hfree sg hsg
      simp only [freeOk, Bool.and_eq_true] at hok
      obtain ⟨hii, hok⟩ := hok
      have hps := intInt_spec hii
      split at hok
      · rename_i hname
        refine ⟨gdyn D1 D2, by rw [hname]; exact hGf, ?_⟩
        split at hok
        · rename_i hret
          rw [hps, hret]
          intro vs v hvs hv
          obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
          refine ⟨?_, fun vs' v' hvs' htr hv' => ?_⟩
          · simp only [gdyn] at hv
            split at hv
            · cases hv; trivial
            · cases hv
          · obtain ⟨c', j', rfl⟩ := hasVs_int2 hvs'
            simp only [List.map, trV, List.cons.injEq, Smtm.SmtValue.Numeral.injEq, and_true] at htr
            obtain ⟨rfl, rfl⟩ := htr
            rw [hv] at hv'
            cases hv'
            rfl
        · cases hok
      · rename_i hname
        refine ⟨_, hGfail _ hname (List.mem_map_of_mem hsg), ?_⟩
        split at hok
        · rename_i hret
          rw [hps, hret]
          intro vs v hvs hv
          obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
          refine ⟨?_, fun vs' v' hvs' htr hv' => ?_⟩
          · simp only [gfail] at hv
            split at hv
            · cases hv; trivial
            · cases hv
          · obtain ⟨c', j', rfl⟩ := hasVs_int2 hvs'
            simp only [List.map, trV, List.cons.injEq, Smtm.SmtValue.Numeral.injEq, and_true] at htr
            obtain ⟨rfl, rfl⟩ := htr
            rw [hv] at hv'
            cases hv'
            rfl
        · cases hok), (fun sg hsg hf => by
      rw [freeSigs_fail (by rw [Inox.termSteps_fns hr]) sg hsg] at hf; cases hf),
      ordOk_of_none (freeSigs_ord (by rw [Inox.termSteps_fns hr]))⟩
    (fun _ he => by cases he) (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) (vals i dv)
    (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _)
  have hbs : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) (vals i dv) = .Ok bs →
      bs = binds s i dv := by
    intro bs hb
    rw [hΓ] at hb
    simp only [List.map] at hb
    rw [bind_vals] at hb
    cases hb
    rfl
  have h1 : ¬ (1 : Int) ≤ 0 := by decide
  apply hns
  · -- the equations of the applications of the lambdas are those of the dispatch function
    intro bs hb e he
    rw [hbs bs hb]
    have hok := hlams e he
    simp only [lamOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
    obtain ⟨⟨⟨hname, heq⟩, sg, hsg, ⟨⟨hsn, hsp⟩, hsr⟩, hsnp⟩, hm⟩ := hok
    have heq' := heq
    simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at heq'
    obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi'⟩ := heq'
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    split at hm
    case h_2 => cases hm
    rename_i y p hps
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at hm
    obtain ⟨⟨hpy, hfr⟩, hcase⟩ := hm
    obtain ⟨hyin, hout⟩ := lam_out h12 hcase
    generalize hDk : gD D1 D2 (code s y) = Dk at hout
    refine ⟨⟨sg, hsg, hsn, Inox.Input.tysEq_eq hsp, Inox.Input.tyEq_eq hsr, by simpa using hsnp⟩,
      ?_, ?_, ?_, hp, ht,
      ?_⟩
    · rw [hps]
      simp [Ne.symm hpy]
    · rw [hps]
      intro q hq s' hs'
      have := hfr s' hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact fun h => this.1 h.symm
      · exact fun h => this.2 h.symm
    · rw [kind_spec hk]
      exact infer_sound hD hF _ _ _ k (hi'.trans hk)
    intro x A _ hhead
    rw [hp, hps] at hhead
    simp only [ptys, List.map, List.head?, Option.mem_def, Option.some.injEq,
      Prod.mk.injEq] at hhead
    have hxy : x = y := (nm_inj hhead.1).symm
    subst hxy
    refine ⟨_, lookup_code hnd i dv hyin, fun vs hvs hhd => ?_, ?_⟩
    · rw [hps] at hvs
      obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
      simp only [List.head?, Option.map, trV, Option.some.injEq,
        Smtm.SmtValue.Numeral.injEq] at hhd
      subst hhd
      exact ⟨1, _, by rw [hname, fcall_graph hGf h1, gdyn_code]⟩
    intro n vs v hvs hhd hcall bs' hbs' ⟨m, v', hv'⟩
    rw [hps] at hvs hbs'
    obtain ⟨c, j, rfl⟩ := hasVs_int2 hvs
    simp only [List.head?, Option.map, trV, Option.some.injEq,
      Smtm.SmtValue.Numeral.injEq] at hhd
    subst hhd
    have hn := fcall_lt hcall
    rw [hname, fcall_graph hGf hn, gdyn_code, hDk] at hcall
    cases hcall
    simp only [List.map, bind_all] at hbs'
    cases hbs'
    obtain ⟨_, hb2⟩ := feval_out (i := j) hO hB (bodyOf e)
      (lookups_param (T := bind_types [] [] []) (lookup_snd hpy _ j)) hout
    obtain ⟨hpj, rfl⟩ := hb2 m v' hv'
    refine ⟨m, _, hv', ?_⟩
    simp [outV, hpj]
  · -- the functions of failures answer whether the bodies fail
    intro bs hb _
    rw [hbs bs hb]
    intro F hF sg hsg hFs e he x hx hhead
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hF
    have hname : sg.name = w.1.name := (nm_inj (uconst_inj hFs)).symm
    have hok := hwits w hw
    simp only [witOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨⟨hne, hmem⟩, _⟩, _⟩, _⟩, _⟩ := hok
    have hsgi : intInt sg = true := by
      rcases hfs sg hsg with h | h
      · rw [hname] at h
        simp at h
        obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hmem
        exact absurd hx'.symm (h x hx)
      · exact h
    have hsps := intInt_spec hsgi
    have hok := hlams e he
    simp only [lamOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
    obtain ⟨⟨⟨_, heq⟩, _⟩, hm⟩ := hok
    have heq' := heq
    simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at heq'
    obtain ⟨⟨⟨hp, _⟩, _⟩, _⟩ := heq'
    split at hm
    case h_2 => cases hm
    rename_i y p hps
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at hm
    obtain ⟨⟨hpy, _⟩, hcase⟩ := hm
    obtain ⟨hyin, hout⟩ := lam_out h12 hcase
    generalize hDk : gD D1 D2 (code s y) = Dk at hout
    rw [hp, hps] at hhead
    simp only [ptys, List.map, List.head?, Option.some.injEq, Prod.mk.injEq] at hhead
    have hxy : x = y := (nm_inj hhead.1).symm
    subst hxy
    refine ⟨_, lookup_code hnd i dv hyin, fun ws hws => ?_⟩
    rw [hsps] at hws
    obtain ⟨c, j, hcw⟩ := hasVs_int2 hws
    simp only [List.cons.injEq] at hcw
    obtain ⟨hc, rfl⟩ := hcw
    cases hc
    have hgf := hGfail _ hne hmem
    refine ⟨⟨1, _, by rw [hname, fcall_graph hgf h1, gfail_code]⟩,
      fun n b hn bs' hbs' => ?_⟩
    have hn' := fcall_lt hn
    rw [hname, fcall_graph hgf hn', gfail_code, hDk] at hn
    simp only [Result.Ok.injEq, Value.BoolV.injEq] at hn
    rw [hps] at hbs'
    simp only [List.map, bind_all] at hbs'
    cases hbs'
    obtain ⟨hb1, hb2⟩ := feval_out (i := j) hO hB (bodyOf e)
      (lookups_param (T := bind_types [] [] []) (lookup_snd hpy _ j)) hout
    refine ⟨fun hbt m v hv => ?_, fun _ hbf => ?_⟩
    · subst hbt
      have := (hb2 m v hv).1
      simp [this] at hn
    · subst hbf
      have hpj : evalLP j Dk.1 = true := by simpa using hn.symm
      exact ⟨1, _, hb1 hpj 1 h1⟩
  · -- the witnesses hold
    intro bs hb _
    rw [hbs bs hb]
    intro w hw
    have hok := hwits w hw
    simp only [witOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem,
      beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨hne, hmem⟩, ha⟩, hb'⟩, hqs⟩, hd⟩ := hok
    have hgf := hGfail _ hne hmem
    have hws : ∃ T, w.2.2.2.1 = [(s.w, T)] := by
      rcases hlist : w.2.2.2.1 with _ | ⟨⟨q, T⟩, _ | _⟩ <;> rw [hlist] at hqs <;>
        simp at hqs
      exact ⟨T, by rw [hqs]⟩
    obtain ⟨T, hT⟩ := hws
    refine ⟨_, _, [.IntV i], .BoolV dv, 1, _, _, lookup_code hnd i dv ha,
      lookup_code hnd i dv hb', ?_, ?_, by rw [fcall_graph hgf h1, gfail_code],
      by rw [fcall_graph hgf h1, gfail_code], ?_⟩
    · rw [hT]
      exact .cons (by simpa [env_vars] using hl.2.2.2) .nil
    · rw [hd]
      exact hl.2.2.1
    intro hne'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
    have hcd : ∀ a b : Id, a ∈ [s.y1, s.y2] → b ∈ [s.y1, s.y2] → code s a ≠ code s b →
        gD D1 D2 (code s a) = D1 ∧ gD D1 D2 (code s b) = D2 ∨
          gD D1 D2 (code s a) = D2 ∧ gD D1 D2 (code s b) = D1 := by
      intro a b ha hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact .inl ⟨gD_y1 .., gD_y2 _ _ h12⟩
      · exact .inr ⟨gD_y2 _ _ h12, gD_y1 ..⟩
      · exact absurd rfl hab
    have hab' : code s w.2.1.1 ≠ code s w.2.2.1.1 := fun h => hne' (by simp [h])
    have hdvt : evalLP i D1.1 = true → evalLP i D2.1 = true → evalPV i D1.2 ≠ evalPV i D2.2 →
        dv = true := by
      intro h1 h2 h3
      simp [hdv, outV, h1, h2, h3]
    rcases hcd _ _ (by simp [ha]) (by simp [hb']) hab' with ⟨hA, hB'⟩ | ⟨hA, hB'⟩ <;>
      rw [hA, hB'] <;> rcases hi with hi | ⟨hi1, hi2, hi3⟩
    · exact .inl (by simpa using hi)
    · exact .inr ⟨by simp [hi1], by simp [hi2], by rw [hdvt hi1 hi2 hi3]⟩
    · exact .inl (by simpa using Ne.symm hi)
    · exact .inr ⟨by simp [hi2], by simp [hi1], by rw [hdvt hi1 hi2 hi3]⟩
  · -- the values make the query true
    refine ⟨?_, binds s i dv, ?_, ?_⟩
    · rw [hΓ]
      simp [vals, HasV]
    · rw [hΓ]
      exact bind_vals s i dv
    · rw [hq]
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · refine ⟨1, Inox.FMono.ftruth_of_bool ?_⟩
        simp [fevalA, feval_boolA, env_vars, hl.1, hl.2.1, hO.value_eq]
      · refine ⟨1, Inox.FMono.ftruth_of_bool ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hya hyb
        rcases hya with ha | ha <;> rcases hyb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha, hb]
          simp only [fevalA, env_vars]
          rw [feval_boolA]
          simp only [fevalA, feval_listA, env_vars, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2,
            fcall_graph hGf h1, gdyn0, gdyn1, hO.value_eq]
          simp [hdv]
        · rw [ha, hb]
          simp only [fevalA, env_vars]
          rw [feval_boolA]
          simp only [fevalA, feval_listA, env_vars, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2,
            fcall_graph hGf h1, gdyn0, gdyn1, hO.value_eq]
          simp [hdv]
          exact eq_comm
        · exact absurd (ha.trans hb.symm) hab

/-! ## Inputs that apply a lambda -/

/-- The variable `f`, the parameter `x` and the body `b` of the lambda, the argument `k` and the
value `c` of an input whose only constraint is that `f` is a lambda of one integer parameter
whose application to `k` is `c`. -/
def appInput : List Expr → Option (Id × Id × Expr × Int × Int)
  | [.And [.Equals (.Variable f) (.Lambda [.Param x .IntegerType] b),
      .Equals (.Application (.Variable f') [.IntegerLiteral k]) (.IntegerLiteral c)]] =>
    if f' = f then some (f, x, b, k, c) else none
  | _ => none

theorem appInput_spec {qs : List Expr} {f x : Id} {b : Expr} {k c : Int}
    (h : appInput qs = some (f, x, b, k, c)) :
    qs = [.And [.Equals (.Variable f) (.Lambda [.Param x .IntegerType] b),
      .Equals (.Application (.Variable f) [.IntegerLiteral k]) (.IntegerLiteral c)]] := by
  unfold appInput at h
  split at h
  · split at h
    · rename_i hf
      subst hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    · cases h
  · cases h

/-- The type of functions from the integers to the integers. -/
def isIntFn : Ty → Bool
  | .FunctionType [.IntegerType] .IntegerType => true
  | _ => false

theorem isIntFn_spec {T : Ty} (h : isIntFn T = true) :
    T = .FunctionType [.IntegerType] .IntegerType := by
  unfold isIntFn at h
  split at h
  · rfl
  · cases h

/-- The check of an input whose only constraint is that its variable is a lambda whose
application to `k` is `c`: the body of the lambda has an outcome, which at `k` fails or isn't
`c`. -/
def lamAppCheck (R : InputRead) : Bool :=
  match appInput R.query, R.vars with
  | some (f, x, b, k, c), [(f', T)] =>
    decide (f' = f) && isIntFn (R.tyOf f' T) &&
      match outOf (inFun R.funs) [(x, (1, 0))] b with
      | some D => decide (outV D k ≠ c)
      | none => false
  | _, _ => false

/-- The input has no solution: where `lamAppCheck` holds, the lambda that the variable is fails
at the argument or has another value, while the application of the variable, which equals it
on the integers, has the value. -/
theorem no_input_solution_lamApp {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (h : lamAppCheck R = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  unfold lamAppCheck at h
  split at h
  case h_2 => cases h
  rename_i f x b k c f' T hin hvars
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, hT⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i D hD
  simp only [decide_eq_true_eq] at h
  have hq := appInput_spec hin
  have hT := isIntFn_spec hT
  obtain ⟨hty, _, bs, hbs, hs⟩ := hsol
  rw [hvars] at hty hbs
  obtain ⟨vf, rfl, hvf⟩ : ∃ vf, vs = [vf] ∧
      FunTyped O R (.FunctionType [.IntegerType] .IntegerType) vf := by
    match vs, hty with
    | [vf], .cons h1 .nil =>
      simp only [hT] at h1
      rcases h1 with ⟨_, _, h⟩ | ⟨h, _⟩
      · simp [isFnTy] at h
      · replace h := has_type_closed hO hTW (by rfl) h
        exact ⟨vf, rfl, funTyped_of_has_type hO hTW rfl h⟩
  obtain ⟨-, ⟨ps, bf, ef, rfl, hps⟩, happ⟩ := hvf
  simp only [List.map, bind_all] at hbs
  cases hbs
  obtain ⟨n, hn⟩ := hs _ (by rw [hq]; exact List.mem_singleton_self _)
  replace hn := Inox.Truth.feval_sound_guarded hO hTW (Inox.FMono.ftruth_bool hn
    (fun _ hv => by exact feval_and_bool' hv))
  simp only [eval, eval_and, eval_bool, env_vars, lookup_var, eval_list, dite_true] at hn
  generalize hlam : Value.ClosureV [Param.Param x .IntegerType] b
    (capture (Env.Env [] [Binding.Binding f' (Value.ClosureV ps bf ef)])
      (.Lambda [Param.Param x .IntegerType] b)) = lam at hn
  cases hA : O.value_eq R.program n (.ClosureV ps bf ef) lam with
  | Stuck => simp [hA] at hn
  | OutOfFuel => simp [hA] at hn
  | Ok same => rw [hO.value_eq] at hA; cases hA

end Inox.LamInput
