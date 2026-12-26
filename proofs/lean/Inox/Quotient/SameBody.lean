/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.Input
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Bodies of the same results, whatever the selections of representations give

The steps of the simplification of a body (`Joined.BodySteps`) are proved where the program alone
decides what a call and a selection give. Next to quotients, the selections of representations give
those of chosen values, and a step such as the one that selects from a construction doesn't hold.
The steps that only rearrange a body do: `(ite c a false)` is `(and c a)`, a conjunction of
conjunctions is one conjunction, `(ite c a true)` is `(or (not c) a)`, and a let of a variable is its body with
the variable in its place.
`norm` takes these steps everywhere in the logical structure of an expression, and keeps its result
with every graph and the same fuel (`norm_eval`): two expressions of the same `norm` have the same
results (`sameBody_eval`), so that the simplified body may stand for the body of the definition
(`sameBody`), whatever steps have made it.
-/

namespace Inox.SameBody

open Inox.Semantics Inox.Simplified

/-- The conjuncts of `e`. -/
def conjs : Expr → List Expr
  | .And es => es
  | e => [e]

/-- The disjuncts of `e`. -/
def disjs : Expr → List Expr
  | .Or es => es
  | e => [e]

/-- `e`, `n` deep, with its lets of variables of `Γ` in place, its conjunctions and disjunctions flat
and its conditions with a literal branch as these. -/
def norm : Nat → List Id → Expr → Expr
  | 0, _, e => e
  | n + 1, Γ, e =>
    match e with
    | .Let x v b =>
      match norm n Γ v with
      | .Variable y => match Γ.contains y, subst x (.Variable y) 1000 b with
        | true, some b' => norm n Γ b'
        | _, _ => .Let x (.Variable y) (norm n (x :: Γ) b)
      | v' => .Let x v' (norm n (x :: Γ) b)
    | .Assume p b => .Assume (norm n Γ p) (norm n Γ b)
    | .Not a => .Not (norm n Γ a)
    | .Equals a b => .Equals (norm n Γ a) (norm n Γ b)
    | .And es => .And (es.flatMap fun a => conjs (norm n Γ a))
    | .Or es => .Or (es.flatMap fun a => disjs (norm n Γ a))
    | .Implies a b => .Or (disjs (.Not (norm n Γ a)) ++ disjs (norm n Γ b))
    | .IfExpr c a b =>
      let c := norm n Γ c
      let a := norm n Γ a
      let b := norm n Γ b
      match a, b with
      | a, .BooleanLiteral false =>
        if boolShaped 1000 a then .And (conjs c ++ conjs a) else .IfExpr c a (.BooleanLiteral false)
      | .BooleanLiteral true, b =>
        if boolShaped 1000 b then .Or (disjs c ++ disjs b) else .IfExpr c (.BooleanLiteral true) b
      | a, .BooleanLiteral true =>
        if boolShaped 1000 a then .Or (.Not c :: disjs a) else .IfExpr c a (.BooleanLiteral true)
      | .BooleanLiteral false, b =>
        if boolShaped 1000 b then .And (.Not c :: conjs b) else .IfExpr c (.BooleanLiteral false) b
      | a, b => .IfExpr c a b
    | .ADT c tps es => .ADT c tps (es.map (norm n Γ))
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map (norm n Γ))
    | e => e

section
variable {As : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem and_append {fuel : Int} {env : Env} : ∀ (es fs : List Expr),
    feval_andA As G O P fuel env (es ++ fs) =
      match feval_andA As G O P fuel env es with
      | .Ok (.BoolV true) => feval_andA As G O P fuel env fs
      | r => r
  | [], fs => by simp [feval_andA]
  | e :: es, fs => by
    rw [List.cons_append, feval_andA, feval_andA, and_append es fs]
    cases feval_boolA As G O P fuel env e with
    | Ok b => cases b <;> simp
    | Stuck => rfl
    | OutOfFuel => rfl

theorem or_append {fuel : Int} {env : Env} : ∀ (es fs : List Expr),
    feval_orA As G O P fuel env (es ++ fs) =
      match feval_orA As G O P fuel env es with
      | .Ok (.BoolV false) => feval_orA As G O P fuel env fs
      | r => r
  | [], fs => by simp [feval_orA]
  | e :: es, fs => by
    rw [List.cons_append, feval_orA, feval_orA, or_append es fs]
    cases feval_boolA As G O P fuel env e with
    | Ok b => cases b <;> simp
    | Stuck => rfl
    | OutOfFuel => rfl

theorem and_eval {fuel : Int} {env : Env} (es : List Expr) :
    fevalA As G O P fuel env (.And es) = feval_andA As G O P fuel env es := by rw [fevalA]

theorem or_eval {fuel : Int} {env : Env} (es : List Expr) :
    fevalA As G O P fuel env (.Or es) = feval_orA As G O P fuel env es := by rw [fevalA]

/-- The result of a proposition, as a value. -/
def asBool : Result Bool → Result Value
  | .Ok b => .Ok (.BoolV b)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

theorem asBool_inj : ∀ {r r' : Result Bool}, asBool r = asBool r' → r = r'
  | .Ok _, .Ok _, h => by cases h; rfl
  | .Stuck, .Stuck, _ => rfl
  | .OutOfFuel, .OutOfFuel, _ => rfl
  | .Ok _, .Stuck, h | .Ok _, .OutOfFuel, h | .Stuck, .Ok _, h | .Stuck, .OutOfFuel, h
  | .OutOfFuel, .Ok _, h | .OutOfFuel, .Stuck, h => by cases h

theorem bool_and {fuel : Int} {env : Env} (es : List Expr) :
    asBool (feval_boolA As G O P fuel env (.And es)) = feval_andA As G O P fuel env es := by
  rw [feval_boolA, fevalA]
  cases h : feval_andA As G O P fuel env es with
  | Ok v => obtain ⟨b, rfl⟩ := eval_and_bool fuel env es h; rfl
  | Stuck => rfl
  | OutOfFuel => rfl

theorem bool_or {fuel : Int} {env : Env} (es : List Expr) :
    asBool (feval_boolA As G O P fuel env (.Or es)) = feval_orA As G O P fuel env es := by
  rw [feval_boolA, fevalA]
  cases h : feval_orA As G O P fuel env es with
  | Ok v => obtain ⟨b, rfl⟩ := eval_or_bool fuel env es h; rfl
  | Stuck => rfl
  | OutOfFuel => rfl

theorem and_conjs {fuel : Int} {env : Env} (e : Expr) :
    feval_andA As G O P fuel env (conjs e) = asBool (feval_boolA As G O P fuel env e) := by
  unfold conjs
  split
  · next es => exact (bool_and es).symm
  · rw [feval_andA, feval_andA]
    cases feval_boolA As G O P fuel env e with
    | Ok b => cases b <;> simp [asBool]
    | Stuck => rfl
    | OutOfFuel => rfl

theorem or_disjs {fuel : Int} {env : Env} (e : Expr) :
    feval_orA As G O P fuel env (disjs e) = asBool (feval_boolA As G O P fuel env e) := by
  unfold disjs
  split
  · next es => exact (bool_or es).symm
  · rw [feval_orA, feval_orA]
    cases feval_boolA As G O P fuel env e with
    | Ok b => cases b <;> simp [asBool]
    | Stuck => rfl
    | OutOfFuel => rfl

theorem bool_congr {fuel : Int} {env : Env} {a b : Expr}
    (h : fevalA As G O P fuel env a = fevalA As G O P fuel env b) :
    feval_boolA As G O P fuel env a = feval_boolA As G O P fuel env b := by
  rw [feval_boolA, feval_boolA, h]

theorem and_flat {fuel : Int} {env : Env} {f : Expr → Expr} : ∀ (es : List Expr),
    (∀ a ∈ es, fevalA As G O P fuel env (f a) = fevalA As G O P fuel env a) →
      feval_andA As G O P fuel env (es.flatMap fun a => conjs (f a)) = feval_andA As G O P fuel env es
  | [], _ => rfl
  | a :: es, h => by
    rw [List.flatMap_cons, and_append, and_conjs, bool_congr (h a List.mem_cons_self),
      and_flat es (fun b hb => h b (List.mem_cons_of_mem _ hb)), feval_andA]
    cases feval_boolA As G O P fuel env a with
    | Ok b => cases b <;> simp [asBool]
    | Stuck => rfl
    | OutOfFuel => rfl

theorem or_flat {fuel : Int} {env : Env} {f : Expr → Expr} : ∀ (es : List Expr),
    (∀ a ∈ es, fevalA As G O P fuel env (f a) = fevalA As G O P fuel env a) →
      feval_orA As G O P fuel env (es.flatMap fun a => disjs (f a)) = feval_orA As G O P fuel env es
  | [], _ => rfl
  | a :: es, h => by
    rw [List.flatMap_cons, or_append, or_disjs, bool_congr (h a List.mem_cons_self),
      or_flat es (fun b hb => h b (List.mem_cons_of_mem _ hb)), feval_orA]
    cases feval_boolA As G O P fuel env a with
    | Ok b => cases b <;> simp [asBool]
    | Stuck => rfl
    | OutOfFuel => rfl

/-- An expression of Boolean shape has the result of the proposition that it is. -/
theorem shaped_eval {fuel : Int} {env : Env} {n : Nat} {e : Expr} (h : boolShaped n e = true) :
    fevalA As G O P fuel env e = asBool (feval_boolA As G O P fuel env e) := by
  rw [feval_boolA]
  cases he : fevalA As G O P fuel env e with
  | Ok v => obtain ⟨b, rfl⟩ := boolShaped_bool fuel env n e h he; rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- The variables `Γ` have values in `env`. -/
def Bound (Γ : List Id) (env : Env) : Prop := ∀ x ∈ Γ, ∃ v, lookup_var (env_vars env) x = .Ok v

theorem Bound.bind {Γ : List Id} {env : Env} (h : Bound Γ env) (x : Id) (v : Value) :
    Bound (x :: Γ) (env_bind env x v) := by
  obtain ⟨tys, vars⟩ := env
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact ⟨v, by simp [env_bind, env_vars, lookup_var]⟩
  · obtain ⟨w, hw⟩ := h y ((List.mem_cons.mp hy).resolve_left hyx)
    exact ⟨w, by simpa [env_bind, env_vars, lookup_var, hyx] using hw⟩

/-- The proposition that a negation is. -/
theorem not_bool {fuel : Int} {env : Env} (a : Expr) :
    feval_boolA As G O P fuel env (.Not a) = (match feval_boolA As G O P fuel env a with
      | .Ok b => .Ok (!b)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  rw [feval_boolA, fevalA]
  cases feval_boolA As G O P fuel env a <;> rfl

theorem list_map {fuel : Int} {env : Env} {f : Expr → Expr} : ∀ (es : List Expr),
    (∀ a ∈ es, fevalA As G O P fuel env (f a) = fevalA As G O P fuel env a) →
      feval_listA As G O P fuel env (es.map f) = feval_listA As G O P fuel env es
  | [], _ => rfl
  | a :: es, h => by
    rw [List.map_cons, feval_listA, feval_listA, h a List.mem_cons_self,
      list_map es fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **`norm` keeps the result**, with the same fuel, whatever the graph answers. -/
theorem norm_eval : ∀ (n : Nat) (Γ : List Id) (e : Expr) (fuel : Int) (env : Env), Bound Γ env →
    fevalA As G O P fuel env (norm n Γ e) = fevalA As G O P fuel env e
  | 0, _, _, _, _, _ => rfl
  | n + 1, Γ, e, fuel, env, hΓ => by
    have ih := norm_eval n
    have ihb := fun e => bool_congr (ih Γ e fuel env hΓ)
    unfold norm
    split
    · next x v b =>
      have hv := ih Γ v fuel env hΓ
      split
      · next y hn =>
        rw [hn] at hv
        split
        · next b' hy hb =>
          obtain ⟨w, hw⟩ := hΓ y (by simpa using hy)
          have hv' : fevalA As G O P fuel env (.Variable y) = .Ok w := by
            cases env; simpa [fevalA, env_vars] using hw
          rw [ih _ _ _ _ hΓ]
          conv_rhs => rw [fevalA, ← hv, hv']
          exact (subst_eval hv' 1000 b b' hb).symm
        · rw [fevalA, hv]; conv_rhs => rw [fevalA]
          split
          · next w _ => exact ih _ _ _ _ (hΓ.bind x w)
          · rfl
          · rfl
      · rw [fevalA, hv]; conv_rhs => rw [fevalA]
        split
        · next w _ => exact ih _ _ _ _ (hΓ.bind x w)
        · rfl
        · rfl
    · simp only [fevalA, ihb, ih _ _ _ _ hΓ]
    · simp only [fevalA, ihb]
    · simp only [fevalA, ih _ _ _ _ hΓ]
    · next es =>
      simp only [fevalA]
      exact and_flat es fun a _ => ih _ _ _ _ hΓ
    · next es =>
      simp only [fevalA]
      exact or_flat es fun a _ => ih _ _ _ _ hΓ
    · next a b =>
      rw [or_eval, or_append, or_disjs, or_disjs, ihb, fevalA, feval_boolA, fevalA, ihb]
      cases feval_boolA As G O P fuel env a with
      | Ok v =>
        cases v
        · simp [asBool]
        · simp only [asBool, Bool.not_true, dite_true]
          cases feval_boolA As G O P fuel env b <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    · next c a b =>
      have hc := ihb c
      have ha := ih _ a fuel env hΓ
      have hb := ih _ b fuel env hΓ
      dsimp only
      split
      · next a' b' hb' =>
        rw [hb'] at hb
        split
        · next hs =>
          rw [and_eval, and_append, and_conjs, and_conjs, hc, ← shaped_eval hs, ha]
          conv_rhs => rw [fevalA, ← hb]
          cases feval_boolA As G O P fuel env c with
          | Ok v => cases v <;> simp [asBool, fevalA]
          | Stuck => rfl
          | OutOfFuel => rfl
        · rw [fevalA, hc, ha, hb]; conv_rhs => rw [fevalA]
      · have ha' : norm n Γ a = .BooleanLiteral true := by assumption
        rw [ha'] at ha
        split
        · next hs =>
          rw [or_eval, or_append, or_disjs, or_disjs, hc, ← shaped_eval hs, hb]
          conv_rhs => rw [fevalA, ← ha]
          cases feval_boolA As G O P fuel env c with
          | Ok v => cases v <;> simp [asBool, fevalA]
          | Stuck => rfl
          | OutOfFuel => rfl
        · rw [fevalA, hc, ha, hb]; conv_rhs => rw [fevalA]
      · next b' hb' _ =>
        have hb0 : norm n Γ b = .BooleanLiteral true := by assumption
        rw [hb0] at hb
        split
        · next hs =>
          rw [or_eval, feval_orA, not_bool, or_disjs, hc, ← shaped_eval hs, ha]
          conv_rhs => rw [fevalA, ← hb]
          cases feval_boolA As G O P fuel env c with
          | Ok v => cases v <;> simp [fevalA]
          | Stuck => rfl
          | OutOfFuel => rfl
        · rw [fevalA, hc, ha, hb]; conv_rhs => rw [fevalA]
      · have ha' : norm n Γ a = .BooleanLiteral false := by assumption
        rw [ha'] at ha
        split
        · next hs =>
          rw [and_eval, feval_andA, not_bool, and_conjs, hc, ← shaped_eval hs, hb]
          conv_rhs => rw [fevalA, ← ha]
          cases feval_boolA As G O P fuel env c with
          | Ok v => cases v <;> simp [fevalA]
          | Stuck => rfl
          | OutOfFuel => rfl
        · rw [fevalA, hc, ha, hb]; conv_rhs => rw [fevalA]
      · rw [fevalA, hc, ha, hb]; conv_rhs => rw [fevalA]
    · next es => simp only [fevalA, list_map es fun a _ => ih _ _ _ _ hΓ]
    · next es => simp only [fevalA, list_map es fun a _ => ih _ _ _ _ hΓ]
    · rfl

end

/-- The bodies `b` and `b1` of a function of the parameters `params` have the same `norm`. -/
def sameBody (params : List Id) (b b1 : Expr) : Bool :=
  Inox.Input.exprEq (norm 1000 params b) (norm 1000 params b1)

/-- **Bodies of the same `norm` have the same results**, with the same fuel, whatever the graph
answers. -/
theorem sameBody_eval {As : Asm} {G : Graph} {O : Oracle} {P : Program} {params : List Id}
    {b b1 : Expr} (h : sameBody params b b1 = true) {fuel : Int} {env : Env} (hb : Bound params env) :
    fevalA As G O P fuel env b1 = fevalA As G O P fuel env b := by
  rw [← norm_eval 1000 params b1 fuel env hb, ← norm_eval 1000 params b fuel env hb,
    Inox.Input.exprEq_eq h]

end Inox.SameBody
