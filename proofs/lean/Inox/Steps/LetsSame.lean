/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Lets
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps of `logic` between two stacks of lets

`SymbolOps.application` makes of the lets of the parameters of a lambda to its arguments (the step
of `beta`) the body where the parameters that are bound to variables are these variables, and the
others are fresh variables bound to their arguments by lets, of which the `let` constructor drops
those of pure arguments that the body doesn't use. Both terms are stacks of lets around bodies
without binders, which are the same once every let is substituted into its body (`Lets.unletIn`).

Where no let value of a stack mentions a variable of its stack, a value of the term evaluates each
of its let values, and the result, whose let values are some of those of the term, has the value of
its substituted body (`letsSame_refines`).
-/

namespace Inox.Steps.LetsSame

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Lets

/-- The lets at the top of `e`, `n` deep, as `Lets.unletIn` substitutes them. -/
def letBinds : Nat → Expr → List (Id × Expr)
  | 0, _ => []
  | n + 1, .Let x v b => (x, v) :: letBinds n b
  | _ + 1, _ => []

/-- No let value of `bs` mentions a variable of `bs`. -/
def apart (bs : List (Id × Expr)) : Bool :=
  bs.all fun p => bs.all fun q => !occurs_free q.1 p.2

/-- `logic`: two stacks of lets, of values that mention no variable of their stack, whose
substituted bodies are the same, where each let value of `t'` is one of `t`. -/
def letsSame (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Let _ _ _ =>
    apart (letBinds 100 t) && apart (letBinds 100 t') &&
      (letBinds 100 t').all (fun q => (letBinds 100 t).any fun p => exprEq 1000 p.2 q.2) &&
      match unletIn 100 t, unletIn 100 t' with
      | some u, some u' => exprEq 1000 u u'
      | _, _ => false
  | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem feval_bind_irr (hA : Inox.FLocal.ALocal As) {x : Id} {a : Expr} {v : Value}
    (h : occurs_free x a = false) (n : Int) (env : Env) :
    fevalA As noGraph O P n (env_bind env x v) a = fevalA As noGraph O P n env a := by
  cases env with
  | Env tys vs =>
  simp only [env_bind]
  refine (Inox.FLocal.flocal_all hA (sizeOf a + 1)).1 a (Nat.lt_succ_self _) n tys _ _ ?_
  intro z hz
  have hzx : z ≠ x := fun e => by rw [e] at hz; rw [hz] at h; cases h
  simp [lookup_var, hzx]

theorem apart_tail {x : Id} {a : Expr} {bs : List (Id × Expr)} (h : apart ((x, a) :: bs) = true) :
    apart bs = true ∧ (∀ p ∈ bs, occurs_free x p.2 = false) ∧
      ∀ q ∈ (x, a) :: bs, occurs_free q.1 a = false := by
  simp only [apart, List.all_eq_true, List.mem_cons, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨?_, fun p hp => h p (Or.inr hp) _ (Or.inl rfl), fun q hq => h _ (Or.inl rfl) q ?_⟩
  · simp only [apart, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact fun p hp q hq => h p (Or.inr hp) q (Or.inr hq)
  · simpa using hq

/-- A value of a stack of lets of values that mention no variable of the stack evaluates each of
them. -/
theorem lets_vals (hA : Inox.FLocal.ALocal As) : ∀ (n : Nat) (t : Expr) (fuel : Int) (env : Env)
    (r : Value), apart (letBinds n t) = true → fevalA As noGraph O P fuel env t = .Ok r →
    ∀ p ∈ letBinds n t, ∃ w, fevalA As noGraph O P fuel env p.2 = .Ok w
  | 0, _, _, _, _, _, _, p, hp => by simp [letBinds] at hp
  | n + 1, t, fuel, env, r, ha, hr, p, hp => by
    cases t
    case Let x a b =>
      simp only [letBinds, List.mem_cons] at hp ha
      obtain ⟨ha', hx, -⟩ := apart_tail ha
      simp only [fevalA] at hr
      split at hr
      · next va hva =>
        rcases hp with rfl | hp
        · exact ⟨va, hva⟩
        · obtain ⟨w, hw⟩ := lets_vals hA n b fuel _ r ha' hr p hp
          exact ⟨w, by rwa [feval_bind_irr hA (hx p hp)] at hw⟩
      · cases hr
      · cases hr
    all_goals simp [letBinds] at hp

/-- A stack of lets whose values have values and mention no variable of the stack has the value of
its substituted body. -/
theorem lets_back (hA : Inox.FLocal.ALocal As) : ∀ (n : Nat) (t u : Expr) (fuel : Int) (env : Env)
    (r : Value), apart (letBinds n t) = true →
    (∀ p ∈ letBinds n t, ∃ w, fevalA As noGraph O P fuel env p.2 = .Ok w) →
    unletIn n t = some u → fevalA As noGraph O P fuel env u = .Ok r →
    fevalA As noGraph O P fuel env t = .Ok r
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | n + 1, t, u, fuel, env, r, ha, hv, hu, hr => by
    cases t
    case Let x a b =>
      simp only [letBinds] at ha hv
      obtain ⟨ha', hx, -⟩ := apart_tail ha
      obtain ⟨va, hva⟩ := hv _ List.mem_cons_self
      simp only [unletIn] at hu
      cases hb : unletIn n b with
      | none => rw [hb] at hu; cases hu
      | some u1 =>
        rw [hb, Option.bind_some] at hu
        have h1 := subst_eval hva 1000 u1 u hu
        rw [← h1] at hr
        have ih := lets_back hA n b u1 fuel _ r ha' (fun p hp => by
          obtain ⟨w, hw⟩ := hv p (List.mem_cons_of_mem _ hp)
          exact ⟨w, by rw [feval_bind_irr hA (hx p hp)]; exact hw⟩) hb hr
        simp only [fevalA, hva]
        exact ih
    all_goals (simp only [unletIn, Option.some.injEq] at hu; subst hu; exact hr)

theorem letsSame_refines (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {t t' : Expr}
    (h : letsSame Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env r _ hr
  unfold letsSame at h
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨ha, ha'⟩, hsub⟩, h⟩ := h
    split at h
    · next u u' hu hu' =>
      rw [← exprEq_eq _ _ _ h] at hu'
      have hvals := lets_vals hA 100 _ fuel env r ha hr
      refine lets_back hA 100 t' u fuel env r ha' (fun q hq => ?_) hu' (unletIn_eval 100 _ u hu fuel env r hr)
      obtain ⟨p, hp, he⟩ := hsub q hq
      rw [← exprEq_eq _ _ _ he]
      exact hvals p hp
    · cases h
  · cases h

end

end Inox.Steps.LetsSame
