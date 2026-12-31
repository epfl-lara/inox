/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Expressions that the constructors of the values of their variables decide

`headE` evaluates an expression knowing only the constructors of the values of its variables, as an invariant
that says something of the values of some constructors only is evaluated for the others.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- What `headE` knows of a value: a Boolean, or a value of a constructor. -/
inductive HeadVal where
  | bool (b : Bool)
  | ctor (c : Id)

/-- The value `v` is one that `h` describes. -/
def HeadVal.Is : HeadVal → Value → Prop
  | .bool b, v => v = .BoolV b
  | .ctor c, v => ∃ θ xs, v = .ADTV c θ xs

mutual
/-- The value of an expression where it only depends on the constructors `Γ` of the variables. -/
def headE (Γ : List (Id × HeadVal)) : Expr → Option HeadVal
  | .Variable x => Γ.lookup x
  | .BooleanLiteral b => some (.bool b)
  | .Let x v b => match headE Γ v with
    | some h => headE ((x, h) :: Γ) b
    | none => none
  | .IsConstructor a c => match headE Γ a with
    | some (.ctor d) => some (.bool (decide (c = d)))
    | _ => none
  | .IfExpr c a b => match headE Γ c with
    | some (.bool true) => headE Γ a
    | some (.bool false) => headE Γ b
    | _ => none
  | .Not a => match headE Γ a with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .Implies a b => match headE Γ a with
    | some (.bool false) => some (.bool true)
    | some (.bool true) => match headE Γ b with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .And es => headAnd Γ es
  | .Or es => headOr Γ es
  | _ => none
/-- `headE` of the conjunction of the expressions. -/
def headAnd (Γ : List (Id × HeadVal)) : List Expr → Option HeadVal
  | [] => some (.bool true)
  | e :: es => match headE Γ e with
    | some (.bool true) => headAnd Γ es
    | some (.bool false) => some (.bool false)
    | _ => none
/-- `headE` of the disjunction of the expressions. -/
def headOr (Γ : List (Id × HeadVal)) : List Expr → Option HeadVal
  | [] => some (.bool false)
  | e :: es => match headE Γ e with
    | some (.bool true) => some (.bool true)
    | some (.bool false) => headOr Γ es
    | _ => none
end

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}

/-- The variables of `Γ` have values that it describes. -/
def HeadsOf (Γ : List (Id × HeadVal)) (env : Env) : Prop :=
  ∀ x h, Γ.lookup x = some h → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ h.Is v

theorem HeadsOf.bind {Γ : List (Id × HeadVal)} {env : Env} (hE : HeadsOf Γ env) {x : Id} {h : HeadVal}
    {v : Value} (hv : h.Is v) : HeadsOf ((x, h) :: Γ) (env_bind env x v) := by
  intro y k hk
  obtain ⟨tys, vs⟩ := env
  rw [List.lookup_cons] at hk
  by_cases hy : y = x
  · subst hy
    simp only [beq_self_eq_true, Option.some.injEq] at hk
    subst hk
    exact ⟨v, by simp [env_bind, env_vars, lookup_var], hv⟩
  · simp only [beq_false_of_ne hy] at hk
    obtain ⟨w, hw, hk⟩ := hE y k hk
    exact ⟨w, by simpa [env_bind, env_vars, lookup_var, hy] using hw, hk⟩

mutual
/-- An expression evaluates to a value that `headE` describes. -/
theorem headE_ok : ∀ (e : Expr) {Γ : List (Id × HeadVal)} {env : Env} {h : HeadVal}, HeadsOf Γ env →
    headE Γ e = some h → ∃ v, fevalA A G O P n env e = .Ok v ∧ h.Is v := by
  intro e Γ env h hE he
  cases e <;> simp only [headE, reduceCtorEq] at he
  case Variable x =>
    obtain ⟨v, hv, hh⟩ := hE x h he
    exact ⟨v, by rw [fevalA]; exact hv, hh⟩
  case BooleanLiteral b => cases he; exact ⟨_, by rw [fevalA], rfl⟩
  case Let x v b =>
    split at he
    · next k hk =>
      obtain ⟨w, hw, hk⟩ := headE_ok v hE hk
      obtain ⟨u, hu, hh⟩ := headE_ok b (hE.bind (x := x) hk) he
      exact ⟨u, by rw [fevalA, hw]; exact hu, hh⟩
    · cases he
  case IsConstructor a c =>
    split at he
    · next d hd =>
      cases he
      obtain ⟨_, hw, θ, xs, rfl⟩ := headE_ok a hE hd
      exact ⟨_, by rw [fevalA, hw], rfl⟩
    · cases he
  case IfExpr c a b =>
    split at he
    · next hc =>
      obtain ⟨_, hw, rfl⟩ := headE_ok c hE hc
      obtain ⟨u, hu, hh⟩ := headE_ok a hE he
      exact ⟨u, by rw [fevalA, feval_boolA, hw]; simpa using hu, hh⟩
    · next hc =>
      obtain ⟨_, hw, rfl⟩ := headE_ok c hE hc
      obtain ⟨u, hu, hh⟩ := headE_ok b hE he
      exact ⟨u, by rw [fevalA, feval_boolA, hw]; simpa using hu, hh⟩
    · cases he
  case Not a =>
    split at he
    · next b hb =>
      cases he
      obtain ⟨_, hw, rfl⟩ := headE_ok a hE hb
      exact ⟨_, by rw [fevalA, feval_boolA, hw], rfl⟩
    · cases he
  case Implies a b =>
    split at he
    · next ha =>
      cases he
      obtain ⟨_, hw, rfl⟩ := headE_ok a hE ha
      exact ⟨_, by rw [fevalA, feval_boolA, hw]; simp, rfl⟩
    · next ha =>
      obtain ⟨_, hw, rfl⟩ := headE_ok a hE ha
      split at he
      · next c hc =>
        cases he
        obtain ⟨_, hu, rfl⟩ := headE_ok b hE hc
        exact ⟨_, by rw [fevalA, feval_boolA, hw]; simp [feval_boolA, hu], rfl⟩
      · cases he
    · cases he
  case And es =>
    obtain ⟨v, hv, hh⟩ := headAnd_ok es hE he
    exact ⟨v, by rw [fevalA]; exact hv, hh⟩
  case Or es =>
    obtain ⟨v, hv, hh⟩ := headOr_ok es hE he
    exact ⟨v, by rw [fevalA]; exact hv, hh⟩
/-- `headE_ok` of a conjunction. -/
theorem headAnd_ok : ∀ (es : List Expr) {Γ : List (Id × HeadVal)} {env : Env} {h : HeadVal}, HeadsOf Γ env →
    headAnd Γ es = some h → ∃ v, feval_andA A G O P n env es = .Ok v ∧ h.Is v
  | [], _, _, _, _, he => by cases he; exact ⟨_, by rw [feval_andA], rfl⟩
  | e :: es, _, _, _, hE, he => by
    simp only [headAnd] at he
    split at he
    · next hc =>
      obtain ⟨_, hw, rfl⟩ := headE_ok e hE hc
      obtain ⟨u, hu, hh⟩ := headAnd_ok es hE he
      exact ⟨u, by rw [feval_andA, feval_boolA, hw]; simpa using hu, hh⟩
    · next hc =>
      cases he
      obtain ⟨_, hw, rfl⟩ := headE_ok e hE hc
      exact ⟨_, by rw [feval_andA, feval_boolA, hw]; simp, rfl⟩
    · cases he
/-- `headE_ok` of a disjunction. -/
theorem headOr_ok : ∀ (es : List Expr) {Γ : List (Id × HeadVal)} {env : Env} {h : HeadVal}, HeadsOf Γ env →
    headOr Γ es = some h → ∃ v, feval_orA A G O P n env es = .Ok v ∧ h.Is v
  | [], _, _, _, _, he => by cases he; exact ⟨_, by rw [feval_orA], rfl⟩
  | e :: es, _, _, _, hE, he => by
    simp only [headOr] at he
    split at he
    · next hc =>
      cases he
      obtain ⟨_, hw, rfl⟩ := headE_ok e hE hc
      exact ⟨_, by rw [feval_orA, feval_boolA, hw]; simp, rfl⟩
    · next hc =>
      obtain ⟨_, hw, rfl⟩ := headE_ok e hE hc
      obtain ⟨u, hu, hh⟩ := headOr_ok es hE he
      exact ⟨u, by rw [feval_orA, feval_boolA, hw]; simpa using hu, hh⟩
    · cases he
end

end

end Inox.Joined
