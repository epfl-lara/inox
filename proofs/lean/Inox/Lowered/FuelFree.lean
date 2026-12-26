/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.Typing
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Expressions whose value does not depend on the fuel

An expression of `fuelFree` calls no function, applies no closure, builds no datatype and only
compares values one of which is of `scalarOut`: it reads variables and literals of integers and
Booleans, through arithmetic, comparisons, Boolean connectives, conditionals and assumptions.
Its value is then the same at any fuel (`fevalA_fuelFree`). The lowering of an assumption of a
lemma's call uses it: the call's arguments are only known to evaluate at the fuel at which the
input's assumption holds, which may exceed the fuel of the input's evaluation.
-/

namespace Inox.FMono

open Inox.Semantics Inox.Typing

/-- The expressions whose value is the same at any fuel. -/
def fuelFree : Expr → Bool
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .Implies a b | .Assume a b => fuelFree a && fuelFree b
  | .UMinus a | .Not a => fuelFree a
  | .IfExpr c a b => fuelFree c && fuelFree a && fuelFree b
  | .Equals a b => fuelFree a && fuelFree b && (scalarOut a || scalarOut b)
  | _ => false

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- An expression of `scalarOut` evaluates to a value of `ScalarV`. -/
theorem fevalA_scalarOut {env : Env} {fuel : Int} {e : Expr} (h : scalarOut e = true)
    {w : Value} (hw : fevalA A G O P fuel env e = .Ok w) : ScalarV w := by
  cases e <;> (simp [scalarOut] at h)
  all_goals
    simp only [fevalA, feval_boolA] at hw
    revert hw
    repeat' split
    all_goals (try simp only [arith_plus, arith_minus, arith_times, real, bv])
    all_goals (repeat' split)
    all_goals first
      | (intro hw; injection hw with hw; subst hw; trivial)
      | (intro hw; cases hw)

/-- The equality of values one of which is of `ScalarV` does not depend on the fuel. -/
theorem value_eq_scalar_fuel (hO : O.Sound) {n m : Int} {a b : Value}
    (h : ScalarV a ∨ ScalarV b) : O.value_eq P n a b = O.value_eq P m a b := by
  rw [hO.value_eq, hO.value_eq]
  cases a <;> cases b <;> simp_all [ScalarV]

set_option linter.unusedSimpArgs false in
/-- An expression of `fuelFree` evaluates alike at any fuel. -/
theorem fevalA_fuelFree (hO : O.Sound) {A' : Asm} {env : Env} (n m : Int) :
    ∀ {e : Expr}, fuelFree e = true → fevalA A G O P n env e = fevalA A' G O P m env e
  | .Variable _, _ | .IntegerLiteral _, _ | .BooleanLiteral _, _ => by simp only [fevalA]
  | .Plus a b, h | .Minus a b, h | .Times a b, h | .Division a b, h | .Remainder a b, h
  | .Modulo a b, h | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h
  | .GreaterEquals a b, h | .Implies a b, h | .Assume a b, h => by
    simp only [fuelFree, Bool.and_eq_true] at h
    simp only [fevalA, feval_boolA, feval_intA, fevalA_fuelFree (A' := A') hO n m h.1,
      fevalA_fuelFree (A' := A') hO n m h.2]
  | .UMinus a, h | .Not a, h => by
    simp only [fuelFree] at h
    simp only [fevalA, feval_boolA, feval_intA, fevalA_fuelFree (A' := A') hO n m h]
  | .IfExpr c a b, h => by
    simp only [fuelFree, Bool.and_eq_true] at h
    simp only [fevalA, feval_boolA, fevalA_fuelFree (A' := A') hO n m h.1.1, fevalA_fuelFree (A' := A') hO n m h.1.2,
      fevalA_fuelFree (A' := A') hO n m h.2]
  | .Equals a b, h => by
    simp only [fuelFree, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    simp only [fevalA, fevalA_fuelFree (A' := A') hO n m ha, fevalA_fuelFree (A' := A') hO n m hb]
    cases hva : fevalA A' G O P m env a with
    | Ok wa =>
      cases hvb : fevalA A' G O P m env b with
      | Ok wb =>
        simp only
        rw [value_eq_scalar_fuel hO (m := m) (by
          rcases hs with hs | hs
          · exact .inl (fevalA_scalarOut hs hva)
          · exact .inr (fevalA_scalarOut hs hvb))]
      | _ => rfl
    | _ => rfl

/-- Expressions of `fuelFree` evaluate alike at any fuel, with any assignment. -/
theorem feval_listA_fuelFree (hO : O.Sound) {A' : Asm} {env : Env} (n m : Int) :
    ∀ {es : List Expr}, (∀ e ∈ es, fuelFree e = true) →
      feval_listA A G O P n env es = feval_listA A' G O P m env es
  | [], _ => by simp only [feval_listA]
  | e :: es, h => by
    simp only [feval_listA, fevalA_fuelFree (A' := A') hO n m (h e (.head _)),
      feval_listA_fuelFree (A' := A') hO n m fun x hx => h x (.tail _ hx)]

/-- A tuple of expressions of `fuelFree` evaluates alike at any fuel, with any assignment. -/
theorem fevalA_tuple_fuelFree (hO : O.Sound) {A' : Asm} {env : Env} (n m : Int) {es : List Expr}
    (h : ∀ e ∈ es, fuelFree e = true) :
    fevalA A G O P n env (.Tuple es) = fevalA A' G O P m env (.Tuple es) := by
  simp only [fevalA, feval_listA_fuelFree (A' := A') hO n m h]

end Inox.FMono
