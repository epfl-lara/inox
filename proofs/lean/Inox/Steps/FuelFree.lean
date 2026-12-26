/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.Semantics

@[expose] public section

/-!
# Propositions whose value doesn't depend on the fuel

The path of Inox's simplifier keeps its conditions in the bodies of lambdas. A closure is applied
with any fuel, so a condition that holds where the lambda is built holds where its body is
evaluated only if its value doesn't depend on the fuel. `fuelFree` is a fragment of such
propositions: variables, integer and Boolean literals, the connectives, conditionals,
arithmetic and comparisons, constructor tests, and equalities with an integer or Boolean literal.
-/

namespace Inox.Steps.FuelFree

open Inox.Semantics

/-- An integer or Boolean literal. -/
def isLit : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | _ => false

/-- Whether the value of `e` doesn't depend on the fuel, `n` deep. -/
def fuelFree : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
    | .Not a | .IsConstructor a _ => fuelFree n a
    | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
    | .GreaterEquals a b | .Implies a b => fuelFree n a && fuelFree n b
    | .Equals a b => (isLit a || isLit b) && fuelFree n a && fuelFree n b
    | .IfExpr c a b => fuelFree n c && fuelFree n a && fuelFree n b
    | .And es | .Or es => es.all (fuelFree n)
    | _ => false

section
variable {O : Oracle} {qa : Question → Bool} {P : Program}

theorem value_eq_lit (hO : O.Sound) {a b : Value} (h : (∃ i, a = .IntV i) ∨ (∃ i, a = .BoolV i) ∨
    (∃ i, b = .IntV i) ∨ (∃ i, b = .BoolV i)) (m m' : Int) :
    O.value_eq P m a b = O.value_eq P m' a b := by
  rw [hO.value_eq, hO.value_eq]
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl

theorem isLit_val {e : Expr} (h : isLit e = true) (m : Int) (env : Env) :
    (∃ i, eval_with O qa P true m env e = .Ok (.IntV i)) ∨
      (∃ i, eval_with O qa P true m env e = .Ok (.BoolV i)) := by
  cases e <;> simp [isLit] at h
  · exact .inl ⟨_, by rw [eval_with]⟩
  · exact .inr ⟨_, by rw [eval_with]⟩

theorem fuelFree_eval (hO : O.Sound) : ∀ (n : Nat) (e : Expr), fuelFree n e = true →
    ∀ (env : Env) (m m' : Int), eval_with O qa P true m env e = eval_with O qa P true m' env e
  | 0, _, h, _, _, _ => by simp [fuelFree] at h
  | n + 1, e, h, env, m, m' => by
    have ih := fun e h => fuelFree_eval hO n e h env m m'
    have hb : ∀ e, fuelFree n e = true →
        eval_bool_with O qa P true m env e = eval_bool_with O qa P true m' env e := by
      intro e he; rw [eval_bool_with, eval_bool_with, ih e he]
    have hand : ∀ es : List Expr, (∀ e ∈ es, fuelFree n e = true) →
        eval_and_with O qa P true m env es = eval_and_with O qa P true m' env es ∧
        eval_or_with O qa P true m env es = eval_or_with O qa P true m' env es := by
      intro es
      induction es with
      | nil => intro _; rw [eval_and_with, eval_and_with, eval_or_with, eval_or_with]; exact ⟨rfl, rfl⟩
      | cons a es iha =>
        intro hes
        have h1 := hb a (hes a List.mem_cons_self)
        obtain ⟨h2, h3⟩ := iha fun e he => hes e (List.mem_cons_of_mem _ he)
        rw [eval_and_with, eval_and_with, eval_or_with, eval_or_with, h1, h2, h3]
        exact ⟨rfl, rfl⟩
    unfold fuelFree at h
    cases e
    case Variable _ | IntegerLiteral _ | BooleanLiteral _ =>
      rw [eval_with, eval_with]
    case Not a =>
      rw [eval_with, eval_with, hb a h]
    case IsConstructor a _ =>
      rw [eval_with, eval_with, ih a h]
    case Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
       | GreaterEquals a b =>
      simp only [Bool.and_eq_true] at h
      rw [eval_with, eval_with, ih a h.1, ih b h.2]
    case Implies a b =>
      simp only [Bool.and_eq_true] at h
      rw [eval_with, eval_with, hb a h.1, hb b h.2]
    case IfExpr c a b =>
      simp only [Bool.and_eq_true] at h
      rw [eval_with, eval_with, hb c h.1.1, ih a h.1.2, ih b h.2]
    case Equals a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hl, ha⟩, hb'⟩ := h
      rw [eval_with, eval_with, ih a ha, ih b hb']
      cases hva : eval_with O qa P true m' env a with
      | Ok va =>
        cases hvb : eval_with O qa P true m' env b with
        | Ok vb =>
          simp only []
          rw [value_eq_lit hO (a := va) (b := vb) ?_ m m']
          rcases hl with hl | hl
          · rcases isLit_val (O := O) (qa := qa) (P := P) hl m' env with ⟨i, hi⟩ | ⟨i, hi⟩
            · rw [hva] at hi; cases hi; exact .inl ⟨i, rfl⟩
            · rw [hva] at hi; cases hi; exact .inr (.inl ⟨i, rfl⟩)
          · rcases isLit_val (O := O) (qa := qa) (P := P) hl m' env with ⟨i, hi⟩ | ⟨i, hi⟩
            · rw [hvb] at hi; cases hi; exact .inr (.inr (.inl ⟨i, rfl⟩))
            · rw [hvb] at hi; cases hi; exact .inr (.inr (.inr ⟨i, rfl⟩))
        | Stuck => rfl
        | OutOfFuel => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    case And es =>
      simp only [List.all_eq_true] at h
      rw [eval_with, eval_with]; exact (hand es h).1
    case Or es =>
      simp only [List.all_eq_true] at h
      rw [eval_with, eval_with]; exact (hand es h).2
    all_goals simp at h

end

end Inox.Steps.FuelFree
