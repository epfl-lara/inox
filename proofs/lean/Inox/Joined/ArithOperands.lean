/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StepIn
import all Inox.FEval
import all Inox.Semantics

/-! # Steps of terms over any operands

The rules of arithmetic ask for the types of the variables that they simplify: `x + 0` is `x` where
`x` is an integer, a real or a bit vector in range. A step of a term whose operands are other terms,
such as calls, is one of the term with variables of their types in the places of these operands
(`Inox.Joined.StepCtx.operandStep`): arithmetic evaluates all operands first, and the variables have
their values.

* `operands` are the operands of the arithmetic of a term that aren't arithmetic themselves,
* `absOp` is the term with a variable in the place of one of them,
* `leads` says that a term evaluates an operand before anything else that has no value, so that the
  term has no value for the reason that the operand has none (`leads_eval`).
-/

public section

namespace Inox.Joined.ArithOperands

open Inox.Semantics Inox.Lowered

/-- The operands of the operation of arithmetic `e`, and the operation. -/
def arith : Expr → Option ((Expr → Expr → Expr) × Expr × Expr)
  | .Plus a b => some (.Plus, a, b)
  | .Minus a b => some (.Minus, a, b)
  | .Times a b => some (.Times, a, b)
  | .Division a b => some (.Division, a, b)
  | .Remainder a b => some (.Remainder, a, b)
  | .Modulo a b => some (.Modulo, a, b)
  | .LessThan a b => some (.LessThan, a, b)
  | .GreaterThan a b => some (.GreaterThan, a, b)
  | .LessEquals a b => some (.LessEquals, a, b)
  | .GreaterEquals a b => some (.GreaterEquals, a, b)
  | .Equals a b => some (.Equals, a, b)
  | _ => none

/-- Whether `e` is a literal of arithmetic or a variable. -/
def simple : Expr → Bool
  | .Variable _ | .IntegerLiteral _ | .FractionLiteral _ _ | .BVLiteral _ _ _ => true
  | _ => false

/-- The operands of the arithmetic of `e`, at most `n` deep, that are neither literals nor variables. -/
def operands : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match arith e, e with
    | some (_, a, b), _ => operands n a ++ operands n b
    | none, .UMinus a | none, .Not a => operands n a
    | none, e => if simple e then [] else [e]

/-- The operands of the arithmetic of `e` (`operands`), each once. -/
def distinct (e : Expr) : List Expr :=
  (operands 1000 e).foldl (fun l a => if l.any (exprEq 1000 a) then l else l ++ [a]) []

/-- `e` with the variable `z` in the places of the operand `a` of its arithmetic. -/
def absOp (z : Id) (a : Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => if exprEq 1000 a e then .Variable z else match arith e, e with
    | some (op, x, y), _ => op (absOp z a n x) (absOp z a n y)
    | none, .UMinus x => .UMinus (absOp z a n x)
    | none, .Not x => .Not (absOp z a n x)
    | none, e => e

/-- Whether `e` is a literal that has a value or a variable that `b` has. -/
def known (b : Id → Bool) : Expr → Bool
  | .Variable z => b z
  | .FractionLiteral _ d => d != 0
  | .IntegerLiteral _ | .BVLiteral _ _ _ => true
  | _ => false

/-- Whether `e` evaluates `a` before any other term than literals and the variables that `b` has. -/
def leads (b : Id → Bool) (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 a e || match arith e, e with
    | some (_, x, y), _ => leads b a n x || known b x && leads b a n y
    | none, .UMinus x | none, .Not x => leads b a n x
    | none, _ => false

/-- A variable that isn't one of `Γ`. -/
def newVar (Γ : List (Id × Ty)) : Id :=
  ((List.range (Γ.length + 1)).map fun i => s!"operand{i}").find?
    (fun x => (ibVarTy Γ x).isNone) |>.getD "operand"

variable {O : Oracle} {P : Program}

/-- A term that evaluates `a` first has no value where `a` has none, for the same reason. -/
theorem leads_eval {m : Int} {env : Env} {b : Id → Bool}
    (hb : ∀ z, b z = true → ∃ v, lookup_var (env_vars env) z = .Ok v) {a : Expr} :
    ∀ (n : Nat) (e : Expr), leads b a n e = true →
      (eval O P true m env a = .Stuck → eval O P true m env e = .Stuck) ∧
      (eval O P true m env a = .OutOfFuel → eval O P true m env e = .OutOfFuel)
  | 0, _, h => by simp [leads] at h
  | n + 1, e, h => by
    rw [leads.eq_def] at h
    simp only [Bool.or_eq_true (exprEq _ _ _)] at h
    rcases h with h | h
    · obtain rfl := exprEq_eq _ _ _ h
      exact ⟨id, id⟩
    have bin : ∀ {x y : Expr}, (leads b a n x || known b x && leads b a n y) = true →
        (eval O P true m env a = .Stuck → eval O P true m env x = .Stuck ∨
          (∃ v, eval O P true m env x = .Ok v) ∧ eval O P true m env y = .Stuck) ∧
        (eval O P true m env a = .OutOfFuel → eval O P true m env x = .OutOfFuel ∨
          (∃ v, eval O P true m env x = .Ok v) ∧ eval O P true m env y = .OutOfFuel) := by
      intro x y h
      rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hv, h⟩
      · have := leads_eval (m := m) hb n x h
        exact ⟨fun h => .inl (this.1 h), fun h => .inl (this.2 h)⟩
      · have := leads_eval (m := m) hb n y h
        have hv : ∃ v, eval O P true m env x = .Ok v := by
          unfold known at hv
          split at hv
          · next z =>
            obtain ⟨v, hv⟩ := hb z hv
            exact ⟨v, by rw [eval]; exact hv⟩
          · rw [bne_iff_ne] at hv
            rw [eval, real, dite_eq_right hv]
            exact ⟨_, rfl⟩
          · exact ⟨_, by rw [eval]⟩
          · exact ⟨_, by rw [eval]⟩
          · cases hv
        exact ⟨fun h => .inr ⟨hv, this.1 h⟩, fun h => .inr ⟨hv, this.2 h⟩⟩
    cases e <;> simp only [arith, Bool.false_eq_true] at h
    case UMinus x =>
      have := leads_eval (m := m) hb n x h
      exact ⟨fun h => by rw [eval, this.1 h], fun h => by rw [eval, this.2 h]⟩
    case Not x =>
      have := leads_eval (m := m) hb n x h
      exact ⟨fun h => by rw [eval, eval_bool, this.1 h], fun h => by rw [eval, eval_bool, this.2 h]⟩
    all_goals
      have hx := bin h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases hx.1 h with h | ⟨⟨v, hv⟩, h⟩ <;> simp only [eval, *]
      · rcases hx.2 h with h | ⟨⟨v, hv⟩, h⟩ <;> simp only [eval, *]

end Inox.Joined.ArithOperands
