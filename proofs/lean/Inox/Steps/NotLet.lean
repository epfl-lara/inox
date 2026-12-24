/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Negations of lets

`ExprOps.negate` pushes a negation into the body of a let: `!(let x = v in b)` becomes
`let x = v in negate(b)`. `Simplified.logicCheck` reads a let as an atom, so it doesn't relate the
two. `notLet` takes the step where the negation of the body becomes the new body by
`logicCheck`, through nested lets.
-/

namespace Inox.Steps.NotLet

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The negation of lets `t` is the lets of the same values `t'` whose body `logicCheck` accepts
for the negation of the body, `n` deep. -/
def notLet : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, t, t' =>
    match t, t' with
    | .Not (.Let x v b), .Let y v' b' =>
      x == y && exprEq 1000 v v' && (notLet n (.Not b) b' || logicCheck [] (.Not b) b')
    | _, _ => false

/-- `logic`: a negation of lets is the lets of the negation of their body. -/
def notLetCheck (_ : List Fact) (t t' : Expr) : Bool := notLet 100 t t'

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem not_let_eval {fuel : Int} {env : Env} {x : Id} {v b : Expr} {va : Value}
    (hva : fevalA As noGraph O P fuel env v = .Ok va) :
    fevalA As noGraph O P fuel env (.Not (.Let x v b)) =
      fevalA As noGraph O P fuel (env_bind env x va) (.Not b) := by
  simp [fevalA, feval_boolA, hva]

theorem notLet_eval : ∀ (n : Nat) (t t' : Expr), notLet n t t' = true →
    ∀ (fuel : Int) (env : Env) (r : Value), fevalA As noGraph O P fuel env t = .Ok r →
      fevalA As noGraph O P fuel env t' = .Ok r
  | 0, _, _, h => by simp [notLet] at h
  | n + 1, t, t', h => by
    intro fuel env r hr
    simp only [notLet] at h
    split at h
    · next x v b y v' b' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hv⟩, h⟩ := h
      rw [← exprEq_eq _ _ _ hv]
      cases hva : fevalA As noGraph O P fuel env v with
      | Ok va =>
        rw [not_let_eval hva] at hr
        have hb : fevalA As noGraph O P fuel (env_bind env x va) b' = .Ok r := by
          rcases h with h | h
          · exact notLet_eval n _ _ h fuel _ r hr
          · exact logicCheck_refines (Gs := []) h fuel _ r (by simp) hr
        simp only [fevalA, hva]
        exact hb
      | Stuck => simp [fevalA, feval_boolA, hva] at hr
      | OutOfFuel => simp [fevalA, feval_boolA, hva] at hr
    · cases h

theorem notLetCheck_refines {Fs : List Fact} {t t' : Expr} (h : notLetCheck Fs t t' = true) :
    Refines (A := As) O P Fs t t' :=
  fun fuel env r _ hr => notLet_eval 100 t t' h fuel env r hr

end

end Inox.Steps.NotLet
