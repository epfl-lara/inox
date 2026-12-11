/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified

/-!
# Steps of the rule `logic`

The checks of the steps of `logic` that `Simplified.ruleCheck` doesn't take, each with the lemma
that the step refines its subterm.

- A conditional whose condition is a literal is the branch that the literal selects (`litIte`).
  The encoder of bags makes `(ite false Leaf b)` of a bag literal, where no earlier element has the
  key of the element, and Inox's simplifier takes the branch.
- A let is its renaming (`letSubst`): the lets of one value whose bodies are the same once their
  variables are that value. Inox renames the variable of a let that comes out of an application.
- An assumption of `true` is its body (`trueAssume`). Inox's simplifier drops it once the
  assumption is decided, as in `assume (not (= 2.0 0.0)) e`.
-/

namespace Inox.Steps.Logic

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `logic` on a conditional whose condition is a literal: the branch that it selects. -/
def litIte (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .IfExpr (.BooleanLiteral c) a b => exprEq 1000 (if c then a else b) t'
  | _ => false

theorem litIte_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : litIte Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold litIte at h
  split at h
  · next c a b =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA, feval_boolA] at hv
    cases c <;> simpa using hv
  · cases h

/-- `logic` on an assumption of `true`: its body. -/
def trueAssume (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Assume (.BooleanLiteral true) b => exprEq 1000 b t'
  | _ => false

theorem trueAssume_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : trueAssume Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold trueAssume at h
  split at h
  · next b =>
    rw [← exprEq_eq _ _ _ h]
    simpa [fevalA, feval_boolA] using hv
  · cases h

/-- `logic` on a let: a let of the same value whose body is the same once the variables are the
value. -/
def letSubst (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Let x a b, .Let y a' b' =>
    exprEq 1000 a a' &&
      match Simplified.subst x a 1000 b, Simplified.subst y a 1000 b' with
      | some c, some c' => exprEq 1000 c c'
      | _, _ => false
  | _, _ => false

theorem letSubst_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : letSubst Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold letSubst at h
  split at h
  · next x a b y a' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hc⟩ := h
    rw [← exprEq_eq _ _ _ ha]
    split at hc
    · next c c' hbc hbc' =>
      rw [← exprEq_eq _ _ _ hc] at hbc'
      simp only [fevalA] at hv ⊢
      cases hva : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Ok va =>
        simp only [hva] at hv ⊢
        rw [subst_eval hva 1000 b c hbc] at hv
        rw [subst_eval hva 1000 b' c hbc']
        exact hv
      | Stuck => simp [hva] at hv
      | OutOfFuel => simp [hva] at hv
    · cases hc
  · cases h

end Inox.Steps.Logic
