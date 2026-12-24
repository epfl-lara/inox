/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps of `logic` that substitute nested lets

`FormulaSimplifier` unfolds a call into the lets of its parameters around the body, and records
the step from those lets to the body where the parameters are the arguments (`fi.inlined`).
`Simplified.unlet` substitutes the value of a let into a body without binders, so it takes the
step of one parameter only: the body of the outer let of several is a let. `unletIn` substitutes
the inner lets first.
-/

namespace Inox.Steps.Lets

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `e` where the value of each of the lets at its top is substituted into its body, from the
inside out, `n` deep, or nothing where a substitution fails. -/
def unletIn : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, .Let x v b => (unletIn n b).bind (subst x v 1000)
  | _ + 1, e => some e

/-- `logic`: lets whose values are substituted into their body. -/
def unletAll (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Let _ _ _ => (unletIn 100 t).any (exprEq 1000 · t')
  | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem unletIn_eval : ∀ (n : Nat) (t t' : Expr), unletIn n t = some t' →
    ∀ (fuel : Int) (env : Env) (r : Value), fevalA As noGraph O P fuel env t = .Ok r →
      fevalA As noGraph O P fuel env t' = .Ok r
  | 0, _, _, h => by cases h
  | n + 1, t, t', h => by
    intro fuel env r hr
    cases t
    case Let x v b =>
      simp only [unletIn] at h
      cases hb : unletIn n b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb, Option.bind_some] at h
        simp only [fevalA] at hr
        split at hr
        · next vv hv =>
          rw [← subst_eval hv 1000 b' t' h]
          exact unletIn_eval n b b' hb fuel _ r hr
        · cases hr
        · cases hr
    all_goals (simp only [unletIn, Option.some.injEq] at h; subst h; exact hr)

theorem unletAll_refines {Fs : List Fact} {t t' : Expr} (h : unletAll Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env r _ hr
  unfold unletAll at h
  split at h
  · next x v b =>
    cases hu : unletIn 100 (.Let x v b) with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      simp only [Option.any_some] at h
      rw [← exprEq_eq _ _ _ h]
      exact unletIn_eval 100 _ u hu fuel env r hr
  · cases h

end

end Inox.Steps.Lets
