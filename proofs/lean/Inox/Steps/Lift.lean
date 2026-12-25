/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `lift`

The assumption of the caller of an application is one of the application: Inox's simplifier
makes `assume p (@ f args)` of `(@ (assume p f) args)` (`lift`). Both evaluate `p`, then, where it
holds, `f` and the arguments, so the step keeps the result.
-/

namespace Inox.Steps.Lift

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `lift`: the application of an assumption of `p` on `f` is the assumption of `p` on the
application of `f`. -/
def lift (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Application (.Assume p f) args => exprEq 1000 (.Assume p (.Application f args)) t'
  | _ => false

theorem lift_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : lift Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold lift at h
  split at h
  · next p f args =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA] at hv ⊢
    cases hb : feval_boolA As noGraph O P fuel env p with
    | Ok b => cases b <;> simp_all
    | Stuck => simp_all
    | OutOfFuel => simp_all
  · cases h

end Inox.Steps.Lift
