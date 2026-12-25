/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `beta`

The checks of the steps of `beta` that `Closures.lean` doesn't take, each with the lemma that the
step refines its subterm.

- The application of a lambda of one parameter to an argument is the let of the parameter to the
  argument (`betaLet`), whatever the argument and the body. Both evaluate the argument, then the
  body where the parameter is its value: the application with one unit of fuel less, which the
  let has at least.
-/

namespace Inox.Steps.Beta

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `beta`: the application of a lambda of one parameter is the let of the parameter to the
argument. -/
def betaLet (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Application (.Lambda [.Param x _] b) [a] => exprEq 1000 (.Let x a b) t'
  | _ => false

theorem betaLet_refines {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound)
    (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {t t' : Expr} (h : betaLet Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold betaLet at h
  split at h
  · next x T b a =>
    rw [← exprEq_eq _ _ _ h]
    cases env with
    | Env tys vars =>
    cases ha : fevalA As noGraph O P fuel (Env.Env tys vars) a with
    | Ok va =>
      simp only [fevalA, feval_listA, ha, capture, fapplyA_closure] at hv
      by_cases hf : fuel ≤ 0
      · simp [hf] at hv
      · simp only [hf, dite_false, param_ids, bind_all, append_env] at hv
        -- The lambda captures the variables free in it, which the body reads but the parameter.
        have hcap : Inox.Local.Agree (.Lambda [.Param x T] b)
            (sort_bindings (trim_vars (.Lambda [.Param x T] b) [] vars)) vars :=
          Inox.Local.agree_capture _ tys vars
        rw [(Inox.FLocal.flocal_all hA _).1 b (Nat.lt_succ_self _) (fuel - 1) tys _ _
          (hcap.bind x va fun z hz hne => by
            simp [occurs_free, occurs_free_params, param_ids, mem_id, hz, hne])] at hv
        have hm := (Inox.FMono.feval_mono_all (A := As) (G := noGraph) hO
          (show fuel - 1 ≤ fuel by omega) b
          (Env.Env tys (append_env [Binding.Binding x va] vars))).ok (by simpa [append_env] using hv)
        simpa [fevalA, ha, env_bind, append_env] using hm
    | Stuck => simp [fevalA, feval_listA, ha] at hv
    | OutOfFuel => simp [fevalA, feval_listA, ha] at hv
  · cases h

end Inox.Steps.Beta
