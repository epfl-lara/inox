/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Quant

/-!
# Steps of the rule `merge`

A quantifier over the parameters of a quantifier is the quantifier over the parameters of both:
Inox's simplifier makes `forall (ps qs) b` of `forall ps (forall qs b)` (`mergeCheck`). This is
`Quant.qext`, where the inner quantifier holds where `b` holds for all values of `qs`, and fails
where `b` fails for some. The parameters of `ps` after the first and those of `qs` are of simple
types, those of `ps` after the first have values, and the names of `qs` aren't those of `ps`. The
body is of any form: it holds or fails alike in environments whose variables have the same values,
in whatever order (`Quant.envInv`).
-/

namespace Inox.Steps.Merge

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant

/-- `merge`: the quantifier over `x :: xr` of the quantifier over `qs` of `b` is the quantifier
over `x :: xr ++ qs` of `b`. -/
def mergeCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall (.Param x T :: xr) (.Forall qs b) =>
    exprEq 1000 (.Forall (.Param x T :: (xr ++ qs)) b) t' && simplePs xr && inhab xr &&
      simplePs qs && (param_ids (.Param x T :: xr)).all (fun y => !(param_ids qs).contains y)
  | _ => false

theorem mergeCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {Fs : List Fact}
    {t t' : Expr} (h : mergeCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold mergeCheck at h
  split at h
  · next x T xr qs b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨he, hxr⟩, hin⟩, hqs⟩, hd⟩ := h
    rw [← exprEq_eq _ _ _ he]
    exact qext hO hTW hxr hin hqs (all_not_contains hd) (envInv b)
      (fun _ _ hS ws hws => by
        rw [Inox.FMono.ftruth_forall] at hS
        exact (Inox.FLocal.asmC_true_iff hO).1 hS ws
          (fun _ => (params_have_types_ext hO qs hqs _ _ ws).trans hws))
      (fun _ _ hS => by
        rw [Inox.FMono.ftruth_forall] at hS
        obtain ⟨ws, -, hws, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hS
        exact ⟨ws, (params_have_types_ext hO qs hqs _ _ ws).trans hws, m, hm⟩) ht
  · cases h

end Inox.Steps.Merge
