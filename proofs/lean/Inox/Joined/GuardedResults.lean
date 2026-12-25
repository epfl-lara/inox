/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Joined.Read
public import Inox.Joined.TypedEval
public import Inox.Joined.GuardedBodies
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The results of closures that check the refinements of their results

The results of a closure whose body is `guardWrap` are of the type of the result, refinement included,
at all arguments where it has one (`resultsRefined_guardWrap`): where its results are of the base of the
type of the result and that base has no refinements or invariants (`argTyOk`), whatever the refinements
or the invariants of the types of the arguments.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {O : Oracle}

/-- **The results of a closure whose body checks the refinement of its result are of the type of its
result** at all arguments of the types of its parameters without their refinements, where its results
are of the base of the type of the result, and that base has no refinements or invariants. -/
theorem resultsRefined_guardWrap (hO : O.Sound) (hTW : O.Answered) {R : InputRead} {T B : Ty}
    {cps : List Param} {ps qs : List Id} {y y0 : Id} {b p : Expr} (hT : isArrow T = true)
    (hres : fnResultTy T = .RefinementType y B p) (hcq : param_ids cps = qs) (hq : qs.Nodup)
    (hps : ps.length = qs.length) (hxs : (refParams T).length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ refParams T, x ∉ qs) (hy0 : y0 ∉ qs)
    (hy0x : y0 ∉ refParams T)
    (hfv : ∀ z, occurs_free z p = true → z = y ∨ z ∈ refParams T)
    (hB : argTyOk R.ctors R.sorts B = true)
    (hv : FunTyped O R T (.ClosureV cps (guardWrap ps qs (refParams T) y y0 b p) (.Env [] []))) :
    ResultsRefined O R T (.ClosureV cps (guardWrap ps qs (refParams T) y y0 b p) (.Env [] [])) := by
  -- the refinement holds of a result, in the environment of the arguments
  have key : ∀ vs n r, apply O R.program true n
      (.ClosureV cps (guardWrap ps qs (refParams T) y y0 b p) (.Env [] [])) vs = .Ok r →
      (refParams T).length = vs.length ∧
      O.holds R.program (.Env [] (.Binding y r :: bindsOf (refParams T) vs)) p = true := by
    intro vs n r hr
    rw [apply] at hr
    split at hr
    · cases hr
    split at hr <;> try cases hr
    next bs hbs =>
    obtain ⟨rfl, hl⟩ := bind_all_bindsOf hbs
    rw [hcq] at hl
    rw [append_env_eq', hcq] at hr
    obtain ⟨-, hp⟩ := (eval_guardWrap hq hl hps hxs hpq hxq hy0 hy0x).1 hr
    simp only [List.cons_append, List.append_nil] at hp
    rw [Inox.Local.eval_local (agree_bindsOf (l2 := []) _ hfv (hxs.trans hl))] at hp
    simp only [List.append_nil] at hp
    exact ⟨hxs.trans hl, hTW.holds_of_eval_true hO hp⟩
  intro xs hxs n r hr
  obtain ⟨Ts, U, rfl⟩ | ⟨qs', U, rfl⟩ : (∃ Ts U, T = .FunctionType Ts U) ∨ (∃ qs U, T = .PiType qs U) := by
    cases T <;> simp_all [isArrow]
  ·
    obtain ⟨h1, -⟩ := (hv.2.2 xs hxs).answer hTW n r hr
    simp only [fnResultTy] at hres
    subst hres
    obtain ⟨-, hh⟩ := key xs n r hr
    simp only [refParams, bindsOf] at hh
    show O.has_type R.program (.Env [] []) r (.RefinementType y B p) = true
    exact hTW.up_has_type hO (fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨hqa _ (has_type_arg hO hTW (ofTy_of_base B h1) hB), hqa _ hh⟩)
  ·
    obtain ⟨h1, -⟩ := (hv.2.2 xs hxs).answer hTW n r hr
    simp only [fnResultTy] at hres
    subst hres
    intro bs hbs
    obtain ⟨rfl, -⟩ := bind_all_bindsOf hbs
    obtain ⟨-, hh⟩ := key xs n r hr
    simp only [refParams] at hh
    rw [append_env_eq', List.append_nil]
    exact hTW.up_has_type hO (fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨hqa _ (has_type_arg hO hTW (ofTy_of_base B h1) hB), hqa _ hh⟩)

end

end Inox.Joined
