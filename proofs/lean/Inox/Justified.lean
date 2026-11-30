/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Skolem
import Inox.Extend

/-!
# Facts justified by the tags of their clauses

Each clause of a template has a tag: the case of the template generator that made it and its role
in that case (`ClauseTag`). A fact that the check doesn't cover holds, given the facts before it,
in the models of `TrustedFacts`, by a lemma of its tag.

This file starts with the counterexamples of quantifiers: a model can always interpret a fresh
symbol `c` as a counterexample of a quantifier `(forall ((x T)) F)` (`skolem_extends`), so that
the instance of the body at `c` holds only if the quantifier does, which the instances of the
quantifier where it holds rely on.
-/

namespace Inox.Justified

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Skolem

/-- A model extends to one that only reinterprets the fresh constant `c`, which the quantifier
`Q` doesn't mention, as a counterexample of `Q`: the instance `ψ` of `Q` at `c` is true in it only
if `Q` is. -/
theorem skolem_extends {M : SmtModel} (hwf : model_wf M) {s : native_String} {T F ψ c : Term}
    {sc : native_String} {Tc : SmtType}
    (hQ : Instantiate.instanceOf (forall1 s T F) ψ = true)
    (hu : Instantiate.instTerm (forall1 s T F) ψ = some c)
    (hc : __eo_to_smt c = SmtTerm.UConst sc Tc) (hTc : Tc = __eo_to_smt_type T)
    (hs : Unreserved sc)
    (hm : mentions sc Tc (__eo_to_smt (forall1 s T F)) = false) :
    ∃ M', Reinterprets c M M' ∧ model_wf M' ∧
      (∀ t, mentions sc Tc t = false → __smtx_model_eval M' t = __smtx_model_eval M t) ∧
      (__smtx_model_eval M' (__eo_to_smt (Instantiate.unguard ψ)) = .Boolean true →
        __smtx_model_eval M' (__eo_to_smt (forall1 s T F)) = .Boolean true) := by
  by_cases hq : __smtx_model_eval M (__eo_to_smt (forall1 s T F)) = .Boolean true
  · exact ⟨M, Or.inl rfl, hwf, fun _ _ => rfl, fun _ => hq⟩
  · obtain ⟨v, hv, hcan, hF⟩ := forall_counterexample hq
    unfold forall1 at hQ hu hm hq ⊢
    subst hTc
    have hwf' := wf_setConst (s := sc) hwf hv hcan
    refine ⟨setConst sc _ M v, Or.inr ⟨sc, _, v, hc, rfl⟩, hwf',
      fun t ht => eval_setConst hs M v t ht, fun hψ => absurd ?_ hF⟩
    have hmF : mentions sc (__eo_to_smt_type T) (__eo_to_smt F) = false := by
      simpa [__eo_to_smt, __eo_to_smt_exists, mentions] using hm
    rw [Instantiate.instanceOf_eval_eq hwf' hQ hu, hc, eval_setConst_self, push_setConst,
      eval_setConst hs _ v _ hmF] at hψ
    exact hψ

end Inox.Justified
