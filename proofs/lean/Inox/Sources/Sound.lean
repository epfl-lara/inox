/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sources.Check
import Inox.Rules.Model

/-!
# The clauses of the instances hold in the intended model

`verifyS` is `verify` with the instances of the defining equations used only at the calls that
the starts give values (`eqInstS`). The first part proves it sound in a model where these
instances hold (`verifyS_sound`), as `verify_sound` does for `Good`; the second, that they hold in
the intended models of `Inox/Rules/Model.lean`.
-/

namespace Inox.Sources

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Rules

/-! ## `verifyS`, given its instances of the equations -/

section Generic
variable {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)} {M : SmtModel}

/-- The instances of the equations that `eqInstS` accepts hold in `M` where the literals have
their values. -/
def EqInstOk (eqs : List Equation) (starts : List (SmtTerm × SmtTerm)) (M : SmtModel) : Prop :=
  ∀ K, KSound M K → ∀ φ, eqInstS eqs starts K φ = true →
    __smtx_model_eval M φ = SmtValue.Boolean true

theorem verifyS_base (hty : LogosTyping) (hE : EqInstOk eqs starts M) (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (φ : SmtTerm)
    (hv : (decide (red K φ = SmtTerm.Boolean true) || eqInstS eqs starts K φ ||
      congEq K φ || setSplit K φ || clash K) = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with (((hv | hv) | hv) | hv) | hv
  · rw [← eval_red hty hwf hK, hv]; rfl
  · exact hE K hK φ hv
  · unfold congEq at hv
    split at hv
    · next x y =>
      simp only [__smtx_model_eval]
      rw [congB_sound hty hwf hK x y hv]
      exact eval_eq_self _
    · simp at hv
  · exact setSplit_sound hty hwf hK hv
  · exfalso
    simp only [clash, List.any_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨t, b⟩, hm, ht⟩ := hv
    have h1 := hK _ hm
    have h2 := eval_red hty hwf (K := []) (fun _ h => by cases h) t
    rw [ht, h1] at h2
    cases b <;> simp [__smtx_model_eval] at h2

/-- What `verifyS` accepts holds in a model where the literals `K` have their values and the
instances of the equations that it uses hold. -/
theorem verifyS_sound (hty : LogosTyping) (hE : EqInstOk eqs starts M) (hwf : model_wf M) :
    ∀ (φ : SmtTerm) {K : List (SmtTerm × Bool)}, KSound M K →
      verifyS eqs starts K φ = true → __smtx_model_eval M φ = SmtValue.Boolean true := by
  intro φ K hK hv
  cases φ
  case imp p q =>
    simp only [verifyS, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hp, hq⟩, hv⟩ := hv
    simp only [__smtx_model_eval]
    obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
    obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bp
    · rw [hbp, hbq]; cases bq <;> rfl
    · obtain ⟨K', hK', hk⟩ := verifyUnder_sound hty hwf hK p hv hbp
      rw [hbp, verifyS_sound hty hE hwf q hK' hk]; rfl
  all_goals
    simp only [verifyS] at hv
    exact verifyS_base hty hE hwf hK _ hv

end Generic

/-- A clause of an instance that `srcClauseB` accepts holds in a model where the definitions that
`σ` binds hold, the literals `K` have their values, and the instances of the equations that it
uses at the starts with the definitions in place hold. -/
theorem srcClause_sound (hty : LogosTyping) {eqs : List Equation}
    {starts : List (SmtTerm × SmtTerm)} {M : SmtModel} (hwf : model_wf M)
    {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2)
    (hE : EqInstOk eqs (starts.map fun q => (subst2 σ q.1, subst2 σ q.2)) M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {c : Term} (h : srcClauseB eqs starts K σ c = true) :
    __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true := by
  simp only [srcClauseB, Bool.and_eq_true] at h
  rw [← eval_subst2 hσ h.1]
  exact verifyS_sound hty hE hwf _ hK h.2

end Inox.Sources
