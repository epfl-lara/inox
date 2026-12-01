/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Skolem
import Inox.Reached
import Inox.Joined

/-!
# Facts justified by the tags of their clauses

Each clause of a template has a tag: the case of the template generator that made it and its role
in that case (`ClauseTag`). A fact that the check doesn't cover may hold, given the clauses and the
facts before it, in the models of `TrustedFacts` by what its tag says it is.

## Instances of quantifiers at their counterexamples

A counterexample instance `(=> g (= c u))` defines the local symbol `c` of a quantifier `q` of the
query by its instance `ψ = u` at a symbol `k` (`TermSteps.skolems`), which the source expressions
have in place of `q`: `k` is then a variable of the query that they read. Where the value of `k` is
a counterexample of `q` (`CxOk`), as the link with the input can choose it to be, the quantifier
holds where `ψ` does, and so does each instance of it: a fact `(=> g φ)` where `φ` is an
instance of `q` and `(=> g ψ)` follows from the clauses before it (`cxCoveredBy`).

The steps of `Inox/Extend.lean` (`Step.skolem`) state the same of a fresh `k`.
-/

namespace Inox.Justified

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- The value of the counterexample of each counterexample instance is one: where its instance
`ψ` is true, so is its quantifier `q`. -/
def CxOk (r : TermSteps) (M : SmtModel) : Prop :=
  ∀ c k q ψ, (c, k, q, ψ) ∈ r.skolems →
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true →
    __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true

/-- `t` follows from the clauses `A`, or `(=> g φ)` where `φ` follows from them and the literals
of `g`; or `t` is an instance `φ` of the quantifier `q` of a counterexample, or `(=> g φ)`, where
`ψ`, the instance of `q` at the counterexample, or `(=> g ψ)`, follows from the clauses `A`, `ψ`
or `(= (=> true ψ) true)` from them and the literals of `g`. -/
def cxCoveredBy (r : TermSteps) (A : List Term) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
    (entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt t) ||
    (match t with
      | .Apply (.Apply (.UOp .imp) g) φ =>
        entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true) (__eo_to_smt φ)
      | _ => false) ||
    r.skolems.any fun (_, _, q, ψ) =>
      (Instantiate.instanceOf q t && entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt ψ)) ||
        match t with
        | .Apply (.Apply (.UOp .imp) g) φ =>
          Instantiate.instanceOf q φ &&
            (entailedBy [] (A.map __eo_to_smt) [] (__eo_to_smt (mkImp g ψ)) ||
              entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true) (__eo_to_smt ψ) ||
              entailedBy [] (A.map __eo_to_smt) (lits (__eo_to_smt g) true)
                (__eo_to_smt (.Apply (.Apply (.UOp .eq) (mkImp (.Boolean true) ψ))
                  (.Boolean true))))
        | _ => false)

theorem imp_false_left {y : SmtValue} (hy : ∃ b, y = SmtValue.Boolean b) :
    __smtx_model_eval_imp (SmtValue.Boolean false) y = SmtValue.Boolean true := by
  obtain ⟨b, rfl⟩ := hy
  cases b <;> rfl

theorem imp_true_right {x : SmtValue} (hx : ∃ b, x = SmtValue.Boolean b) :
    __smtx_model_eval_imp x (SmtValue.Boolean true) = SmtValue.Boolean true := by
  obtain ⟨b, rfl⟩ := hx
  cases b <;> rfl

/-- What `cxCoveredBy` decides holds where the clauses `A` and `CxOk` do. -/
theorem cxCoveredBy_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOk r M) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) {t : Term}
    (h : cxCoveredBy r A t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [cxCoveredBy, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
  have hC : ∀ x ∈ A.map __eo_to_smt, __smtx_model_eval M x = SmtValue.Boolean true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hA a ha
  simp only [Bool.or_eq_true] at h
  rcases h with (he | h) | h
  · exact entailedBy_sound hty hgood hwf hC hK he
  · split at h
    · next g φ =>
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      show __smtx_model_eval_imp _ _ = _
      obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
      cases b
      · rw [hb]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) h]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)
  rw [List.any_eq_true] at h
  obtain ⟨⟨c, k, q, ψ⟩, hmem, h⟩ := h
  have hq := hcx c k q ψ hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hi, he⟩ | h
  · exact Instantiate.instanceOf_sound hwf hi (hq (entailedBy_sound hty hgood hwf hC hK he))
  · split at h
    · next g φ =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hi, he⟩ := h
      obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt g) (y := __eo_to_smt φ) htb
      have hor : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean false ∨
          __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases he with (he | he) | he
        · have himp := entailedBy_sound hty hgood hwf hC hK he
          rw [eo_to_smt_mkImp] at himp
          exact imp_true himp
        all_goals
          obtain ⟨b, hb⟩ := eval_bool hty hwf hgb
          cases b
          · exact .inl hb
          refine .inr ?_
          have he' := entailedBy_sound hty hgood hwf hC (lits_sound _ true hb) he
        · exact he'
        · have he'' : __smtx_model_eval M (SmtTerm.eq (SmtTerm.imp (SmtTerm.Boolean true)
              (__eo_to_smt ψ)) (SmtTerm.Boolean true)) = SmtValue.Boolean true := he'
          have himp := eval_eq_bool he'' (v := true) rfl
          rcases imp_true himp with h0 | h0
          · simp [__smtx_model_eval] at h0
          · exact h0
      show __smtx_model_eval_imp _ _ = _
      rcases hor with hg | hψ
      · rw [hg]
        exact imp_false_left (eval_bool hty hwf hφb)
      · rw [show __smtx_model_eval M (__eo_to_smt φ) = SmtValue.Boolean true from
          Instantiate.instanceOf_sound hwf hi (hq hψ)]
        exact imp_true_right (eval_bool hty hwf hgb)
    · exact absurd h (by simp)

/-- The facts that the check covers, or `cxCoveredBy` from the clauses and the facts before them,
from their first occurrence. -/
def justCovered (r : TermSteps) (covered : Term → Bool) (t : Term) : Bool :=
  covered t ||
    cxCoveredBy r (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t)) t

theorem takeWhile_sub {t : Term} :
    ∀ (pre post : List Term) x, x ∈ (pre ++ t :: post).takeWhile (fun x => !decide (x = t)) →
      x ∈ pre
  | [], post, x, hx => by simp at hx
  | a :: pre, post, x, hx => by
    by_cases ha : a = t
    · subst ha
      simp at hx
    · simp only [List.cons_append, List.takeWhile_cons, ha, decide_false, Bool.not_false,
        ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (takeWhile_sub pre post x hx)

/-- Weakening the coverage of a list of facts by what holds of a fact given what is before its
first occurrence. -/
theorem factsHoldExcept_weaken {Good : SmtModel → Prop} {cov1 cov2 : Term → Bool}
    {base L : List Term}
    (hcov : ∀ t, cov2 t = true → cov1 t = true ∨
      ∀ assums, (∀ a ∈ base ++ L.takeWhile (fun x => !decide (x = t)), a ∈ assums) →
        Holds Good assums t) :
    ∀ (pre post : List Term), pre ++ post = L →
      FactsHoldExcept Good cov2 (base ++ pre) post → FactsHoldExcept Good cov1 (base ++ pre) post
  | _, [], _, _ => trivial
  | pre, t :: post, hL, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rcases hcov t h1 with h | h
        · exact .inl h
        · refine .inr (h _ fun a ha => ?_)
          rcases List.mem_append.mp ha with ha | ha
          · exact List.mem_append_left _ ha
          · rw [← hL] at ha
            exact List.mem_append_right _ (takeWhile_sub pre post a ha)
      · exact .inr h1
    · have := factsHoldExcept_weaken hcov (pre ++ [t]) post (by simpa using hL)
        (by simpa using h2)
      simpa using this

/-- Where the counterexamples have values that are ones (`CxOk`) in the models of `TrustedFacts`,
trusting the facts that `justCovered` doesn't cover trusts those that `covered` doesn't. -/
theorem trustedFacts_of_justified (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    (hcx : ∀ bs M, Agrees G O P D S Γ (Env.Env [] bs) M → CxOk r M)
    (h : TrustedFacts G O P D S Γ r (justCovered r covered)) :
    TrustedFacts G O P D S Γ r covered := by
  intro bs
  have := factsHoldExcept_weaken (cov1 := covered) (cov2 := justCovered r covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := fun M => Agrees G O P D S Γ (Env.Env [] bs) M ∧ ∀ st ∈ r.fresh, st.Only M)
    (fun t ht => by
      simp only [justCovered, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hG hsat => ?_
        exact cxCoveredBy_sound hty hsat.1 (hcx bs M hG.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h bs)
  simpa using this

/-- `InputTrusted`, the trust of `no_input_solution_tr`, from the trust of the facts that neither
the check nor `cxCoveredBy` covers, where the counterexamples have values that are ones in the
models where the calls and the variables agree with the input's solution, as the link chooses
them. -/
theorem inputTrusted_of_justified (hty : LogosTyping) {O : Oracle} {R : Joined.InputRead}
    {r : TermSteps} {L0 : Joined.Link}
    (hcx : ∀ L, Joined.linkCheckAt R r L = true → ∀ bs M,
      Agrees (Joined.appGraph O R L Joined.codes) O (Joined.linkProgram R r L0) (dataOf r)
        (sigsR r) (varsOf (sigsR r) r.query) (Env.Env [] bs) M → CxOk r M)
    (h : ∀ L, Joined.linkCheckAt R r L = true → TrustedFacts (Joined.appGraph O R L Joined.codes) O
      (Joined.linkProgram R r L0) (dataOf r) (sigsR r) (varsOf (sigsR r) r.query) r
      (justCovered r (reachedCoveredT r (L0.refinements R) (Joined.resultRefsOf R r L0) true
        (Joined.appRefsOf R r L0)))) :
    Joined.InputTrusted O R r L0 :=
  fun L hL => trustedFacts_of_justified hty (hcx L hL) (h L hL)

end Inox.Justified
