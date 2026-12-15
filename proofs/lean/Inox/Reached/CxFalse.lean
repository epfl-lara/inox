/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Justified
import Inox.Reached.Theorem

/-!
# Counterexamples whose instances the query makes false

A counterexample of a quantifier `q` of the query, at the symbol `k`, is one (`Justified.CxOk`)
where its instance `ψ` is false: `ψ` is then true only where `q` is. The query has the instance in
the place of the quantifier, so a query that needs the instance to be false, as one that needs `q`
to be false does, makes it false in each of its solutions: the base clauses entail `(not ψ)`. A
counterexample that a skolem step makes fresh is one where the clauses of the steps hold
(`Step.skolem`, whose clause is `(=> ψ q)`).

Where each counterexample of the query is one or the other (`cxFalseCheck`), the counterexamples
are ones in every model of `TrustedFacts`, so the facts that follow where they are ones
(`Justified.justCovered`) need no trust (`trustedFacts_of_cxFalse`), and the query has no solution
where each fact is covered by the check or follows so (`no_solution_of_reachedLCx`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.Justified

set_option linter.unusedSectionVars false

/-- Each counterexample of the query has a skolem step that makes it fresh, or an instance whose
negation the base clauses entail. -/
def cxFalseCheck (r : TermSteps) : Bool :=
  r.skolems.all fun (_, k, q, ψ) =>
    (r.fresh.any fun st => match st with
      | .skolem k' q' ψ' => decide (k' = k) && decide (q' = q) && decide (ψ' = ψ)
      | _ => false) ||
    entailedBy [] (r.base.map __eo_to_smt) [] (SmtTerm.not (__eo_to_smt ψ))

/-- Where the clauses of the steps hold, the counterexamples of `cxFalseCheck` are ones. -/
theorem cxOk_of_cxFalse (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcb : cxFalseCheck r = true) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true)
    (hext : ∀ a ∈ extend r.base r.fresh, a ∈ A) : CxOk r M := by
  intro c k q ψ hmem hψ
  have h := List.all_eq_true.mp hcb _ hmem
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨st, hst, hm⟩ | hent
  · cases st with
    | skolem k' q' ψ' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
      have hcl := hA _ (hext _ (clause_mem_extend (t := mkImp ψ' q') hst (by simp [Step.clauses])))
      rw [eo_to_smt_mkImp] at hcl
      rcases imp_true hcl with h0 | h0
      · rw [hψ] at h0; cases h0
      · exact h0
    | _ => simp at hm
  · have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
    have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
    have hn := entailedBy_sound hty hgood hwf (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hA a (hext a (mem_extend ha))) hK hent
    simp only [__smtx_model_eval, hψ] at hn
    cases hn

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-- `Justified.trustedFacts_of_justified`, where the counterexamples are ones by
`cxFalseCheck`. -/
theorem trustedFacts_of_cxFalse (hty : LogosTyping) {G : Graph} {O : Oracle}
    {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps}
    {covered : Term → Bool} (hcb : cxFalseCheck r = true)
    (h : TrustedFacts G O P D S Γ r (justCovered r covered)) :
    TrustedFacts G O P D S Γ r covered := by
  intro bs
  have := factsHoldExcept_weaken (cov1 := covered) (cov2 := justCovered r covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r)
    (fun t ht => by
      simp only [justCovered, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M _ hsat => ?_
        have hA : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
            __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true :=
          fun a ha => hsat.2 a (hsub a ha)
        exact cxCovers_sound hty hsat.1
          (cxOk_of_cxFalse hty hsat.1 hcb hA (fun a ha => List.mem_append_left _ ha)) hA
          (fun a ha => List.mem_append_left _ ha) ht)
    [] r.facts (by simp) (by simpa using h bs)
  simpa using this

/-- `no_solution_of_reachedLTr` where each fact is covered by the check or follows where the
counterexamples are ones (`justCovered`), as they are by `cxFalseCheck`: nothing is trusted. -/
theorem no_solution_of_reachedLCx {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hall : r.facts.all (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit))) = true)
    (hcb : cxFalseCheck r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedLTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hLc hX
    (trustedFacts_of_cxFalse hty hcb (trustedFacts_of_all hall))

end Inox.Bridge
