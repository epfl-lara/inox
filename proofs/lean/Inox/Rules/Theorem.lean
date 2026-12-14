/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.Sources.Axiom
import Inox.Entailed

/-!
# The rules theorem, in the intended model

The kinds whose lemmas hold in the intended model of `Inox/Rules/Model.lean`, together:

- the clauses of the instances, by their sources (`Sources.sourceFacts`, `holds_sourceFact`);
- the instances of the axioms, by the counterexamples of their quantifiers (`Sources.axiomB`,
  `holds_axiom`), where the counterexamples of the query are ones;
- the clauses that the lemmas of the paths decide (`reachedI`, `holds_reachedI`): `Unreachable`,
  the instances of defining equations whose guards guard their calls, the assumptions of calls;
- the `Enables` facts `(=> b c)` of a target after its step, under whose blocker evaluation goes
  through each call of the instances that the target starts (`enablesI`, `holds_enablesI`): every
  target means its starts, so these hold by the lemma of the kind `Enables`
  (`enables_fact_sem`);
- the facts that follow from the clauses of the steps and the facts that the lemmas above cover
  (`clausesI`, `holds_clausesI`), such as a `Dispatched` fact `(=> (not rest) (not b))` whose
  `rest` the definitions of the steps and their roots make true.

`no_agreeing_model_of_rulesI` concludes that an accepted certificate has no model where the calls
and the variables agree with a solution, given that the other facts hold in the intended models.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- The `Enables` facts `(=> b c)` of a target `c` of a step, under whose blocker `b` evaluation
goes through each call of the instances that `c` starts, with all the steps (`cyclicFactP` where
every target means its starts). -/
def enablesI (r : TermSteps) (t : Term) : Bool :=
  cyclicFactP r (pathsOf r) (startCands r) (allTargets r) t

/-- The facts that the lemmas of the sources, the paths and `Enables` cover in the intended model,
whatever the facts before them. -/
def baseCovI (r : TermSteps) (t : Term) : Bool :=
  (Sources.sourceFacts r).contains t || (reachedI r t || enablesI r t)

/-- The clauses that hold in the intended models of the clauses of the steps: these clauses, and
the facts that `baseCovI` covers. -/
def clausesOfI (r : TermSteps) : List SmtTerm :=
  (extend r.base r.fresh ++ r.facts.filter (baseCovI r)).map __eo_to_smt

/-- The facts that follow from `clausesOfI`, with the literals that the base clauses and the roots
make known (`entailedBy`). -/
def clausesI (r : TermSteps) (t : Term) : Bool :=
  Inox.entailedBy [] (clausesOfI r) r.baseLits (__eo_to_smt t)

/-- The facts that the lemmas of the kinds cover in the intended model. -/
def coveredI (r : TermSteps) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (reachedI r t || (enablesI r t || clausesI r t))

section Theorem
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A fact that `clausesI` accepts holds in the models of the base clauses and the clauses of the
steps where the facts that `baseCovI` covers hold. -/
theorem holds_clausesI (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {t : Term}
    (ht : clausesI r t = true) {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums)
    (hcov : ∀ M, Good M → Satisfies M assums → ∀ u ∈ r.facts, baseCovI r u = true →
      __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true) :
    Holds Good assums t := by
  intro M hM hsat
  have hext : ∀ u ∈ extend r.base r.fresh,
      __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true :=
    fun u hu => hsat.2 u (hsub hu)
  refine Inox.entailedBy_sound hty (eqs := []) (by intro e he; simp at he) hsat.1 ?_
    (kSound_baseLits hty hsat.1 hext) ht
  intro c hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hu with hu | hu
  · exact hext u hu
  · obtain ⟨hu, hb⟩ := List.mem_filter.mp hu
    exact hcov M hM hsat u hu hb

/-- **Enables, of a target after its step, in the intended model.** A fact `(=> b c)` that
`enablesI` accepts holds in the intended models of the clauses of the steps. -/
theorem holds_enablesI (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (ht : enablesI r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold enablesI cyclicFactP cyclicFactQ at ht
  split at ht
  · next b c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
    obtain ⟨⟨⟨hbool, hcy⟩, st, hst, hc⟩, hchk⟩ := ht
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
    case enables c' bs =>
      subst hc
      exact enables_fact_sem hO hty hS hP hEnv hst hcy hchk hbool hbase hE halls hnd hM.1
        (fun st hs t ht => hsub (clause_mem_extend hs ht)) hsat
        (fun st hs => (semOnly_mix_all hs).mpr (hM.2 st hs))
  · cases ht

/-- The rules theorem in the intended model: where the certificate is accepted, the intended model
exists (`intendedCheck`) and the counterexamples of the query are ones in it, no model where the
calls and the variables agree with a solution satisfies the query, given that the facts that the
lemmas of the kinds don't cover (`coveredI`) hold in the intended models. -/
theorem no_agreeing_model_of_rulesI (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredI r)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := by
  have hnd : (targetsOf r.fresh).Nodup := by
    simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  have := Justified.factsHoldExcept_weaken
    (cov1 := fun t => (Sources.sourceFacts r).contains t ||
      Sources.axiomB r (Sources.axiomSubst r t) t)
    (cov2 := coveredI r) (base := extend r.base r.fresh) (L := r.facts)
    (Good := Intended G O P D S Γ env r)
    (fun t ht => by
      simp only [coveredI, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl (by simpa only [Bool.or_eq_true] using ht)
      · exact .inr fun assums hsub => by
          rcases ht with ht | ht
          · exact holds_reachedI hO hty hS hP hEnv hDr hSr hnd hbase hE hEB halls ht
              (fun a ha => hsub a (List.mem_append_left _ ha))
          · rcases ht with ht | ht
            · exact holds_enablesI hO hty hS hP hEnv hnd hbase hE halls ht
                (fun a ha => hsub a (List.mem_append_left _ ha))
            · have hsub' : extend r.base r.fresh ⊆ assums :=
                fun a ha => hsub a (List.mem_append_left _ ha)
              refine holds_clausesI hty ht hsub' fun M hM hsat u _ hu => ?_
              simp only [baseCovI, Bool.or_eq_true] at hu
              rcases hu with hu | hu | hu
              · exact Sources.holds_sourceFact hO hty hS hP hE hM
                  ⟨hsat.1, fun a ha => hsat.2 a (hsub' ha)⟩ (List.contains_iff_mem.mp hu)
              · exact holds_reachedI hO hty hS hP hEnv hDr hSr hnd hbase hE hEB halls hu hsub' M
                  hM hsat
              · exact holds_enablesI hO hty hS hP hEnv hnd hbase hE halls hu hsub' M hM hsat)
    [] r.facts (by simp) (by simpa using hfacts)
  exact Sources.no_agreeing_model_of_axioms sound hO hty hS hP hEnv hAccept hr hcheck htrust
    hapart hin hbase hE halls hcx (by simpa using this)

end Theorem

end Inox.Rules
