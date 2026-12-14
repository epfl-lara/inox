/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.Sources.Axiom

/-!
# The rules theorem, in the intended model

The kinds whose lemmas hold in the intended model of `Inox/Rules/Model.lean`, together:

- the clauses of the instances, by their sources (`Sources.sourceFacts`, `holds_sourceFact`);
- the instances of the axioms, by the counterexamples of their quantifiers (`Sources.axiomB`,
  `holds_axiom`), where the counterexamples of the query are ones;
- the clauses that the lemmas of the paths decide (`reachedI`, `holds_reachedI`): `Unreachable`,
  the instances of defining equations whose guards guard their calls, the assumptions of calls.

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

/-- The facts that the lemmas of the kinds cover in the intended model. -/
def coveredI (r : TermSteps) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    reachedI r t

section Theorem
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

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
      · exact .inr fun assums hsub =>
          holds_reachedI hO hty hS hP hEnv hDr hSr hnd hbase hE hEB halls ht
            (fun a ha => hsub a (List.mem_append_left _ ha)))
    [] r.facts (by simp) (by simpa using hfacts)
  exact Sources.no_agreeing_model_of_axioms sound hO hty hS hP hEnv hAccept hr hcheck htrust
    hapart hin hbase hE halls hcx (by simpa using this)

end Theorem

end Inox.Rules
