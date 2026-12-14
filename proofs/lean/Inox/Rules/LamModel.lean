/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Model
import Inox.Rules.LamUnfold

/-!
# The lambdas in the intended model

The intended model of `Inox/Rules/Model.lean` gives each start of an instance of a template whose
source is a call its meaning: the call gives a value. For the template of a lambda application,
that call is the application of the dispatcher of the lambda's type to the callee and the
arguments, as the checker lowers the source `(@ f x1 … xn)` (`Lowering.Tables.lowerSource`), so
the start means `Called` of the dispatcher application (`called_of_start`), which is what the
lemma of `Unfold` of a lambda (`lam_unfold`) needs.

The other meaning that the lambda rules need is that of the codes of lambdas: the code symbol of
a lambda made at a site, under the site's guard, is the code of the closure that evaluation
creates there (`LamAt`). Those symbols are made by the steps of instances, so their meanings
depend on the instances' values; they are stated here, apart from `Intended`, as `LamSites`, a
list of the sites with their guards, contexts and environments. `IntendedL` is both.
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

variable [FunTyping] [FunCodes]

/-- A site where a lambda is made: under `guard`, the lambda of the equation `e` is made in the
environment `env` of the context `Γ`. -/
structure LamSite where
  guard : SmtTerm
  ctx : List (Id × Ty)
  env : Env
  eq : Equation

section LamModel
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (D S) in
/-- Under the guard of each site, the code of the site's lambda is the code of its closure. -/
def LamSites (sites : List LamSite) (M : SmtModel) : Prop :=
  ∀ q ∈ sites, __smtx_model_eval M q.guard = SmtValue.Boolean true → LamAt D S q.ctx q.env M q.eq

variable (G O P D S) in
/-- The intended models where the codes of the lambdas of the sites are those of their
closures. -/
def IntendedL (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (sites : List LamSite)
    (M : SmtModel) : Prop :=
  Intended G O P D S Γ env r M ∧ LamSites D S sites M

/-- In the intended model, where the target of an `Enables` step holds, each call of the
instances that it starts gives a value. -/
theorem called_of_start {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) {c : Term} {bs : List Term} (hst : Step.enables c bs ∈ r.fresh)
    (hc : __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true)
    {q : SmtTerm × SmtTerm} (hq : q ∈ startCands r) (hq1 : q.1 = __eo_to_smt c) :
    Called G O P D S M q.2 :=
  (hI.2 _ hst).mp hc q hq hq1

/-- **Unfold, of a lambda application, in the intended model.** Where the start of an instance of
the template of a lambda application holds, its call being the application of the dispatcher to
the code of a lambda made at a site whose guard holds, the application has the value of the
lambda's body with the arguments for its parameters. -/
theorem lam_unfold_intended (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {sites : List LamSite} {M : SmtModel} (hw : model_wf M)
    (hI : IntendedL G O P D S Γ env r sites M)
    {g : SmtTerm} {Γe : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    {e : Equation} (hsite : ⟨g, Γe, .Env tys vars, e⟩ ∈ sites)
    (hg : __smtx_model_eval M g = SmtValue.Boolean true)
    (hEe : EnvTy D Γe (.Env tys vars)) (hVe : VarsOk D Γe (.Env tys vars) M)
    (hinj : ∀ s ∈ S, s.app = true → s.name = (sigOf e).name → AppInj G O P D s)
    {c : Id} {C : Ty} {xs : List (Id × Ty)} (hps : (sigOf e).params = (c, C) :: xs)
    {us : List SmtTerm}
    (hparams : paramsB e.params (.UConst (nm c) (trT D C) :: us) = true)
    (hnb : noBinder (tr D S (xs ++ Γe) (bodyOf e)) = true)
    {st : Term} {bs : List Term} (hst : Step.enables st bs ∈ r.fresh)
    (hstart : __smtx_model_eval M (__eo_to_smt st) = SmtValue.Boolean true)
    {q : SmtTerm × SmtTerm} (hq : q ∈ startCands r) (hq1 : q.1 = __eo_to_smt st)
    (hq2 : q.2 = spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
      (.UConst (nm c) (trT D C) :: us)) :
    __smtx_model_eval M (.eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) (.UConst (nm c) (trT D C) :: us))
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γe) (bodyOf e)))) = SmtValue.Boolean true := by
  have hcalled := called_of_start hI.1 hst hstart hq hq1
  rw [hq2] at hcalled
  exact lam_unfold hO hty hS hP hw hI.1.1.1 (hI.2 _ hsite hg) hEe hVe hinj hps hparams hnb hcalled

end LamModel

end Inox.Rules
