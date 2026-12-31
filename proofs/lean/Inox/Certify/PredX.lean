/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.QuotientClauses
public import Inox.Joined.PredTotal
public import Inox.Rules.PredUnfold

@[expose] public section

/-!
# The clauses of the predicates of a certificate

`predX` gives the clauses of the calls of predicates in the steps of a certificate
(`Inox.Rules.predClauses`), where the predicates hold or fail at any arguments of their types
(`Inox.Joined.predTot`). They hold in the models of the query and of the steps (`predX_hold`), so the facts of the
certificate may follow from them (`coverAll`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined

/-- The clauses of the calls of the predicates that `tot` marks in the steps (`predClauses`). -/
def predX (r : TermSteps) (tot : Id → Bool) : List SmtTerm :=
  if r.equations.any fun e => tot (sigOf e).name then Inox.Rules.predClauses r tot (stepSubterms r) else []

/-- **The clauses of `predX` hold** in a model where the calls of the functions and of the predicates and
the variables agree, and where the clauses of the steps hold. -/
theorem predX_hold [FunTyping] {G : Graph} {O : Oracle} {P : Program} (hty : LogosTyping) {r : TermSteps}
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hPE : Inox.Rules.PredEqsOk G O P (dataOf r) (sigsR r) r.equations) {tot : Id → Bool}
    (htot : Inox.Rules.PredTotal G O P (dataOf r) (sigsR r) tot) {env : Env} {M : SmtModel}
    (hw : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      env M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hbnd : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true) :
    ∀ c ∈ predX r tot, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold predX at hc
  split at hc
  · exact Inox.Rules.predClauses_hold hty hD hFo hPE htot hw hA hEnv hbnd hcl hc
  · cases hc

end Inox.Certify
