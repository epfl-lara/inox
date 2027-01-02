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

/-- The Booleans of the fragment that the bodies of the predicates assume around them (`pcondsE`), at
the arguments of the calls of these predicates that are conjuncts (`pconjs`) of the propositions of the
query: where a solution makes such a call hold, the body of its predicate has a truth there, so these
Booleans hold (`predAsmX_hold`). -/
def predAsmX (r : TermSteps) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  ((queryOf r.tuples (appIds r) r.query).filter fun q => !qhOnly D S Γ q).flatMap fun q =>
    (pconjs q).flatMap fun c => match c with
    | .FunctionInvocation f [] args =>
      match findSig S f with
      | some s =>
        if inferArgs D S Γ args (s.params.map Prod.snd) && (trs D S Γ args).all noVarB then
          (r.equations.filter fun e => (sigOf e).prop && (sigOf e).name == f &&
              paramsB e.params (trs D S Γ args)).flatMap fun e =>
            ((pcondsE (bodyOf e)).filter fun p => decide (infer D S (sigOf e).params p = some .bool) &&
                quantOnly (tr D S (sigOf e).params p)).map
              fun p => substSmt (bindParams e.params (trs D S Γ args)) (tr D S (sigOf e).params p)
        else []
      | none => []
    | _ => []

/-- **The clauses of `predAsmX` hold** in a model where the calls of the functions and the variables
agree, with the variables set to a solution of the propositions of the query that are not read as
`QH` alone. -/
theorem predAsmX_hold [FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle} {P : Program}
    (hO : O.Sound) (hty : LogosTyping) {r : TermSteps}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) (hF : FoData (dataOf r))
    (hPE : Inox.Rules.PredEqsOk G O P (dataOf r) (sigsR r) r.equations) {bs : List Binding}
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = false →
      ∃ n, ftruth G O P n (Env.Env [] bs) q = .Ok true) :
    ∀ c ∈ predAsmX r, __smtx_model_eval M c = .Boolean true := by
  intro t ht
  simp only [predAsmX, List.mem_flatMap, List.mem_filter, Bool.not_eq_true'] at ht
  obtain ⟨q, ⟨hq, hqh⟩, c, hc', ht⟩ := ht
  obtain ⟨n, hn⟩ := hsol q hq hqh
  obtain ⟨m, hm⟩ := pconjs_hold hn c hc'
  split at ht
  · next f args =>
    split at ht
    · next s hs =>
      split at ht
      · next hif =>
        simp only [Bool.and_eq_true] at hif
        obtain ⟨hia, hnv⟩ := hif
        simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at ht
        obtain ⟨e, ⟨he, ⟨hp, hname⟩, hpar⟩, p, ⟨hpE, hpi, hqo⟩, rfl⟩ := ht
        obtain ⟨hsS, hfs⟩ := findSig_spec hs
        obtain ⟨hse, hpe, -, -, hasm⟩ := hPE e he hp
        have hss : sigOf e = s := sig_eq_of_name hS.nodup hse hsS (hname.trans hfs.symm)
        rw [ftruth_call] at hm
        cases hfl : feval_list G O P m (Env.Env [] bs) args with
        | Ok vs =>
          rw [hfl] at hm
          obtain ⟨hl, hargs⟩ := inferArgs_sound hS.data hF _ _ args _ hia
          obtain ⟨hvs, hvM⟩ := ev_list hEnv args (s.params.map Prod.snd) vs (by simpa using hl)
            (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP m) (hargs p hp)) hfl
          have hvM := hvM M hw (hc m) hV
          obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hpar
          have hσ' : ∀ x ∈ bindParams e.params (trs (dataOf r) (sigsR r)
              (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) args),
              Unreserved x.1 ∧ plainHead x.2.2 = true ∧ noVarB x.2.2 = true :=
            fun x hx => ⟨(hσ x hx).1, (hσ x hx).2, List.all_eq_true.mp hnv _ (mem_bindParams_snd hx)⟩
          rw [eval_substQ hσ' M _ hqo, bindingValues_bindParams, trs_eq, hvM, hpe]
          subst hss
          exact hasm M hw hc vs m true hvs (by rw [hname]; exact hm) p hpE hpi
        | Stuck => rw [hfl] at hm; cases hm
        | OutOfFuel => rw [hfl] at hm; cases hm
      · cases ht
    · cases ht
  · cases ht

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
