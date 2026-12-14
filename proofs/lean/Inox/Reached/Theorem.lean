/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Steps
import Inox.PropQuery

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The theorem -/

/-- What the check of `Inox/Source.lean` gives for a function of the equations, with its body, in
a program that has the functions `extra` after them
and the refinements `R`. -/
theorem eqBody_of_checkR (R : List Refinement) {D : List Data} (hD : DataOk D) (hF : FoData D)
    {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation} (he : e ∈ eqs)
    (h : eqCheck D (sigsOf eqs ++ U) e = true) {G : Graph} (hG : G (sigOf e).name = none) :
    EqBody G (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) e := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
  have hpf := sigOf_prop_of_check h
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩, ?_,
    hp, ht, hpf⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

/-- The value that a binding of the values `vs` gives a variable, of what `Q` says of `vs`. -/
theorem bind_lookup_with {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw, hwT⟩ := bind_lookup_with ps vs bs' hbs' hvs x T hx'
      exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩

/-- The facts that the check doesn't cover, `covered` being what it covers, hold, given the
facts before them, in every model that agrees with the evaluation of a solution of the query (its
calls and its variables) at the values `bs` of the variables, and in which the fresh symbols of
the steps are only what they define: a trusted assumption, which holds where the check covers
every fact (`trustedFacts_of_all`). -/
def TrustedFacts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (r : TermSteps) (covered : Term → Bool) : Prop :=
  ∀ bs, FactsHoldExcept (fun M => Agrees G O P D S Γ (Env.Env [] bs) M ∧
    ∀ st ∈ r.fresh, st.Only M) covered (extend r.base r.fresh) r.facts

theorem trustedFacts_of_all {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    (h : r.facts.all covered = true) : TrustedFacts G O P D S Γ r covered :=
  fun _ => factsHoldExcept_of_all h

/-- `no_solution_of_reachedTrAt`, also with the equations `Lc` of the applications of lambdas
that are the closures of their bodies at the values of the solution (`LamClos`), whose instances
at the applications that evaluation goes through the check then takes (`Paths.lamClos`). -/
theorem no_solutionQ_of_reachedTrAtL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamClos (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  have hPB := predBodies_of_check Rf hD hF (extra := extra) (fe := fe) hS' hE' hG
    (freeSigs_prop r)
  have hE : ∀ e ∈ funEqs r, EqBody G (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e := fun e he => by
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    exact eqBody_of_checkR Rf (U := freeSigs r) hD hF hS' he
      (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hG e he)
  have hΓ := varsFresh_of_check hF hΓ'
  have hpl : plainCheck r = false → ProgPlain (dataOf r)
      (programWithR (dataOf r) Rf r.equations extra fe) := fun h =>
    progPlain_programWithR_nil rfl (propsOk_spec hRf h)
  have hplS : (∃ s ∈ sigsR r, s.prop = true) → ProgPlain (dataOf r)
      (programWithR (dataOf r) Rf r.equations extra fe) := by
    rintro ⟨s, hs, hp⟩
    apply hpl
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      simp only [plainCheck, Bool.and_eq_false_iff, List.all_eq_false]
      exact .inl (.inl ⟨e, he, by simp [hp]⟩)
    · rw [freeSigs_prop r s hs] at hp; cases hp
  intro vs htv hRa hLs hFs hWs hLcs hWvs htrustF ⟨hvs, bs, hbs, hsol⟩
  have hTy : typed = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A → ∃ w,
      lookup_var (env_vars (Env.Env [] bs)) x = .Ok w ∧
        O.Det (.has_type (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] bs) w A)
          true := by
    intro ht x A hA hx
    obtain ⟨w, hw, hwt⟩ := bind_lookup_with _ vs bs hbs (htv ht) x A hx
    exact ⟨w, hw, has_type_vars_det bs [] w hA hwt⟩
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  -- an expression of the plain query holds in the reading `QH`
  have hqhP : ∀ q ∈ plainQuery r, ∃ n, QH G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) n (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol q hq0
    exact ⟨n, SolutionQ.qh (feval_of_truth_q hO hty hS hP hq' hEnv) hn⟩
  have hsolP : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q =
        .Ok (.BoolV true) := by
    intro q hq
    obtain ⟨hq, hf⟩ := mem_queryEv.mp hq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol q hq0
    rcases hn with hn | ⟨hf', _⟩
    · exact ⟨⟨q', hq'⟩, n, feval_of_truth_q hO hty hS hP hq' hEnv hn⟩
    · exact absurd hf' (by simp [fnEqOf] at hf; simp [hf])
  have hplainT : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n
        (Env.Env [] bs) q = .Ok (.BoolV true) := by
    intro t ht
    rcases mem_baseEv ht with ⟨ht, hne⟩ | hc
    swap
    · -- a conjunct of an expression with equalities of function values, which holds in `QH`
      obtain ⟨q, hq, e, he, hb, htr⟩ := mem_conjEv hc
      obtain ⟨n, hn⟩ := hqhP q hq
      refine ⟨e, ?_, htr, n, atomsQ_qh hn e he⟩
      simp only [boolTyB] at hb
      split at hb
      · next k hk =>
        have hk' := infer_sound hD hF _ _ e k hk
        rw [of_decide_eq_true hb] at hk'
        exact hk'
      · cases hb
    obtain ⟨-, ht'⟩ := List.mem_filter.mp ht
    obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF ht'
    have hqP : q ∈ plainQuery r := List.mem_filter.mpr ⟨hq, hqi⟩
    obtain ⟨-, q0, hq0⟩ := query_ty_of_check hD hF q hqP
    obtain ⟨n, hn⟩ := hsol q hq
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · rcases hn with hn | ⟨hf, _⟩
      · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n,
          eval_of_q hqq _ _ (feval_of_truth_q hO hty hS hP hq0 hEnv hn)⟩
      · exact absurd htr (hne q hq hf)
    · exact ⟨p, hpt, htr, n, eval_of_pHolds hpt
        (qh_conds (SolutionQ.qh (feval_of_truth_q hO hty hS hP hq0 hEnv) hn) p hp)⟩
  have hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n
        (Env.Env [] bs) q = .Ok v := fun t ht => by
    obtain ⟨q, hq, htr, n, hn⟩ := hplainT t ht
    exact ⟨q, hq, htr, n, _, hn⟩
  have hEP : ∀ e ∈ r.equations, (sigOf e).prop = true →
      PredEq G (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) e :=
    fun e he hp => by
      have hq := peqCheck_of_P (List.all_eq_true.mp hE' e he) hp
      simp only [peqCheck, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact ⟨List.mem_append_left _ (List.mem_map_of_mem he),
        hasBody_of_eq Rf hD hF hS' he (hG e he), hq.1.1.1, hq.1.1.2⟩
  have hpq : ∀ q ∈ propQuery r, PTy (dataOf r) (sigsR r) true
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n, ftruth G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q =
        .Ok true := by
    intro q hq
    obtain ⟨hq0, hni⟩ := List.mem_filter.mp hq
    refine ⟨?_, ?_⟩
    swap
    · obtain ⟨n, hn⟩ := hsol q hq0
      rcases hn with hn | ⟨_, hi, _⟩
      · exact ⟨n, hn⟩
      · simp [hi] at hni
    have hB := hB'
    simp only [baseCheck, Bool.and_eq_true, List.all_eq_true] at hB
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq0
    rcases Bool.or_eq_true_iff.mp (hB.1 s hs) with h' | h'
    · simp [h'] at hni
    · exact pinfer_sound hD hF _ true _ _ h'
  have hN := wf_varsModel hS.data hM0 hvs
  have hw := wf_star (defs (dataOf r) (sigsR r)) (interpP G O
    (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) M0 cd hM0 hN rfl
  have hcalls := fun m => callsOk_starP hO hty hS hP cd hM0 hN rfl m
  have hpcalls := fun m => pcalls_starP hO hty hS hP hPB hplS cd hM0 hN rfl m
  have hvars := varsOk_starP (G := G) (O := O)
    (P := programWithR (dataOf r) Rf r.equations extra fe) hΓ M0 cd hbs []
  refine no_good_model_of_accept_only sound hty
    (Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) hAccept hr hcheck htrust
    (keeps_of_apart hapart)
    (factsHold_of_except_sub
      (fun _ h _ hsub => holds_reachedCovered hO hty hS hP hNA rfl hEnv hbase rfl rfl hE rfl
        (fun q hq => ⟨(hsolP q hq).1, (hsolP q hq).2.imp fun _ hn => ⟨_, hn⟩⟩) hPB hEP hpq hRr hTy
        (hRa bs hbs) (hLs bs hbs) (hFs bs hbs) (hWs bs hbs) (hLcs bs hbs) (hWvs bs hbs) hX h hsub)
      (fun _ h => h)
      (htrustF bs hbs)) _ ⟨hcalls, hvars, hpcalls⟩ ⟨hw, fun t ht => ?_⟩
  by_cases hpb : plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query t = true
  · obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF hpb
    obtain ⟨n, hn⟩ := hqhP q (List.mem_filter.mpr ⟨hq, hqi⟩)
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · rw [htr, tr_of_q hqq]
      exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars
        ((qh_of_q hqq).1 hn) (hasTy_of_q hqq)
    · rw [htr]
      exact bool_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars hpt
        (eval_of_pHolds hpt (qh_conds hn p hp))
  · rcases base_of_check hD hF hB' t ht with h | ⟨q, hq, hpt, htr⟩
    · exact absurd h hpb
    obtain ⟨n, hn⟩ := hsol q hq
    rcases hn with hn | ⟨-, hqi, hqh⟩
    · have hpl' := hpl (by
        simp only [plainCheck, Bool.and_eq_false_iff, List.all_eq_false]
        exact .inr ⟨t, ht, by simpa using hpb⟩)
      rw [htr]
      exact pev hO hty hS hP.data hpl' (fun m => call_ty' hO hty hS hP m) hpt n _ true hEnv hn _ hw
        hcalls (fun _ => hpcalls) hvars
    · obtain ⟨-, q', hq'⟩ := query_ty_of_check hD hF q (List.mem_filter.mpr ⟨hq, hqi⟩)
      rw [htr, tr_of_q hq']
      exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars
        ((qh_of_q hq').1 hqh) (hasTy_of_q hq')

/-- `no_solutionQ_of_reachedTrAtL`, of the solutions where each expression of the query evaluates. -/
theorem no_solution_of_reachedTrAtL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamClos (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 h8 hsol =>
    no_solutionQ_of_reachedTrAtL sound hO hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX vs h1 h2 h3 h4 h5 h6 h7 h8
      (solutionQ_of hsol)

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted at the
values of a solution. The query of an accepted certificate has no solution in the program of the
certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedTrAt {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls)
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs htrustF =>
    no_solution_of_reachedTrAtL (Lc := []) sound hO hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA (wit := false) (fun h => (h (by simp [lamEqClauses])).elim) vs htv hRa hLs hFs hWs (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) htrustF

/-- `no_solution_of_reachedTrAt`, of the solutions in the reading `QH`. -/
theorem no_solutionQ_of_reachedTrAt {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls [] wit)
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs hWv htrustF =>
    no_solutionQ_of_reachedTrAtL (Lc := []) sound hO hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA (wit := wit) (fun h => (h (by simp [lamEqClauses])).elim) vs htv hRa hLs hFs hWs (fun _ _ _ h => by cases h)
      hWv htrustF

/-- The base clauses are true in the models that agree with a solution of the query. -/
theorem base_true_of_solution {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true))
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  intro t ht
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
  obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hplain.2 t ht)
  obtain ⟨n, hn⟩ := hsol q hq
  have ⟨p, hpt, htr, hp⟩ : ∃ p, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p ∧
      feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) p =
        .Ok (.BoolV true) := by
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), eval_of_q hqq _ _ hn⟩
    · exact ⟨p, hpt, htr, eval_of_pHolds hpt (cond_eval q hn p hp)⟩
  obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) hpt _ _ hEnv hp
  rw [htr, hM _ hwf (hA.1 n) hA.2]
  rfl


/-- `base_true_of_solution`, of the solutions in the reading `QH`. -/
theorem base_true_of_solutionQR {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
      hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
      QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, -⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
  intro t ht
  obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hplain.2 t ht)
  obtain ⟨n, hn⟩ := hsol q hq
  have hqh : QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    rcases hn with hn | ⟨_, hn⟩
    · exact .bool hn
    · exact hn
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · rw [htr, tr_of_q hqq]
    exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2
      ((qh_of_q hqq).1 hqh) (hasTy_of_q hqq)
  · rw [htr]
    exact bool_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2 hpt
      (eval_of_pHolds hpt (qh_conds hqh p hp))

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted
(`TrustedFacts`). -/
theorem no_solution_of_reachedTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (reachedCoveredT r Rf Rr typed Ra Ls)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := fun vs htv hRa hLs hFs hWs =>
  no_solution_of_reachedTrAt sound hO hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA vs htv
    hRa hLs hFs hWs fun bs _ => htrustF bs

/-- The query of an accepted certificate has no solution in the program of the certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedA {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed Ra Ls = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1.1 hreached.1.2 hG hU
    hRr hNA (trustedFacts_of_all hreached.2)
/-- What `LamClos` asks of the equation `e` that the certificate decides: all of it but the value
of the variable of the lambda. -/
def lamClosB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    (match Γ.lookup c with
      | some C' => tyEqB D C' C
      | none => false) &&
    (S.any fun s => s.app && decide (s.name = (sigOf e).name) &&
      tysEqB D (s.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      tyEqB D s.ret (sigOf e).ret) &&
    decide ((sigOf e).params.map Prod.fst).Nodup &&
    ((sigOf e).params.all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf e).ret).isSome &&
    decide (infer D S (xs ++ Γ) (bodyOf e) = kind D (sigOf e).ret) &&
    decide (e.params = ptys D (sigOf e).params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)))
  | [] => false

/-- The variables that are bound to values have values. -/
theorem bind_lookup_val : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var (env_vars (Env.Env [] bs)) x = .Ok v
  | [], _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, [], bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    cases h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      exact ⟨v, by simp only [env_vars]; rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw⟩ := bind_lookup_val ps vs bs' hbs' x T hx'
      exact ⟨w, by
        simp only [env_vars] at hw ⊢
        rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw⟩

/-- The variable of the lambda of the equation `e`, its first parameter, has in `env` the same
value of Logos as the closure in `env` of the body of `e` with its other parameters, which is of
the type of the variable. -/
def LamVal (D : List Data) (env : Env) (e : Equation) : Prop :=
  match (sigOf e).params with
  | (c, C) :: xs => ∃ cv, lookup_var (env_vars env) c = .Ok cv ∧
      HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
      trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env)
  | [] => True

theorem lamClos_of_check (hD : DataOk D) (hF : FoData D) {Γ : List (Id × Ty)} {env : Env}
    {e : Equation} (h : lamClosB D S Γ e = true) (hv : LamVal D env e)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    LamClos D S Γ env e := by
  unfold lamClosB at h
  unfold LamVal at hv
  split at h
  · next c C xs hps =>
    rw [hps] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hΓ, s, hs, ⟨⟨happ, hn⟩, hp⟩, hr⟩, hnd⟩, hfr⟩, hk⟩, hi⟩, hpe⟩, hterm⟩ := h
    replace hp := tysEqB_eq hp
    replace hr := tyEqB_eq hr
    replace hΓ : Γ.lookup c = some C := by
      split at hΓ
      · next C' hC' => rw [hC', tyEqB_eq hΓ]
      · cases hΓ
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    rw [hk] at hi
    have hty := infer_sound hD hF S (xs ++ Γ) _ k hi
    rw [← kind_spec hk] at hty
    exact ⟨c, C, xs, s, hps, hΓ, hs, happ, hn, hp, hr, hps ▸ hnd, fun p hp' s' hs' =>
      hfr p (hps ▸ hp') s' hs', hty, hpe, hterm, hvals, hv⟩
  · cases h

/-- The equations of the applications of the lambdas of `r` that are those of closures of their
bodies, up to the values of their variables (`lamClosB`), where the bodies read the variables of
the query that they capture as variables. -/
def lamsOf (r : TermSteps) : List Equation :=
  (r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst }).filter (lamClosB (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))

theorem lamsOf_all (r : TermSteps) : (lamsOf r).all (lamClosB (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true :=
  List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2

/-- The query of an accepted certificate has no solution where its variables of the lambdas of
the equations `Lc` are the closures of their bodies, up to what the script tells apart
(`LamVal`, `lamClosB`): the check also takes the instances of these equations at the applications that
evaluation goes through. The facts that the check doesn't cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedLTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : Lc.all (lamClosB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (reachedCoveredT r Rf [] false [] [] Lc wit)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamVal (dataOf r) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hLv hWv => no_solution_of_reachedTrAtL sound hO hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
    (Rr := []) (Ra := []) (Ls := []) (fun _ h _ => by cases h)
    (fun h => h.elim (fun h => absurd rfl h) (fun h => absurd rfl h)) hX
    vs (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs e he => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      exact lamClos_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc e he) (hLv bs hbs e he) (bind_lookup_val _ vs bs hbs))
    hWv fun bs _ => htrustF bs

/-- `no_solution_of_reachedLTr` where the check covers every fact. -/
theorem no_solution_of_reachedL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf [] false [] [] Lc wit = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : Lc.all (lamClosB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamVal (dataOf r) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedLTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1.1 hreached.1.2 hG hU hLc hX
    (trustedFacts_of_all hreached.2)

/-- `no_solution_of_reachedA` without refinements of results at applied codes. -/
theorem no_solution_of_reachedU {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed [] = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.Det (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv => no_solution_of_reachedA sound hO hty hAccept hr hcheck htrust hsrc hreached hG hU hRr
    (fun h => h.elim hNA fun h => absurd rfl h)
    vs htv (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) fun _ _ h => absurd rfl h

/-- `no_solution_of_reachedU` where the variables of the query may not be of their types in the
program. -/
theorem no_solution_of_reachedX {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckX r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs => no_solution_of_reachedU (typed := false) sound hO hty hAccept hr hcheck htrust hsrc hreached
    hG hU hRr hNA vs (fun h => by cases h)

/-- `no_solution_of_reachedU` where the variables of the query are of their types in the program:
the check takes the instances of the quantifiers that the query assumes at its variables. -/
theorem no_solution_of_reachedT {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckT r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, List.Forall₂ (fun v T => O.Det (.has_type (programWithR (dataOf r) Rf r.equations extra fe)
        (Env.Env [] []) v T) true) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h => no_solution_of_reachedU (typed := true) sound hO hty hAccept hr hcheck htrust hsrc
    hreached hG hU hRr hNA vs (fun _ => h)

/-- `no_solution_of_reachedX` where the results of the free functions have no refinements. -/
theorem no_solution_of_reachedR {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckR r Rf = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedX (Rr := []) sound hO hty hAccept hr hcheck htrust hsrc hreached hG hU
    (fun _ he => by cases he) (fun h => absurd rfl h)

/-- `no_solution_of_reachedR` in the program without refinements. -/
theorem no_solution_of_reached {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simpa only [programWithR_nil] using no_solution_of_reachedR (Rf := []) (fe := .NoFunctionEquality) sound hO hty hAccept hr
    hcheck htrust hsrc hreached hG (by simpa only [programWithR_nil] using hU)

/-- `no_solution_of_reached` for a certificate whose query and equations call only functions that
the equations define: the query has no solution in the program of the equations. -/
theorem no_solution_of_reached_closed {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) (hfree : freeSigs r = [])
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none) :
    ∀ vs, ¬ Solution G O (programOf (dataOf r) r.equations) (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsOf r.equations) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  have h := no_solution_of_reached (G := G) (O := O) sound hO hty hAccept hr hcheck htrust hsrc hreached
    (extra := []) hG (by rw [hfree]; exact ⟨fun s hs => by simp at hs, fun s hs => by simp at hs, ordOk_of_none fun s hs => by simp at hs⟩)
  simpa [hfree, programWith_nil, sigsR] using h

end Inox.Bridge
