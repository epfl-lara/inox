/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sources.Check
import Inox.Rules.Model
import Inox.Reached.Sound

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
open Inox.Model
open Inox.Semantics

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

/-! ## The instances of the equations at the calls that the starts give values -/

section Started
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A call that `startedCall` accepts gives a value, where the calls of the starts that hold do. -/
theorem called_of_startedCall (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {starts : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M starts)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : startedCall eqs starts K c = true) : Called G O P D S M c := by
  simp only [startedCall, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨q, hq, hk, hc⟩ := h
  have hpar := hJ q hq (hK _ (known_mem hk))
  rcases hc with rfl | hc
  · exact hpar
  · exact called_of_reachesBody hO hty hS hP hE hw hcalls hK hpar hc

/-- The instances of the defining equations of functions that `eqInstS` accepts hold in a model
where the calls agree and the calls of the starts that hold give values. -/
theorem eqInstOk_of_inv (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {starts : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M starts) :
    EqInstOk eqs starts M := by
  intro K hK φ h
  unfold eqInstS at h
  split at h
  · next lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨hst, e, he, hinst, hhead⟩ := h
    have hcalled := called_of_startedCall hO hty hS hP hE hw hcalls hJ hK hst
    simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
    obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
    obtain ⟨hσ, htyped⟩ := params_of_paramsB hty hw hparams
    have hgood := goodOn_callsV hO hty hS hP hE hw hcalls e he _ htyped
    rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
    refine hgood.2 ?_
    intro s hs hfor
    obtain ⟨s', hs', us, vs, hl, hus, hvs, n, v, hcall⟩ := hcalled
    obtain ⟨-, body, hbody, _, _, hterm⟩ := hfor
    rw [hl] at hhead ⊢
    simp only [lhsOf, hterm, smtHead_spine, smtHead, smtArgs_spine, smtArgs,
      List.nil_append] at hhead ⊢
    have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
    subst hss
    exact ⟨vs, hvs, hus, n, v, hcall.call hP hs hbody⟩
  · simp at h

/-! ## The starts, in the intended model -/

omit [FunTyping] [FunCodes] in
theorem noBinder_spine : ∀ (us : List SmtTerm) (f : SmtTerm), noBinder (spine f us) = true →
    noBinder f = true ∧ ∀ u ∈ us, noBinder u = true
  | [], f, h => ⟨by simpa [spine] using h, fun _ hu => absurd hu List.not_mem_nil⟩
  | a :: as, f, h => by
    rw [spine] at h
    obtain ⟨h1, h2⟩ := noBinder_spine as _ h
    simp only [noBinder, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h1.2
    · exact h2 u hu

/-- A call stays a call that gives a value once definitions that hold are put in place in it,
where they keep its function. -/
theorem called_subst2 {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2)
    {c : SmtTerm} (hc : Called G O P D S M c) (hB : substB σ c = true)
    (hh : subst2 σ (smtHead c) = smtHead c) : Called G O P D S M (subst2 σ c) := by
  obtain ⟨s, hs, us, vs, rfl, hus, hvs, hres⟩ := hc
  simp only [substB, Bool.and_eq_true] at hB
  rw [smtHead_spine] at hh
  simp only [smtHead] at hh
  have hn1 := (noBinder_spine _ _ hB.1).2
  rw [substSmt_spine] at hB
  have hn2 := (noBinder_spine _ _ hB.2).2
  refine ⟨s, hs, us.map (subst2 σ), vs, ?_, ?_, hvs, hres⟩
  · simp only [subst2, substSmt_spine, List.map_map, Function.comp_def]
    simp only [subst2] at hh
    rw [hh]
    rfl
  · rw [← hus, List.map_map]
    apply List.map_congr_left
    intro u hu
    exact eval_subst2 hσ (by
      simp only [substB, Bool.and_eq_true]
      exact ⟨hn1 u hu, hn2 _ (List.mem_map_of_mem hu)⟩)

omit [FunTyping] [FunCodes] in
theorem enables_of_mem_targetsOf {c : Term} {sts : List Step} (h : c ∈ targetsOf sts) :
    ∃ bs, Step.enables c bs ∈ sts := by
  simp only [targetsOf, List.mem_filterMap] at h
  obtain ⟨st, hst, h⟩ := h
  cases st <;> simp at h
  subst h
  exact ⟨_, hst⟩

/-- In an intended model, the calls of the starts that `semStarts` keeps, with the definitions in
place, give values where their starts hold. -/
theorem inv_semStarts {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hM : Intended G O P D S Γ env r M) {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    Inv G O P D S M ((semStarts r σ).map fun q => (subst2 σ q.1, subst2 σ q.2)) := by
  intro q hq hq1
  obtain ⟨⟨st, c0⟩, hmem, rfl⟩ := List.mem_map.mp hq
  simp only [semStarts, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hmem
  obtain ⟨hcand, ⟨⟨htg, hb1⟩, hb2⟩, hh⟩ := hmem
  simp only at hq1
  rw [eval_subst2 hσ hb1] at hq1
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htg
  obtain ⟨bs, hst⟩ := enables_of_mem_targetsOf ht
  have hsem := hM.2 _ hst
  simp only [SemOnly, StartMeans, callMeans] at hsem
  exact called_subst2 hσ (hsem.1 hq1 (__eo_to_smt t, c0) hcand rfl) hb2 hh

/-! ## The clauses of the instances -/

/-- The clauses of the instances that `sourceFacts` accepts hold in the intended models where the
base clauses and the clauses of the fresh-symbol steps hold. -/
theorem holds_sourceFact (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel}
    (hM : Intended G O P D S Γ env r M) (hsat : Satisfies M (extend r.base r.fresh))
    {t : Term} (ht : t ∈ sourceFacts r) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceFacts, List.mem_flatMap, List.mem_filter] at ht
  obtain ⟨⟨defs, cs⟩, _, _, hc⟩ := ht
  have hK : KSound M r.baseLits := kSound_baseLits hty hsat.1 hsat.2
  have hσ : ∀ e ∈ ((defs ++ r.typingCalls).filter
      (Std.HashSet.ofList (extend r.base r.fresh)).contains).filterMap defBinding,
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he
    obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
    simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
    exact defBinding_sound hty hsat.1 hb (hsat.2 d hd.2)
  exact srcClause_sound hty hsat.1 hσ
    (eqInstOk_of_inv hO hty hS hP hE hsat.1 hM.1.1 (inv_semStarts hM hσ)) hK hc

/-- `no_agreeing_model_of_intended`, with the clauses of the instances that the source check
accepts (`sourceFacts`) covered: they hold in the intended models (`holds_sourceFact`), so only
the other facts are left to hold there. -/
theorem no_agreeing_model_of_sources (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (fun t => (sourceFacts r).contains t)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies _M r.base :=
  no_agreeing_model_of_intended sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hbase
    hE halls (factsHold_of_except_sub (fun _t ht _assums hsub M hM hsat =>
      holds_sourceFact hO hty hS hP hE hM ⟨hsat.1, fun u hu => hsat.2 u (hsub hu)⟩
        (List.contains_iff_mem.mp ht)) (fun _ h => h) hfacts)

end Started

end Inox.Sources
