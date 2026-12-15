/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.Sources.Axiom
import Inox.Entailed
import Inox.Reached.Theorem
import Inox.Rules.EqualityCheck
import Inox.Rules.LamCheck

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
  (Sources.sourceFacts r).contains t || (reachedI r t || enablesI r t || queryI r t)

/-- The guarded definitions `(=> g (= c rhs))` of Booleans as the clauses that their steps make
true beyond their clauses (`Step.Only`): `c` is true where `g` is false, and so `c` itself where
`rhs` is `true` (`guardedTrue` without the targets of `Enables` steps, which mean their starts in
the intended model). -/
def guardedTrueD (r : TermSteps) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | _ => none

/-- The clauses that hold in the intended models of the clauses of the steps: these clauses, the
facts that `baseCovI` covers, the guarded definitions as `guardedTrueD` reads them, that terms of
datatypes are of their constructors (`exhaustClauses`), the clauses with the definitions of values
and of the local symbols of instances in place (`valueClauses`, `substClauses`), and the clauses
of the witnesses of the query (`witClausesV`). -/
def clausesOfI (r : TermSteps) (X : List SmtTerm := []) : List SmtTerm :=
  (extend r.base r.fresh ++ r.facts.filter (baseCovI r)).map __eo_to_smt ++ guardedTrueD r ++
    exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
    substClauses r (baseCovI r) ++
    witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) true ++
    X

/-- The facts that follow from `clausesOfI`, with the literals that the base clauses and the roots
make known (`entailedBy`), also once the definitions of guards or of values are in place
(`guardedSubst`, `plainSubst`). -/
def clausesI (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  Inox.entailedBy [] (clausesOfI r X) r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh (clausesOfI r X) r.baseLits t ||
      plainSubst r.fresh (clausesOfI r X) r.baseLits t)

/-- The facts that the lemmas of the kinds cover in the intended model, with the clauses `X` that
hold in the models that the theorem is about. -/
def coveredIX (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (reachedI r t || (enablesI r t || (queryI r t || clausesI r X t)))

/-- The facts that the lemmas of the kinds cover in the intended model. -/
def coveredI (r : TermSteps) (t : Term) : Bool := coveredIX r [] t

/-- The clauses of the closures of the lambdas of the query (`lamsOf`) that hold where their codes
are the closures of their bodies (`LamCodes`): the values and the failures of the applications
of their dispatchers to them, and the orders of their codes. -/
def lamClausesI (r : TermSteps) : List SmtTerm :=
  closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (lamsOf r) ++
    closFailClauses r (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (lamsOf r) ++
    ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (lamsOf r)

/-- The facts that the lemmas of the kinds cover in the intended models where the codes of the
lambdas of the query are the closures of their bodies. -/
def coveredIL (r : TermSteps) (t : Term) : Bool := coveredIX r (lamClausesI r) t

/-- The facts that `coveredIX` and the equality rules cover in the intended model. -/
def coveredIXEq (r : TermSteps) (eqs : List Id) (X : List SmtTerm) (t : Term) : Bool :=
  coveredIX r X t || equalityI r eqs t

/-- The facts covered by the base rules and equality rules in the intended model. -/
def coveredIEq (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  coveredIXEq r eqs [] t

/-- The facts covered by the base rules, closure clauses, and equality rules. -/
def coveredILEq (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  coveredIXEq r eqs (lamClausesI r) t

/-- The facts covered by the base rules and lambda rules over `sites`. -/
noncomputable def coveredILam (r : TermSteps) (D : List Data) (S : List Sig)
    (sites : List LamSite) (t : Term) : Bool :=
  coveredI r t || lamI r D S sites t

/-- The facts covered by the base rules and lambda rules over capture sites `cs`. -/
noncomputable def coveredICap (r : TermSteps) (D : List Data) (S : List Sig)
    (cs : List CapSite) (t : Term) : Bool :=
  coveredI r t || lamCapI r D S cs t

/-- The facts covered by the base rules, equality rules, and lambda rules over `sites`. -/
noncomputable def coveredIEqLam (r : TermSteps) (eqs : List Id) (D : List Data) (S : List Sig)
    (sites : List LamSite) (t : Term) : Bool :=
  coveredIEq r eqs t || lamI r D S sites t

/-- The facts covered by the base rules, equality rules, and lambda rules over capture sites `cs`. -/
noncomputable def coveredIEqCap (r : TermSteps) (eqs : List Id) (D : List Data) (S : List Sig)
    (cs : List CapSite) (t : Term) : Bool :=
  coveredIEq r eqs t || lamCapI r D S cs t

private theorem mem_append_left' {α : Type _} {xs ys : List α} : xs ⊆ xs ++ ys :=
  fun _ hx => List.mem_append.mpr (.inl hx)

private theorem factsHoldExcept_of_cov {Good1 Good2 : SmtModel → Prop}
    (himpl : ∀ M, Good1 M → Good2 M)
    {cov1 cov2 : Term → Bool} {base : List Term}
    (hcov : ∀ t assums, base ⊆ assums → cov2 t = true → cov1 t = true ∨ Holds Good1 assums t) :
    ∀ {assums facts : List Term}, base ⊆ assums →
      FactsHoldExcept Good2 cov2 assums facts →
      FactsHoldExcept Good1 cov1 assums facts
  | _, [], _, _ => trivial
  | assums, t :: ts, hsub, h => by
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, factsHoldExcept_of_cov himpl hcov (List.Subset.trans hsub mem_append_left') hts⟩
    rcases ht with h2 | hhold
    · exact hcov t assums hsub h2
    · exact .inr fun M hM hsat => hhold M (himpl M hM) hsat

section Theorem
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A fact that `clausesI` accepts holds in the models of the base clauses and the clauses of the
steps where the clauses of `clausesOfI` hold. -/
theorem holds_clausesI (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {X : List SmtTerm} {t : Term}
    (ht : clausesI r X t = true) {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums)
    (hC : ∀ M, Good M → Satisfies M assums → ∀ c ∈ clausesOfI r X,
      __smtx_model_eval M c = SmtValue.Boolean true) :
    Holds Good assums t := by
  intro M hM hsat
  have hK := kSound_baseLits hty hsat.1 fun u hu => hsat.2 u (hsub hu)
  simp only [clausesI, Bool.or_eq_true] at ht
  rcases ht with ht | ht | ht
  · exact Inox.entailedBy_sound hty (eqs := []) (by intro e he; simp at he) hsat.1 (hC M hM hsat)
      hK ht
  · exact guardedSubst_sound hty hsub hsat (hC M hM hsat) hK ht
  · exact plainSubst_sound hty hsub hsat (hC M hM hsat) hK ht

/-- The clauses of `guardedTrueD` hold in the models of the clauses of the steps where each guarded
definition is as its step says (`Step.Only`). -/
theorem guardedTrueD_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hO : ∀ st ∈ r.fresh, isEnablesStep st = false → st.Only M) :
    ∀ c ∈ guardedTrueD r, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
  cases st <;> simp only [reduceCtorEq] at hc
  rename_i a g rhs
  split at hc
  · next hT =>
    cases hc
    have ho := hO _ hst rfl hT.1
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hT.2
    obtain ⟨ba, hba⟩ := eval_bool hty hsat.1 hT.1
    split
    · next hr =>
      subst hr
      cases bg
      · exact ho hbg
      · have hcl := hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))
        simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
        rcases imp_true hcl with h' | h'
        · cases h'
        · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
            (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
            (by simp [__eo_to_smt, __smtx_model_eval])
    cases bg
    · rw [ho hbg] at hba
      cases hba
      simp only [__smtx_model_eval, hbg, ho hbg]
      rfl
    · simp only [__smtx_model_eval, hbg, hba]
      cases ba <;> rfl
  · cases hc

/-- **Enables, of a target after its step, in the intended model.** A fact `(=> b c)` that
`enablesI` accepts holds in the intended models of the clauses of the steps. -/
theorem holds_enablesI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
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
      exact enables_fact_sem hO hTW hty hS hP hEnv hst hcy hchk hbool hbase hE halls hnd hM.1
        (fun st hs t ht => hsub (clause_mem_extend hs ht)) hsat
        (fun st hs => (semOnly_mix_all hs).mpr (hM.2 st hs))
  · cases ht

/-- The rules theorem in the intended model: where the certificate is accepted, the intended model
exists (`intendedCheck`) and the counterexamples of the query are ones in it, no model where the
calls and the variables agree with a solution satisfies the query, given that the facts that the
lemmas of the kinds don't cover (`coveredI`) hold in the intended models. -/
theorem no_agreeing_model_of_rulesK (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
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
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M) (coveredIX r X)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  have hnd : (targetsOf r.fresh).Nodup := by
    simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  have := Justified.factsHoldExcept_weaken (cov1 := fun _ => false) (cov2 := coveredIX r X)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := fun M => Intended G O P D S Γ env r M ∧ K M)
    (fun t ht => .inr fun assums hsub => by
      have hsub' : extend r.base r.fresh ⊆ assums :=
        fun a ha => hsub a (List.mem_append_left _ ha)
      simp only [coveredIX, Bool.or_eq_true] at ht
      rcases ht with (ht | ht) | ht | ht | ht | ht
      · intro M hMK hsat
        exact Sources.holds_sourceFact hO hty hS hP hE hMK.1
          ⟨hsat.1, fun u hu => hsat.2 u (hsub' hu)⟩ (List.contains_iff_mem.mp ht)
      · exact Sources.holds_axiom hty (fun M h hw => hcx M h.1 hw) ht hsub
      · intro M hMK hsat
        exact holds_reachedI hO hTW hty hS hP hEnv hDr hSr hnd hbase hE hEB halls ht hsub' M hMK.1
          hsat
      · intro M hMK hsat
        exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls ht hsub' M hMK.1 hsat
      · intro M hMK hsat
        exact holds_queryI hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE halls hqs ht hsub' M
          hMK.1 hsat
      · refine holds_clausesI hty ht hsub' fun M hMK hsat c hc => ?_
        have hM := hMK.1
        have hKM := hMK.2
        have hext : ∀ u ∈ extend r.base r.fresh,
            __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true :=
          fun u hu => hsat.2 u (hsub' hu)
        have hbc : ∀ u, baseCovI r u = true →
            __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true := by
          intro u hu
          simp only [baseCovI, Bool.or_eq_true] at hu
          rcases hu with hu | (hu | hu) | hu
          · exact Sources.holds_sourceFact hO hty hS hP hE hM ⟨hsat.1, hext⟩
              (List.contains_iff_mem.mp hu)
          · exact holds_reachedI hO hTW hty hS hP hEnv hDr hSr hnd hbase hE hEB halls hu hsub' M
              hM hsat
          · exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls hu hsub' M hM hsat
          · exact holds_queryI hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE halls hqs hu hsub' M
              hM hsat
        simp only [clausesOfI, List.mem_append] at hc
        rcases hc with (((((hc | hc) | hc) | hc) | hc) | hc) | hc
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_append.mp hu with hu | hu
          · exact hext u hu
          · exact hbc u (List.mem_filter.mp hu).2
        · exact guardedTrueD_sound hty hsub' hsat
            (fun st hst _ => by
              have h := hM.2 st hst
              cases st <;> first | exact h | simp_all [isEnablesStep]) c hc
        · exact eval_exhaustClauses hty hsat.1 (hDr ▸ hS.data) _ c hc
        · simp only [valueClauses] at hc
          split at hc
          · cases hc
          · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
            split at hc
            swap
            · cases hc
            next hnb =>
            cases hc
            simp only [Bool.and_eq_true] at hnb
            have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
                M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
              intro e he'
              obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
              cases st <;> simp only [reduceCtorEq] at hb
              rename_i c' u'
              exact defBinding_sound hty hsat.1 hb
                (hext _ (clause_mem_extend (t := Extend.mkEq c' u') hst
                  (List.mem_singleton.mpr rfl)))
            rw [eval_substN hσ _ _ hnb.2]
            exact hext u hu
        · simp only [substClauses, List.mem_map, List.mem_filter, Bool.or_eq_true,
            Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
          obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hc
          rw [← eval_of_substituted hty hsub' hsat hq]
          rcases hq' with hq' | hq'
          · exact hext _ hq'
          · exact hbc _ hq'
        · subst hDr hSr hΓr
          exact witClausesV_sound hS hP hty hEnv hM.1 hsat.1 (fun _ => hWv) c hc
        · exact hX M hM hKM ⟨hsat.1, hext⟩ c hc)
    [] r.facts (by simp) (by simpa using hfacts)
  exact no_agreeing_model_of_intendedK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hbase hE halls hK (factsHold_of_except_sub (covered := fun _ => false)
      (ctx := extend r.base r.fresh) (fun _ ht => by cases ht) (fun _ h => h)
      (by simpa using this))

/-- The rules theorem in the intended model (`no_agreeing_model_of_rulesK` where every intended
model counts). -/
theorem no_agreeing_model_of_rulesI (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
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
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredI r)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    (X := []) (fun _ _ _ _ c hc => by simp at hc)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

/-- **The rules theorem, with the lambdas of the query.** `no_agreeing_model_of_rulesK` in the
intended models where the codes of the lambdas of the query (`lamsOf`) are the closures of their
bodies (`LamCodes`), which also cover the clauses of their closures (`lamClausesI`). -/
theorem no_agreeing_model_of_rulesL (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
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
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : CodesFresh D S Γ r (lamsOf r))
    (hLc : ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1)
    (hfacts : FactsHoldExcept
      (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M) (coveredIL r)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs (keeps_codes hcodes) (X := lamClausesI r)
    (fun M hM hk hsat c hc => by
      have hL : ∀ q ∈ lamEnvs Γ env (lamsOf r), LamClos D S Γ env M q.2.1 q.2.2 q.1 :=
        fun q hq => lamClos_of hq (hLc q hq) hM.1.2.1 hk
      simp only [lamClausesI, List.mem_append] at hc
      subst hDr hSr hΓr
      rcases hc with (hc | hc) | hc
      · exact closValClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
      · exact closFailClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
      · exact ordClauses_sound hP hEnv hM.1 hL c hc)
    hfacts

/-- Intended-model soundness with an invariant `K`, extra clauses `X`, and equality laws `eqIds`. -/
theorem no_agreeing_model_of_rulesKEq
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heq : EqLaws G O P D S eqIds)
    {K : SmtModel → Prop}
    (hK : ∀ st ∈ r.fresh, KeepsConst K st.const)
    {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredIXEq r eqIds X) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs hK hX
    (factsHoldExcept_of_cov (fun _ h => h) (fun t assums hsub hc => by
      simp only [coveredIXEq, Bool.or_eq_true] at hc
      rcases hc with hix | heqt
      · exact .inl hix
      · exact .inr fun M ⟨hI, _⟩ hsat =>
          holds_equalityI hO hTW hty hS hP hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE halls heq heqt hsub M hI hsat)
      (fun _ hx => hx) hfacts)

/-- Intended-model soundness with base rules and equality laws `eqIds`. -/
theorem no_agreeing_model_of_rulesEq
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heq : EqLaws G O P D S eqIds)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredIEq r eqIds)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base :=
  fun M hM =>
    no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
      hbase hE hEB halls hcx hΓr hWv hpw hqs heq
      (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (X := [])
      (fun _ _ _ _ _ hc => by simp at hc)
      (factsHoldExcept_of_cov (fun _ h => h.1) (fun _ _ _ hc => .inl hc)
        (fun _ hx => hx) hfacts)
      M hM trivial

/-- Intended-model soundness with closure clauses `lamClausesI r` and equality laws `eqIds`. -/
theorem no_agreeing_model_of_rulesLEq
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : CodesFresh D S Γ r (lamsOf r))
    (hLc : ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1)
    {eqIds : List Id} (heq : EqLaws G O P D S eqIds)
    (hfacts : FactsHoldExcept
      (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M) (coveredILEq r eqIds)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs heq (keeps_codes hcodes) (X := lamClausesI r)
    (fun M hM hk hsat c hc => by
      have hL : ∀ q ∈ lamEnvs Γ env (lamsOf r), LamClos D S Γ env M q.2.1 q.2.2 q.1 :=
        fun q hq => lamClos_of hq (hLc q hq) hM.1.2.1 hk
      simp only [lamClausesI, List.mem_append] at hc
      subst hDr hSr hΓr
      rcases hc with (hc | hc) | hc
      · exact closValClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
      · exact closFailClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
      · exact ordClauses_sound hP hEnv hM.1 hL c hc)
    hfacts

end Theorem

section TheoremClasses

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Intended-model soundness with lambda rules over `sites` under `FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesLam
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    (hSiteK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S sites M ∧ SiteVarsOk D sites M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M)
        (coveredILam r D S sites) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S sites M → SiteVarsOk D sites M →
       ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  intro M hAg hLS hSV
  refine no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs hSiteK (X := [])
    (fun _ _ _ _ _ hc => by simp at hc)
    (factsHoldExcept_of_cov (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun t assums hsub hc => by
      simp only [coveredILam, Bool.or_eq_true] at hc
      rcases hc with hi | hlam
      · exact .inl hi
      · exact .inr fun M hM hsat =>
          holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls hSiteEnv hSiteTys hlam hsub M ⟨⟨hM.1, hM.2.1⟩, hM.2.2⟩ hsat)
      (fun _ hx => hx) hfacts)
    M hAg ⟨hLS, hSV⟩

/-- Intended-model soundness with lambda rules over capture sites `cs` under `FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesCap
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {cs : List CapSite} (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    (hCapK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M)
        (coveredICap r D S cs) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S (cs.map (·.site)) M →
       SiteVarsOk D (cs.map (·.site)) M → CapVarsOk D cs M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  intro M hAg hLS hSV hCap
  refine no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs hCapK (X := [])
    (fun _ _ _ _ _ hc => by simp at hc)
    (factsHoldExcept_of_cov (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun t assums hsub hc => by
      simp only [coveredICap, Bool.or_eq_true] at hc
      rcases hc with hi | hlam
      · exact .inl hi
      · exact .inr fun M hM hsat =>
          holds_lamCapI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls hSiteEnv hSiteTys hlam hsub M ⟨⟨hM.1, hM.2.1⟩, hM.2.2⟩ hsat)
      (fun _ hx => hx) hfacts)
    M hAg ⟨hLS, hSV, hCap⟩

/-- Intended-model soundness combining equality laws `eqIds` and lambda rules over `sites` under
`FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesEqLam
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    (hSiteK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S sites M ∧ SiteVarsOk D sites M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M)
        (coveredIEqLam r eqIds D S sites) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S sites M → SiteVarsOk D sites M →
       ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  intro M hAg hLS hSV
  refine no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs heq hSiteK (X := [])
    (fun _ _ _ _ _ hc => by simp at hc)
    (factsHoldExcept_of_cov (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun t assums hsub hc => by
      simp only [coveredIEqLam, Bool.or_eq_true] at hc
      rcases hc with hieq | hlam
      · exact .inl hieq
      · exact .inr fun M hM hsat =>
          holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls hSiteEnv hSiteTys hlam hsub M ⟨⟨hM.1, hM.2.1⟩, hM.2.2⟩ hsat)
      (fun _ hx => hx) hfacts)
    M hAg ⟨hLS, hSV⟩

/-- Intended-model soundness combining equality laws `eqIds` and lambda rules over capture sites `cs`
under `FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesEqCap
    (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    {cs : List CapSite} (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    (hCapK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M)
        (coveredIEqCap r eqIds D S cs) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S (cs.map (·.site)) M →
       SiteVarsOk D (cs.map (·.site)) M → CapVarsOk D cs M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  intro M hAg hLS hSV hCap
  refine no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr hSr
    hbase hE hEB halls hcx hΓr hWv hpw hqs heq hCapK (X := [])
    (fun _ _ _ _ _ hc => by simp at hc)
    (factsHoldExcept_of_cov (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun t assums hsub hc => by
      simp only [coveredIEqCap, Bool.or_eq_true] at hc
      rcases hc with hieq | hlam
      · exact .inl hieq
      · exact .inr fun M hM hsat =>
          holds_lamCapI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls hSiteEnv hSiteTys hlam hsub M ⟨⟨hM.1, hM.2.1⟩, hM.2.2⟩ hsat)
      (fun _ hx => hx) hfacts)
    M hAg ⟨hLS, hSV, hCap⟩

end TheoremClasses

end Inox.Rules
