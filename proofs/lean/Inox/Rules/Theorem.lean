/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.Sources.Axiom
import Inox.Entailed
import Inox.Reached.Theorem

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

end Theorem

end Inox.Rules
