/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Enables
public import Inox.Rules.ModelCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The intended model of a solution

The plan of `doc/rules.md` proves each kind of rule sound in one model, the intended model `M σ`
of a solution `σ` of the query, rather than in every model of the clauses before it. This module
defines that model, as the models that it selects, and proves that one extends any model of the
base clauses where the calls and the variables agree with `σ`.

In it:
- the variables and the calls of the functions of the program are their values in `σ`
  (`Agrees`);
- the start of an `Unfold` instance of a template whose source is a call, which is the target of
  the `Enables` rules that reach the instance, means that this call gives a value (`StartMeans`).
  The certificate gives the start and the call of each such instance (`TermSteps.starts`, read
  from the instance's blocker and its template's source), so the meaning comes from the
  template and not from the shapes of the clauses around it, as `callCands` reads it;
- the start of any other instance, or one whose blockers aren't shown to reach its call, or whose step doesn't depend
  on itself through others and has all the blockers of the target, means that one of its blockers holds. Which targets have which meaning is chosen target by target
  (`semTargets`);
- every other symbol that a step introduces is what its step makes it (`Step.Only`): a defined
  symbol, such as a local blocker or value of an instance, is its definition, a `Hypothesis`
  literal is `false`.

The meaning of a call doesn't depend on the order of the steps, and steps that depend on each other
follow the others as a block (`extend_sat_block`), so cycles of steps are no problem.

The model exists where each `Enables` step's blockers imply its target's meaning, which is the
lemma of the kind `Enables`, and where the steps are fresh. `intendedCheck`
(`Inox/Rules/ModelCheck.lean`) decides it, `extend_sat_intended` gives the model, and
`no_agreeing_model_of_intended` concludes: an accepted certificate has no model where the calls and
the variables agree with a solution, given that its facts hold in the intended models
(`Intended`). The lemmas of the other kinds are about these models.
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

section Model
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D S) in
/-- The meaning of the target `c` in the intended model: that each call of an instance that it
starts gives a value, for a target of `semTargets`, and that one of its blockers holds, for any
other. -/
def StartMeans (r : TermSteps) (c : Term) (M : SmtModel) : Prop :=
  mixMeans G O P D S r.fresh (startCands r) (semTargets r) c M

theorem startMeans_sem {r : TermSteps} {c : Term} {M : SmtModel}
    (hc : isCyc (semTargets r) c = true) :
    StartMeans G O P D S r c M ↔ callMeans G O P D S (startCands r) c M := by
  simp only [StartMeans, mixMeans, hc, ↓reduceIte]

variable (G O P D S) in
/-- The intended models of a solution `env` of the query `Γ`: the calls and the variables agree
with it, each target of an `Enables` step holds exactly where its meaning does (`StartMeans`), and
each other step is as `Step.Only` says. `CondOk` says that the query evaluates in the solution, so that the calls in the
conditions of its assumptions give values. -/
def Intended (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (M : SmtModel) : Prop :=
  Agrees G O P D S Γ env M ∧ (∀ st ∈ r.fresh, SemOnly (StartMeans G O P D S r) st M) ∧ CondOk G O P D S Γ env r

/-- The calls of the starts give values where their targets hold, in the intended models. -/
theorem inv_startsI {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hM : Intended G O P D S Γ env r M) : Inv G O P D S M (startsI r) :=
  inv_sem (all := r.fresh) hM.2.1

/-! ## The intended model exists -/

theorem termsBefore_clauses {c : Term} {bs : List Term} {assums : List Term}
    (hsub : ∀ t ∈ (Step.enables c bs).clauses, t ∈ assums) : termsBefore bs assums = true := by
  simp only [termsBefore, List.all_eq_true, List.any_eq_true]
  intro b hb p hp
  refine ⟨mkImp b c, hsub _ (List.mem_map_of_mem hb), ?_⟩
  have hm : mentions p.1 p.2 (__eo_to_smt b) = true :=
    ((mem_addConsts [] p.1 p.2 _).mp hp).resolve_left List.not_mem_nil
  simp [eo_to_smt_mkImp, mentions, hm]

/-- The steps of the value strata of `strataFreshB` are definitions of values. -/
theorem strataFreshB_val {sem : Term → Bool} : ∀ {strata : List BlockStratum}
    {names : Std.HashSet native_String}, strataFreshB sem strata names = true →
      ∀ st, BlockStratum.val st ∈ strata → (valStepConst st).isSome = true
  | [], _, _, _, hm => by cases hm
  | .val st' :: rest, names, h, st, hm => by
    simp only [strataFreshB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      unfold valStepFreshB at h
      split at h
      · next hv => rw [hv]; rfl
      · cases h.1
    · exact strataFreshB_val h.2 st hm
  | .bool sts :: rest, names, h, st, hm => by
    simp only [strataFreshB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact strataFreshB_val h.2 st hm

/-- What `strataEnablesOkB` gives of the strata of a block: the `Enables` steps of its `.bool`
strata have blockers, and the meanings of their targets that mean their calls are about the clauses
before them (`StrataMeansKeeps`), and hold where one of their blockers does (`StrataBl`). -/
theorem strata_obligations [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps} {cands : List (SmtTerm × SmtTerm)}
    {cyc : List SmtTerm} {all : List Step} (hnd : (targetsOf all).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    {Good : SmtModel → Prop} (hgoodA : ∀ M, Good M → Agrees G O P D S Γ env M) :
    ∀ (strata : List BlockStratum) (done : List Step) (assums : List Term),
      (∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) → (∀ st ∈ done, st ∈ all) →
      (∀ st ∈ strata.flatMap BlockStratum.steps, st ∈ all) →
      strataEnablesOkB (condSrcOf r) (pathsOf r) cands cyc done assums strata = true →
      (∀ sts, BlockStratum.bool sts ∈ strata → ∀ c bs, Step.enables c bs ∈ sts → bs ≠ [] ∧
        (isCyc cyc c = true → MeansKeeps (mixMeans G O P D S all cands cyc) c
          (assums ++ (strata.flatMap BlockStratum.steps).flatMap Step.clauses))) ∧
      StrataMeansKeeps (isCyc cyc) (mixMeans G O P D S all cands cyc) strata assums ∧
      StrataBl (isCyc cyc) (mixMeans G O P D S all cands cyc) Good strata done assums
  | [], _, _, _, _, _, _ => ⟨fun _ h => (by cases h), trivial, trivial⟩
  | .val st :: rest, done, assums, hsub, hdin, hin, hchk => by
    have hsub' : ∀ st0 ∈ done ++ [st], ∀ t ∈ st0.clauses, t ∈ assums ++ st.clauses := by
      intro st0 h t ht
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hsub st0 h t ht)
      · rw [List.mem_singleton.mp h] at ht; exact List.mem_append_right _ ht
    obtain ⟨h1, h2, h3⟩ := strata_obligations hO hTW hty hS hP hEnv hnd hbase hE halls hcs hgoodA
      rest (done ++ [st]) (assums ++ st.clauses) hsub'
      (fun st0 h => (List.mem_append.mp h).elim (hdin st0)
        fun h => hin st0 (by rw [List.mem_singleton.mp h]; simp [BlockStratum.steps]))
      (fun st0 h => hin st0 (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h)) hchk
    refine ⟨fun sts hsts c bs h => ?_, h2, h3⟩
    rcases List.mem_cons.mp hsts with hsts | hsts
    · cases hsts
    · obtain ⟨hne, hk⟩ := h1 sts hsts c bs h
      exact ⟨hne, fun hc => (hk hc).mono fun a ha => by
        simpa [BlockStratum.steps, List.flatMap_append, List.append_assoc] using ha⟩
  | .bool sts :: rest, done, assums, hsub, hdin, hin, hchk => by
    simp only [strataEnablesOkB, Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨hen, hchk⟩ := hchk
    have hins : ∀ st ∈ sts, st ∈ all := fun st h => hin st (by simp [BlockStratum.steps, h])
    have hdin' : ∀ st ∈ done ++ sts, st ∈ all := fun st h =>
      (List.mem_append.mp h).elim (hdin st) (hins st)
    have hsub' : ∀ st0 ∈ done ++ sts, ∀ t ∈ st0.clauses, t ∈ assums ++ sts.flatMap Step.clauses := by
      intro st0 h t ht
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hsub st0 h t ht)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h, ht⟩)
    have hen' : ∀ c bks, Step.enables c bks ∈ sts → bks ≠ [] ∧ (isCyc cyc c = true →
        callsBefore cands c assums = true ∧ enablesSemB r cands cyc (done ++ sts) c bks = true) := by
      intro c bks h
      have h' := hen _ h
      simp only [enablesOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at h'
      refine ⟨h'.1, fun hcy => ?_⟩
      rcases h'.2 with h'' | h''
      · rw [hcy] at h''; cases h''
      · exact h''
    obtain ⟨h1, h2, h3⟩ := strata_obligations hO hTW hty hS hP hEnv hnd hbase hE halls hcs hgoodA
      rest (done ++ sts) (assums ++ sts.flatMap Step.clauses) hsub' hdin'
      (fun st0 h => hin st0 (by simp only [List.flatMap_cons, List.mem_append]; exact .inr h)) hchk
    refine ⟨fun sts' hsts c bs h => ?_, ⟨fun c bks h hcy => mix_keeps_cyc hcy ((hen' c bks h).2 hcy).1, h2⟩,
      ⟨?_, h3⟩⟩
    · rcases List.mem_cons.mp hsts with hsts | hsts
      · cases hsts
        refine ⟨(hen' c bs h).1, fun hc => (mix_keeps_cyc hc ((hen' c bs h).2 hc).1).mono fun a ha => ?_⟩
        exact List.mem_append_left _ ha
      · obtain ⟨hne, hk⟩ := h1 sts' hsts c bs h
        exact ⟨hne, fun hc => (hk hc).mono fun a ha => by
          simpa [BlockStratum.steps, List.flatMap_append, List.append_assoc] using ha⟩
    · intro M' hM hd hs hpre c bks h hcy b0 hb0 hbv
      simp only [mixMeans, hcy, ↓reduceIte]
      refine enables_sem_obligation_of hO hTW hty hS hP hEnv ((hen' c bks h).2 hcy).2 hbase hE
        halls hcs hnd hdin' (hgoodA M' hM) hs.1 (fun c' rhs h' => ?_) (fun c' g rhs h' => ?_) (fun st h' => ?_) b0
        hb0 hbv
      · rcases List.mem_append.mp h' with h' | h'
        · exact hs.2 _ (hsub _ h' _ (by simp [Step.clauses]))
        · exact (hpre _ h').1 _ (by simp [Step.clauses])
      · rcases List.mem_append.mp h' with h' | h'
        · exact hs.2 _ (hsub _ h' _ (by simp [Step.clauses]))
        · exact (hpre _ h').1 _ (by simp [Step.clauses])
      · rcases List.mem_append.mp h' with h' | h'
        · exact hd st h'
        · have := hpre st h'
          cases st <;> first | exact this.2 | exact this

/-- A block of steps that `valBlocksOkB` accepts extends a model of the clauses before it that `Good`
selects, with the meanings of the targets of the steps before it and of its own. -/
theorem extend_sat_blocks [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps} {cands : List (SmtTerm × SmtTerm)}
    {cyc : List SmtTerm} {all : List Step} (hnd : (targetsOf all).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    {Good : SmtModel → Prop} (hgoodA : ∀ M, Good M → Agrees G O P D S Γ env M) :
    ∀ (blocks : List (List Step)) (names : Std.HashSet native_String) (done : List Step)
      (assums : List Term), NamesCover names assums →
      (∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) →
      (∀ st ∈ done, SemKept (mixMeans G O P D S all cands cyc) st assums) →
      (∀ st ∈ done, st ∈ all) → (∀ st ∈ blocks.flatten, st ∈ all) →
      (∀ st ∈ blocks.flatten, KeepsConst Good st.const) →
      valBlocksOkB (condSrcOf r) (pathsOf r) cands cyc names done assums blocks = true →
      ∀ M, Good M → Satisfies M assums →
        (∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) →
        ∃ M', Good M' ∧ Satisfies M' (assums ++ blocks.flatten.flatMap Step.clauses) ∧
          ∀ st ∈ done ++ blocks.flatten, SemOnly (mixMeans G O P D S all cands cyc) st M'
  | [], _, done, assums, _, _, _, _, _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, by simpa using hsat, fun st h => hdone st (by simpa using h)⟩
  | b :: bs, names, done, assums, hcov, hsub, hkept, hdin, hin, hk, hchk, M, hgood, hsat, hdone => by
    simp only [valBlocksOkB, Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨hb, hrest⟩ := hchk
    have hinb : ∀ st ∈ b, st ∈ all := fun st h => hin st (by simp [h])
    have hkb : ∀ st ∈ b, KeepsConst Good st.const := fun st h => hk st (by simp [h])
    have hsub' : ∀ st ∈ done ++ b, ∀ t ∈ st.clauses, t ∈ assums ++ b.flatMap Step.clauses := by
      intro st h t ht
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hsub st h t ht)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, h, ht⟩)
    have hstep : ∃ M', Good M' ∧ Satisfies M' (assums ++ b.flatMap Step.clauses) ∧
        (∀ st ∈ done ++ b, SemOnly (mixMeans G O P D S all cands cyc) st M') ∧
        ∀ c bks, Step.enables c bks ∈ b → bks ≠ [] ∧ (isCyc cyc c = true →
          MeansKeeps (mixMeans G O P D S all cands cyc) c (assums ++ b.flatMap Step.clauses)) := by
      have hokE : ∀ d c bks, enablesOkB (condSrcOf r) (pathsOf r) cands cyc d assums (.enables c bks) = true →
          bks ≠ [] ∧ (isCyc cyc c = true →
            MeansKeeps (mixMeans G O P D S all cands cyc) c (assums ++ b.flatMap Step.clauses)) := by
        intro d c bks h'
        simp only [enablesOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at h'
        refine ⟨h'.1, fun hcy => (mix_keeps_cyc hcy ?_).mono fun a ha => List.mem_append_left _ ha⟩
        rcases h'.2 with h'' | h''
        · rw [hcy] at h''; cases h''
        · exact h''.1
      rcases hb with (hb | hb) | hb
      · split at hb
        case h_2 => cases hb
        next st =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨hf, hen⟩, hbef⟩ := hb
        have hfresh := fresh_of_freshB hcov hf
        have hks := hkb st List.mem_cons_self
        have hok : SemOk Good (mixMeans G O P D S all cands cyc) done st assums := by
          cases st
          case fact => exact absurd hfresh.1 (by simp [Step.isFact])
          case enables c bks =>
            simp only [enablesOkB, blockersBefore, Bool.and_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', List.isEmpty_eq_false_iff] at hen hbef
            obtain ⟨hne, hsem⟩ := hen
            have hst := hinb _ List.mem_cons_self
            cases hcy : isCyc cyc c
            · refine ⟨hfresh, hks, hne, mix_keeps_blockers hnd hst (by simp [hcy])
                (hbef.resolve_left (by simp [hcy])), fun M _ _ _ b hb hbv => ?_⟩
              simp only [mixMeans, hcy, blockersOf_eq hnd hst]
              exact ⟨b, hb, hbv⟩
            · obtain ⟨hcb, hreach⟩ := hsem.resolve_left (by simp [hcy])
              refine ⟨hfresh, hks, hne, mix_keeps_cyc hcy hcb, fun M hM hs hd b hb hbv => ?_⟩
              simp only [mixMeans, hcy, ↓reduceIte]
              exact enables_sem_obligation hO hTW hty hS hP hEnv hreach hbase hE halls hcs hnd hdin
                (hgoodA M hM) hsub hs hd b hb hbv
          all_goals exact ⟨hfresh, hks⟩
        obtain ⟨M', hg', hs', _, ho, hold⟩ := extends_sem hty hok hgood hsat
          (fun st0 h0 => ⟨hsub st0 h0, hkept st0 h0, hdone st0 h0⟩)
        refine ⟨M', hg', by simpa using hs', fun st0 h0 => ?_, fun c bks h0 => ?_⟩
        · rcases List.mem_append.mp h0 with h0 | h0
          · exact hold st0 h0
          · rw [List.mem_singleton.mp h0]; exact ho
        · rw [← List.mem_singleton.mp h0] at hen
          exact hokE _ c bks hen
      · simp only [List.all_eq_true] at hb
        obtain ⟨hfb, hen⟩ := hb
        have hfresh := blockFresh_of_blockFreshB hcov hfb
        have hen' : ∀ c bks, Step.enables c bks ∈ b → isCyc cyc c = true →
            callsBefore cands c assums = true ∧
              enablesSemB r cands cyc (done ++ b) c bks = true := by
          intro c bks h hcy
          have h' := hen _ h
          simp only [enablesOkB, hcy, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
          exact h'.2
        have hdin' : ∀ st ∈ done ++ b, st ∈ all := fun st h =>
          (List.mem_append.mp h).elim (hdin st) (hinb st)
        obtain ⟨M', ⟨hg', hd'⟩, hs', ho⟩ := extend_sat_block hty
          (Good := fun M => Good M ∧ ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M)
          (sem := isCyc cyc) (means := mixMeans G O P D S all cands cyc) hfresh
          (by
            intro st hst s T hc M v ⟨hM, hd⟩
            obtain ⟨s', hs', hu, ha, _, _⟩ := hfresh.2.2 st hst
            have hc' := step_const_eq_of_cycleStepConst hs'
            rw [hc] at hc'
            cases hc'
            exact ⟨hkb st hst s .Bool hc M v hM, fun st0 h0 =>
              semOnly_setConst (hsub st0 h0) (hkept st0 h0) hu ha v (hd st0 h0)⟩)
          (fun c bks h hcy => mix_keeps_cyc hcy (hen' c bks h hcy).1)
          (fun c bks h hcy M' => by
            simp only [mixMeans, hcy, blockersOf_eq hnd (hinb _ h)]
            exact Iff.rfl)
          (by
            intro M' ⟨hM, hd⟩ hs hpre c bks h hcy b0 hb0 hbv
            simp only [mixMeans, hcy, ↓reduceIte]
            refine enables_sem_obligation_of hO hTW hty hS hP hEnv (hen' c bks h hcy).2 hbase hE
              halls hcs hnd hdin' (hgoodA M' hM) hs.1 (fun c' rhs h' => ?_) (fun c' g rhs h' => ?_)
              (fun st h' => ?_) b0 hb0 hbv
            · rcases List.mem_append.mp h' with h' | h'
              · exact hs.2 _ (hsub _ h' _ (by simp [Step.clauses]))
              · exact (hpre _ h').1 _ (by simp [Step.clauses])
            · rcases List.mem_append.mp h' with h' | h'
              · exact hs.2 _ (hsub _ h' _ (by simp [Step.clauses]))
              · exact (hpre _ h').1 _ (by simp [Step.clauses])
            · rcases List.mem_append.mp h' with h' | h'
              · exact hd st h'
              · have := hpre st h'
                cases st <;> first | exact this.2 | exact this)
          ⟨hgood, hdone⟩ hsat
        exact ⟨M', hg', hs', fun st h => (List.mem_append.mp h).elim (hd' st) (ho st),
          fun c bks h => hokE _ c bks (hen _ h)⟩
      · split at hb
        case h_2 => cases hb
        next strata hstr =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hfs, hse⟩ := hb
        have hmem := mem_stratifyBlock hstr
        obtain ⟨h1, h2, h3⟩ := strata_obligations hO hTW hty hS hP hEnv hnd hbase hE halls hcs hgoodA
          strata done assums hsub hdin (fun st h => hinb st ((hmem st).mp h)) hse
        obtain ⟨M', hg', hs', ho'⟩ := extend_sat_strata hty (Good := Good)
          (strataFresh_of_strataFreshB hcov hfs) hsub hkept
          (fun st h => hkb st ((hmem st).mp h))
          (fun sts hsts c bs h => (h1 sts hsts c bs h).1) h2
          (fun sts hsts c bs h hcy M' => by
            have hst := hinb _ ((hmem _).mp (List.mem_flatMap.mpr ⟨_, hsts, h⟩))
            simp only [mixMeans, hcy, blockersOf_eq hnd hst]
            exact Iff.rfl) h3 hgood hsat hdone
        have hcl : ∀ t, t ∈ (strata.flatMap BlockStratum.steps).flatMap Step.clauses ↔
            t ∈ b.flatMap Step.clauses := by
          intro t
          rw [List.mem_flatMap, List.mem_flatMap]
          exact ⟨fun ⟨st, h, ht⟩ => ⟨st, (hmem st).mp h, ht⟩, fun ⟨st, h, ht⟩ => ⟨st, (hmem st).mpr h, ht⟩⟩
        refine ⟨M', hg', ⟨hs'.1, fun t ht => hs'.2 t ?_⟩, fun st h => ho' st ?_, fun c bks h => ?_⟩
        · rcases List.mem_append.mp ht with ht | ht
          · exact List.mem_append_left _ ht
          · exact List.mem_append_right _ ((hcl t).mpr ht)
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ ((hmem st).mpr h)
        · obtain ⟨sts, hsts, hin'⟩ := List.mem_flatMap.mp ((hmem _).mpr h)
          cases sts with
          | val st =>
            simp only [BlockStratum.steps, List.mem_singleton] at hin'
            -- a value stratum has no `Enables` step
            have hv := strataFreshB_val hfs st hsts
            rw [← hin'] at hv
            simp [valStepConst] at hv
          | bool sts =>
            obtain ⟨hne, hk⟩ := h1 sts hsts c bks hin'
            exact ⟨hne, fun hc => (hk hc).mono fun a ha => by
              rcases List.mem_append.mp ha with ha | ha
              · exact List.mem_append_left _ ha
              · exact List.mem_append_right _ ((hcl a).mp ha)⟩
    obtain ⟨M1, hg1, hs1, ho1, hen⟩ := hstep
    have hkept' : ∀ st ∈ done ++ b,
        SemKept (mixMeans G O P D S all cands cyc) st (assums ++ b.flatMap Step.clauses) := by
      intro st h
      rcases List.mem_append.mp h with h0 | h0
      · exact (hkept st h0).mono fun a ha => List.mem_append_left _ ha
      · cases st
        case enables c bks =>
          have hst := hinb _ h0
          obtain ⟨hne, hk⟩ := hen c bks h0
          refine ⟨hne, ?_⟩
          cases hcy : isCyc cyc c
          · exact mix_keeps_blockers hnd hst (by simp [hcy]) (termsBefore_clauses (hsub' _ h))
          · exact hk hcy
        all_goals trivial
    obtain ⟨M2, hg2, hs2, ho2⟩ := extend_sat_blocks hO hTW hty hS hP hEnv hnd hbase hE halls hcs hgoodA
      bs _ (done ++ b) (assums ++ b.flatMap Step.clauses) (namesCover_append hcov _) hsub' hkept'
      (fun st h => (List.mem_append.mp h).elim (hdin st) (hinb st))
      (fun st h => hin st (by simp only [List.flatten_cons, List.mem_append]; exact .inr h))
      (fun st h => hk st (by simp only [List.flatten_cons, List.mem_append]; exact .inr h))
      hrest M1 hg1 hs1 ho1
    exact ⟨M2, hg2, by simpa [List.flatMap_append, List.append_assoc] using hs2,
      fun st h => ho2 st (by simpa [List.append_assoc] using h)⟩

omit [FunTyping] [FunCodes] in
theorem extend_eq_append :
    ∀ (assums : List Term) (sts : List Step), extend assums sts = assums ++ sts.flatMap Step.clauses
  | assums, [] => (List.append_nil assums).symm
  | assums, st :: sts => by
    change extend (assums ++ st.clauses) sts = _
    rw [extend_eq_append (assums ++ st.clauses) sts, List.flatMap_cons, List.append_assoc]

omit [FunTyping] [FunCodes] in
/-- The clauses that the check of the intended model starts from hold where the base clauses do. -/
theorem satisfies_modelBase {M : SmtModel} {r : TermSteps} (h : Satisfies M r.base) :
    Satisfies M (modelBase r) := by
  refine ⟨h.1, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · refine (List.mem_append.mp ht).elim (h.2 t) fun ht => ?_
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    rw [Extend.eo_to_smt_mkEq]
    simp only [__smtx_model_eval]
    exact eval_eq_self _
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    rw [Extend.eo_to_smt_mkEq]
    simp only [__smtx_model_eval]
    exact eval_eq_self _

/-- An accepted certificate whose steps `intendedCheckExt` accepts (as it accepts those that
`intendedCheck` does, `intendedCheck_imp_intendedCheckExt`) has no model of its base clauses
where the calls and the variables agree with a solution, given that its facts hold in its intended
models, with the clauses before them. The models may be those that a predicate `K` also selects,
which the fresh constants of the steps keep: such as the codes of the lambdas of the query, which
are the closures of their bodies.

The steps `r` may be read from the certificate in any way (`hassums`), as long as every assumption
of its proof is one of their clauses (`closedCheck`). -/
theorem no_agreeing_model_of_intended [G.Reads] (sound : LogosSound) (hO : O.Sound)
    (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp}
    {checked : Checked} {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (hcheck : closedCheck r = true) (htrust : r.TrustedHold) (hapart : apart D S Γ r = true)
    (hin : intendedCheckExt r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (hfacts : FactsHold (fun M => Intended G O P D S Γ env r M ∧ K M) (extend r.base r.fresh)
      r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  intro M hA hKM hsat
  simp only [intendedCheckExt, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hnd, hen⟩ := hin
  obtain ⟨M1, ⟨hA1, hK1⟩, hs1, ho1⟩ := extend_sat_blocks hO hTW hty hS hP hEnv (all := r.fresh) hnd
    hbase hE halls hcs (Good := fun M => Agrees G O P D S Γ env M ∧ K M) (fun _ h => h.1)
    (blocksOf r.fresh) _ [] (modelBase r) (namesCover_base _) (by simp) (by simp) (by simp)
    (fun st h => by rwa [flatten_blocksOf] at h)
    (fun st h => by
      rw [flatten_blocksOf] at h
      exact KeepsConst.and (keeps_of_apart hapart st h) (hK st h))
    hen M ⟨hA, hKM⟩ (satisfies_modelBase hsat) (by simp)
  rw [flatten_blocksOf] at hs1
  replace hs1 : Satisfies M1 (extend r.base r.fresh) := by
    rw [extend_eq_append]
    refine ⟨hs1.1, fun t ht => hs1.2 t ?_⟩
    simp only [modelBase, List.mem_append] at ht ⊢
    exact ht.elim (fun h => .inl (.inl (.inl h))) .inr
  rw [flatten_blocksOf, List.nil_append] at ho1
  obtain ⟨cmds, hParse⟩ := hassums
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨hderived, hmem⟩ := hcheck
  have hrest : StepsOk (fun M => Intended G O P D S Γ env r M ∧ K M) (extend r.base r.fresh)
      (r.facts.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) :=
    stepsOk_append (stepsOk_facts hfacts)
      (stepsOk_derived hty _ (fun t ht => mem_extend ht) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M2, _, hs2⟩ := extend_sat_good hty _ _ _ hrest M1 ⟨⟨hA1, ho1, hcs⟩, hK1⟩ hs1
  rw [← extend_append] at hs2
  have hs2' : Satisfies M2 (extend r.base r.steps) := by
    simpa [TermSteps.steps, List.append_assoc] using hs2
  refine no_model_of_accept sound certificate checked r.assums cmds hAccept hParse M2
    ⟨hs2'.1, fun a ha => ?_⟩
  have hm := hmem a ha
  simp only [List.mem_append] at hm
  exact hm.elim (hs2'.2 a) fun ht => htrust a ht M2 hs2'.1

end Model

end Inox.Rules
