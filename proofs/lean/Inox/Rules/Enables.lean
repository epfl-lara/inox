/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Means
public import Inox.Reached.Steps
public import Inox.Rules.EnablesCheck
public import Inox.Rules.NormSound
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The rule `Enables`, for calls

The target of an `Enables` rule is the activation literal of the calls that an instance of a
template unfolds. Its meaning is that each of these calls gives a value (`callMeans`), and the
rule holds where its blocker implies that: where the blocker holds, evaluation goes through the
call. `Inox/Rules/EnablesCheck.lean` checks that for each `Enables` step and for each of its blockers, as `reachedBy`
of `Inox/Reached/Check.lean` decides it, with the definitions of the steps before it and the calls
that the targets of those steps guard (`enablesSemB`), and proves that the step then meets the
obligation of `StepsSemOk` (`enables_sem_obligation`).

Unlike `Paths.guards`, the check reads no activation literal as holding only where one of its
blockers does (`Paths.under` with no `enab`): a target holds where its meaning does, and so may
hold where none of its first blockers does, as a cycle of calls makes it.

The meaning of a target is about the arguments of its calls, which have to be defined before the
target: `callMeans_keeps` gives `MeansKeeps` where the constants of these calls are among those of
the clauses before the step.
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

/-! ## The constants of a term -/

theorem mem_addConsts (acc : List (native_String × SmtType)) (s : native_String) (T : SmtType)
    (t : SmtTerm) : (s, T) ∈ addConsts acc t ↔ (s, T) ∈ acc ∨ mentions s T t = true := by
  cases t
  case UConst s' T' =>
    simp only [addConsts, mentions, List.mem_cons, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact Or.inr h
      · exact Or.inl ⟨rfl, rfl⟩
  all_goals
    simp only [addConsts, mentions, Bool.or_eq_true, Bool.false_eq_true, or_false, or_assoc,
      mem_addConsts]
termination_by structural t

theorem mem_addConsts_of_mentions {s : native_String} {T : SmtType} {t : SmtTerm}
    (h : mentions s T t = true) : (s, T) ∈ addConsts [] t :=
  (mem_addConsts [] s T t).mpr (Or.inr h)

theorem mentions_spine {s : native_String} {T : SmtType} :
    ∀ {f : SmtTerm} {us : List SmtTerm}, mentions s T (spine f us) = false →
      mentions s T f = false ∧ ∀ u ∈ us, mentions s T u = false
  | f, [], h => ⟨h, by simp⟩
  | f, a :: as, h => by
    obtain ⟨hfa, has⟩ := mentions_spine (f := .Apply f a) (us := as) h
    simp only [mentions, Bool.or_eq_false_iff] at hfa
    refine ⟨hfa.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hfa.2
    · exact has u hu

/-! ## The meaning of a target -/

section Enables
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Reinterpreting a constant that a call doesn't mention doesn't change whether it gives a
value. -/
theorem called_setConst {M : SmtModel} {s : native_String} {T : SmtType} (v : SmtValue)
    (hs : Unreserved s) {c : SmtTerm} (hm : mentions s T c = false) :
    Called G O P D S (setConst s T M v) c ↔ Called G O P D S M c := by
  constructor
  · rintro ⟨s', hs', us, vs, rfl, hus, hvs, hres⟩
    have hu := (mentions_spine hm).2
    refine ⟨s', hs', us, vs, rfl, ?_, hvs, hres⟩
    rw [← hus]
    exact List.map_congr_left fun u h => (eval_setConst hs M v u (hu u h)).symm
  · rintro ⟨s', hs', us, vs, rfl, hus, hvs, hres⟩
    have hu := (mentions_spine hm).2
    refine ⟨s', hs', us, vs, rfl, ?_, hvs, hres⟩
    rw [← hus]
    exact List.map_congr_left fun u h => eval_setConst hs M v u (hu u h)

variable (G O P D S) in
/-- The meaning of the target `c` of an `Enables` step, among the pairs `cands` of an activation
literal and a call that it guards: each call that `c` guards gives a value. -/
def callMeans (cands : List (SmtTerm × SmtTerm)) (c : Term) (M : SmtModel) : Prop :=
  ∀ q ∈ cands, q.1 = __eo_to_smt c → Called G O P D S M q.2

theorem callMeans_keeps {cands : List (SmtTerm × SmtTerm)} {c : Term} {assums : List Term}
    (h : callsBefore cands c assums = true) :
    MeansKeeps (callMeans G O P D S cands) c assums := by
  intro M s T v hs hfresh
  simp only [callsBefore, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true] at h
  refine forall_congr' fun q => imp_congr_right fun hq => imp_congr_right fun hqc => ?_
  apply called_setConst v hs
  cases hm : mentions s T q.2
  · rfl
  · rcases h q hq with h | h
    · exact absurd hqc h
    · obtain ⟨a, ha, hma⟩ := h (s, T) (mem_addConsts_of_mentions hm)
      rw [hfresh a ha] at hma
      cases hma

/-! ## The meanings of the targets

A target of `cyc` means that the calls that it guards give values, and holds where they do: its
facts `(=> b c)`, which come after it, then hold where `b` makes the calls go through. Any other
target means its blockers, as `Step.Only` says of it, which the paths read (`doneEnab`). -/

theorem targetsOf_cons (st : Step) (sts : List Step) :
    targetsOf (st :: sts) = (match st with
      | .enables c _ => [c]
      | _ => []) ++ targetsOf sts := by
  cases st <;> simp [targetsOf]

/-- The blockers of the `Enables` steps of `sts` of the target `c`. -/
def blockersOf (c : Term) (sts : List Step) : List Term :=
  sts.flatMap fun st => match st with
    | .enables c' bs => if c' = c then bs else []
    | _ => []

theorem blockersOf_cons (c : Term) (st : Step) (sts : List Step) :
    blockersOf c (st :: sts) = (match st with
      | .enables c' bs => if c' = c then bs else []
      | _ => []) ++ blockersOf c sts := by
  simp only [blockersOf, List.flatMap_cons]

theorem mem_targetsOf {c : Term} {bs : List Term} :
    ∀ {sts : List Step}, Step.enables c bs ∈ sts → c ∈ targetsOf sts
  | [], h => absurd h List.not_mem_nil
  | st :: sts, h => by
    rw [targetsOf_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_append_right _ (mem_targetsOf h)

theorem blockersOf_nil {c : Term} : ∀ {sts : List Step}, c ∉ targetsOf sts → blockersOf c sts = []
  | [], _ => rfl
  | st :: sts, h => by
    rw [targetsOf_cons] at h
    rw [blockersOf_cons]
    cases st
    case enables c' bs =>
      simp only [List.singleton_append, List.mem_cons, not_or] at h
      simp only [Ne.symm h.1, ↓reduceIte, List.nil_append]
      exact blockersOf_nil h.2
    all_goals
      simp only [List.nil_append] at h ⊢
      exact blockersOf_nil h

/-- With distinct targets, the blockers of a target are those of its step. -/
theorem blockersOf_eq {c : Term} {bs : List Term} :
    ∀ {sts : List Step}, (targetsOf sts).Nodup → Step.enables c bs ∈ sts → blockersOf c sts = bs
  | [], _, h => absurd h List.not_mem_nil
  | st :: sts, hnd, h => by
    rw [targetsOf_cons] at hnd
    rw [blockersOf_cons]
    cases st
    case enables c' bs' =>
      simp only [List.singleton_append, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with h | h
      · simp only [Step.enables.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [↓reduceIte, blockersOf_nil hnd.1, List.append_nil]
      · have hne : c' ≠ c := fun he => hnd.1 (he ▸ mem_targetsOf h)
        simp only [hne, ↓reduceIte, List.nil_append]
        exact blockersOf_eq hnd.2 h
    all_goals
      simp only [List.nil_append] at hnd ⊢
      exact blockersOf_eq hnd ((List.mem_cons.mp h).resolve_left (by simp))

variable (G O P D S) in
/-- The meaning of the target `c` among the steps `sts`: for a target of `cyc`, that the calls that
it guards give values (`callMeans`); for any other, that one of its blockers holds. -/
def mixMeans (sts : List Step) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) (c : Term)
    (M : SmtModel) : Prop :=
  if isCyc cyc c = true then callMeans G O P D S cands c M
  else ∃ b ∈ blockersOf c sts, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true

theorem mix_keeps_cyc {sts : List Step} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {c : Term} {assums : List Term} (hcy : isCyc cyc c = true)
    (h : callsBefore cands c assums = true) :
    MeansKeeps (mixMeans G O P D S sts cands cyc) c assums := by
  intro M s T v hs hfresh
  simp only [mixMeans, hcy, ↓reduceIte]
  exact callMeans_keeps h M s T v hs hfresh

theorem mix_keeps_blockers {sts : List Step} {cands : List (SmtTerm × SmtTerm)}
    {cyc : List SmtTerm} {c : Term} {bs assums : List Term} (hnd : (targetsOf sts).Nodup)
    (hst : Step.enables c bs ∈ sts) (hcy : ¬ isCyc cyc c = true)
    (h : termsBefore bs assums = true) :
    MeansKeeps (mixMeans G O P D S sts cands cyc) c assums := by
  intro M s T v hs hfresh
  simp only [mixMeans, hcy, blockersOf_eq hnd hst]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  have hmf : mentions s T (__eo_to_smt b) = false := by
    cases hm : mentions s T (__eo_to_smt b)
    · rfl
    · simp only [termsBefore, List.all_eq_true, List.any_eq_true] at h
      obtain ⟨a, ha, hma⟩ := h b hb (s, T) (mem_addConsts_of_mentions hm)
      rw [hfresh a ha] at hma
      cases hma
  rw [← eval_setConst hs M v _ hmf]

/-! ## The paths of the steps before a target -/

theorem eval_of_imp {M : SmtModel} {a b : SmtTerm} (h : __smtx_model_eval M (.imp a b) = SmtValue.Boolean true)
    (ha : __smtx_model_eval M a = SmtValue.Boolean true) : __smtx_model_eval M b = SmtValue.Boolean true := by
  simp only [__smtx_model_eval, ha] at h
  generalize __smtx_model_eval M b = v at h
  cases v <;> simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, SmtEval.native_not,
    SmtEval.native_or]

/-- A model of the definitions of the steps `done` where the calls and the variables agree and the
targets hold where their meanings do is one that the check is about, with the paths of `done`. -/
theorem ctx_sem_of {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {all done : List Step}
    {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hwf : model_wf M) (hdef : ∀ c rhs, Step.define c rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkEq c rhs)) = SmtValue.Boolean true)
    (hdefG : ∀ c g rhs, Step.defineGuarded c g rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkImp g (Extend.mkEq c rhs))) = SmtValue.Boolean true)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) :
    Ctx G O P D S Γ env (pathsSem r cyc done) M where
  gdefs := by
    intro d hd hg
    simp only [pathsSem, pathsSemP, doneGuarded, List.mem_filterMap] at hd
    obtain ⟨st, hst, hd⟩ := hd
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hd
    case defineGuarded c g rhs =>
      subst hd
      have h := hdefG c g rhs hst
      simp only [Extend.eo_to_smt_mkImp, Extend.eo_to_smt_mkEq] at h
      exact eval_of_imp h hg
  alls := halls
  wf := hwf
  calls := hA.1
  vars := hA.2.1
  base := hbase
  defs := by
    intro d hd
    simp only [pathsSem, pathsSemP, doneDefs, List.mem_filterMap] at hd
    obtain ⟨st, hst, hd⟩ := hd
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hd
    case define c rhs =>
      subst hd
      have h := hdef c rhs hst
      simpa only [Extend.eo_to_smt_mkEq] using h
  enab := by
    intro q hq _ hv
    simp only [pathsSem, pathsSemP, doneEnab, List.mem_filterMap] at hq
    obtain ⟨st, hst, hq⟩ := hq
    cases st <;> simp only [reduceCtorEq] at hq
    case enables c bs =>
      by_cases hcy : isCyc cyc c = true
      · simp only [hcy, ↓reduceIte] at hq
        cases hq
      · simp only [hcy] at hq
        cases hq
        have hm := (hdone _ hst).mp hv
        simp only [mixMeans, hcy, blockersOf_eq hnd (hdin _ hst)] at hm
        obtain ⟨b, hb, hbv⟩ := hm
        exact ⟨_, List.mem_map_of_mem hb, hbv⟩
  known := by intro p hp; simp [pathsSem, pathsSemP] at hp
  eqs := hE

/-- A model of the clauses of the steps `done` where the calls and the variables agree and the
targets hold where their meanings do is one that the check is about, with the paths of `done`. -/
theorem ctx_sem {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {all done : List Step}
    {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) :
    Ctx G O P D S Γ env (pathsSem r cyc done) M :=
  ctx_sem_of hA hsat.1 (fun _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses])))
    (fun _ _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses]))) hnd hdin
    hdone hbase hE halls

/-- The targets of `done` of `cyc` that hold where their meanings do imply that the calls they
guard give values. -/
theorem inv_sem {all done : List Step} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {M : SmtModel} (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) :
    Inv G O P D S M (candsOf cands cyc done) := by
  intro q hq hv
  simp only [candsOf, List.mem_filter, doneTargets, List.contains_iff_mem,
    List.mem_filterMap] at hq
  obtain ⟨hq, st, hst, hc⟩ := hq
  cases st <;> simp only [reduceCtorEq] at hc
  case enables c bs =>
    by_cases hcy : isCyc cyc c = true
    · simp only [hcy, ↓reduceIte] at hc
      simp only [Option.some.injEq] at hc
      rw [← hc] at hv
      have hm := (hdone _ hst).mp hv
      simp only [mixMeans, hcy, ↓reduceIte] at hm
      exact hm q hq hc.symm
    · simp only [hcy] at hc
      cases hc

/-! ## The obligation of a step -/

/-- What the check of the conditions of assumptions (`CondSrc`) relies on: the datatypes, the
signatures and the variables are those read from the certificate, the expressions of the query
evaluate, and the equations are those of the bodies of the program. -/
structure CondOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) : Prop where
  data : D = dataOf r
  sigs : S = sigsR r
  vars : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  query : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v
  bodies : ∀ e ∈ funEqs r, EqBody G O P D S e

/-- The calls in the conditions of the assumptions that the evaluation of a call goes through give
values, where the call does. -/
theorem called_of_bodyCond [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {s : CondSrc} (hsD : s.D = D) (hsS : s.S = S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {c c' : SmtTerm} (hpar : Called G O P D S M c') (h : bodyCondCalls s eqs K c c' = true) :
    Called G O P D S M c := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨hs, hbody, hbty, hpe, hterm, -⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [hsD, hsS, lhsOf, hterm, Bool.and_eq_true, decide_eq_true_eq, smtHead_spine,
    smtArgs_spine, smtHead, smtArgs, List.nil_append] at h
  obtain ⟨hhead, hr, hparams⟩ := h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    condCalled_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  exact called_of_subst hS hs hpe hs2 hus0 hvs0 hcall0

/-- The calls in the conditions of the assumptions that evaluation goes through, from the query or
from a call that gives a value, give values. -/
theorem called_of_condReached [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hcs : CondOk G O P D S Γ env r) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c : SmtTerm}
    (h : condReached (condSrcOf r) (funEqs r) J K c = true) : Called G O P D S M c := by
  simp only [condReached, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨q, hq, h⟩ | ⟨j, hj, hk, h⟩
  · have hv : varsOf r.tuples (fnVars r.tuples r.fns) S r.query = Γ := by
      conv_rhs => rw [hcs.vars, ← hcs.sigs]
    simp only [condSrcOf, List.mem_filter, ← hcs.data, ← hcs.sigs, hv] at hq h
    obtain ⟨⟨q', hq'⟩, n, v, hv⟩ := hcs.query q hq.1
    have hqt : HasTy D S Γ q .BooleanType := by
      have hb := hq.2
      simp only [Bool.and_eq_true, boolTyB] at hb
      obtain ⟨hD, hb⟩ := hb
      split at hb
      · next k hk =>
        have hk' := infer_sound hS.data (foData_of_check hD) S Γ q k hk
        rw [of_decide_eq_true hb] at hk'
        exact hk'
      · cases hb
    obtain ⟨s, hs, us, vs, hc, hus, hvs, hres⟩ := called_of_assumesCall hO hty hS hP
      (call_ty' hO hty hS hP n) hqt hEnv hv hw (hcalls n) hV hw (fun _ _ _ => rfl) hK h
    exact ⟨s, hs, us, vs, hc, hus, hvs, hres⟩
  · exact called_of_bodyCond hO hty hS hP hcs.data.symm hcs.sigs.symm hcs.bodies hw hcalls hK
      (hJ j hj (hK _ (known_mem hk))) h

/-- One side of a disjunction that is true is. -/
theorem eval_or_cases {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.or x y) = SmtValue.Boolean true) :
    __smtx_model_eval M x = SmtValue.Boolean true ∨ __smtx_model_eval M y = SmtValue.Boolean true := by
  rw [__smtx_model_eval] at h
  unfold __smtx_model_eval_or at h
  split at h
  · next b b' hx hy =>
    rw [hx, hy]
    cases b
    · exact .inr (by simpa [SmtEval.native_or] using h)
    · exact .inl rfl
  · cases h

theorem openOr_mem {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : openOr K = some (x, y)) :
    (.or x y, true) ∈ K := by
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some h
  split at he
  · split at he
    · cases he
    · cases he; exact hk
  · cases he

theorem openIte_bool {t g : SmtTerm} (h : openIte t = some g) : __smtx_typeof g = .Bool := by
  fun_induction openIte t with
  | case1 c _ _ hc => cases h; exact hc
  | case2 => cases h
  | case3 f x ihf ihx => exact (Option.or_eq_some_iff.mp h).elim ihf fun h => ihx h.2
  | case4 => cases h

theorem openTrue_red {K : List (SmtTerm × Bool)} {x : SmtTerm} (h : openTrue K = some x) :
    red K x = .Boolean true := by
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  split at hk
  · split at hk
    · cases hk
    · exact of_decide_eq_true (p := red K x = .Boolean true)
        (List.find?_some (p := fun z => decide (red K z = .Boolean true)) hk)
  · cases hk

/-- One of the terms of `openCase` is true. -/
theorem openCase_cases (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c x y : SmtTerm} (h : openCase K c = some (x, y)) :
    __smtx_model_eval M x = SmtValue.Boolean true ∨ __smtx_model_eval M y = SmtValue.Boolean true := by
  unfold openCase at h
  split at h
  · next g hg =>
    cases h
    obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hwf (openIte_bool hg)
    cases b
    · right
      simp only [__smtx_model_eval, hb]
      rfl
    · exact .inl hb
  · split at h
    · next z hz =>
      cases h
      have hx := eval_red hty hwf hK x
      rw [openTrue_red hz] at hx
      left
      rw [← hx]
      simp [__smtx_model_eval]
    · exact eval_or_cases (hK _ (openOr_mem h))

/-- **`unneg` negates**: where `t` is a Boolean, `unneg t` is the other one. -/
theorem eval_unneg {M : SmtModel} (t : SmtTerm) : ∀ {v : Bool}, __smtx_model_eval M t = SmtValue.Boolean v →
    __smtx_model_eval M (unneg t) = SmtValue.Boolean (!v) := by
  fun_induction unneg t with
  | case1 e =>
    intro v h
    rw [__smtx_model_eval] at h
    unfold __smtx_model_eval_not at h
    split at h
    · next b hb => cases h; rw [hb]; simp [SmtEval.native_not]
    · cases h
  | case2 x y ihx ihy | case3 x y ihx ihy =>
    intro v h
    rw [__smtx_model_eval]
    rw [__smtx_model_eval] at h
    first | unfold __smtx_model_eval_or at h | unfold __smtx_model_eval_and at h
    split at h
    · next a b hx hy =>
      cases h
      rw [ihx hx, ihy hy]
      cases a <;> cases b <;> rfl
    · cases h
  | case4 c a b iha ihb =>
    intro v h
    rw [__smtx_model_eval]
    rw [__smtx_model_eval] at h
    unfold __smtx_model_eval_ite at h ⊢
    split at h
    · next hc => rw [hc]; exact iha h
    · next hc => rw [hc]; exact ihb h
    · cases h
  | case5 a b | case6 a b | case7 a b | case8 a b =>
    intro v h
    rw [__smtx_model_eval]
    rw [__smtx_model_eval] at h
    simp only [__smtx_model_eval_geq, __smtx_model_eval_gt] at h ⊢
    first
      | (unfold __smtx_model_eval_lt at h; unfold __smtx_model_eval_leq)
      | (unfold __smtx_model_eval_leq at h; unfold __smtx_model_eval_lt)
    split at h
    · next x y hx hy => cases h; rw [hx, hy]; simp [SmtEval.native_zleq, SmtEval.native_zlt, ← decide_not, not_lt, not_le]
    · next x y hx hy => cases h; rw [hx, hy]; simp [native_rleq, native_rlt, ← decide_not, not_lt, not_le]
    · cases h
  | case9 b =>
    intro v h
    rw [__smtx_model_eval] at h
    cases h
    rfl
  | case10 t =>
    intro v h
    rw [__smtx_model_eval, h]
    rfl

/-- The literals that `negLits` makes of literals that have their values have them too. -/
theorem kSound_withNeg {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (withNeg K) := by
  refine kSound_append hK fun k hk => ?_
  obtain ⟨⟨t, v⟩, hm, he⟩ := List.mem_filterMap.mp hk
  have ht := hK _ hm
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at he <;> subst he <;> exact eval_unneg _ ht

theorem kSound_caseLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K K' : List (SmtTerm × Bool)}
    (hK : KSound M K) (hK' : KSound M K') : KSound M (caseLits K K') :=
  have h := kSound_append hK hK'
  kSound_append h fun k hk => kSound_unitLits hty hwf h k (List.mem_of_mem_filter hk)

/-- Where the literals hold, the value of a connective that they give its operands is its value. -/
theorem eval_connVal (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {t : SmtTerm} {v : Bool} (h : connVal K t = some v) :
    __smtx_model_eval M t = SmtValue.Boolean v := by
  have er := eval_red hty hwf hK
  unfold connVal at h
  split at h
  · next x =>
    split at h
    · next u hu => cases h; have := er x; rw [hu] at this; simp [__smtx_model_eval, ← this]; rfl
    · cases h
  all_goals first
    | cases h
    | (rename_i x y
       split at h
       · next u w hu hw =>
         cases h
         have h1 := er x; have h2 := er y
         rw [hu] at h1; rw [hw] at h2
         simp [__smtx_model_eval, ← h1, ← h2]; rfl
       · cases h)

theorem not_clashK (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) : clashK K = false := by
  rw [clashK, Bool.or_eq_false_iff]
  refine ⟨?_, List.any_eq_false.mpr fun k hk h => ?_⟩
  swap
  · have hv := hK k hk
    rw [eval_connVal hty hwf hK (of_decide_eq_true h)] at hv
    cases hb : k.2 <;> simp [hb] at hv
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, List.any_eq_false.mpr fun k hk h => ?_⟩
  swap
  · split at h
    · next x y =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hx := eval_red hty hwf hK x
      have hy := eval_red hty hwf hK y
      rw [h.1] at hx
      rw [h.2] at hy
      rcases eval_or_cases (hK _ hk) with hv | hv
      · rw [hv] at hx; simp [__smtx_model_eval] at hx
      · rw [hv] at hy; simp [__smtx_model_eval] at hy
    · cases h
  rw [List.any_eq_false]
  intro k hk h
  have hv := hK k hk
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [of_decide_eq_true h] at hv
    cases hb : k.2 <;> simp [hb, __smtx_model_eval] at hv
  · have hw := hK _ (known_mem (of_decide_eq_true h))
    cases hb : k.2 <;> simp [hb] at hv hw <;> simp [hv] at hw

theorem kSound_redLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    KSound M (redLits K) := by
  refine kSound_append hK fun k hk => ?_
  obtain ⟨⟨t, b⟩, hm, he⟩ := List.mem_filterMap.mp hk
  have ht := hK _ hm
  split at he
  · next h =>
    cases h
    cases he
    simpa only [__smtx_model_eval, eval_red hty hwf hK] using ht
  · next h =>
    cases h
    cases he
    simpa only [__smtx_model_eval, eval_red hty hwf hK] using ht
  · cases he

section
variable [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hcs : CondOk G O P D S Γ env r) {p : Paths} (hp : p.eqs = funEqs r) {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
include hO hTW hty hS hP hEnv hcs hp hM hJ

/-- A call that evaluation goes through with its arguments reduced (`reachedRed`) gives a value. -/
theorem called_of_reachedRed {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedRed (condSrcOf r) p p.norm J K c = true) : Called G O P D S M c := by
  have hc : ∀ {c : SmtTerm}, Called G O P D S M (redCall p.norm K c) ↔ Called G O P D S M c :=
    called_map fun t => (eval_red hty hM.wf hK _).trans (eval_norm hM hty t)
  have hJ' : Inv G O P D S M (J.map fun j => (j.1, redCall p.norm K j.2)) := by
    intro j hj hv
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
    exact hc.mpr (hJ j' hj' hv)
  have hL := kSound_redLits hty hM.wf hK
  simp only [reachedRed, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, hjq, hk⟩ | h | h
  · exact hc.mp (hjq ▸ hJ' j hj (hL _ (known_mem hk)))
  · exact hc.mp (called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hL h)
  · exact hc.mp (called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hL (hp ▸ h))

/-- A call that evaluation goes through in each case (`reachedInCases`) gives a value. -/
theorem called_of_reachedInCases {c : SmtTerm} : ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K →
    reachedInCases (condSrcOf r) p p.norm J c n K = true → Called G O P D S M c
  | 0, K, hK, h => by
    rw [reachedInCases, not_clashK hty hM.wf hK, Bool.false_or] at h
    exact called_of_reachedRed hO hTW hty hS hP hEnv hcs hp hM hJ hK h
  | n + 1, K, hK, h => by
    rw [reachedInCases, not_clashK hty hM.wf hK, Bool.false_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact called_of_reachedRed hO hTW hty hS hP hEnv hcs hp hM hJ hK h
    split at h
    · cases h
    · next x y ho =>
      have key : ∀ t ∈ [x, y], __smtx_model_eval M t = SmtValue.Boolean true → Called G O P D S M c :=
        fun t hm ht => by
          have h1 := kSound_under hty hM.wf (kSound_append (kSound_closeK hM.close
            (p.defs.length + p.ones.length) (lits_sound _ true ht)) hM.known)
          refine called_of_reachedInCases n (kSound_caseLits hty hM.wf hK (kSound_append h1 fun k hk => ?_))
            (List.all_eq_true.mp h t hm)
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
          exact (eval_norm hM hty k'.1).trans (h1 k' hk')
      exact (openCase_cases hty hM.wf hK ho).elim (key x (by simp)) (key y (by simp))

/-- The guarded definitions whose guards hold have the values of their constants. -/
theorem gBinds_sound {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ e ∈ gBinds p.gdefs K, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp he
  obtain ⟨g, hg, hgd⟩ := List.mem_filterMap.mp hd
  split at hgd
  · next hr =>
    cases hgd
    have hgv : __smtx_model_eval M g.1 = SmtValue.Boolean true := by
      rw [← eval_red hty hM.wf hK, hr]; rfl
    have h := hM.gdefs g hg hgv
    split at he
    · next s T hs =>
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only at hs
        rw [hs] at h
        exact ⟨⟨hc.1.1, hc.1.2⟩, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hM.wf hc.2)⟩
      · cases he
    · cases he
  · cases hgd

theorem eval_gNorm {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm) :
    __smtx_model_eval M (gNorm (gBinds p.gdefs K) p.norm t) = __smtx_model_eval M t :=
  (eval_normT (gBinds_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK) 8 _).trans (eval_norm hM hty t)

/-- A call that evaluation goes through with the guarded definitions whose guards hold in place (`reachedG`)
gives a value. -/
theorem called_of_reachedG {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedG (condSrcOf r) p (gBinds p.gdefs K) p.norm J K c = true) : Called G O P D S M c := by
  have hf := eval_gNorm hO hTW hty hS hP hEnv hcs hp hM hJ hK
  have hc : Called G O P D S M (spine (smtHead c) ((smtArgs c).map (gNorm (gBinds p.gdefs K) p.norm))) ↔
      Called G O P D S M c := called_map hf
  have hK' : KSound M (K ++ K.map fun l => (gNorm (gBinds p.gdefs K) p.norm l.1, l.2)) := by
    refine kSound_append hK fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hk
    exact (hf k.1).trans (hK k hk')
  have hJ' : Inv G O P D S M (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map (gNorm (gBinds p.gdefs K) p.norm)))) := by
    intro j hj hv
    rcases List.mem_append.mp hj with hj | hj
    · exact hJ j hj hv
    · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
      exact (called_map hf).mpr (hJ j' hj' hv)
  simp only [reachedG, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, hjq, hk⟩ | h | h
  · exact hc.mp (hjq ▸ hJ j hj (hK' _ (known_mem hk)))
  · exact hc.mp (called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK' h)
  · exact hc.mp (called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK' (hp ▸ h))

/-- The value that `blkVal` gives a constant is its value. -/
theorem blkVal_sound {K : List (SmtTerm × Bool)} (hK : KSound M K) {b : SmtTerm} {v : Bool}
    (h : blkVal p.mergeDefs K b = some v) : __smtx_model_eval M b = SmtValue.Boolean v := by
  unfold blkVal at h
  split at h
  · cases h
  · next d ds hd =>
    have hmem : d ∈ (p.defs.filter fun e => decide (e.1 = b)).map (·.2) := by
      have : p.mergeDefs.dl b = (p.defs.filter fun e => decide (e.1 = b)).map (·.2) := rfl
      rw [← this, hd]
      exact List.mem_cons_self
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨he, hb⟩ := List.mem_filter.mp he
    split at h
    · next w hw =>
      cases h
      exact hK _ (known_mem hw)
    · split at h
      · next hv =>
        split at h
        · next w hr =>
          cases h
          have heq := eval_eq_true_eq (hM.defs e he) (ne_regLan_of_valueSortB hty hM.wf hv)
          rw [of_decide_eq_true hb] at heq
          rw [heq, ← eval_red hty hM.wf hK, hr]
          simp [__smtx_model_eval]
        · cases h
      · cases h

theorem condVal_sound {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm} {v : Bool}
    (h : condVal p.mergeDefs K c = some v) : __smtx_model_eval M c = SmtValue.Boolean v := by
  unfold condVal at h
  split at h
  · exact blkVal_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK h
  · split at h
    · next w hr =>
      cases h
      rw [← eval_red hty hM.wf hK, hr]
      simp [__smtx_model_eval]
    · cases h

/-- `pickTop` keeps the value. -/
theorem eval_pickTop {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm) :
    __smtx_model_eval M (pickTop p.mergeDefs K t) = __smtx_model_eval M t := by
  fun_induction pickTop p.mergeDefs K t with
  | case1 c x y hv ih =>
    rw [ih]
    conv_rhs => rw [__smtx_model_eval]
    rw [condVal_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK hv]
    rfl
  | case2 c x y hv ih =>
    rw [ih]
    conv_rhs => rw [__smtx_model_eval]
    rw [condVal_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK hv]
    rfl
  | case3 => rfl
  | case4 => rfl

/-- The guarded definitions whose guards the literals decide true have the values of their constants. -/
theorem pickG_sound {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ e ∈ pickG p.mergeDefs K, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp he
  obtain ⟨g, hg, hgd⟩ := List.mem_filterMap.mp hd
  split at hgd
  · next hr =>
    cases hgd
    have h := hM.gdefs g hg (condVal_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK hr)
    split at he
    · next s T hs =>
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only at hs
        rw [hs] at h
        exact ⟨⟨hc.1.1, hc.1.2⟩, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hM.wf hc.2)⟩
      · cases he
    · cases he
  · cases hgd

theorem pickBinds_sound {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ e ∈ pickBinds p.mergeDefs K, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  obtain ⟨e', he', he⟩ := List.mem_filterMap.mp he
  dsimp only at he
  split at he
  · next hph =>
    cases he
    have h : (Unreserved e'.1 ∧ plainHead e'.2.2 = true) ∧
        M.values (model_key e'.1 e'.2.1) = __smtx_model_eval M e'.2.2 := by
      rcases List.mem_append.mp he' with he' | he'
      · exact binds_sound hM hty e' he'
      · exact pickG_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK e' he'
    exact ⟨⟨h.1.1, hph⟩, h.2.trans (eval_pickTop hO hTW hty hS hP hEnv hcs hp hM hJ hK _).symm⟩
  · cases he

/-- `pickConst` keeps the value. -/
theorem eval_pickConst {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm) :
    __smtx_model_eval M (pickConst p.mergeDefs K t) = __smtx_model_eval M t := by
  unfold pickConst
  split
  · next s T =>
    split
    · next d ds hd =>
      split
      · next hv =>
        have hmem : d ∈ (p.defs.filter fun e => decide (e.1 = SmtTerm.UConst s T)).map (·.2) := by
          have : p.mergeDefs.dl (SmtTerm.UConst s T) = (p.defs.filter fun e => decide (e.1 = SmtTerm.UConst s T)).map (·.2) := rfl
          rw [← this, hd]
          exact List.mem_cons_self
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨he, hb⟩ := List.mem_filter.mp he
        have heq := eval_eq_true_eq (hM.defs e he) (ne_regLan_of_valueSortB hty hM.wf hv)
        rw [of_decide_eq_true hb] at heq
        rw [eval_pickTop hO hTW hty hS hP hEnv hcs hp hM hJ hK, heq]
      · rfl
    · rfl
  · rfl

theorem eval_pickNorm {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm) :
    __smtx_model_eval M (pickNorm p.mergeDefs K t) = __smtx_model_eval M t := by
  unfold pickNorm
  exact (eval_flatT M _).trans ((eval_normT (pickBinds_sound hO hTW hty hS hP hEnv hcs hp hM hJ hK) _ _).trans
    (eval_pickConst hO hTW hty hS hP hEnv hcs hp hM hJ hK t))

/-- A call that evaluation goes through with the conditionals that the literals decide taken to their branch
(`mergeLeaf`) gives a value. -/
theorem called_of_mergeLeaf {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : mergeLeaf (condSrcOf r) p p.mergeDefs J K c = true) : Called G O P D S M c := by
  have hf := eval_pickNorm hO hTW hty hS hP hEnv hcs hp hM hJ hK
  have hc : Called G O P D S M (spine (smtHead c) ((smtArgs c).map (pickNorm p.mergeDefs K))) ↔
      Called G O P D S M c := called_map hf
  have hK' : KSound M (K ++ K.map fun l => (pickNorm p.mergeDefs K l.1, l.2)) := by
    refine kSound_append hK fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hk
    exact (hf k.1).trans (hK k hk')
  have hJ' : Inv G O P D S M (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map (pickNorm p.mergeDefs K)))) := by
    intro j hj hv
    rcases List.mem_append.mp hj with hj | hj
    · exact hJ j hj hv
    · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
      exact (called_map hf).mpr (hJ j' hj' hv)
  simp only [mergeLeaf, not_clashK hty hM.wf hK, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, hjq, hk⟩ | h | h
  · exact hc.mp (hjq ▸ hJ j hj (hK' _ (known_mem hk)))
  · exact hc.mp (called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK' h)
  · exact hc.mp (called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK' (hp ▸ h))

/-- A call that the leaf reaches in each case of a disjunction that holds (`mergeCasesL`) gives a value, where the
leaf gives one under literals that hold. -/
theorem called_of_mergeCasesL {leaf : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool} {c : SmtTerm}
    (hleaf : ∀ K N, KSound M K → (∀ l ∈ N, l ∈ K) → leaf K N = true → Called G O P D S M c)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm)
    (ht : __smtx_model_eval M t = SmtValue.Boolean true)
    (h : mergeCasesL p.under p.norm leaf K t = true) : Called G O P D S M c := by
  fun_induction mergeCasesL p.under p.norm leaf K t with
  | case1 x y ihx ihy =>
    simp only [Bool.and_eq_true] at h
    exact (eval_or_cases ht).elim (fun hx => ihx hx h.1) fun hy => ihy hy h.2
  | case2 => simp [__smtx_model_eval] at ht
  | case3 t _ _ K' =>
    have h1 := kSound_under hty hM.wf (kSound_append (kSound_closeK hM.close
      (p.defs.length + p.ones.length) (lits_sound _ true ht)) hM.known)
    refine hleaf _ _ (kSound_append (kSound_append hK h1) fun k hk => ?_) (fun l hl => ?_) h
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
      exact (eval_norm hM hty k'.1).trans (h1 k' hk')
    · rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_filter.mp hl).1

/-- A call that Inox merged, which evaluation goes through with the conditionals that the literals decide taken to
their branch, or in each case of a disjunction of the literals `new` among `K`, as deep as `n` merges
(`reachedMergedN`), gives a value. -/
theorem called_of_reachedMergedN {c : SmtTerm} : ∀ (n : Nat) {K new : List (SmtTerm × Bool)}, KSound M K →
    (∀ l ∈ new, l ∈ K) → reachedMergedN (condSrcOf r) p p.mergeDefs p.norm J c n K new = true →
      Called G O P D S M c
  | 0, K, _, hK, _, h => by
    rw [reachedMergedN] at h
    exact called_of_mergeLeaf hO hTW hty hS hP hEnv hcs hp hM hJ hK h
  | n + 1, K, new, hK, hnew, h => by
    rw [reachedMergedN, Bool.or_eq_true] at h
    rcases h with h | h
    · exact called_of_mergeLeaf hO hTW hty hS hP hEnv hcs hp hM hJ hK h
    obtain ⟨k, hk, hc⟩ := List.any_eq_true.mp h
    split at hc
    · next x y =>
      exact called_of_mergeCasesL hO hTW hty hS hP hEnv hcs hp hM hJ
        (fun K' N hK' hN h' => called_of_reachedMergedN n hK' hN h') hK _ (hK _ (hnew _ hk)) hc
    · cases hc

/-- A call that Inox merged, which evaluation goes through with the conditionals that the literals decide taken to
their branch, or in each case of a disjunction that they make true (`reachedMerged`), gives a value. -/
theorem called_of_reachedMerged {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedMerged (condSrcOf r) p p.mergeDefs p.norm J K c = true) : Called G O P D S M c :=
  called_of_reachedMergedN hO hTW hty hS hP hEnv hcs hp hM hJ _ hK (fun _ h => h) h

/-- Where a blocker holds from which evaluation goes through the calls that the target `c` starts (`enablesSemBQ`), each of
these calls gives a value. -/
theorem callMeans_of_enablesSemBQ {cands : List (SmtTerm × SmtTerm)} {c : Term} {bs : List Term}
    (hchk : enablesSemBQ (condSrcOf r) p J cands c bs = true) {b : Term} (hb : b ∈ bs)
    (hbv : __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true) : callMeans G O P D S cands c M := by
  intro q hq hqc
  have hK := kSound_withNorm hM hty (kSound_under hty hM.wf
    (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound _ true hbv)) hM.known))
  have hJ' := inv_normCalls hM hty hJ
  have hq' : q.2 ∈ (cands.filter fun q => decide (q.1 = __eo_to_smt c)).map (·.2) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simpa using hqc⟩)
  simp only [enablesSemBQ, Bool.or_eq_true, List.isEmpty_iff] at hchk
  rcases hchk with h | h
  · rw [h] at hq'
    cases hq'
  · have h := List.all_eq_true.mp (List.all_eq_true.mp h b hb) q.2 hq'
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((((⟨j, hj, hjq, hk⟩ | (h | h) | h | h) | ⟨_, h⟩) | h) | h) | ⟨_, h⟩
    · exact hjq ▸ hJ j hj (hK _ (known_mem hk))
    · exact called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK h
    · exact (called_normCall hM hty).mp (called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK h)
    · exact called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK (hp ▸ h)
    · exact (called_normCall hM hty).mp
        (called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK (hp ▸ h))
    · have hK := kSound_withNeg hK
      simp only [reachedNeg, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨j, hj, hjq, hk⟩ | (h | h) | h | h
      · have hc := not_clashK hty hM.wf hK
        simp only [Paths.under] at h; rw [hc] at h; cases h
      · exact hjq ▸ hJ j hj (hK _ (known_mem hk))
      · exact called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK h
      · exact (called_normCall hM hty).mp (called_of_reachedBy hO hTW hty hS hP hEnv hM hJ' hK h)
      · exact called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK (hp ▸ h)
      · exact (called_normCall hM hty).mp
          (called_of_condReached hO hty hS hP hEnv hcs hM.wf hM.calls hM.vars hJ' hK (hp ▸ h))
    · simp only [reachedGG, Bool.and_eq_true] at h
      exact called_of_reachedG hO hTW hty hS hP hEnv hcs hp hM hJ hK h.2
    · exact called_of_reachedInCases hO hTW hty hS hP hEnv hcs hp hM hJ 12 hK h
    · exact called_of_reachedMerged hO hTW hty hS hP hEnv hcs hp hM hJ hK h

end

/-- The obligation of an `Enables` step that `enablesSemB` accepts: where a blocker holds, in a
model of the definitions of the steps `done` where the calls and the variables agree and the targets
before it hold where their meanings do, each call that the target guards gives a value. -/
theorem enables_sem_obligation_of [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {all done : List Step} {c : Term} {bs : List Term}
    (hchk : enablesSemB r cands cyc done c bs = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hwf : model_wf M) (hdef : ∀ c rhs, Step.define c rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkEq c rhs)) = SmtValue.Boolean true)
    (hdefG : ∀ c g rhs, Step.defineGuarded c g rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkImp g (Extend.mkEq c rhs))) = SmtValue.Boolean true)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      callMeans G O P D S cands c M := by
  exact fun b hb hbv => callMeans_of_enablesSemBQ hO hTW hty hS hP hEnv hcs rfl
    (ctx_sem_of (r := r) hA hwf hdef hdefG hnd hdin hdone hbase hE halls)
    (inv_sem (G := G) (O := O) (P := P) (D := D) (S := S) hdone) hchk hb hbv

/-- The obligation of an `Enables` step that `enablesSemB` accepts: where a blocker holds, in a
model of the clauses before it where the calls and the variables agree and the targets before it
hold where their meanings do, each call that the target guards gives a value. -/
theorem enables_sem_obligation [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {all done : List Step} {c : Term} {bs : List Term}
    (hchk : enablesSemB r cands cyc done c bs = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      callMeans G O P D S cands c M :=
  enables_sem_obligation_of hO hTW hty hS hP hEnv hchk hbase hE halls hcs hnd hdin hA hsat.1
    (fun _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses])))
    (fun _ _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses]))) hdone

/-- A fact `(=> b c)` of a target of `cyc`, whose blocker `enablesSemB` accepts with all the steps,
holds in the models of all the clauses of the steps where the calls and the variables agree and
the targets hold where their meanings do. -/
theorem enables_fact_sem [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm} {b c : Term}
    {bs : List Term} (hst : Step.enables c bs ∈ r.fresh) (hcy : isCyc cyc c = true)
    (hchk : enablesSemB r cands cyc r.fresh c [b] = true)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    (hnd : (targetsOf r.fresh).Nodup)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ r.fresh, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hsem : ∀ st ∈ r.fresh, SemOnly (mixMeans G O P D S r.fresh cands cyc) st M) :
    __smtx_model_eval M (__eo_to_smt (mkImp b c)) = SmtValue.Boolean true := by
  have h : __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true ↔
      callMeans G O P D S cands c M := by
    have h0 := hsem _ hst
    simp only [SemOnly, mixMeans, hcy, ↓reduceIte] at h0
    exact h0
  exact enables_fact_of_means hty hsat.1 hbool h fun hbv =>
    enables_sem_obligation hO hTW hty hS hP hEnv hchk hbase hE halls hcs hnd (fun st h => h) hA hsub hsat
      hsem b List.mem_cons_self hbv

/-! ## All the steps -/

/-- Reinterpreting a constant keeps the models that two predicates select where it keeps those
of each. -/
theorem KeepsConst.and {Good K : SmtModel → Prop} {c : Term} (h1 : KeepsConst Good c)
    (h2 : KeepsConst K c) : KeepsConst (fun M => Good M ∧ K M) c :=
  fun s T hc M v hM => ⟨h1 s T hc M v hM.1, h2 s T hc M v hM.2⟩

theorem SemOk.and {Good K : SmtModel → Prop} {means : Term → SmtModel → Prop}
    {done : List Step} {st : Step} {assums : List Term} (h : SemOk Good means done st assums)
    (hk : KeepsConst K st.const) : SemOk (fun M => Good M ∧ K M) means done st assums := by
  cases st <;> simp only [SemOk, Step.const] at h hk ⊢
  case fact t =>
    intro M hM hs
    exact h M hM.1 hs
  case enables c bs =>
    exact ⟨h.1, KeepsConst.and h.2.1 hk, h.2.2.1, h.2.2.2.1,
      fun M hM hs hd b hb hbt => h.2.2.2.2 M hM.1 hs hd b hb hbt⟩
  all_goals exact ⟨h.1, KeepsConst.and h.2 hk⟩

/-- The steps that `StepsSemOk` takes for `Good` it takes for `Good` and a predicate that their
fresh constants keep. -/
theorem StepsSemOk.and {Good K : SmtModel → Prop} {means : Term → SmtModel → Prop} :
    ∀ {done : List Step} {assums : List Term} {sts : List Step},
      StepsSemOk Good means done assums sts → (∀ st ∈ sts, KeepsConst K st.const) →
      StepsSemOk (fun M => Good M ∧ K M) means done assums sts
  | _, _, [], _, _ => by simp only [StepsSemOk]
  | done, assums, st :: sts, h, hk => by
    simp only [StepsSemOk] at h ⊢
    exact ⟨SemOk.and h.1 (hk st List.mem_cons_self),
      StepsSemOk.and h.2 fun s hs => hk s (List.mem_cons_of_mem _ hs)⟩

end Enables

end Inox.Rules
