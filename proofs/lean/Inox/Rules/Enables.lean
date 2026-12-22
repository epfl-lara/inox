/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Means
import Inox.Reached.Steps
import Inox.Rules.EnablesCheck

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

/-- With distinct targets, the steps that hold where their meanings do have `Step.Only`, but for
the targets of `cycTargets` (`OnlyNC`): the facts that the paths cover hold there. -/
theorem onlyNC_of_mix {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hnd : (targetsOf r.fresh).Nodup)
    (h : ∀ st ∈ r.fresh, SemOnly (mixMeans G O P D S r.fresh cands (cycTargets r)) st M) :
    OnlyNC r M := by
  intro st hst hnc
  cases st
  case enables c bs =>
    have hcy : ¬ isCyc (cycTargets r) c = true := by
      rcases hnc with h' | h'
      · exact absurd h' (by simp [isEnablesStep])
      · exact fun h'' => h' (List.contains_iff_mem.mp h'')
    intro _ hv
    have hm := (h _ hst).mp hv
    simp only [mixMeans, hcy, blockersOf_eq hnd hst] at hm
    exact hm
  all_goals exact h _ hst

/-! ## The paths of the steps before a target -/

/-- A model of the definitions of the steps `done` where the calls and the variables agree and the
targets hold where their meanings do is one that the check is about, with the paths of `done`. -/
theorem ctx_sem_of {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {all done : List Step}
    {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hwf : model_wf M) (hdef : ∀ c rhs, Step.define c rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkEq c rhs)) = SmtValue.Boolean true)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    Ctx G O P D S Γ env (pathsSem r cyc done) M where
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
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    Ctx G O P D S Γ env (pathsSem r cyc done) M :=
  ctx_sem_of hA hsat.1 (fun _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses]))) hnd hdin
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

/-- The obligation of an `Enables` step that `enablesSemB` accepts: where a blocker holds, in a
model of the definitions of the steps `done` where the calls and the variables agree and the targets before it
hold where their meanings do, each call that the target guards gives a value. -/
theorem enables_sem_obligation_of (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {all done : List Step} {c : Term} {bs : List Term}
    (hchk : enablesSemB r cands cyc done c bs = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hwf : model_wf M) (hdef : ∀ c rhs, Step.define c rhs ∈ done →
      __smtx_model_eval M (__eo_to_smt (Extend.mkEq c rhs)) = SmtValue.Boolean true)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      callMeans G O P D S cands c M := by
  intro b hb hbv q hq hqc
  have hM := ctx_sem_of (r := r) hA hwf hdef hnd hdin hdone hbase hE halls
  have hJ := inv_sem (G := G) (O := O) (P := P) (D := D) (S := S) hdone
  simp only [enablesSemB, enablesSemBP, enablesSemBQ, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hchk
  rcases hchk q hq with h | h
  · exact absurd hqc h
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hM hJ
      (kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close
          ((pathsSem r cyc done).defs.length + (pathsSem r cyc done).ones.length)
          (lits_sound _ true hbv)) hM.known)) (h b hb)

/-- The obligation of an `Enables` step that `enablesSemB` accepts: where a blocker holds, in a
model of the clauses before it where the calls and the variables agree and the targets before it
hold where their meanings do, each call that the target guards gives a value. -/
theorem enables_sem_obligation (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm}
    {all done : List Step} {c : Term} {bs : List Term}
    (hchk : enablesSemB r cands cyc done c bs = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hnd : (targetsOf all).Nodup) (hdin : ∀ st ∈ done, st ∈ all)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hdone : ∀ st ∈ done, SemOnly (mixMeans G O P D S all cands cyc) st M) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      callMeans G O P D S cands c M :=
  enables_sem_obligation_of hO hTW hty hS hP hEnv hchk hbase hE halls hnd hdin hA hsat.1
    (fun _ _ hst => hsat.2 _ (hsub _ hst _ (by simp [Step.clauses]))) hdone

/-- A fact `(=> b c)` of a target of `cyc`, whose blocker `enablesSemB` accepts with all the steps,
holds in the models of all the clauses of the steps where the calls and the variables agree and
the targets hold where their meanings do. -/
theorem enables_fact_sem (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm} {b c : Term}
    {bs : List Term} (hst : Step.enables c bs ∈ r.fresh) (hcy : isCyc cyc c = true)
    (hchk : enablesSemB r cands cyc r.fresh c [b] = true)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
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
    enables_sem_obligation hO hTW hty hS hP hEnv hchk hbase hE halls hnd (fun st h => h) hA hsub hsat
      hsem b List.mem_cons_self hbv

/-! ## All the steps -/

/-- The steps that `enablesSemAll` accepts, fresh, of constants that keep the models where the
calls and the variables agree, can follow the clauses before them with the meanings of their
targets (`StepsSemOk`). -/
theorem stepsSemOk_of_enablesSemAll (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm} {all : List Step}
    (hnd : (targetsOf all).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    ∀ (sts : List Step) (assums : List Term) (done : List Step), StepsFresh assums sts →
      (∀ st ∈ sts, KeepsConst (Agrees G O P D S Γ env) st.const) →
      (∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) →
      (∀ st ∈ done, st ∈ all) → (∀ st ∈ sts, st ∈ all) →
      enablesSemAll r cands cyc done assums sts = true →
      StepsSemOk (Agrees G O P D S Γ env) (mixMeans G O P D S all cands cyc) done assums sts
  | [], _, _, _, _, _, _, _, _ => trivial
  | st :: sts, assums, done, ⟨hf, hfs⟩, hk, hsub, hdin, hin, hchk => by
    simp only [enablesSemAll, enablesSemAllP, Bool.and_eq_true] at hchk
    obtain ⟨hst, hrest⟩ := hchk
    have hsub' : ∀ st0 ∈ done ++ [st], ∀ t ∈ st0.clauses, t ∈ assums ++ st.clauses := by
      intro st0 h0 t ht
      rcases List.mem_append.mp h0 with h0 | h0
      · exact List.mem_append_left _ (hsub st0 h0 t ht)
      · rw [List.mem_singleton.mp h0] at ht
        exact List.mem_append_right _ ht
    have hdin' : ∀ st0 ∈ done ++ [st], st0 ∈ all := by
      intro st0 h0
      rcases List.mem_append.mp h0 with h0 | h0
      · exact hdin st0 h0
      · rw [List.mem_singleton.mp h0]
        exact hin st List.mem_cons_self
    refine ⟨?_, stepsSemOk_of_enablesSemAll hO hTW hty hS hP hEnv hnd hbase hE halls sts _ _ hfs
      (fun st' h => hk st' (List.mem_cons_of_mem _ h)) hsub' hdin'
      (fun st' h => hin st' (List.mem_cons_of_mem _ h)) hrest⟩
    have hk0 := hk st List.mem_cons_self
    have hin0 := hin st List.mem_cons_self
    cases st
    case fact => exact absurd hf.1 (by simp [Step.isFact])
    case enables c bs =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hst
      obtain ⟨hne, hrest'⟩ := hst
      by_cases hcy : isCyc cyc c = true
      · simp only [hcy, ↓reduceIte] at hrest'
        simp only [Bool.and_eq_true] at hrest'
        obtain ⟨hcb, hen⟩ := hrest'
        refine ⟨hf, hk0, hne, mix_keeps_cyc hcy hcb, fun M hA hsat hdone b hb hbv => ?_⟩
        simp only [mixMeans, hcy, ↓reduceIte]
        exact enables_sem_obligation hO hTW hty hS hP hEnv hen hbase hE halls hnd hdin hA hsub hsat
          hdone b hb hbv
      · simp only [hcy] at hrest'
        refine ⟨hf, hk0, hne, mix_keeps_blockers hnd hin0 hcy hrest', fun M _ _ _ b hb hbv => ?_⟩
        simp only [mixMeans, hcy, blockersOf_eq hnd hin0]
        exact ⟨b, hb, hbv⟩
    all_goals exact ⟨hf, hk0⟩

/-- The steps of an accepted certificate whose `Enables` steps `enablesCheck` accepts can follow
the base clauses with the meanings of their targets, in the models where the calls and the
variables agree. -/
theorem stepsSemOk_of_check (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hcheck : r.check = true)
    (hapart : apart D S Γ r = true) (hen : enablesCheck r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    StepsSemOk (Agrees G O P D S Γ env)
      (mixMeans G O P D S r.fresh (callCands r) (cycTargets r)) [] r.base r.fresh := by
  simp only [enablesCheck, Bool.and_eq_true, decide_eq_true_eq] at hen
  obtain ⟨hnd, hen⟩ := hen
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hfresh, -⟩, -⟩ := hcheck
  exact stepsSemOk_of_enablesSemAll hO hTW hty hS hP hEnv hnd hbase hE halls r.fresh r.base []
    (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh) (keeps_of_apart hapart)
    (by simp) (by simp) (fun st h => h) hen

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

/-- An accepted certificate whose `Enables` steps `enablesCheck` accepts has no model where the
calls and the variables agree, given that its facts hold in the models of the clauses before them
where, too, each target holds exactly where its meaning does (`mixMeans`): there, the steps whose
targets are not of `cycTargets` have `Step.Only` (`onlyNC_of_mix`), and the facts `cyclicFactB`
accepts hold (`enables_fact_sem`). -/
theorem no_agreeing_model_of_accept_mix (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hen : enablesCheck r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (hfacts : FactsHold (fun M => (Agrees G O P D S Γ env M ∧ K M) ∧
      ∀ st ∈ r.fresh, SemOnly (mixMeans G O P D S r.fresh (callCands r) (cycTargets r)) st M)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M ∧ K M → ¬ Satisfies M r.base :=
  no_good_model_of_accept_sem sound hty _ _ hAccept hr hcheck htrust
    (StepsSemOk.and (stepsSemOk_of_check hO hTW hty hS hP hEnv hcheck hapart hen hbase hE halls) hK)
    hfacts

/-! ## The facts -/

theorem factsHoldExcept_mono {Good Good' : SmtModel → Prop} {c c' : Term → Bool}
    (hG : ∀ M, Good' M → Good M) (hc : ∀ t, c t = true → c' t = true) :
    ∀ {assums ts : List Term}, FactsHoldExcept Good c assums ts → FactsHoldExcept Good' c' assums ts
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2⟩ =>
    ⟨h1.imp (hc _) (fun h M hM hsat => h M (hG M hM) hsat), factsHoldExcept_mono hG hc h2⟩

variable (G O P D S) in
/-- The models that the facts of `r` are about: where the calls and the variables agree and, if
`enablesCheck` accepts `r`, each target holds exactly where its meaning does (`mixMeans`), and
otherwise each step has `Step.Only`. -/
def RulesGood (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (M : SmtModel) : Prop :=
  Agrees G O P D S Γ env M ∧
    if enablesCheck r = true then
      ∀ st ∈ r.fresh, SemOnly (mixMeans G O P D S r.fresh (callCands r) (cycTargets r)) st M
    else ∀ st ∈ r.fresh, st.Only M

theorem coveredMix_of {r : TermSteps} {covered : Term → Bool} {t : Term}
    (h : covered t = true) : coveredMix r covered t = true := by
  simp [coveredMix, h]

theorem all_coveredMix {r : TermSteps} {covered : Term → Bool} {ts : List Term}
    (h : ts.all covered = true) : ts.all (coveredMix r covered) = true := by
  simp only [List.all_eq_true] at h ⊢
  exact fun t ht => coveredMix_of (h t ht)

/-- An accepted certificate has no model where the calls and the variables agree, given that the
facts that `covered` covers hold where, besides, the steps but those of cyclic targets have
`Step.Only` (`OnlyNC`), and that the others but the cyclic facts that `enablesCheck` shows hold in
the models that `RulesGood` says. -/
theorem no_agreeing_model_of_accept_rules (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {covered : Term → Bool}
    (hcov : ∀ t, covered t = true → ∀ assums, extend r.base r.fresh ⊆ assums →
      Holds (fun M => Agrees G O P D S Γ env M ∧ OnlyNC r M ∧ K M) assums t)
    (hfacts : FactsHoldExcept (RulesGood G O P D S Γ env r) (coveredMix r covered)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  intro M0 hA0 hK0
  by_cases hen : enablesCheck r = true
  · have hnd : (targetsOf r.fresh).Nodup := by
      have h := hen
      simp only [enablesCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    refine no_agreeing_model_of_accept_mix sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart
      hen hbase hE halls hK (factsHold_of_except_sub (ctx := extend r.base r.fresh) ?_
        (fun _ h => h)
        (factsHoldExcept_mono (fun M hM => ⟨hM.1.1, by simp only [hen, ↓reduceIte]; exact hM.2⟩)
          (fun _ h => h) hfacts)) M0 ⟨hA0, hK0⟩
    intro t ht assums hsub M hM hsat
    simp only [coveredMix, hen, Bool.true_and, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact hcov t ht assums hsub M ⟨hM.1.1, onlyNC_of_mix hnd hM.2, hM.1.2⟩ hsat
    · unfold cyclicFactB cyclicFactP cyclicFactQ at ht
      split at ht
      · next b c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
        obtain ⟨⟨⟨hbool, hcy⟩, st, hst, hc⟩, hchk⟩ := ht
        cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
        case enables c' bs =>
          subst hc
          exact enables_fact_sem hO hTW hty hS hP hEnv hst hcy hchk hbool hbase hE halls hnd hM.1.1
            (fun st hs t ht => hsub (clause_mem_extend hs ht)) hsat hM.2
      · cases ht
  · have hc : ∀ t, coveredMix r covered t = true → covered t = true := by
      intro t h
      simpa [coveredMix, hen] using h
    exact no_good_model_of_accept_only sound hty (fun M => Agrees G O P D S Γ env M ∧ K M) hAccept
      hr hcheck htrust (fun st hs => KeepsConst.and (keeps_of_apart hapart st hs) (hK st hs))
      (factsHold_of_except_sub (ctx := extend r.base r.fresh)
        (fun t ht assums hsub M hM hsat =>
          hcov t ht assums hsub M ⟨hM.1.1, onlyNC_of_only hM.2, hM.1.2⟩ hsat)
        (fun _ h => h)
        (factsHoldExcept_mono (fun M hM => ⟨hM.1.1, by simp only [hen]; exact hM.2⟩) hc hfacts))
      M0 ⟨hA0, hK0⟩

end Enables

end Inox.Rules
