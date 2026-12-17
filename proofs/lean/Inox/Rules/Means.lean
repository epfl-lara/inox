/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.RuleSteps

/-!
# The target of an `Enables` rule, by what it means

`unrolling.RuleKernel` interprets the target of the `Enables` rules, the blocker under which an
instance of a template holds, as what that instance is about: the call that it unfolds gives a
value, or the expression that it states holds. `Inox/Extend.lean` interprets it as the disjunction
of the blockers of its first `Enables` rule (`enables_extends`, `Step.Only`), which is enough to
satisfy the clauses of that rule, but not those of the `Enables` rules of the same target that come
later, which are facts that hold only if the target is true where their blockers are: a cycle of
calls gives such rules.

This module interprets the target by a meaning `P` instead: where each blocker of the step implies
`P`, the model that makes the target `P` satisfies the step's clauses, and in it the target holds
exactly where `P` does (`enables_extends_means`). A later `Enables` rule of the same target then
holds where its blocker implies `P`, the same obligation as the first one's
(`enables_fact_of_means`). That obligation, that evaluation reaches the instance where a blocker of
a path to it holds, is the lemma of the kind `Enables`, which `Inox/Rules/` proves from the sources
of the templates; this module is only about models.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- `Enables`: `(=> b c)` for each blocker `b` of `bs`, for a fresh constant `c` that the blockers
do not mention, where each blocker that holds implies `P`. The model makes `c` the truth of `P`,
so there `c` holds exactly where `P` does. -/
theorem enables_extends_means (hty : LogosTyping) {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) {c : Term} {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = SmtTerm.UConst s T) (hs : Unreserved s)
    (hfresh : ∀ a ∈ assums, mentions s T (__eo_to_smt a) = false)
    {b0 : Term} {bs : List Term} (hbs : ∀ b ∈ b0 :: bs, mentions s T (__eo_to_smt b) = false)
    (hbool : ∀ b ∈ b0 :: bs, __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool)
    (P : Prop)
    (hP : ∀ b ∈ b0 :: bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true → P) :
    ∃ M', Satisfies M' (assums ++ (b0 :: bs).map fun b => mkImp b c) ∧ Reinterprets c M M' ∧
      (__smtx_model_eval M' (__eo_to_smt c) = SmtValue.Boolean true ↔ P) := by
  classical
  have h0 := hbool b0 List.mem_cons_self
  rw [eo_to_smt_mkImp, hc] at h0
  have hT := uconst_bool (typeof_imp_bool h0).2
  subst hT
  let v := SmtValue.Boolean (decide P)
  have himp : ∀ b ∈ b0 :: bs, __smtx_model_eval (setConst s SmtType.Bool M v)
      (__eo_to_smt (mkImp b c)) = SmtValue.Boolean true := by
    intro b hb
    have h := hbool b hb
    rw [eo_to_smt_mkImp, hc] at h
    obtain ⟨x, hx⟩ := eval_bool hty hsat.1 (typeof_imp_bool h).1
    have hb' := eval_setConst hs M v _ (hbs b hb)
    have hl := eval_setConst_self (s := s) (T := SmtType.Bool) M v
    rw [eo_to_smt_mkImp, hc]
    simp only [__smtx_model_eval] at hl hb' ⊢
    rw [hl, hb', hx]
    cases x
    · rfl
    · simp only [v, decide_eq_true (hP b hb hx)]
      rfl
  refine ⟨setConst s SmtType.Bool M v,
    satisfies_setConst hsat hs hfresh (by simp [v, __smtx_typeof_value])
      (by simp [v, __smtx_value_canonical]) ?_,
    Or.inr ⟨_, _, _, hc, rfl⟩, ?_⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact himp b hb
  · rw [hc, eval_setConst_self]
    simp [v]

/-- A later `Enables` rule `(=> b c)` of a target `c` that holds exactly where `P` does holds where
its blocker implies `P`. -/
theorem enables_fact_of_means {M : SmtModel} (hty : LogosTyping) (hwf : model_wf M) {b c : Term}
    (hbool : __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool) {P : Prop}
    (hc : __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true ↔ P)
    (hP : __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true → P) :
    __smtx_model_eval M (__eo_to_smt (mkImp b c)) = SmtValue.Boolean true := by
  rw [eo_to_smt_mkImp] at hbool ⊢
  obtain ⟨hbb, hcb⟩ := typeof_imp_bool hbool
  obtain ⟨x, hx⟩ := eval_bool hty hwf hbb
  obtain ⟨y, hy⟩ := eval_bool hty hwf hcb
  simp only [__smtx_model_eval]
  rw [hx, hy]
  cases x
  · cases y <;> rfl
  · have h1 := hc.mpr (hP hx)
    rw [hy] at h1
    cases h1
    rfl

/-! ## Steps whose targets have meanings -/

/-- What the model of the steps has, with the targets of the `Enables` steps by their meanings
`means`: such a target holds exactly where its meaning does, and the other steps are as
`Step.Only` says. -/
def SemOnly (means : Term → SmtModel → Prop) (st : Step) (M : SmtModel) : Prop :=
  match st with
  | .enables c _ => (__smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true ↔ means c M)
  | _ => st.Only M

/-- The meaning of `c` doesn't change where a constant that `assums` don't mention is
reinterpreted: it is about the terms of `assums` and the symbols of the program. -/
def MeansKeeps (means : Term → SmtModel → Prop) (c : Term) (assums : List Term) : Prop :=
  ∀ M (s : native_String) (T : SmtType) (v : SmtValue), Unreserved s →
    (∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) →
    (means c (setConst s T M v) ↔ means c M)

theorem MeansKeeps.mono {means : Term → SmtModel → Prop} {c : Term} {A B : List Term}
    (h : MeansKeeps means c A) (hAB : ∀ a ∈ A, a ∈ B) : MeansKeeps means c B :=
  fun M s T v hs hB => h M s T v hs fun a ha => hB a (hAB a ha)

/-- What an `Enables` step keeps of its meaning once it follows `assums`: it has blockers, and its
meaning is about the terms of `assums`. -/
def SemKept (means : Term → SmtModel → Prop) (st : Step) (assums : List Term) : Prop :=
  match st with
  | .enables c bs => bs ≠ [] ∧ MeansKeeps means c assums
  | _ => True

theorem SemKept.mono {means : Term → SmtModel → Prop} {st : Step} {A B : List Term}
    (h : SemKept means st A) (hAB : ∀ a ∈ A, a ∈ B) : SemKept means st B := by
  cases st <;> simp only [SemKept] at h ⊢
  case enables => exact ⟨h.1, h.2.mono hAB⟩

/-- Reinterpreting a constant that `assums` don't mention keeps `SemOnly` of a step whose clauses
are among them. -/
theorem semOnly_setConst {means : Term → SmtModel → Prop} {st : Step} {assums : List Term}
    (hsub : ∀ t ∈ st.clauses, t ∈ assums) (hkept : SemKept means st assums)
    {s : native_String} {T : SmtType} (hs : Unreserved s)
    (hfresh : ∀ a ∈ assums, mentions s T (__eo_to_smt a) = false) {M : SmtModel} (v : SmtValue)
    (h : SemOnly means st M) : SemOnly means st (setConst s T M v) := by
  cases st
  case enables c bs =>
    simp only [SemKept] at hkept
    simp only [SemOnly] at h ⊢
    obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil bs hkept.1
    have hm := hfresh _ (hsub (mkImp b0 c) (List.mem_map_of_mem hb0))
    simp only [eo_to_smt_mkImp, mentions, Bool.or_eq_false_iff] at hm
    rw [eval_setConst hs M v _ hm.2, hkept.2 M s T v hs hfresh]
    exact h
  all_goals exact Step.only_setConst (M := M) hsub hs hfresh v h

/-- The step can follow `assums`, and the steps `done` before it, among the models that `Good`
selects, where the targets of `Enables` steps have the meanings `means`: a fact holds in each of
them that satisfies `assums`, a fresh constant is fresh and its reinterpretation keeps them, and
the blockers of an `Enables` step imply its target's meaning, which is about the terms of
`assums`, in each of them that satisfies `assums` and has the meanings of the steps before. -/
def SemOk (Good : SmtModel → Prop) (means : Term → SmtModel → Prop) (done : List Step)
    (st : Step) (assums : List Term) : Prop :=
  match st with
  | .fact t => Holds Good assums t
  | .enables c bs => st.Fresh assums ∧ KeepsConst Good c ∧ bs ≠ [] ∧ MeansKeeps means c assums ∧
      ∀ M, Good M → Satisfies M assums → (∀ st0 ∈ done, SemOnly means st0 M) →
        ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true → means c M
  | _ => st.Fresh assums ∧ KeepsConst Good st.const

/-- A model of `assums` that `Good` selects, with the meanings of the steps `done`, extends to one
of `assums` and the clauses of a step that can follow them, with its meaning too. -/
theorem extends_sem (hty : LogosTyping) {Good : SmtModel → Prop}
    {means : Term → SmtModel → Prop} {done : List Step} {st : Step} {assums : List Term}
    (hst : SemOk Good means done st assums) {M : SmtModel} (hgood : Good M)
    (hsat : Satisfies M assums)
    (hdone : ∀ st0 ∈ done, (∀ t ∈ st0.clauses, t ∈ assums) ∧ SemKept means st0 assums ∧
      SemOnly means st0 M) :
    ∃ M', Good M' ∧ Satisfies M' (assums ++ st.clauses) ∧ SemKept means st assums ∧
      SemOnly means st M' ∧ ∀ st0 ∈ done, SemOnly means st0 M' := by
  by_cases hfact : st.isFact = true
  · cases st <;> simp only [Step.isFact, Bool.false_eq_true] at hfact
    case fact t =>
      refine ⟨M, hgood, ⟨hsat.1, fun u hu => ?_⟩, trivial, trivial,
        fun st0 h0 => (hdone st0 h0).2.2⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hsat.2 u hu
      · rw [List.mem_singleton.mp hu]
        exact hst M hgood hsat
  · -- the model of the step's clauses, and that the earlier steps keep their meanings in it
    have hkeep : ∀ (M' : SmtModel), st.Fresh assums → Reinterprets st.const M M' →
        ∀ st0 ∈ done, SemOnly means st0 M' := by
      intro M' hf hr st0 h0
      obtain ⟨_, s, T, hc, hs, hfresh, _⟩ := hf
      rcases hr with rfl | ⟨s', T', v, hc', rfl⟩
      · exact (hdone st0 h0).2.2
      · rw [hc] at hc'
        cases hc'
        exact semOnly_setConst (hdone st0 h0).1 (hdone st0 h0).2.1 hs hfresh v
          (hdone st0 h0).2.2
    cases st
    case enables c bs =>
      obtain ⟨hf, hk, hne, hmk, hP⟩ := hst
      obtain ⟨b0, bs0, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨_, s, T, hc, hs, hfresh, hparts, hbool, _⟩ := id hf
      simp only [Step.parts, Step.clauses, List.mem_map] at hparts hbool
      obtain ⟨M', hM', hr, hiff⟩ := enables_extends_means hty hsat hc hs hfresh
        (fun b hb => hparts b hb) (fun b hb => hbool _ ⟨b, hb, rfl⟩) (means c M)
        (fun b hb hbv => hP M hgood hsat (fun st0 h0 => (hdone st0 h0).2.2) b hb hbv)
      simp only [Step.const] at hc hr hiff
      refine ⟨M', good_of_reinterprets hk hgood hr, hM', ⟨hne, hmk⟩, ?_, hkeep M' hf hr⟩
      · show _ ↔ _
        rw [hiff]
        rcases hr with rfl | ⟨s', T', v, hc', rfl⟩
        · exact Iff.rfl
        · rw [hc] at hc'
          cases hc'
          exact (hmk M s T v hs hfresh).symm
    case fact => exact absurd rfl hfact
    all_goals
      obtain ⟨hf, hk⟩ := hst
      obtain ⟨M', hM', hr, ho⟩ := Step.extends_reinterprets hty hf hsat
      exact ⟨M', good_of_reinterprets hk hgood hr, hM', trivial, ho, hkeep M' hf hr⟩

/-- Each step of `sts` can follow `assums` and the clauses of the steps before it, with the
meanings of the targets, among the models that `Good` selects. -/
def StepsSemOk (Good : SmtModel → Prop) (means : Term → SmtModel → Prop) :
    List Step → List Term → List Step → Prop
  | _, _, [] => True
  | done, assums, st :: sts =>
    SemOk Good means done st assums ∧ StepsSemOk Good means (done ++ [st]) (assums ++ st.clauses) sts

/-- A model of the base assumptions that `Good` selects extends to one of them and of the clauses
of steps that can follow them, in which the targets of the `Enables` steps hold exactly where their
meanings do. -/
theorem extend_sat_sem (hty : LogosTyping) (Good : SmtModel → Prop)
    (means : Term → SmtModel → Prop) :
    ∀ (sts : List Step) (assums : List Term) (done : List Step),
      StepsSemOk Good means done assums sts → ∀ M, Good M → Satisfies M assums →
        (∀ st ∈ done, (∀ t ∈ st.clauses, t ∈ assums) ∧ SemKept means st assums ∧
          SemOnly means st M) →
        ∃ M', Good M' ∧ Satisfies M' (extend assums sts) ∧ ∀ st ∈ done ++ sts, SemOnly means st M'
  | [], _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, hsat, fun st h => (hdone st (by simpa using h)).2.2⟩
  | st :: sts, assums, done, ⟨hst, hsts⟩, M, hgood, hsat, hdone => by
    obtain ⟨M', hgood', hM', hkept, ho, hkeep⟩ := extends_sem hty hst hgood hsat hdone
    obtain ⟨M'', hg, hs, hall⟩ := extend_sat_sem hty Good means sts (assums ++ st.clauses)
      (done ++ [st]) hsts M' hgood' hM' (by
        intro st0 h0
        have hsub : ∀ a ∈ assums, a ∈ assums ++ st.clauses := fun a ha => List.mem_append_left _ ha
        rcases List.mem_append.mp h0 with h0 | h0
        · exact ⟨fun t ht => hsub t ((hdone st0 h0).1 t ht), (hdone st0 h0).2.1.mono hsub,
            hkeep st0 h0⟩
        · rw [List.mem_singleton.mp h0]
          exact ⟨fun t ht => List.mem_append_right _ ht, hkept.mono hsub, ho⟩)
    exact ⟨M'', hg, hs, fun st0 h0 => hall st0 (by simpa using h0)⟩

/-! ## An accepted certificate -/

/-- `no_good_model_of_accept_only`, where the targets of the `Enables` steps have the meanings
`means`: the facts only have to hold in the models in which each target holds exactly where its
meaning does, and each `Enables` step's blockers imply its target's meaning (`StepsSemOk`), which
is what the rule states about the semantics. -/
theorem no_good_model_of_accept_sem (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) (means : Term → SmtModel → Prop) {certificate : Logos.Sexp}
    {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hsem : StepsSemOk Good means [] r.base r.fresh)
    (hfacts : FactsHold (fun M => Good M ∧ ∀ st ∈ r.fresh, SemOnly means st M)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Good M → ¬ Satisfies M r.base := by
  obtain ⟨cmds, hParse⟩ := termSteps_parse hr
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨⟨_, hderived⟩, hmem⟩ := hcheck
  have hno0 := no_model_of_accept sound certificate checked r.assums cmds hAccept hParse
  have hno : ∀ M, ¬ Satisfies M (extend r.base r.steps) := fun M ⟨hwf, h⟩ =>
    hno0 M ⟨hwf, fun a ha => by
      have hm := hmem a ha
      simp only [List.mem_append] at hm
      exact hm.elim (h a) fun ht => htrust a ht M hwf⟩
  intro M hgood hsat
  obtain ⟨M', hgood', hsat', hsemM⟩ := extend_sat_sem hty Good means r.fresh r.base [] hsem M
    hgood hsat (by simp)
  have hrest : StepsOk (fun M => Good M ∧ ∀ st ∈ r.fresh, SemOnly means st M)
      (extend r.base r.fresh)
      (r.facts.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) :=
    stepsOk_append (stepsOk_facts hfacts)
      (stepsOk_derived hty _ (fun t ht => mem_extend ht) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M'', _, hsat''⟩ := extend_sat_good hty _ _ _ hrest M'
    ⟨hgood', fun st h => hsemM st (by simpa using h)⟩ hsat'
  rw [← extend_append] at hsat''
  exact hno M'' (by simpa [TermSteps.steps, List.append_assoc] using hsat'')

end Inox.Rules
