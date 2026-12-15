/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.LamExtract

/-!
# Soundness of `OpenJunctions` (`AssumedComplete`) completeness assumptions

Inox creates open junctions (`OpenJunctions.scala`) in its template managers:

* `OpenAnd` (`AssumedComplete.Always`), used for `typedResults` in `LambdaTemplates.scala` and
  `reads` in `TypeTemplates.scala`. Each link step defines a blocker `b_k` as a conjunction of
  collected elements and the next blocker `b_{k+1}` (guarded for `reads` via `defineGuarded`,
  unguarded for `typedResults` via `define`), ending at a fresh tail symbol `rest`. The
  completeness assumption is `rest` (`rest = true`).

* `OpenOr` (`AssumedComplete.Always` for `equalLambdas` in `LambdaTemplates.scala`, and
  `AssumedComplete.ForModels` for `dispatch` in `LambdaTemplates.scala`). Each link step defines
  `b_k` as a disjunction of collected elements and `b_{k+1}`, ending at `rest`. For
  `AssumedComplete.Always`, the completeness assumption is `(not rest)` (`rest = false`), allowing
  `isFree` (`(not (or init... b_0))`) to hold when none of the active lambdas match; for
  `AssumedComplete.ForModels` (`dispatch`), `rest` is unconstrained (`Step.root`) and setting it
  to `true` satisfies `(=> (not b_0) (not blocker))`, while under `(not rest)` and all disjuncts
  false it entails `(not blocker)`.

This module formalizes:
1. Low-level SMT Boolean evaluation, conjunction/disjunction flattening, and step-clause lemmas
   (`Step.define`, `Step.defineGuarded`, `Step.defineGuardedR`, `Step.enables`, `Step.Only`).
2. Semantic completeness conditions (`CompleteReads`, `CompleteTypedResults`,
   `CompleteEqualLambdas`, `CompleteDispatch`, `CompleteAssumptions`) and intended-model chain
   soundness theorems (`openAnd_sound`, `openAndRel_sound`, `typedResults_sound`, `reads_sound`,
   `openOr_false_sound`, `openOr_true_sound`, `openOr_sound`, `equalLambdas_sound`,
   `dispatch_forModels_sound`, `dispatch_refute_sound`, `dispatch_sound`).
3. Intended-model extension for unconstrained Boolean `Step.root` symbols (`setConst_intended`,
   `setRoots_intended`, and the root soundness corollaries).
4. Computable `Bool` recognizers (`completeAndB`, `completeOrB`, `openJunctionB`, and their `With`
   variants) proved sound in `Intended`.
5. Top-level composition (`no_agreeing_model_of_rulesComplete`,
   `no_agreeing_model_of_rulesCompleteWith`, `no_agreeing_model_of_rulesComplete0`) with
   `no_agreeing_model_of_rulesK` and `no_agreeing_model_of_rulesKWith`.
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
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-! ## Low-level SMT Boolean evaluation, `extend` membership, and step-clause helpers -/

section EvalHelpers

theorem base_mem_extend_aux : ∀ (sts : List Step) (acc : List Term) {t : Term},
    t ∈ acc → t ∈ extend acc sts
  | [], _, _, h => h
  | st :: sts, acc, t, h => by
    simp only [extend]
    exact base_mem_extend_aux sts (acc ++ st.clauses) (List.mem_append_left _ h)

theorem base_mem_extend {r : TermSteps} {t : Term} (ht : t ∈ r.base) :
    t ∈ extend r.base r.fresh :=
  base_mem_extend_aux r.fresh r.base ht

theorem mem_extend_cases_aux : ∀ (sts : List Step) (acc : List Term) {t : Term},
    t ∈ extend acc sts → t ∈ acc ∨ ∃ st ∈ sts, t ∈ st.clauses
  | [], _, _, h => Or.inl h
  | st :: sts, acc, t, h => by
    simp only [extend] at h
    rcases mem_extend_cases_aux sts (acc ++ st.clauses) h with ha | ⟨st', hst', ht'⟩
    · rcases List.mem_append.mp ha with hacc | hcl
      · exact Or.inl hacc
      · exact Or.inr ⟨st, List.mem_cons_self, hcl⟩
    · exact Or.inr ⟨st', List.mem_cons_of_mem st hst', ht'⟩

theorem mem_extend_cases {r : TermSteps} {t : Term} (ht : t ∈ extend r.base r.fresh) :
    t ∈ r.base ∨ ∃ st ∈ r.fresh, t ∈ st.clauses :=
  mem_extend_cases_aux r.fresh r.base ht

theorem eo_to_smt_mkImp_eq (a b : Term) :
    __eo_to_smt (mkImp a b) = .imp (__eo_to_smt a) (__eo_to_smt b) := by
  simp [mkImp, __eo_to_smt]

theorem eval_not_true_iff (M : SmtModel) (u : SmtTerm) :
    __smtx_model_eval M (.not u) = .Boolean true ↔
      __smtx_model_eval M u = .Boolean false := by
  simp only [__smtx_model_eval]
  cases __smtx_model_eval M u <;> simp [__smtx_model_eval_not, native_not]

theorem eval_not_false_iff (M : SmtModel) (u : SmtTerm) :
    __smtx_model_eval M (.not u) = .Boolean false ↔
      __smtx_model_eval M u = .Boolean true := by
  simp only [__smtx_model_eval]
  cases __smtx_model_eval M u <;> simp [__smtx_model_eval_not, native_not]

theorem eval_and_true_iff (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.and a b) = .Boolean true ↔
      __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval]
  cases __smtx_model_eval M a <;> cases __smtx_model_eval M b <;>
    simp [__smtx_model_eval_and, native_and]

theorem eval_and_false_left {M : SmtModel} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false)
    (hb : ∃ v, __smtx_model_eval M b = .Boolean v) :
    __smtx_model_eval M (.and a b) = .Boolean false := by
  obtain ⟨v, hv⟩ := hb
  simp only [__smtx_model_eval, ha, hv, __smtx_model_eval_and, native_and]
  cases v <;> rfl

theorem eval_and_false_right {M : SmtModel} {a b : SmtTerm}
    (ha : ∃ v, __smtx_model_eval M a = .Boolean v)
    (hb : __smtx_model_eval M b = .Boolean false) :
    __smtx_model_eval M (.and a b) = .Boolean false := by
  obtain ⟨v, hv⟩ := ha
  simp only [__smtx_model_eval, hv, hb, __smtx_model_eval_and, native_and]
  cases v <;> rfl

theorem eval_or_false_iff (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.or a b) = .Boolean false ↔
      __smtx_model_eval M a = .Boolean false ∧ __smtx_model_eval M b = .Boolean false := by
  simp only [__smtx_model_eval]
  cases __smtx_model_eval M a <;> cases __smtx_model_eval M b <;>
    simp [__smtx_model_eval_or, native_or]

theorem eval_or_true_left {M : SmtModel} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean true)
    (hb : ∃ v, __smtx_model_eval M b = .Boolean v) :
    __smtx_model_eval M (.or a b) = .Boolean true := by
  obtain ⟨v, hv⟩ := hb
  simp only [__smtx_model_eval, ha, hv, __smtx_model_eval_or, native_or]
  cases v <;> rfl

theorem eval_or_true_right {M : SmtModel} {a b : SmtTerm}
    (ha : ∃ v, __smtx_model_eval M a = .Boolean v)
    (hb : __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.or a b) = .Boolean true := by
  obtain ⟨v, hv⟩ := ha
  simp only [__smtx_model_eval, hv, hb, __smtx_model_eval_or, native_or]
  cases v <;> rfl

theorem eval_imp_true_of_false {M : SmtModel} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false)
    (hb : ∃ v, __smtx_model_eval M b = .Boolean v) :
    __smtx_model_eval M (.imp a b) = .Boolean true := by
  obtain ⟨v, hv⟩ := hb
  simp only [__smtx_model_eval, ha, hv, __smtx_model_eval_imp, __smtx_model_eval_not,
    __smtx_model_eval_or, native_not, native_or]
  cases v <;> rfl

theorem eval_imp_true_of_true {M : SmtModel} {a b : SmtTerm}
    (ha : ∃ v, __smtx_model_eval M a = .Boolean v)
    (hb : __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.imp a b) = .Boolean true := by
  obtain ⟨v, hv⟩ := ha
  simp only [__smtx_model_eval, hv, hb, __smtx_model_eval_imp, __smtx_model_eval_not,
    __smtx_model_eval_or, native_not, native_or]
  cases v <;> rfl

theorem eval_imp_mp {M : SmtModel} {a b : SmtTerm}
    (himp : __smtx_model_eval M (.imp a b) = .Boolean true)
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval, ha, __smtx_model_eval_imp, __smtx_model_eval_not,
    native_not] at himp
  cases hb : __smtx_model_eval M b with
  | Boolean v =>
    rw [hb] at himp
    cases v <;> simp [__smtx_model_eval_or, native_or] at himp ⊢
  | _ =>
    rw [hb] at himp
    simp [__smtx_model_eval_or] at himp

theorem eval_imp_mt {M : SmtModel} {a b : SmtTerm}
    (himp : __smtx_model_eval M (.imp a b) = .Boolean true)
    (hb : __smtx_model_eval M b = .Boolean false) :
    __smtx_model_eval M a = .Boolean false := by
  simp only [__smtx_model_eval, hb, __smtx_model_eval_imp] at himp
  cases ha : __smtx_model_eval M a with
  | Boolean v =>
    rw [ha] at himp
    cases v <;> simp [__smtx_model_eval_not, __smtx_model_eval_or, native_not, native_or] at himp ⊢
  | _ =>
    rw [ha] at himp
    simp [__smtx_model_eval_not, __smtx_model_eval_or] at himp

theorem eval_imp_false_iff (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.imp a b) = .Boolean false ↔
      __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean false := by
  simp only [__smtx_model_eval, __smtx_model_eval_imp]
  cases __smtx_model_eval M a <;> cases __smtx_model_eval M b <;>
    simp [__smtx_model_eval_not, __smtx_model_eval_or, native_not, native_or]

theorem eval_eq_of_true_bool_right {M : SmtModel} {a b : SmtTerm} {v : Bool}
    (heq : __smtx_model_eval M (.eq a b) = .Boolean true)
    (hb : __smtx_model_eval M b = .Boolean v) :
    __smtx_model_eval M a = .Boolean v := by
  rw [eval_eq_term, hb] at heq
  cases ha : __smtx_model_eval M a with
  | Boolean w =>
    rw [ha] at heq
    simp [__smtx_model_eval_eq, native_veq] at heq
    simp [heq]
  | _ =>
    rw [ha] at heq
    simp [__smtx_model_eval_eq, native_veq] at heq

theorem eval_eq_of_true_bool_left {M : SmtModel} {a b : SmtTerm} {v : Bool}
    (heq : __smtx_model_eval M (.eq a b) = .Boolean true)
    (ha : __smtx_model_eval M a = .Boolean v) :
    __smtx_model_eval M b = .Boolean v := by
  rw [eval_eq_term, ha] at heq
  cases hb : __smtx_model_eval M b with
  | Boolean w =>
    rw [hb] at heq
    simp [__smtx_model_eval_eq, native_veq] at heq
    simp [heq]
  | _ =>
    rw [hb] at heq
    simp [__smtx_model_eval_eq, native_veq] at heq

theorem eval_eq_bool_true_left {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M (.eq a (.Boolean true)) = .Boolean true := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_bool_true_right {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M (.eq (.Boolean true) a) = .Boolean true := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_bool_false_left {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M (.eq a (.Boolean false)) = .Boolean true := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_bool_false_right {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M (.eq (.Boolean false) a) = .Boolean true := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_true_of_false_left {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M (.eq a (.Boolean true)) = .Boolean false := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_true_of_false_right {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M (.eq (.Boolean true) a) = .Boolean false := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_false_of_true_left {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M (.eq a (.Boolean false)) = .Boolean false := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_false_of_true_right {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M (.eq (.Boolean false) a) = .Boolean false := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_eq, native_veq]

theorem eval_eq_bool_same {M : SmtModel} {a b : SmtTerm}
    (heq : __smtx_model_eval M a = __smtx_model_eval M b)
    (hb : ∃ v, __smtx_model_eval M a = .Boolean v) :
    __smtx_model_eval M (.eq a b) = .Boolean true := by
  obtain ⟨v, hv⟩ := hb
  simp [eval_eq_term, ← heq, hv, __smtx_model_eval_eq, native_veq]

theorem eval_eq_bool_diff {M : SmtModel} {a b : SmtTerm}
    (ha : ∃ va, __smtx_model_eval M a = .Boolean va)
    (hb : ∃ vb, __smtx_model_eval M b = .Boolean vb)
    (hne : __smtx_model_eval M a ≠ __smtx_model_eval M b) :
    __smtx_model_eval M (.eq a b) = .Boolean false := by
  obtain ⟨va, hva⟩ := ha
  obtain ⟨vb, hvb⟩ := hb
  rw [hva, hvb] at hne
  have hba : va ≠ vb := fun h => hne (by rw [h])
  cases va <;> cases vb <;> simp_all [eval_eq_term, __smtx_model_eval_eq, native_veq]

/-- Flat conjuncts of an `SmtTerm` tree (`and` decomposed recursively). -/
def andConjuncts : SmtTerm → List SmtTerm
  | .and a b => andConjuncts a ++ andConjuncts b
  | u => [u]

/-- Flat disjuncts of an `SmtTerm` tree (`or` decomposed recursively). -/
def orDisjuncts : SmtTerm → List SmtTerm
  | .or a b => orDisjuncts a ++ orDisjuncts b
  | u => [u]

theorem eval_andConjuncts_true {M : SmtModel} : ∀ (u : SmtTerm),
    (∀ c ∈ andConjuncts u, __smtx_model_eval M c = .Boolean true) →
    __smtx_model_eval M u = .Boolean true := by
  intro u h
  unfold andConjuncts at h
  split at h
  · next a b =>
    simp only [List.mem_append] at h
    exact (eval_and_true_iff M a b).mpr
      ⟨eval_andConjuncts_true a fun c hc => h c (Or.inl hc),
       eval_andConjuncts_true b fun c hc => h c (Or.inr hc)⟩
  · exact h _ List.mem_cons_self

theorem andConjuncts_eval_true {M : SmtModel} : ∀ (u : SmtTerm),
    __smtx_model_eval M u = .Boolean true →
    ∀ c ∈ andConjuncts u, __smtx_model_eval M c = .Boolean true := by
  intro u h c hc
  unfold andConjuncts at hc
  split at hc
  · next a b =>
    have ⟨ha, hb⟩ := (eval_and_true_iff M a b).mp h
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · exact andConjuncts_eval_true a ha c hc
    · exact andConjuncts_eval_true b hb c hc
  · simp only [List.mem_singleton] at hc
    subst hc; exact h

theorem eval_orDisjuncts_false {M : SmtModel} : ∀ (u : SmtTerm),
    (∀ d ∈ orDisjuncts u, __smtx_model_eval M d = .Boolean false) →
    __smtx_model_eval M u = .Boolean false := by
  intro u h
  unfold orDisjuncts at h
  split at h
  · next a b =>
    simp only [List.mem_append] at h
    exact (eval_or_false_iff M a b).mpr
      ⟨eval_orDisjuncts_false a fun d hd => h d (Or.inl hd),
       eval_orDisjuncts_false b fun d hd => h d (Or.inr hd)⟩
  · exact h _ List.mem_cons_self

theorem eval_bool_of_orDisjuncts {M : SmtModel} : ∀ (u : SmtTerm),
    (∀ d ∈ orDisjuncts u, ∃ b, __smtx_model_eval M d = .Boolean b) →
    ∃ b, __smtx_model_eval M u = .Boolean b := by
  intro u h
  unfold orDisjuncts at h
  split at h
  · next a b =>
    simp only [List.mem_append] at h
    obtain ⟨ba, hba⟩ := eval_bool_of_orDisjuncts a fun d hd => h d (Or.inl hd)
    obtain ⟨bb, hbb⟩ := eval_bool_of_orDisjuncts b fun d hd => h d (Or.inr hd)
    exact ⟨native_or ba bb, by simp [__smtx_model_eval, hba, hbb, __smtx_model_eval_or]⟩
  · exact h _ List.mem_cons_self

theorem eval_orDisjuncts_true {M : SmtModel} : ∀ (u : SmtTerm),
    (∀ d ∈ orDisjuncts u, ∃ b, __smtx_model_eval M d = .Boolean b) →
    (∃ d ∈ orDisjuncts u, __smtx_model_eval M d = .Boolean true) →
    __smtx_model_eval M u = .Boolean true := by
  intro u hbool hex
  obtain ⟨d, hd, hdt⟩ := hex
  unfold orDisjuncts at hbool hd
  split at hd
  · next a b =>
    simp only [List.mem_append] at hbool hd
    rcases hd with hda | hdb
    · have ha := eval_orDisjuncts_true a (fun x hx => hbool x (Or.inl hx)) ⟨d, hda, hdt⟩
      have hb := eval_bool_of_orDisjuncts b fun x hx => hbool x (Or.inr hx)
      exact eval_or_true_left ha hb
    · have ha := eval_bool_of_orDisjuncts a fun x hx => hbool x (Or.inl hx)
      have hb := eval_orDisjuncts_true b (fun x hx => hbool x (Or.inr hx)) ⟨d, hdb, hdt⟩
      exact eval_or_true_right ha hb
  · simp only [List.mem_singleton] at hd
    subst hd; exact hdt

theorem eval_define_bool_of_sat {r : TermSteps} {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {c rhs : Term} (hst : Step.define c rhs ∈ r.fresh) {v : Bool}
    (hrhs : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean v) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean v := by
  have hcl : Extend.mkEq c rhs ∈ extend r.base r.fresh :=
    clause_mem_extend hst (by simp [Step.clauses])
  have hev := hsat.2 _ (hsub hcl)
  rw [Extend.eo_to_smt_mkEq] at hev
  exact eval_eq_of_true_bool_right hev hrhs

theorem eval_defineGuarded_bool_of_sat {r : TermSteps} {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {c g rhs : Term} (hst : Step.defineGuarded c g rhs ∈ r.fresh)
    (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true) {v : Bool}
    (hrhs : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean v) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean v := by
  have hcl : mkImp g (Extend.mkEq c rhs) ∈ extend r.base r.fresh :=
    clause_mem_extend hst (by simp [Step.clauses])
  have hev := hsat.2 _ (hsub hcl)
  rw [eo_to_smt_mkImp_eq, Extend.eo_to_smt_mkEq] at hev
  exact eval_eq_of_true_bool_right (eval_imp_mp hev hg) hrhs

theorem eval_defineGuarded_only {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M)
    {c g rhs : Term} (hst : Step.defineGuarded c g rhs ∈ r.fresh)
    (ht : __smtx_typeof (__eo_to_smt c) = .Bool)
    (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean false) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean true :=
  hI.2 _ hst ht hg

theorem eval_defineGuardedR_bool_of_sat {r : TermSteps} {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {c g rhs : Term} (hst : Step.defineGuardedR c g rhs ∈ r.fresh)
    (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true) {v : Bool}
    (hrhs : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean v) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean v := by
  have hcl : mkImp g (Extend.mkEq rhs c) ∈ extend r.base r.fresh :=
    clause_mem_extend hst (by simp [Step.clauses])
  have hev := hsat.2 _ (hsub hcl)
  rw [eo_to_smt_mkImp_eq, Extend.eo_to_smt_mkEq] at hev
  exact eval_eq_of_true_bool_left (eval_imp_mp hev hg) hrhs

theorem eval_enables_of_sat {r : TermSteps} {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {c : Term} {bs : List Term} (hst : Step.enables c bs ∈ r.fresh)
    {b : Term} (hb : b ∈ bs)
    (hbt : __smtx_model_eval M (__eo_to_smt b) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean true := by
  have hcl : mkImp b c ∈ extend r.base r.fresh := by
    refine clause_mem_extend hst ?_
    simp [Step.clauses, List.mem_map]
    exact ⟨b, hb, rfl⟩
  have hev := hsat.2 _ (hsub hcl)
  rw [eo_to_smt_mkImp_eq] at hev
  exact eval_imp_mp hev hbt

theorem eval_enables_false_of_only {M : SmtModel} (hty : LogosTyping) (hw : model_wf M)
    {c : Term} {bs : List Term} (ho : (Step.enables c bs).Only M)
    (hne : bs ≠ []) (ht : __smtx_typeof (__eo_to_smt c) = .Bool)
    (hbf : ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = .Boolean false) :
    __smtx_model_eval M (__eo_to_smt c) = .Boolean false := by
  obtain ⟨bv, hbv⟩ := eval_bool hty hw ht
  cases bv with
  | false => exact hbv
  | true =>
    have ⟨b, hb, hbt⟩ := ho hne hbv
    have hf := hbf b hb
    rw [hf] at hbt
    cases hbt

end EvalHelpers

/-! ## Semantic models of `OpenAnd` and `OpenOr` chains and completeness conditions -/

section OpenJunctionModels

/-- A single link step in an `OpenAnd` chain (`lhs = (and elems... next)`), optionally guarded by
`guard`. -/
structure OpenAndLink where
  guard : Option Term
  lhs : Term
  elems : List Term
  next : Term

/-- A step `st` implements an unconditional/total `OpenAnd` link `lnk`:
either unguarded `Step.define`, or `Step.defineGuarded` with Boolean LHS and guard (where
`Step.Only` sets LHS to `true` when the guard is `false`). -/
def OpenAndStep (st : Step) (lnk : OpenAndLink) : Prop :=
  match lnk.guard with
  | none =>
    ∃ rhs, st = .define lnk.lhs rhs ∧
      ∀ u ∈ andConjuncts (__eo_to_smt rhs),
        u ∈ lnk.elems.map __eo_to_smt ∨ u = __eo_to_smt lnk.next
  | some g =>
    ∃ rhs, st = .defineGuarded lnk.lhs g rhs ∧
      __smtx_typeof (__eo_to_smt lnk.lhs) = .Bool ∧
      __smtx_typeof (__eo_to_smt g) = .Bool ∧
      ∀ u ∈ andConjuncts (__eo_to_smt rhs),
        u ∈ lnk.elems.map __eo_to_smt ∨ u = __eo_to_smt lnk.next

/-- A step `st` implements a guarded-relativized `OpenAnd` link `lnk` (allowing `define`,
`defineGuarded`, and `defineGuardedR`). -/
def OpenAndStepRel (st : Step) (lnk : OpenAndLink) : Prop :=
  match lnk.guard with
  | none =>
    ∃ rhs, st = .define lnk.lhs rhs ∧
      ∀ u ∈ andConjuncts (__eo_to_smt rhs),
        u ∈ lnk.elems.map __eo_to_smt ∨ u = __eo_to_smt lnk.next
  | some g =>
    ∃ rhs, (st = .defineGuarded lnk.lhs g rhs ∨ st = .defineGuardedR lnk.lhs g rhs) ∧
      ∀ u ∈ andConjuncts (__eo_to_smt rhs),
        u ∈ lnk.elems.map __eo_to_smt ∨ u = __eo_to_smt lnk.next

/-- A chain of `OpenAndStep` links in `r.fresh` leading from `head` to `rest`. -/
inductive OpenAndChain (r : TermSteps) : Term → Term → List OpenAndLink → Prop where
  | nil (rest : Term) : OpenAndChain r rest rest []
  | cons {head mid rest : Term} {lnk : OpenAndLink} {links : List OpenAndLink}
      (hlhs : lnk.lhs = head) (hnext : lnk.next = mid)
      (hstep : ∃ st ∈ r.fresh, OpenAndStep st lnk)
      (htail : OpenAndChain r mid rest links) :
      OpenAndChain r head rest (lnk :: links)

/-- A chain of `OpenAndStepRel` links in `r.fresh` leading from `head` to `rest`. -/
inductive OpenAndChainRel (r : TermSteps) : Term → Term → List OpenAndLink → Prop where
  | nil (rest : Term) : OpenAndChainRel r rest rest []
  | cons {head mid rest : Term} {lnk : OpenAndLink} {links : List OpenAndLink}
      (hlhs : lnk.lhs = head) (hnext : lnk.next = mid)
      (hstep : ∃ st ∈ r.fresh, OpenAndStepRel st lnk)
      (htail : OpenAndChainRel r mid rest links) :
      OpenAndChainRel r head rest (lnk :: links)

/-- A single link step in an `OpenOr` chain (`lhs = (or elems... next)`), optionally guarded by
`guard`. -/
structure OpenOrLink where
  guard : Option Term
  lhs : Term
  elems : List Term
  next : Term

/-- A step `st` implements an `OpenOr` link `lnk` (`lhs = (or elems... next)`), via `define`,
`defineGuarded`, or `defineGuardedR`. -/
def OpenOrStep (st : Step) (lnk : OpenOrLink) : Prop :=
  ∃ rhs,
    (match lnk.guard with
     | none => st = .define lnk.lhs rhs
     | some g => st = .defineGuarded lnk.lhs g rhs ∨ st = .defineGuardedR lnk.lhs g rhs) ∧
    (∀ u ∈ orDisjuncts (__eo_to_smt rhs),
      u ∈ lnk.elems.map __eo_to_smt ∨ u = __eo_to_smt lnk.next) ∧
    (__eo_to_smt lnk.next ∈ orDisjuncts (__eo_to_smt rhs)) ∧
    (∀ u ∈ orDisjuncts (__eo_to_smt rhs), __smtx_typeof u = .Bool)

/-- A chain of `OpenOrStep` links in `r.fresh` leading from `head` to `rest`. -/
inductive OpenOrChain (r : TermSteps) : Term → Term → List OpenOrLink → Prop where
  | nil (rest : Term) : OpenOrChain r rest rest []
  | cons {head mid rest : Term} {lnk : OpenOrLink} {links : List OpenOrLink}
      (hlhs : lnk.lhs = head) (hnext : lnk.next = mid)
      (hstep : ∃ st ∈ r.fresh, OpenOrStep st lnk)
      (htail : OpenOrChain r mid rest links) :
      OpenOrChain r head rest (lnk :: links)

/-- All completeness assumptions (`OpenAnd` `rest` / `OpenOr` `(not rest)`) hold in `M`. -/
def CompleteAssumptions (completeTerms : List Term) (M : SmtModel) : Prop :=
  ∀ t ∈ completeTerms, __smtx_model_eval M (__eo_to_smt t) = .Boolean true

/-- Semantic completeness condition for a general `OpenAnd` chain from `head` to `rest`:
the tail `rest` is `true`, and under each link's guard every collected element holds. -/
def CompleteOpenAnd (r : TermSteps) (head rest : Term) (links : List OpenAndLink)
    (M : SmtModel) : Prop :=
  OpenAndChain r head rest links ∧
  __smtx_model_eval M (__eo_to_smt rest) = .Boolean true ∧
  ∀ lnk ∈ links,
    (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) →
    ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean true

/-- Semantic completeness condition for `reads` (`TypeTemplates.scala`): `result` is the head of a
guarded `OpenAnd` chain ending at `rest`, `rest` holds, and every read-typing element holds under
its blocker guard. -/
def CompleteReads (r : TermSteps) (result rest : Term) (links : List OpenAndLink)
    (M : SmtModel) : Prop :=
  CompleteOpenAnd r result rest links M

/-- Semantic completeness condition for `typedResults` (`LambdaTemplates.scala`): `res` is defined
from `head` under registration blocker `bReg`, `head` chains to `rest` via `OpenAnd`, `rest`
holds, and all instantiated application typings hold under their link guards. -/
def CompleteTypedResults (r : TermSteps) (bReg res head rest : Term) (links : List OpenAndLink)
    (M : SmtModel) : Prop :=
  (∃ st ∈ r.fresh,
    st = .define res head ∨
    (st = .defineGuarded res bReg head ∧
      __smtx_typeof (__eo_to_smt res) = .Bool ∧
      __smtx_typeof (__eo_to_smt bReg) = .Bool) ∨
    st = .defineGuardedR res bReg head) ∧
  OpenAndChain r head rest links ∧
  __smtx_model_eval M (__eo_to_smt rest) = .Boolean true ∧
  ∀ lnk ∈ links,
    (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) →
    ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean true

/-- Semantic completeness condition for `equalLambdas` (`LambdaTemplates.scala`): `isFree` is
defined under `active` as `(not initOr)` (`__eo_to_smt rhs = .not (__eo_to_smt initOr)`) where
`orDisjuncts initOr ⊆ inits ++ [head]`, `head` chains via `OpenOr` to `rest`, and whenever
`active` holds in `M`, `rest` is `false`, all `inits` are `false`, and every `OpenOr` link guard
holds while all its disjuncts evaluate to `false`. -/
def CompleteEqualLambdas (r : TermSteps) (active isFree initOr head rest : Term)
    (inits : List Term) (links : List OpenOrLink) (M : SmtModel) : Prop :=
  (∃ st ∈ r.fresh, ∃ rhs,
    __eo_to_smt rhs = .not (__eo_to_smt initOr) ∧
    (st = .define isFree rhs ∨
     (st = .defineGuarded isFree active rhs ∧
       __smtx_typeof (__eo_to_smt isFree) = .Bool ∧
       __smtx_typeof (__eo_to_smt active) = .Bool) ∨
     st = .defineGuardedR isFree active rhs)) ∧
  (∀ u ∈ orDisjuncts (__eo_to_smt initOr),
    u ∈ inits.map __eo_to_smt ∨ u = __eo_to_smt head) ∧
  OpenOrChain r head rest links ∧
  (__smtx_model_eval M (__eo_to_smt active) = .Boolean true →
    __smtx_model_eval M (__eo_to_smt rest) = .Boolean false ∧
    (∀ d ∈ inits, __smtx_model_eval M (__eo_to_smt d) = .Boolean false) ∧
    ∀ lnk ∈ links,
      (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) ∧
      ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean false)

/-- Semantic completeness condition for `dispatch` (`LambdaTemplates.scala`): `head` chains via
`OpenOr` to `rest`, the `Dispatched` clause `(=> (not head) (not blocker))` is in
`extend r.base r.fresh`, and either `rest = true` with link guards holding (`ForModels` / upward
true) or `rest = false` with all disjuncts false (`Refute`). -/
def CompleteDispatch (r : TermSteps) (blocker head rest : Term)
    (links : List OpenOrLink) (M : SmtModel) : Prop :=
  (∃ d ∈ extend r.base r.fresh,
    __eo_to_smt d = .imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker))) ∧
  OpenOrChain r head rest links ∧
  ((__smtx_model_eval M (__eo_to_smt rest) = .Boolean true ∧
      ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
        __smtx_model_eval M (__eo_to_smt g) = .Boolean true) ∨
   (__smtx_model_eval M (__eo_to_smt rest) = .Boolean false ∧
      ∀ lnk ∈ links,
        (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) ∧
        ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean false))

section Soundness

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
variable {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}

/-- Completeness assumptions placed in `r.base` automatically hold in every model satisfying
`extend r.base r.fresh`. -/
theorem completeBase_holds {M : SmtModel} (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {t : Term} (ht : t ∈ r.base) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true :=
  hsat.2 t (hsub (base_mem_extend ht))

/-- Any model satisfying `CompleteAssumptions completeTerms M` entails every clause `u` whose
evaluation follows from `CompleteAssumptions` (in particular every `t ∈ completeTerms`). -/
theorem complete_entailed_sound {completeTerms : List Term} {M : SmtModel}
    (hc : CompleteAssumptions completeTerms M) {u : Term}
    (himp : (∀ t ∈ completeTerms, __smtx_model_eval M (__eo_to_smt t) = .Boolean true) →
      __smtx_model_eval M (__eo_to_smt u) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt u) = .Boolean true :=
  himp hc

/-- Single `OpenAnd` link step soundness in `Intended`. -/
theorem openAnd_step_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {lnk : OpenAndLink}
    (hst : ∃ st ∈ r.fresh, OpenAndStep st lnk)
    (hnext : __smtx_model_eval M (__eo_to_smt lnk.next) = .Boolean true)
    (helems : (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) →
      ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt lnk.lhs) = .Boolean true := by
  obtain ⟨st, hstMem, hstSpec⟩ := hst
  unfold OpenAndStep at hstSpec
  cases hguard : lnk.guard with
  | none =>
    rw [hguard] at hstSpec
    obtain ⟨rhs, rfl, hconj⟩ := hstSpec
    refine eval_define_bool_of_sat hsat hsub hstMem ?_
    apply eval_andConjuncts_true
    intro u hu
    rcases hconj u hu with hmem | rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact helems (fun _ hg => by rw [hguard] at hg; cases hg) e he
    · exact hnext
  | some g =>
    rw [hguard] at hstSpec
    obtain ⟨rhs, rfl, htlhs, htg, hconj⟩ := hstSpec
    obtain ⟨bv, hbv⟩ := eval_bool hty hsat.1 htg
    cases bv with
    | false =>
      exact eval_defineGuarded_only hI hstMem htlhs hbv
    | true =>
      refine eval_defineGuarded_bool_of_sat hsat hsub hstMem hbv ?_
      apply eval_andConjuncts_true
      intro u hu
      rcases hconj u hu with hmem | rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact helems (fun g' hg' => by rw [hguard] at hg'; cases hg'; exact hbv) e he
      · exact hnext

/-- Full `OpenAnd` chain soundness in `Intended`: if `rest` holds and every link's elements hold
under its guard, then the head `b_0` holds in `M`. -/
theorem openAnd_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {head rest : Term} {links : List OpenAndLink}
    (hchain : OpenAndChain r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean true)
    (helems : ∀ lnk ∈ links,
      (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) →
      ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean true := by
  induction hchain with
  | nil _ => exact hrest
  | @cons head mid rest lnk links hlhs hnext hstep htail ih =>
    have hmid : __smtx_model_eval M (__eo_to_smt mid) = .Boolean true :=
      ih hrest (fun l hl => helems l (List.mem_cons_of_mem lnk hl))
    rw [← hlhs]
    refine openAnd_step_sound hty hI hsat hsub hstep ?_ (helems lnk List.mem_cons_self)
    rw [hnext]
    exact hmid

/-- `OpenAnd` soundness packaged from `CompleteOpenAnd`. -/
theorem openAnd_complete_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {head rest : Term} {links : List OpenAndLink}
    (hc : CompleteOpenAnd r head rest links M) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean true :=
  openAnd_sound hty hI hsat hsub hc.1 hc.2.1 hc.2.2

/-- Guarded/relativized `OpenAnd` chain soundness: under explicit guards holding for every step
along `links`, `head` holds in `M`. -/
theorem openAndRel_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {head rest : Term} {links : List OpenAndLink}
    (hchain : OpenAndChainRel r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean true)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (helems : ∀ lnk ∈ links, ∀ e ∈ lnk.elems,
      __smtx_model_eval M (__eo_to_smt e) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean true := by
  induction hchain with
  | nil _ => exact hrest
  | @cons head mid rest lnk links hlhs hnext hstep htail ih =>
    have hmid : __smtx_model_eval M (__eo_to_smt mid) = .Boolean true :=
      ih hrest (fun l hl => hguards l (List.mem_cons_of_mem lnk hl))
        (fun l hl => helems l (List.mem_cons_of_mem lnk hl))
    obtain ⟨st, hstMem, hstSpec⟩ := hstep
    rw [← hlhs]
    unfold OpenAndStepRel at hstSpec
    cases hguard : lnk.guard with
    | none =>
      rw [hguard] at hstSpec
      obtain ⟨rhs, rfl, hconj⟩ := hstSpec
      refine eval_define_bool_of_sat hsat hsub hstMem ?_
      apply eval_andConjuncts_true
      intro u hu
      rcases hconj u hu with hmem | rfl
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact helems lnk List.mem_cons_self e he
      · rw [hnext]; exact hmid
    | some g =>
      rw [hguard] at hstSpec
      obtain ⟨rhs, rfl | rfl, hconj⟩ := hstSpec
      · have hg := hguards lnk List.mem_cons_self g hguard
        refine eval_defineGuarded_bool_of_sat hsat hsub hstMem hg ?_
        apply eval_andConjuncts_true
        intro u hu
        rcases hconj u hu with hmem | rfl
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
          exact helems lnk List.mem_cons_self e he
        · rw [hnext]; exact hmid
      · have hg := hguards lnk List.mem_cons_self g hguard
        refine eval_defineGuardedR_bool_of_sat hsat hsub hstMem hg ?_
        apply eval_andConjuncts_true
        intro u hu
        rcases hconj u hu with hmem | rfl
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
          exact helems lnk List.mem_cons_self e he
        · rw [hnext]; exact hmid

/-- `reads` soundness (`TypeTemplates.scala`): under `CompleteReads`, the head typing result
holds in `M`. -/
theorem reads_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {result rest : Term} {links : List OpenAndLink}
    (hreads : CompleteReads r result rest links M) :
    __smtx_model_eval M (__eo_to_smt result) = .Boolean true :=
  openAnd_complete_sound hty hI hsat hsub hreads

/-- `typedResults` soundness (`LambdaTemplates.scala`): under `CompleteTypedResults`, whenever
`bReg` holds (or unconditionally if the outer step is `define` or `defineGuarded` with Bool sorts),
the typing result `res` holds in `M`. -/
theorem typedResults_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums) {bReg res head rest : Term}
    {links : List OpenAndLink}
    (htr : CompleteTypedResults r bReg res head rest links M) :
    (__smtx_model_eval M (__eo_to_smt bReg) = .Boolean true →
      __smtx_model_eval M (__eo_to_smt res) = .Boolean true) ∧
    ((∃ st ∈ r.fresh,
        st = .define res head ∨
        (st = .defineGuarded res bReg head ∧
          __smtx_typeof (__eo_to_smt res) = .Bool ∧
          __smtx_typeof (__eo_to_smt bReg) = .Bool)) →
      __smtx_model_eval M (__eo_to_smt res) = .Boolean true) := by
  obtain ⟨⟨st, hstMem, hstForm⟩, hchain, hrest, helems⟩ := htr
  have hhead : __smtx_model_eval M (__eo_to_smt head) = .Boolean true :=
    openAnd_sound hty hI hsat hsub hchain hrest helems
  refine ⟨?_, ?_⟩
  · intro hb
    rcases hstForm with rfl | ⟨rfl, _, _⟩ | rfl
    · exact eval_define_bool_of_sat hsat hsub hstMem hhead
    · exact eval_defineGuarded_bool_of_sat hsat hsub hstMem hb hhead
    · exact eval_defineGuardedR_bool_of_sat hsat hsub hstMem hb hhead
  · rintro ⟨st', hst', rfl | ⟨rfl, htres, htb⟩⟩
    · exact eval_define_bool_of_sat hsat hsub hst' hhead
    · obtain ⟨bv, hbv⟩ := eval_bool hty hsat.1 htb
      cases bv with
      | false => exact eval_defineGuarded_only hI hst' htres hbv
      | true => exact eval_defineGuarded_bool_of_sat hsat hsub hst' hbv hhead

/-- Single `OpenOr` falsehood step soundness: if `next` is `false`, every active guard holds, and
all explicit disjuncts in `rhs` are `false`, then `lhs` is `false`. -/
theorem openOr_false_step_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {lnk : OpenOrLink} (hst : ∃ st ∈ r.fresh, OpenOrStep st lnk)
    (hguardOk : ∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (hnext : __smtx_model_eval M (__eo_to_smt lnk.next) = .Boolean false)
    (helems : ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean false) :
    __smtx_model_eval M (__eo_to_smt lnk.lhs) = .Boolean false := by
  obtain ⟨st, hstMem, rhs, hstKind, hdisj, _, _⟩ := hst
  have hrhsFalse : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean false := by
    apply eval_orDisjuncts_false
    intro u hu
    rcases hdisj u hu with hmem | rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact helems e he
    · exact hnext
  cases hguard : lnk.guard with
  | none =>
    simp only [hguard] at hstKind
    subst hstKind
    exact eval_define_bool_of_sat hsat hsub hstMem hrhsFalse
  | some g =>
    simp only [hguard] at hstKind
    have hg := hguardOk g hguard
    rcases hstKind with rfl | rfl
    · exact eval_defineGuarded_bool_of_sat hsat hsub hstMem hg hrhsFalse
    · exact eval_defineGuardedR_bool_of_sat hsat hsub hstMem hg hrhsFalse

/-- Full `OpenOr` falsehood propagation soundness: when `rest = false`, link guards hold, and
every link disjunct is `false`, the head `b_0` is `false` (and `(not b_0)` is `true`). -/
theorem openOr_false_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {head rest : Term} {links : List OpenOrLink}
    (hchain : OpenOrChain r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean false)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (helems : ∀ lnk ∈ links, ∀ e ∈ lnk.elems,
      __smtx_model_eval M (__eo_to_smt e) = .Boolean false) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean false := by
  induction hchain with
  | nil _ => exact hrest
  | @cons head mid rest lnk links hlhs hnext hstep htail ih =>
    have hmid : __smtx_model_eval M (__eo_to_smt mid) = .Boolean false :=
      ih hrest (fun l hl => hguards l (List.mem_cons_of_mem lnk hl))
        (fun l hl => helems l (List.mem_cons_of_mem lnk hl))
    rw [← hlhs]
    refine openOr_false_step_sound hsat hsub hstep
      (hguards lnk List.mem_cons_self) ?_ (helems lnk List.mem_cons_self)
    rw [hnext]; exact hmid

/-- Guarded `OpenOr` soundness (`(=> active (not rest))` + guarded chain): whenever `active`
holds, `head = false` and `(not head) = true`. -/
theorem openOr_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {active head rest : Term} {links : List OpenOrLink}
    (hchain : OpenOrChain r head rest links)
    (hrest : __smtx_model_eval M (.imp (__eo_to_smt active) (.not (__eo_to_smt rest))) =
      .Boolean true)
    (hactive : __smtx_model_eval M (__eo_to_smt active) = .Boolean true)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (helems : ∀ lnk ∈ links, ∀ e ∈ lnk.elems,
      __smtx_model_eval M (__eo_to_smt e) = .Boolean false) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean false ∧
      __smtx_model_eval M (.not (__eo_to_smt head)) = .Boolean true := by
  have hnotRest : __smtx_model_eval M (.not (__eo_to_smt rest)) = .Boolean true :=
    eval_imp_mp hrest hactive
  have hrestFalse : __smtx_model_eval M (__eo_to_smt rest) = .Boolean false :=
    (eval_not_true_iff M (__eo_to_smt rest)).mp hnotRest
  have hheadFalse := openOr_false_sound hsat hsub hchain hrestFalse hguards helems
  exact ⟨hheadFalse, (eval_not_true_iff M (__eo_to_smt head)).mpr hheadFalse⟩

/-- Single `OpenOr` truth step soundness: if `next = true` and step guards hold, then
`lhs = true`. -/
theorem openOr_true_step_sound (hty : LogosTyping) {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {lnk : OpenOrLink} (hst : ∃ st ∈ r.fresh, OpenOrStep st lnk)
    (hguardOk : ∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (hnext : __smtx_model_eval M (__eo_to_smt lnk.next) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt lnk.lhs) = .Boolean true := by
  obtain ⟨st, hstMem, rhs, hstKind, _, hnextMem, htyRhs⟩ := hst
  have hrhsTrue : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean true :=
    eval_orDisjuncts_true (__eo_to_smt rhs)
      (fun u hu => eval_bool hty hsat.1 (htyRhs u hu))
      ⟨__eo_to_smt lnk.next, hnextMem, hnext⟩
  cases hguard : lnk.guard with
  | none =>
    simp only [hguard] at hstKind
    subst hstKind
    exact eval_define_bool_of_sat hsat hsub hstMem hrhsTrue
  | some g =>
    simp only [hguard] at hstKind
    have hg := hguardOk g hguard
    rcases hstKind with rfl | rfl
    · exact eval_defineGuarded_bool_of_sat hsat hsub hstMem hg hrhsTrue
    · exact eval_defineGuardedR_bool_of_sat hsat hsub hstMem hg hrhsTrue

/-- Full `OpenOr` truth propagation soundness (`ForModels` / `dispatch`): if `rest = true` and
step guards hold, then `head = true`. -/
theorem openOr_true_sound (hty : LogosTyping) {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {head rest : Term} {links : List OpenOrLink}
    (hchain : OpenOrChain r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean true)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean true := by
  induction hchain with
  | nil _ => exact hrest
  | @cons head mid rest lnk links hlhs hnext hstep htail ih =>
    have hmid : __smtx_model_eval M (__eo_to_smt mid) = .Boolean true :=
      ih hrest (fun l hl => hguards l (List.mem_cons_of_mem lnk hl))
    rw [← hlhs]
    refine openOr_true_step_sound hty hsat hsub hstep (hguards lnk List.mem_cons_self) ?_
    rw [hnext]; exact hmid

/-- `equalLambdas` soundness (`LambdaTemplates.scala`): under `CompleteEqualLambdas`, when `active`
holds `isFree = true` (and unconditionally when `isFree` is defined via `defineGuarded` with
Bool sorts). -/
theorem equalLambdas_sound (hty : LogosTyping) {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums)
    {active isFree initOr head rest : Term} {inits : List Term} {links : List OpenOrLink}
    (hcel : CompleteEqualLambdas r active isFree initOr head rest inits links M) :
    (__smtx_model_eval M (__eo_to_smt active) = .Boolean true →
      __smtx_model_eval M (__eo_to_smt isFree) = .Boolean true) ∧
    ((∃ st ∈ r.fresh, ∃ rhs,
        __eo_to_smt rhs = .not (__eo_to_smt initOr) ∧
        st = .defineGuarded isFree active rhs ∧
        __smtx_typeof (__eo_to_smt isFree) = .Bool ∧
        __smtx_typeof (__eo_to_smt active) = .Bool) →
      __smtx_model_eval M (__eo_to_smt isFree) = .Boolean true) := by
  obtain ⟨⟨st, hstMem, rhs, hrhsNot, hstForm⟩, hdisjInit, hchain, hactCond⟩ := hcel
  have hWhenActive : __smtx_model_eval M (__eo_to_smt active) = .Boolean true →
      __smtx_model_eval M (.not (__eo_to_smt initOr)) = .Boolean true := by
    intro hact
    obtain ⟨hrest, hinits, hlinks⟩ := hactCond hact
    have hhead : __smtx_model_eval M (__eo_to_smt head) = .Boolean false :=
      openOr_false_sound hsat hsub hchain hrest
        (fun lnk hl => (hlinks lnk hl).1) (fun lnk hl => (hlinks lnk hl).2)
    have hinitFalse : __smtx_model_eval M (__eo_to_smt initOr) = .Boolean false := by
      apply eval_orDisjuncts_false
      intro u hu
      rcases hdisjInit u hu with hmem | rfl
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
        exact hinits d hd
      · exact hhead
    exact (eval_not_true_iff M (__eo_to_smt initOr)).mpr hinitFalse
  refine ⟨?_, ?_⟩
  · intro hact
    have hnotInit : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean true := by
      rw [hrhsNot]; exact hWhenActive hact
    rcases hstForm with rfl | ⟨rfl, _, _⟩ | rfl
    · exact eval_define_bool_of_sat hsat hsub hstMem hnotInit
    · exact eval_defineGuarded_bool_of_sat hsat hsub hstMem hact hnotInit
    · exact eval_defineGuardedR_bool_of_sat hsat hsub hstMem hact hnotInit
  · rintro ⟨st', hst', rhs', hrhsNot', rfl, htFree, htAct⟩
    obtain ⟨bv, hbv⟩ := eval_bool hty hsat.1 htAct
    cases bv with
    | false => exact eval_defineGuarded_only hI hst' htFree hbv
    | true =>
      have hnotInit : __smtx_model_eval M (__eo_to_smt rhs') = .Boolean true := by
        rw [hrhsNot']; exact hWhenActive hbv
      exact eval_defineGuarded_bool_of_sat hsat hsub hst' hbv hnotInit

/-- `dispatch` (`AssumedComplete.ForModels`) soundness when `rest = true` along active guards:
the `OpenOr` head is `true`, so `(not head) = false` and `(=> (not head) (not blocker))` holds. -/
theorem dispatch_forModels_sound (hty : LogosTyping) {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {blocker head rest : Term} {links : List OpenOrLink}
    (hchain : OpenOrChain r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean true)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (hblk : ∃ b, __smtx_model_eval M (__eo_to_smt blocker) = .Boolean b) :
    __smtx_model_eval M (__eo_to_smt head) = .Boolean true ∧
      __smtx_model_eval M (.imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker))) =
        .Boolean true := by
  have hhead := openOr_true_sound hty hsat hsub hchain hrest hguards
  have hnotHead : __smtx_model_eval M (.not (__eo_to_smt head)) = .Boolean false :=
    (eval_not_false_iff M (__eo_to_smt head)).mpr hhead
  obtain ⟨bv, hbv⟩ := hblk
  have hnotBlk : ∃ v, __smtx_model_eval M (.not (__eo_to_smt blocker)) = .Boolean v :=
    ⟨!bv, by simp [__smtx_model_eval, hbv, __smtx_model_eval_not, native_not]⟩
  exact ⟨hhead, eval_imp_true_of_false hnotHead hnotBlk⟩

/-- `dispatch` soundness under completeness (`rest = false` and all disjuncts false): `head = false`
and via `(=> (not head) (not blocker)) ∈ extend r.base r.fresh`, `(not blocker)` holds (`blocker`
is `false`). -/
theorem dispatch_refute_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {blocker head rest : Term} {links : List OpenOrLink}
    (hdisp : ∃ d ∈ extend r.base r.fresh,
      __eo_to_smt d = .imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker)))
    (hchain : OpenOrChain r head rest links)
    (hrest : __smtx_model_eval M (__eo_to_smt rest) = .Boolean false)
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (helems : ∀ lnk ∈ links, ∀ e ∈ lnk.elems,
      __smtx_model_eval M (__eo_to_smt e) = .Boolean false) :
    __smtx_model_eval M (.not (__eo_to_smt blocker)) = .Boolean true ∧
      __smtx_model_eval M (__eo_to_smt blocker) = .Boolean false := by
  obtain ⟨d, hd, hdeq⟩ := hdisp
  have hheadFalse := openOr_false_sound hsat hsub hchain hrest hguards helems
  have hnotHeadTrue : __smtx_model_eval M (.not (__eo_to_smt head)) = .Boolean true :=
    (eval_not_true_iff M (__eo_to_smt head)).mpr hheadFalse
  have himp := hsat.2 d (hsub hd)
  rw [hdeq] at himp
  have hnotBlk := eval_imp_mp himp hnotHeadTrue
  exact ⟨hnotBlk, (eval_not_true_iff M (__eo_to_smt blocker)).mp hnotBlk⟩

/-- Combined `dispatch` soundness from `CompleteDispatch`. -/
theorem dispatch_sound {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {blocker head rest : Term} {links : List OpenOrLink}
    (hc : CompleteDispatch r blocker head rest links M) :
    __smtx_model_eval M (.imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker))) =
      .Boolean true ∧
    (__smtx_model_eval M (__eo_to_smt rest) = .Boolean false →
      (∀ lnk ∈ links,
        (∀ g, lnk.guard = some g → __smtx_model_eval M (__eo_to_smt g) = .Boolean true) ∧
        ∀ e ∈ lnk.elems, __smtx_model_eval M (__eo_to_smt e) = .Boolean false) →
      __smtx_model_eval M (.not (__eo_to_smt blocker)) = .Boolean true) := by
  obtain ⟨d, hd, hdeq⟩ := hc.1
  have himp : __smtx_model_eval M (.imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker))) =
      .Boolean true := by
    simpa [hdeq] using hsat.2 d (hsub hd)
  refine ⟨himp, ?_⟩
  intro hrf hcond
  exact (dispatch_refute_sound hsat hsub ⟨d, hd, hdeq⟩ hc.2.1 hrf
    (fun lnk hl => (hcond lnk hl).1) (fun lnk hl => (hcond lnk hl).2)).1

end Soundness

end OpenJunctionModels

/-! ## Unconstrained Boolean root extension in `Intended` -/

section RootExtension

/-- Semantic condition that `c` is an unconstrained Boolean `Step.root` symbol in `r.fresh`
with name `s` unmentioned in `r.base`, all steps' clauses/guards/enables, and `startCands r`. -/
structure UnconstrainedRoot (r : TermSteps) (c : Term) where
  name : native_String
  toSmt : __eo_to_smt c = .UConst name .Bool
  unreserved : Unreserved name
  memFresh : Step.root c ∈ r.fresh
  noBase : ∀ b ∈ r.base, mentions name .Bool (__eo_to_smt b) = false
  noStepClauses : ∀ st ∈ r.fresh, ∀ cl ∈ st.clauses, mentions name .Bool (__eo_to_smt cl) = false
  noStepOnly : ∀ st ∈ r.fresh, match st with
    | .defineGuarded c' g' _ =>
      mentions name .Bool (__eo_to_smt c') = false ∧ mentions name .Bool (__eo_to_smt g') = false
    | .enables c' bs =>
      mentions name .Bool (__eo_to_smt c') = false ∧
      ∀ b ∈ bs, mentions name .Bool (__eo_to_smt b) = false
    | _ => True
  noStartCands : ∀ q ∈ startCands r,
    mentions name .Bool q.1 = false ∧ mentions name .Bool q.2 = false

/-- Computable check that `s` of sort `.Bool` is not mentioned by `st`'s guards/clauses/targets. -/
def stepNoMentionBool (s : native_String) (st : Step) : Bool :=
  st.clauses.all (fun cl => !mentions s .Bool (__eo_to_smt cl)) &&
  match st with
  | .defineGuarded c' g' _ =>
    !mentions s .Bool (__eo_to_smt c') && !mentions s .Bool (__eo_to_smt g')
  | .enables c' bs =>
    !mentions s .Bool (__eo_to_smt c') && bs.all (fun b => !mentions s .Bool (__eo_to_smt b))
  | _ => true

/-- Computable recognizer for `UnconstrainedRoot r c` (when `Unreserved s` holds). -/
def unconstrainedRootB (r : TermSteps) (c : Term) : Bool :=
  match __eo_to_smt c with
  | .UConst s .Bool =>
    r.fresh.any (fun st => match st with | .root c' => c' == c | _ => false) &&
    r.base.all (fun b => !mentions s .Bool (__eo_to_smt b)) &&
    r.fresh.all (stepNoMentionBool s) &&
    (startCands r).all (fun q => !mentions s .Bool q.1 && !mentions s .Bool q.2)
  | _ => false

theorem unconstrainedRoot_of_B {r : TermSteps} {c : Term}
    (hB : unconstrainedRootB r c = true)
    (hunres : ∀ s, __eo_to_smt c = .UConst s .Bool → Unreserved s) :
    Nonempty (UnconstrainedRoot r c) := by
  unfold unconstrainedRootB at hB
  split at hB
  · next s hs =>
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at hB
    obtain ⟨⟨⟨⟨st0, hst0Mem, hst0Eq⟩, hbase⟩, hfresh⟩, hstart⟩ := hB
    have hmem : Step.root c ∈ r.fresh := by
      cases st0 with
      | root c' =>
        simp only [beq_iff_eq] at hst0Eq
        subst hst0Eq; exact hst0Mem
      | _ => cases hst0Eq
    refine ⟨⟨s, hs, hunres s hs, hmem, hbase, ?_, ?_, hstart⟩⟩
    · intro st hst cl hcl
      have hf := hfresh st hst
      simp only [stepNoMentionBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hf
      exact hf.1 cl hcl
    · intro st hst
      have hf := hfresh st hst
      simp only [stepNoMentionBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hf
      cases st <;> simp_all
  · cases hB

theorem setConst_intended {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {c : Term} (ur : UnconstrainedRoot r c) (hKc : KeepsConst K c)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh)) (v : Bool) :
    let M' := setConst ur.name .Bool M (.Boolean v)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      __smtx_model_eval M' (__eo_to_smt c) = .Boolean v := by
  intro M'
  have hKA : Keeps (Agrees G O P D S Γ env) ur.name .Bool :=
    keeps_of_apart hapart (.root c) ur.memFresh ur.name .Bool ur.toSmt
  have hKM_keeps : Keeps K ur.name .Bool := hKc ur.name .Bool ur.toSmt
  have hAgrees' : Agrees G O P D S Γ env M' := hKA M (.Boolean v) hI.1
  have hK' : K M' := hKM_keeps M (.Boolean v) hKM
  have hFresh' : ∀ st ∈ r.fresh, SemOnly (StartMeans G O P D S r) st M' := by
    intro st hst
    have hprev := hI.2 st hst
    have ho := ur.noStepOnly st hst
    cases st with
    | enables c' bs =>
      simp only [SemOnly] at hprev ⊢
      obtain ⟨hmc', _⟩ := ho
      have hec' : __smtx_model_eval M' (__eo_to_smt c') = __smtx_model_eval M (__eo_to_smt c') :=
        eval_setConst ur.unreserved M (.Boolean v) (__eo_to_smt c') hmc'
      have hmeans : StartMeans G O P D S r c' M' ↔ StartMeans G O P D S r c' M := by
        simp only [StartMeans, callMeans]
        refine forall_congr' fun q => imp_congr_right fun hq => imp_congr_right fun _ => ?_
        exact called_setConst (.Boolean v) ur.unreserved (ur.noStartCands q hq).2
      simpa only [hec', hmeans] using hprev
    | defineGuarded c' g' rhs' =>
      simp only [SemOnly, Step.Only] at hprev ⊢
      obtain ⟨hmc', hmg'⟩ := ho
      intro htc' hg'
      rw [eval_setConst ur.unreserved M (.Boolean v) (__eo_to_smt g') hmg'] at hg'
      rw [eval_setConst ur.unreserved M (.Boolean v) (__eo_to_smt c') hmc']
      exact hprev htc' hg'
    | _ => simp only [SemOnly, Step.Only]
  have hSat' : Satisfies M' (extend r.base r.fresh) := by
    refine ⟨wf_setConst_bool hsat.1 v, ?_⟩
    intro t ht
    have hment : mentions ur.name .Bool (__eo_to_smt t) = false := by
      rcases mem_extend_cases ht with hbase | ⟨st, hst, hcl⟩
      · exact ur.noBase t hbase
      · exact ur.noStepClauses st hst t hcl
    rw [eval_setConst ur.unreserved M (.Boolean v) (__eo_to_smt t) hment]
    exact hsat.2 t ht
  have hval : __smtx_model_eval M' (__eo_to_smt c) = .Boolean v := by
    rw [ur.toSmt]
    exact eval_setConst_self M (.Boolean v)
  exact ⟨⟨hAgrees', hFresh'⟩, hK', hSat', hval⟩

/-- Converts a list of root target-value pairs `(c, b)` into SMT assumptions (`c` or `(not c)`). -/
def rootsTerms (roots : List (Term × Bool)) : List SmtTerm :=
  roots.map fun (c, b) => if b then __eo_to_smt c else .not (__eo_to_smt c)

/-- Simultaneous extension over a list of distinct unconstrained Boolean root symbols. -/
def UnconstrainedRoots (r : TermSteps) (K : SmtModel → Prop) (roots : List (Term × Bool)) : Prop :=
  (∀ cb ∈ roots, Nonempty (UnconstrainedRoot r cb.1) ∧ KeepsConst K cb.1) ∧
  (roots.map fun cb => __eo_to_smt cb.1).Nodup

theorem setRoots_intended {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop} :
    ∀ {roots : List (Term × Bool)} {M : SmtModel},
      UnconstrainedRoots r K roots →
      Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∃ M', Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
        ∀ t ∈ rootsTerms roots, __smtx_model_eval M' t = .Boolean true
  | [], M, _, hI, hKM, hsat => ⟨M, hI, hKM, hsat, fun _ h => by simp [rootsTerms] at h⟩
  | (c, v) :: rest, M, hroots, hI, hKM, hsat => by
    obtain ⟨hurAll, hnodup⟩ := hroots
    obtain ⟨⟨ur⟩, hKc⟩ := hurAll (c, v) List.mem_cons_self
    have hrestRoots : UnconstrainedRoots r K rest := by
      refine ⟨fun cb hcb => hurAll cb (List.mem_cons_of_mem (c, v) hcb), ?_⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      exact hnodup.2
    obtain ⟨M1, hI1, hK1, hsat1, hterms1⟩ := setRoots_intended hapart hrestRoots hI hKM hsat
    have hstep := setConst_intended hapart ur hKc hI1 hK1 hsat1 v
    refine ⟨setConst ur.name .Bool M1 (.Boolean v), hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    intro t ht
    simp only [rootsTerms, List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | htRest
    · cases v
      · simpa using (eval_not_true_iff _ _).mpr hstep.2.2.2
      · simpa using hstep.2.2.2
    · simp only [List.mem_map] at htRest
      obtain ⟨⟨c', v'⟩, hmem', rfl⟩ := htRest
      have hne : __eo_to_smt c' ≠ __eo_to_smt c := by
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
        intro heq
        exact hnodup.1 ⟨(c', v'), hmem', heq⟩
      have hprev := hterms1 _ (List.mem_map.mpr ⟨(c', v'), hmem', rfl⟩)
      obtain ⟨⟨ur'⟩, _⟩ := hurAll (c', v') (List.mem_cons_of_mem (c, v) hmem')
      have hment : mentions ur.name .Bool (__eo_to_smt c') = false := by
        rw [ur'.toSmt]
        simp only [mentions, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left
        intro heq
        apply hne
        rw [ur'.toSmt, ur.toSmt, heq]
      cases v'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hprev ⊢
        rw [eval_setConst ur.unreserved M1 (.Boolean v) (.not (__eo_to_smt c'))
          (by simp [mentions, hment])]
        exact hprev
      · simp only [↓reduceIte] at hprev ⊢
        rw [eval_setConst ur.unreserved M1 (.Boolean v) (__eo_to_smt c') hment]
        exact hprev

/-- When `rest` is an unconstrained Boolean root symbol, any intended model satisfying
`extend r.base r.fresh` extends to an intended model satisfying `rest = true` and `head = true`
along an `OpenAnd` chain whenever all link elements hold under their guards. -/
theorem openAnd_root_sound (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {head rest : Term} {links : List OpenAndLink} (hchain : OpenAndChain r head rest links)
    (ur : UnconstrainedRoot r rest) (hKc : KeepsConst K rest)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh))
    (helems : ∀ lnk ∈ links,
      (∀ g, lnk.guard = some g →
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt g) = .Boolean true) →
      ∀ e ∈ lnk.elems,
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt e) = .Boolean true) :
    let M' := setConst ur.name .Bool M (.Boolean true)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      __smtx_model_eval M' (__eo_to_smt rest) = .Boolean true ∧
      __smtx_model_eval M' (__eo_to_smt head) = .Boolean true := by
  have hset := setConst_intended hapart ur hKc hI hKM hsat true
  refine ⟨hset.1, hset.2.1, hset.2.2.1, hset.2.2.2, ?_⟩
  exact openAnd_sound hty hset.1 hset.2.2.1 (fun _ h => h) hchain hset.2.2.2 helems

/-- `reads` root extension soundness (`TypeTemplates.scala`). -/
theorem reads_root_sound (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {result rest : Term} {links : List OpenAndLink} (hchain : OpenAndChain r result rest links)
    (ur : UnconstrainedRoot r rest) (hKc : KeepsConst K rest)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh))
    (helems : ∀ lnk ∈ links,
      (∀ g, lnk.guard = some g →
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt g) = .Boolean true) →
      ∀ e ∈ lnk.elems,
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt e) = .Boolean true) :
    let M' := setConst ur.name .Bool M (.Boolean true)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      CompleteReads r result rest links M' ∧
      __smtx_model_eval M' (__eo_to_smt result) = .Boolean true := by
  have h := openAnd_root_sound hty hapart hchain ur hKc hI hKM hsat helems
  exact ⟨h.1, h.2.1, h.2.2.1, ⟨hchain, h.2.2.2.1, helems⟩, h.2.2.2.2⟩

/-- `typedResults` root extension soundness (`LambdaTemplates.scala`). -/
theorem typedResults_root_sound (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {bReg res head rest : Term} {links : List OpenAndLink}
    (hwrap : ∃ st ∈ r.fresh,
      st = .define res head ∨
      (st = .defineGuarded res bReg head ∧
        __smtx_typeof (__eo_to_smt res) = .Bool ∧
        __smtx_typeof (__eo_to_smt bReg) = .Bool) ∨
      st = .defineGuardedR res bReg head)
    (hchain : OpenAndChain r head rest links)
    (ur : UnconstrainedRoot r rest) (hKc : KeepsConst K rest)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh))
    (helems : ∀ lnk ∈ links,
      (∀ g, lnk.guard = some g →
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt g) = .Boolean true) →
      ∀ e ∈ lnk.elems,
        __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt e) = .Boolean true) :
    let M' := setConst ur.name .Bool M (.Boolean true)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      (__smtx_model_eval M' (__eo_to_smt bReg) = .Boolean true →
        __smtx_model_eval M' (__eo_to_smt res) = .Boolean true) := by
  have hset := setConst_intended hapart ur hKc hI hKM hsat true
  have htr : CompleteTypedResults r bReg res head rest links (setConst ur.name .Bool M (.Boolean true)) :=
    ⟨hwrap, hchain, hset.2.2.2, helems⟩
  exact ⟨hset.1, hset.2.1, hset.2.2.1, (typedResults_sound hty hset.1 hset.2.2.1 (fun _ h => h) htr).1⟩

/-- `equalLambdas` root extension soundness (`LambdaTemplates.scala`): setting unconstrained `rest`
to `false` preserves `Intended` and yields `(not rest) = true`. -/
theorem equalLambdas_root_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {rest : Term} (ur : UnconstrainedRoot r rest) (hKc : KeepsConst K rest)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh)) :
    let M' := setConst ur.name .Bool M (.Boolean false)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      __smtx_model_eval M' (__eo_to_smt rest) = .Boolean false ∧
      __smtx_model_eval M' (.not (__eo_to_smt rest)) = .Boolean true := by
  have hset := setConst_intended hapart ur hKc hI hKM hsat false
  exact ⟨hset.1, hset.2.1, hset.2.2.1, hset.2.2.2,
    (eval_not_true_iff _ _).mpr hset.2.2.2⟩

/-- `dispatch` (`AssumedComplete.ForModels`) root extension soundness (`LambdaTemplates.scala`):
setting unconstrained `rest` to `true` preserves `Intended` and satisfies `(=> (not head) (not blocker))`. -/
theorem dispatch_root_sound (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {blocker head rest : Term} {links : List OpenOrLink} (hchain : OpenOrChain r head rest links)
    (ur : UnconstrainedRoot r rest) (hKc : KeepsConst K rest)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh))
    (hguards : ∀ lnk ∈ links, ∀ g, lnk.guard = some g →
      __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt g) = .Boolean true)
    (hblk : ∃ b, __smtx_model_eval (setConst ur.name .Bool M (.Boolean true)) (__eo_to_smt blocker) = .Boolean b) :
    let M' := setConst ur.name .Bool M (.Boolean true)
    Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      __smtx_model_eval M' (__eo_to_smt head) = .Boolean true ∧
      __smtx_model_eval M' (.imp (.not (__eo_to_smt head)) (.not (__eo_to_smt blocker))) =
        .Boolean true := by
  have hset := setConst_intended hapart ur hKc hI hKM hsat true
  have hd := dispatch_forModels_sound hty hset.2.2.1 (fun _ h => h) hchain hset.2.2.2 hguards hblk
  exact ⟨hset.1, hset.2.1, hset.2.2.1, hd.1, hd.2⟩

end RootExtension

/-! ## Computable `Bool` recognizers (`completeAndB`, `completeOrB`, `openJunctionB`) -/

section Checkers

mutual
/-- Flattens a term known to evaluate to `true` into simpler terms known to evaluate to `true`. -/
def flattenTrue : SmtTerm → List SmtTerm
  | .and a b => flattenTrue a ++ flattenTrue b
  | .not u => flattenFalse u
  | u => [u]

/-- Flattens a term known to evaluate to `false` into terms known to evaluate to `true`. -/
def flattenFalse : SmtTerm → List SmtTerm
  | .or a b => flattenFalse a ++ flattenFalse b
  | .not u => flattenTrue u
  | .imp a b => flattenTrue a ++ flattenFalse b
  | u => [.not u]
end

mutual
theorem eval_flattenTrue {M : SmtModel} : ∀ (u : SmtTerm),
    __smtx_model_eval M u = .Boolean true →
    ∀ v ∈ flattenTrue u, __smtx_model_eval M v = .Boolean true := by
  intro u h v hv
  unfold flattenTrue at hv
  split at hv
  · next a b =>
    have ⟨ha, hb⟩ := (eval_and_true_iff M a b).mp h
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · exact eval_flattenTrue a ha v hv
    · exact eval_flattenTrue b hb v hv
  · next w =>
    have hw := (eval_not_true_iff M w).mp h
    exact eval_flattenFalse w hw v hv
  · simp only [List.mem_singleton] at hv
    subst hv; exact h

theorem eval_flattenFalse {M : SmtModel} : ∀ (u : SmtTerm),
    __smtx_model_eval M u = .Boolean false →
    ∀ v ∈ flattenFalse u, __smtx_model_eval M v = .Boolean true := by
  intro u h v hv
  unfold flattenFalse at hv
  split at hv
  · next a b =>
    have ⟨ha, hb⟩ := (eval_or_false_iff M a b).mp h
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · exact eval_flattenFalse a ha v hv
    · exact eval_flattenFalse b hb v hv
  · next w =>
    have hw := (eval_not_false_iff M w).mp h
    exact eval_flattenTrue w hw v hv
  · next a b =>
    have ⟨ha, hb⟩ := (eval_imp_false_iff M a b).mp h
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · exact eval_flattenTrue a ha v hv
    · exact eval_flattenFalse b hb v hv
  · simp only [List.mem_singleton] at hv
    subst hv
    exact (eval_not_true_iff M u).mpr h
end

/-- Base known-true SMT context collected from `r.base` and all step clauses in `r.fresh`. -/
def baseCtx (r : TermSteps) : List SmtTerm :=
  (r.base.flatMap fun b => flattenTrue (__eo_to_smt b)) ++
  (r.fresh.flatMap fun st => st.clauses.flatMap fun c => flattenTrue (__eo_to_smt c))

theorem eval_baseCtx {r : TermSteps} {assums : List Term} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums) :
    ∀ u ∈ baseCtx r, __smtx_model_eval M u = .Boolean true := by
  intro u hu
  simp only [baseCtx, List.mem_append, List.mem_flatMap] at hu
  rcases hu with ⟨b, hb, hub⟩ | ⟨st, hst, cl, hcl, hucl⟩
  · exact eval_flattenTrue (__eo_to_smt b) (hsat.2 b (hsub (base_mem_extend hb))) u hub
  · exact eval_flattenTrue (__eo_to_smt cl) (hsat.2 cl (hsub (clause_mem_extend hst hcl))) u hucl

/-- Checks whether `u` is directly known `true` in `ctx`. -/
def memTrueCtx (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  u == .Boolean true ||
  ctx.any fun h => h == u || h == .eq u (.Boolean true) || h == .eq (.Boolean true) u

/-- Checks whether `u` is directly known `false` in `ctx`. -/
def memFalseCtx (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  u == .Boolean false ||
  ctx.any fun h => h == .not u || h == .eq u (.Boolean false) || h == .eq (.Boolean false) u

theorem eval_of_memTrueCtx {M : SmtModel} {ctx : List SmtTerm}
    (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) {u : SmtTerm}
    (hm : memTrueCtx ctx u = true) :
    __smtx_model_eval M u = .Boolean true := by
  simp only [memTrueCtx, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm
  rcases hm with rfl | ⟨h, hh, hcase⟩
  · rfl
  · have hhTrue := hctx h hh
    rcases hcase with ((rfl | rfl) | rfl)
    · exact hhTrue
    · exact eval_eq_of_true_bool_right hhTrue rfl
    · exact eval_eq_of_true_bool_left hhTrue rfl

theorem eval_of_memFalseCtx {M : SmtModel} {ctx : List SmtTerm}
    (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) {u : SmtTerm}
    (hm : memFalseCtx ctx u = true) :
    __smtx_model_eval M u = .Boolean false := by
  simp only [memFalseCtx, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm
  rcases hm with rfl | ⟨h, hh, hcase⟩
  · rfl
  · have hhTrue := hctx h hh
    rcases hcase with ((rfl | rfl) | rfl)
    · exact (eval_not_true_iff M u).mp hhTrue
    · exact eval_eq_of_true_bool_right hhTrue rfl
    · exact eval_eq_of_true_bool_left hhTrue rfl

mutual
/-- Structural Boolean evaluator for truth given step hooks `stepTrue` and `stepFalse`. -/
def evalTrueCore (stepTrue stepFalse : List SmtTerm → SmtTerm → Bool)
    (ctx : List SmtTerm) : SmtTerm → Bool
  | .not v =>
    memTrueCtx ctx (.not v) ||
    evalFalseCore stepTrue stepFalse ctx v ||
    stepTrue ctx (.not v)
  | .and a b =>
    memTrueCtx ctx (.and a b) ||
    (evalTrueCore stepTrue stepFalse ctx a && evalTrueCore stepTrue stepFalse ctx b) ||
    stepTrue ctx (.and a b)
  | .or a b =>
    memTrueCtx ctx (.or a b) ||
    (evalTrueCore stepTrue stepFalse ctx a && __smtx_typeof b == .Bool) ||
    (__smtx_typeof a == .Bool && evalTrueCore stepTrue stepFalse ctx b) ||
    stepTrue ctx (.or a b)
  | .imp a b =>
    memTrueCtx ctx (.imp a b) ||
    (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool &&
      (evalFalseCore stepTrue stepFalse ctx a ||
       evalTrueCore stepTrue stepFalse (flattenTrue a ++ ctx) b)) ||
    stepTrue ctx (.imp a b)
  | .eq a b =>
    memTrueCtx ctx (.eq a b) ||
    (b == .Boolean true && evalTrueCore stepTrue stepFalse ctx a) ||
    (a == .Boolean true && evalTrueCore stepTrue stepFalse ctx b) ||
    (b == .Boolean false && evalFalseCore stepTrue stepFalse ctx a) ||
    (a == .Boolean false && evalFalseCore stepTrue stepFalse ctx b) ||
    (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool &&
      ((evalTrueCore stepTrue stepFalse ctx a && evalTrueCore stepTrue stepFalse ctx b) ||
       (evalFalseCore stepTrue stepFalse ctx a && evalFalseCore stepTrue stepFalse ctx b))) ||
    stepTrue ctx (.eq a b)
  | u => memTrueCtx ctx u || stepTrue ctx u

/-- Structural Boolean evaluator for falsehood given step hooks `stepTrue` and `stepFalse`. -/
def evalFalseCore (stepTrue stepFalse : List SmtTerm → SmtTerm → Bool)
    (ctx : List SmtTerm) : SmtTerm → Bool
  | .not v =>
    memFalseCtx ctx (.not v) ||
    evalTrueCore stepTrue stepFalse ctx v ||
    stepFalse ctx (.not v)
  | .or a b =>
    memFalseCtx ctx (.or a b) ||
    (evalFalseCore stepTrue stepFalse ctx a && evalFalseCore stepTrue stepFalse ctx b) ||
    stepFalse ctx (.or a b)
  | .and a b =>
    memFalseCtx ctx (.and a b) ||
    (evalFalseCore stepTrue stepFalse ctx a && __smtx_typeof b == .Bool) ||
    (__smtx_typeof a == .Bool && evalFalseCore stepTrue stepFalse ctx b) ||
    stepFalse ctx (.and a b)
  | .imp a b =>
    memFalseCtx ctx (.imp a b) ||
    (evalTrueCore stepTrue stepFalse ctx a && evalFalseCore stepTrue stepFalse ctx b) ||
    stepFalse ctx (.imp a b)
  | .eq a b =>
    memFalseCtx ctx (.eq a b) ||
    (b == .Boolean true && evalFalseCore stepTrue stepFalse ctx a) ||
    (a == .Boolean true && evalFalseCore stepTrue stepFalse ctx b) ||
    (b == .Boolean false && evalTrueCore stepTrue stepFalse ctx a) ||
    (a == .Boolean false && evalTrueCore stepTrue stepFalse ctx b) ||
    (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool &&
      ((evalTrueCore stepTrue stepFalse ctx a && evalFalseCore stepTrue stepFalse ctx b) ||
       (evalFalseCore stepTrue stepFalse ctx a && evalTrueCore stepTrue stepFalse ctx b))) ||
    stepFalse ctx (.eq a b)
  | u => memFalseCtx ctx u || stepFalse ctx u
end

section EvalCoreSound

mutual
private theorem evalTrueCore_sound (stepTrue stepFalse : List SmtTerm → SmtTerm → Bool)
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hstepT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      stepTrue ctx u = true → __smtx_model_eval M u = .Boolean true)
    (hstepF : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      stepFalse ctx u = true → __smtx_model_eval M u = .Boolean false)
    (ctx : List SmtTerm) (u : SmtTerm)
    (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    (he : evalTrueCore stepTrue stepFalse ctx u = true) :
    __smtx_model_eval M u = .Boolean true := by
  unfold evalTrueCore at he
  split at he
  · next v =>
    simp only [Bool.or_eq_true] at he
    rcases he with (hm | hv) | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact (eval_not_true_iff M v).mpr
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx v hctx hv)
    · exact hstepT ctx (.not v) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with (hm | ⟨ha, hb⟩) | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact (eval_and_true_iff M a b).mpr
        ⟨evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha,
         evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb⟩
    · exact hstepT ctx (.and a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ((hm | ⟨ha, htb⟩) | ⟨hta, hb⟩) | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact eval_or_true_left
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
        (eval_bool hty hw htb)
    · exact eval_or_true_right
        (eval_bool hty hw hta)
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · exact hstepT ctx (.or a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with (hm | ⟨⟨hta, htb⟩, ha | hb⟩) | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact eval_imp_true_of_false
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
        (eval_bool hty hw htb)
    · obtain ⟨va, hva⟩ := eval_bool hty hw hta
      cases va with
      | false => exact eval_imp_true_of_false hva (eval_bool hty hw htb)
      | true =>
        have hctx' : ∀ h ∈ flattenTrue a ++ ctx, __smtx_model_eval M h = .Boolean true := by
          intro h hh
          rcases List.mem_append.mp hh with hf | hc
          · exact eval_flattenTrue a hva h hf
          · exact hctx h hc
        exact eval_imp_true_of_true ⟨true, hva⟩
          (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF (flattenTrue a ++ ctx) b hctx' hb)
    · exact hstepT ctx (.imp a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with (((((hm | ⟨rfl, ha⟩) | ⟨rfl, hb⟩) | ⟨rfl, ha⟩) | ⟨rfl, hb⟩) |
        ⟨⟨_, _⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩) | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact eval_eq_bool_true_left
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
    · exact eval_eq_bool_true_right
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · exact eval_eq_bool_false_left
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
    · exact eval_eq_bool_false_right
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · have hta := evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha
      have htb := evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb
      exact eval_eq_bool_same (by rw [hta, htb]) ⟨true, hta⟩
    · have hfa := evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha
      have hfb := evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb
      exact eval_eq_bool_same (by rw [hfa, hfb]) ⟨false, hfa⟩
    · exact hstepT ctx (.eq a b) hctx hs
  · simp only [Bool.or_eq_true] at he
    rcases he with hm | hs
    · exact eval_of_memTrueCtx hctx hm
    · exact hstepT ctx _ hctx hs

private theorem evalFalseCore_sound (stepTrue stepFalse : List SmtTerm → SmtTerm → Bool)
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hstepT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      stepTrue ctx u = true → __smtx_model_eval M u = .Boolean true)
    (hstepF : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      stepFalse ctx u = true → __smtx_model_eval M u = .Boolean false)
    (ctx : List SmtTerm) (u : SmtTerm)
    (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    (he : evalFalseCore stepTrue stepFalse ctx u = true) :
    __smtx_model_eval M u = .Boolean false := by
  unfold evalFalseCore at he
  split at he
  · next v =>
    simp only [Bool.or_eq_true] at he
    rcases he with (hm | hv) | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact (eval_not_false_iff M v).mpr
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx v hctx hv)
    · exact hstepF ctx (.not v) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with (hm | ⟨ha, hb⟩) | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact (eval_or_false_iff M a b).mpr
        ⟨evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha,
         evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb⟩
    · exact hstepF ctx (.or a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ((hm | ⟨ha, htb⟩) | ⟨hta, hb⟩) | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact eval_and_false_left
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
        (eval_bool hty hw htb)
    · exact eval_and_false_right
        (eval_bool hty hw hta)
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · exact hstepF ctx (.and a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with (hm | ⟨ha, hb⟩) | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact (eval_imp_false_iff M a b).mpr
        ⟨evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha,
         evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb⟩
    · exact hstepF ctx (.imp a b) hctx hs
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with (((((hm | ⟨rfl, ha⟩) | ⟨rfl, hb⟩) | ⟨rfl, ha⟩) | ⟨rfl, hb⟩) |
        ⟨⟨_, _⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩) | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact eval_eq_true_of_false_left
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
    · exact eval_eq_true_of_false_right
        (evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · exact eval_eq_false_of_true_left
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha)
    · exact eval_eq_false_of_true_right
        (evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb)
    · have hta := evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha
      have hfb := evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb
      exact eval_eq_bool_diff ⟨true, hta⟩ ⟨false, hfb⟩ (by rw [hta, hfb]; simp)
    · have hfa := evalFalseCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx a hctx ha
      have htb := evalTrueCore_sound stepTrue stepFalse hty hw hstepT hstepF ctx b hctx hb
      exact eval_eq_bool_diff ⟨false, hfa⟩ ⟨true, htb⟩ (by rw [hfa, htb]; simp)
    · exact hstepF ctx (.eq a b) hctx hs
  · simp only [Bool.or_eq_true] at he
    rcases he with hm | hs
    · exact eval_of_memFalseCtx hctx hm
    · exact hstepF ctx _ hctx hs
end

end EvalCoreSound

/-- Modus Ponens / equality congruence hook for truth over a context `ctx`. -/
def ctxStepTrue (recT : List SmtTerm → SmtTerm → Bool) (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  ctx.any fun h =>
    match h with
    | .imp p q => (q == u || u ∈ andConjuncts q) && recT ctx p
    | .eq a b => (a == u && recT ctx b) || (b == u && recT ctx a)
    | _ => false

/-- Modus Tollens / equality congruence hook for falsehood over a context `ctx`. -/
def ctxStepFalse (recF : List SmtTerm → SmtTerm → Bool) (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  ctx.any fun h =>
    match h with
    | .imp p q => p == u && __smtx_typeof p == .Bool && recF ctx q
    | .eq a b => (a == u && recF ctx b) || (b == u && recF ctx a)
    | _ => false

theorem ctxStepTrue_sound {M : SmtModel} {recT : List SmtTerm → SmtTerm → Bool}
    (hrecT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recT ctx u = true → __smtx_model_eval M u = .Boolean true)
    {ctx : List SmtTerm} (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    {u : SmtTerm} (hs : ctxStepTrue recT ctx u = true) :
    __smtx_model_eval M u = .Boolean true := by
  simp only [ctxStepTrue, List.any_eq_true] at hs
  obtain ⟨h, hh, hb⟩ := hs
  have hhTrue := hctx h hh
  split at hb
  · next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    have hq := eval_imp_mp hhTrue (hrecT ctx p hctx hb.2)
    rcases hb.1 with rfl | hmem
    · exact hq
    · exact andConjuncts_eval_true q hq u hmem
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact eval_eq_of_true_bool_right hhTrue (hrecT ctx b hctx hb)
    · exact eval_eq_of_true_bool_left hhTrue (hrecT ctx a hctx ha)
  · cases hb

theorem ctxStepFalse_sound {M : SmtModel} {recF : List SmtTerm → SmtTerm → Bool}
    (hrecF : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recF ctx u = true → __smtx_model_eval M u = .Boolean false)
    {ctx : List SmtTerm} (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    {u : SmtTerm} (hs : ctxStepFalse recF ctx u = true) :
    __smtx_model_eval M u = .Boolean false := by
  simp only [ctxStepFalse, List.any_eq_true] at hs
  obtain ⟨h, hh, hb⟩ := hs
  have hhTrue := hctx h hh
  split at hb
  · next p q =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨⟨rfl, _⟩, hq⟩
    exact eval_imp_mt hhTrue (hrecF ctx q hctx hq)
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact eval_eq_of_true_bool_right hhTrue (hrecF ctx b hctx hb)
    · exact eval_eq_of_true_bool_left hhTrue (hrecF ctx a hctx ha)
  · cases hb

/-- Single-step unfolding for `OpenAnd` (`define`, `defineGuarded`, `defineGuardedR`) +
context Modus Ponens / equality rewriting. -/
def openAndStepTrue (r : TermSteps) (recT : List SmtTerm → SmtTerm → Bool)
    (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  r.fresh.any (fun st => match st with
    | .define c rhs => __eo_to_smt c == u && recT ctx (__eo_to_smt rhs)
    | .defineGuarded c g rhs =>
      __eo_to_smt c == u &&
      __smtx_typeof (__eo_to_smt c) == .Bool &&
      __smtx_typeof (__eo_to_smt g) == .Bool &&
      recT (flattenTrue (__eo_to_smt g) ++ ctx) (__eo_to_smt rhs)
    | .defineGuardedR c g rhs =>
      __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recT ctx (__eo_to_smt rhs)
    | _ => false) ||
  ctxStepTrue recT ctx u

/-- Single-step unfolding for full junction truth (adds `Step.enables` positive implications). -/
def openAllStepTrue (r : TermSteps) (recT : List SmtTerm → SmtTerm → Bool)
    (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  openAndStepTrue r recT ctx u ||
  r.fresh.any fun st => match st with
    | .enables c bs => __eo_to_smt c == u && bs.any fun b => recT ctx (__eo_to_smt b)
    | _ => false

/-- Single-step unfolding for falsehood (`define`, `defineGuarded`, `defineGuardedR`, and context
Modus Tollens / equality rewriting). -/
def openStepFalse (r : TermSteps) (recT recF : List SmtTerm → SmtTerm → Bool)
    (ctx : List SmtTerm) (u : SmtTerm) : Bool :=
  r.fresh.any (fun st => match st with
    | .define c rhs => __eo_to_smt c == u && recF ctx (__eo_to_smt rhs)
    | .defineGuarded c g rhs =>
      __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recF ctx (__eo_to_smt rhs)
    | .defineGuardedR c g rhs =>
      __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recF ctx (__eo_to_smt rhs)
    | _ => false) ||
  ctxStepFalse recF ctx u

theorem openAndStepTrue_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hI : Intended G O P D S Γ env r M)
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {recT : List SmtTerm → SmtTerm → Bool}
    (hrecT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recT ctx u = true → __smtx_model_eval M u = .Boolean true)
    {ctx : List SmtTerm} (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    {u : SmtTerm} (hs : openAndStepTrue r recT ctx u = true) :
    __smtx_model_eval M u = .Boolean true := by
  simp only [openAndStepTrue, Bool.or_eq_true, List.any_eq_true] at hs
  rcases hs with ⟨st, hst, hb⟩ | hctxStep
  · split at hb
    · next c rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨rfl, hr⟩
      exact eval_define_bool_of_sat hsat hsub hst (hrecT ctx (__eo_to_smt rhs) hctx hr)
    · next c g rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨⟨rfl, htc⟩, htg⟩, hr⟩
      obtain ⟨bv, hbv⟩ := eval_bool hty hw htg
      cases bv with
      | false => exact eval_defineGuarded_only hI hst htc hbv
      | true =>
        refine eval_defineGuarded_bool_of_sat hsat hsub hst hbv
          (hrecT (flattenTrue (__eo_to_smt g) ++ ctx) (__eo_to_smt rhs) ?_ hr)
        intro h hh
        rcases List.mem_append.mp hh with hf | hc
        · exact eval_flattenTrue (__eo_to_smt g) hbv h hf
        · exact hctx h hc
    · next c g rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨rfl, hg⟩, hr⟩
      have hgt := hrecT ctx (__eo_to_smt g) hctx hg
      exact eval_defineGuardedR_bool_of_sat hsat hsub hst hgt
        (hrecT ctx (__eo_to_smt rhs) hctx hr)
    · cases hb
  · exact ctxStepTrue_sound hrecT hctx hctxStep

theorem openAllStepTrue_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hI : Intended G O P D S Γ env r M)
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {recT : List SmtTerm → SmtTerm → Bool}
    (hrecT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recT ctx u = true → __smtx_model_eval M u = .Boolean true)
    {ctx : List SmtTerm} (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    {u : SmtTerm} (hs : openAllStepTrue r recT ctx u = true) :
    __smtx_model_eval M u = .Boolean true := by
  simp only [openAllStepTrue, Bool.or_eq_true, List.any_eq_true] at hs
  rcases hs with h1 | ⟨st, hst, hb⟩
  · exact openAndStepTrue_sound hty hw hI hsat hsub hrecT hctx h1
  · split at hb
    · next c bs =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hb
      rcases hb with ⟨rfl, b, hmem, hbt⟩
      exact eval_enables_of_sat hsat hsub hst hmem (hrecT ctx (__eo_to_smt b) hctx hbt)
    · cases hb

theorem openStepFalse_sound {r : TermSteps} {assums : List Term}
    {M : SmtModel} (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    {recT recF : List SmtTerm → SmtTerm → Bool}
    (hrecT : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recT ctx u = true → __smtx_model_eval M u = .Boolean true)
    (hrecF : ∀ ctx u, (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      recF ctx u = true → __smtx_model_eval M u = .Boolean false)
    {ctx : List SmtTerm} (hctx : ∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true)
    {u : SmtTerm} (hs : openStepFalse r recT recF ctx u = true) :
    __smtx_model_eval M u = .Boolean false := by
  simp only [openStepFalse, Bool.or_eq_true, List.any_eq_true] at hs
  rcases hs with ⟨st, hst, hb⟩ | hctxStep
  · split at hb
    · next c rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨rfl, hr⟩
      exact eval_define_bool_of_sat hsat hsub hst (hrecF ctx (__eo_to_smt rhs) hctx hr)
    · next c g rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨rfl, hg⟩, hr⟩
      have hgt := hrecT ctx (__eo_to_smt g) hctx hg
      exact eval_defineGuarded_bool_of_sat hsat hsub hst hgt
        (hrecF ctx (__eo_to_smt rhs) hctx hr)
    · next c g rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨rfl, hg⟩, hr⟩
      have hgt := hrecT ctx (__eo_to_smt g) hctx hg
      exact eval_defineGuardedR_bool_of_sat hsat hsub hst hgt
        (hrecF ctx (__eo_to_smt rhs) hctx hr)
    · cases hb
  · exact ctxStepFalse_sound hrecF hctx hctxStep

/-- Bounded `OpenAnd` truth recognizer (`completeAndWithB`). -/
def openAndTrueIn (r : TermSteps) : Nat → List SmtTerm → SmtTerm → Bool
  | 0, ctx, u => evalTrueCore (fun _ _ => false) (fun _ _ => false) ctx u
  | k + 1, ctx, u =>
    evalTrueCore (openAndStepTrue r (openAndTrueIn r k)) (fun _ _ => false) ctx u

mutual
/-- Bounded `OpenOr` truth recognizer (`completeOrWithB`). -/
def openOrTrueIn (r : TermSteps) : Nat → List SmtTerm → SmtTerm → Bool
  | 0, ctx, u => evalTrueCore (fun _ _ => false) (fun _ _ => false) ctx u
  | k + 1, ctx, u =>
    evalTrueCore (openAllStepTrue r (openOrTrueIn r k))
      (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) ctx u

/-- Bounded `OpenOr` falsehood recognizer (`completeOrWithB`). -/
def openOrFalseIn (r : TermSteps) : Nat → List SmtTerm → SmtTerm → Bool
  | 0, ctx, u => evalFalseCore (fun _ _ => false) (fun _ _ => false) ctx u
  | k + 1, ctx, u =>
    evalFalseCore (openAllStepTrue r (openOrTrueIn r k))
      (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) ctx u
end

/-- Bounded unified `OpenJunction` (`OpenAnd` + `OpenOr`) truth and falsehood recognizers. -/
def openTrueIn (r : TermSteps) : Nat → List SmtTerm → SmtTerm → Bool := openOrTrueIn r
def openFalseIn (r : TermSteps) : Nat → List SmtTerm → SmtTerm → Bool := openOrFalseIn r

theorem openAndTrueIn_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hI : Intended G O P D S Γ env r M)
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums) :
    ∀ (k : Nat) (ctx : List SmtTerm) (u : SmtTerm),
      (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
      openAndTrueIn r k ctx u = true → __smtx_model_eval M u = .Boolean true
  | 0, ctx, u, hctx, h =>
    evalTrueCore_sound (fun _ _ => false) (fun _ _ => false) hty hw
      (fun _ _ _ hb => by cases hb) (fun _ _ _ hb => by cases hb) ctx u hctx h
  | k + 1, ctx, u, hctx, h =>
    evalTrueCore_sound (openAndStepTrue r (openAndTrueIn r k)) (fun _ _ => false) hty hw
      (fun c v hc hs => openAndStepTrue_sound hty hw hI hsat hsub
        (openAndTrueIn_sound hty hw hI hsat hsub k) hc hs)
      (fun _ _ _ hb => by cases hb) ctx u hctx h

theorem openOrIn_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}
    (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (hI : Intended G O P D S Γ env r M)
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums) :
    ∀ (k : Nat),
      (∀ (ctx : List SmtTerm) (u : SmtTerm),
        (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
        openOrTrueIn r k ctx u = true → __smtx_model_eval M u = .Boolean true) ∧
      (∀ (ctx : List SmtTerm) (u : SmtTerm),
        (∀ h ∈ ctx, __smtx_model_eval M h = .Boolean true) →
        openOrFalseIn r k ctx u = true → __smtx_model_eval M u = .Boolean false)
  | 0 =>
    ⟨fun ctx u hctx h => evalTrueCore_sound (fun _ _ => false) (fun _ _ => false) hty hw
      (fun _ _ _ hb => by cases hb) (fun _ _ _ hb => by cases hb) ctx u hctx h,
     fun ctx u hctx h => evalFalseCore_sound (fun _ _ => false) (fun _ _ => false) hty hw
      (fun _ _ _ hb => by cases hb) (fun _ _ _ hb => by cases hb) ctx u hctx h⟩
  | k + 1 => by
    have ih := openOrIn_sound hty hw hI hsat hsub k
    refine ⟨?_, ?_⟩
    · intro ctx u hctx h
      exact evalTrueCore_sound (openAllStepTrue r (openOrTrueIn r k))
        (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) hty hw
        (fun c v hc hb => openAllStepTrue_sound hty hw hI hsat hsub ih.1 hc hb)
        (fun c v hc hb => openStepFalse_sound hsat hsub ih.1 ih.2 hc hb) ctx u hctx h
    · intro ctx u hctx h
      exact evalFalseCore_sound (openAllStepTrue r (openOrTrueIn r k))
        (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) hty hw
        (fun c v hc hb => openAllStepTrue_sound hty hw hI hsat hsub ih.1 hc hb)
        (fun c v hc hb => openStepFalse_sound hsat hsub ih.1 ih.2 hc hb) ctx u hctx h

/-- Computable recognizer for `OpenAnd` (`typedResults`, `reads`, `CompleteAssumptions`) facts,
parameterized by extra true assumptions `X`. -/
def completeAndWithB (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  openAndTrueIn r (r.fresh.length + 1) (X ++ baseCtx r) (__eo_to_smt t)

/-- Computable recognizer for `OpenAnd` facts using only `r.base` and `r.fresh`. -/
def completeAndB (r : TermSteps) (t : Term) : Bool :=
  completeAndWithB r [] t

/-- Computable recognizer for `OpenOr` (`equalLambdas`, `isFree`, `dispatch`) facts,
parameterized by extra true assumptions `X`. -/
def completeOrWithB (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  openOrTrueIn r (r.fresh.length + 1) (X ++ baseCtx r) (__eo_to_smt t)

/-- Computable recognizer for `OpenOr` facts using only `r.base` and `r.fresh`. -/
def completeOrB (r : TermSteps) (t : Term) : Bool :=
  completeOrWithB r [] t

/-- Unified computable recognizer for `OpenAnd`, `OpenOr`, and combined `OpenJunction` facts,
parameterized by extra true assumptions `X`. -/
def openJunctionWithB (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  completeAndWithB r X t || completeOrWithB r X t ||
  openTrueIn r (r.fresh.length + 1) (X ++ baseCtx r) (__eo_to_smt t)

/-- Unified computable recognizer for `OpenJunction` facts using only `r.base` and `r.fresh`. -/
def openJunctionB (r : TermSteps) (t : Term) : Bool :=
  openJunctionWithB r [] t

theorem eval_with_baseCtx {r : TermSteps} {assums : List Term} {X : List SmtTerm} {M : SmtModel}
    (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums)
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true) :
    ∀ h ∈ X ++ baseCtx r, __smtx_model_eval M h = .Boolean true := by
  intro h hh
  rcases List.mem_append.mp hh with hx | hb
  · exact hX h hx
  · exact eval_baseCtx hsat hsub h hb

theorem holds_completeAndWithB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {assums : List Term} {X : List SmtTerm} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums)
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    {t : Term} (hB : completeAndWithB r X t = true) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true :=
  openAndTrueIn_sound hty hsat.1 hI hsat hsub (r.fresh.length + 1) (X ++ baseCtx r) (__eo_to_smt t)
    (eval_with_baseCtx hsat hsub hX) hB

theorem holds_completeAndB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {t : Term} (hB : completeAndB r t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hI hsat =>
  holds_completeAndWithB hty hI hsat hsub (fun _ hc => by simp at hc) hB

theorem holds_completeOrWithB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {assums : List Term} {X : List SmtTerm} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums)
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    {t : Term} (hB : completeOrWithB r X t = true) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true :=
  (openOrIn_sound hty hsat.1 hI hsat hsub (r.fresh.length + 1)).1 (X ++ baseCtx r) (__eo_to_smt t)
    (eval_with_baseCtx hsat hsub hX) hB

theorem holds_completeOrB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {t : Term} (hB : completeOrB r t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hI hsat =>
  holds_completeOrWithB hty hI hsat hsub (fun _ hc => by simp at hc) hB

theorem holds_openJunctionWithB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {assums : List Term} {X : List SmtTerm} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums)
    (hsub : extend r.base r.fresh ⊆ assums)
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    {t : Term} (hB : openJunctionWithB r X t = true) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true := by
  simp only [openJunctionWithB, Bool.or_eq_true] at hB
  rcases hB with (h1 | h2) | h3
  · exact holds_completeAndWithB hty hI hsat hsub hX h1
  · exact holds_completeOrWithB hty hI hsat hsub hX h2
  · exact holds_completeOrWithB hty hI hsat hsub hX h3

theorem holds_openJunctionB (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {t : Term} (hB : openJunctionB r t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hI hsat =>
  holds_openJunctionWithB hty hI hsat hsub (fun _ hc => by simp at hc) hB

end Checkers

/-! ## Top-level composition (`no_agreeing_model_of_rulesComplete`) -/

section Composition

private theorem factsHoldExcept_discharge {Good : SmtModel → Prop} {c1 c2 : Term → Bool}
    (base : List Term) : ∀ {assums ts : List Term},
    base ⊆ assums →
    (∀ assums' t, base ⊆ assums' → c2 t = true → Holds Good assums' t) →
    FactsHoldExcept Good (fun t => c1 t || c2 t) assums ts →
    FactsHoldExcept Good c1 assums ts
  | _, [], _, _, _ => trivial
  | assums, t :: ts, hsub, hd, ⟨h1, h2⟩ => by
    refine ⟨?_, factsHoldExcept_discharge base (List.Subset.trans hsub (List.subset_append_left _ _))
      hd h2⟩
    rcases hc1 : c1 t with _ | _
    · rcases hc2 : c2 t with _ | _
      · exact h1.elim (fun h => by simp [hc1, hc2] at h) (fun h => Or.inr h)
      · exact Or.inr (hd assums t hsub hc2)
    · exact Or.inl rfl

/-- Top-level intended-model soundness composing `openJunctionWithB` and an arbitrary `extCov`
cleanly with `no_agreeing_model_of_rulesKWith`. -/
theorem no_agreeing_model_of_rulesCompleteWith (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hinc : intendedCheck r = true)
    (hD : D = dataOf r) (hS' : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓ : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hwits : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPeq : P = programWithR D [] eqs extra fe)
    (hqev : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    {extCov : Term → Bool}
    (hext : ∀ t assums, extend r.base r.fresh ⊆ assums → extCov t = true →
      Holds (Intended G O P D S Γ env r) assums t)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || openJunctionWithB r X t || extCov t)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  have hfacts0 : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => (coveredIX r X t || extCov t) || openJunctionWithB r X t)
      (extend r.base r.fresh) r.facts :=
    factsHoldExcept_mono (fun _ h => h) (fun t ht => by
      cases hc : coveredIX r X t <;> cases ho : openJunctionWithB r X t <;>
        cases he : extCov t <;> simp_all) hfacts
  have hfacts' : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || extCov t) (extend r.base r.fresh) r.facts := by
    refine factsHoldExcept_discharge (extend r.base r.fresh) (fun _ h => h) ?_ hfacts0
    intro assums t hsub hopen M ⟨hI, hKM⟩ hsat
    have hsatExt : Satisfies M (extend r.base r.fresh) :=
      ⟨hsat.1, fun u hu => hsat.2 u (hsub hu)⟩
    exact holds_openJunctionWithB hty hI hsat hsub (hX M hI hKM hsatExt) hopen
  exact no_agreeing_model_of_rulesKWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust
    hapart hinc hD hS' hbase hE hEB halls hcx hΓ hwits hPeq hqev hK hX hext hfacts'

/-- Top-level intended-model soundness for `OpenJunctions` (`AssumedComplete`) composing directly
with `no_agreeing_model_of_rulesK`. -/
theorem no_agreeing_model_of_rulesComplete (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hinc : intendedCheck r = true)
    (hD : D = dataOf r) (hS' : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓ : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hwits : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPeq : P = programWithR D [] eqs extra fe)
    (hqev : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || openJunctionWithB r X t)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesCompleteWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust
    hapart hinc hD hS' hbase hE hEB halls hcx hΓ hwits hPeq hqev hK hX (extCov := fun _ => false)
    (fun _ _ _ h => Bool.noConfusion h)
    (factsHoldExcept_mono (fun _ h => h) (fun t h => by simp [h]) hfacts)

/-- Top-level intended-model soundness composing `openJunctionWithB` with `extraRulesB` from
`Inox.Rules.LamExtract` (`dispatchedB`, `sameLambdaB`, `witnessB`). -/
theorem no_agreeing_model_of_rulesCompleteExt (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hinc : intendedCheck r = true)
    (hD : D = dataOf r) (hS' : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓ : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hwits : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPeq : P = programWithR D [] eqs extra fe)
    (hqev : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = .Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || openJunctionWithB r X t || extraRulesB r t)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  have hfacts0 : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => (coveredIX r X t || extraRulesB r t) || openJunctionWithB r X t)
      (extend r.base r.fresh) r.facts :=
    factsHoldExcept_mono (fun _ h => h) (fun t ht => by
      cases hc : coveredIX r X t <;> cases ho : openJunctionWithB r X t <;>
        cases he : extraRulesB r t <;> simp_all) hfacts
  have hfacts' : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || extraRulesB r t) (extend r.base r.fresh) r.facts := by
    refine factsHoldExcept_discharge (extend r.base r.fresh) (fun _ h => h) ?_ hfacts0
    intro assums t hsub hopen M ⟨hI, hKM⟩ hsat
    have hsatExt : Satisfies M (extend r.base r.fresh) :=
      ⟨hsat.1, fun u hu => hsat.2 u (hsub hu)⟩
    exact holds_openJunctionWithB hty hI hsat hsub (hX M hI hKM hsatExt) hopen
  exact no_agreeing_model_of_rulesKExt sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust
    hapart hinc hD hS' hbase hE hEB halls hcx hΓ hwits hPeq hqev hK hX hfacts'

/-- Pure `Intended` specialization (with trivial `K` and empty `X`) covering `coveredI r t ||
openJunctionB r t`. -/
theorem no_agreeing_model_of_rulesComplete0 (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hinc : intendedCheck r = true)
    (hD : D = dataOf r) (hS' : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓ : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hwits : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPeq : P = programWithR D [] eqs extra fe)
    (hqev : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = .Ok v)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r)
      (fun t => coveredI r t || openJunctionB r t)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := by
  intro M hA hsat
  refine no_agreeing_model_of_rulesComplete sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust
    hapart hinc hD hS' hbase hE hEB halls hcx hΓ hwits hPeq hqev
    (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (X := [])
    (fun _ _ _ _ _ hc => by simp at hc) ?_ M hA trivial hsat
  exact factsHoldExcept_mono (fun _ h => h.1) (fun t ht => by
    simp only [Bool.or_eq_true] at ht ⊢
    rcases ht with h | h
    · exact Or.inl (by simpa [coveredI] using h)
    · exact Or.inr (by simpa [openJunctionB] using h)) hfacts

/-- Any intended model satisfying `extend r.base r.fresh` extends across unconstrained Boolean
`Step.root` tails `roots` to an intended model validating every fact accepted by
`openJunctionWithB r (rootsTerms roots ++ X)`. -/
theorem holds_openJunctionWithB_roots (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hapart : apart D S Γ r = true) {K : SmtModel → Prop}
    {roots : List (Term × Bool)} (hroots : UnconstrainedRoots r K roots)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hKM : K M)
    (hsat : Satisfies M (extend r.base r.fresh)) {X : List SmtTerm} :
    ∃ M', Intended G O P D S Γ env r M' ∧ K M' ∧ Satisfies M' (extend r.base r.fresh) ∧
      (∀ t ∈ rootsTerms roots, __smtx_model_eval M' t = .Boolean true) ∧
      ((∀ c ∈ X, __smtx_model_eval M' c = .Boolean true) →
        ∀ t, openJunctionWithB r (rootsTerms roots ++ X) t = true →
          __smtx_model_eval M' (__eo_to_smt t) = .Boolean true) := by
  obtain ⟨M', hI', hK', hsat', hr⟩ := setRoots_intended hapart hroots hI hKM hsat
  refine ⟨M', hI', hK', hsat', hr, fun hX t hopen => ?_⟩
  refine holds_openJunctionWithB hty hI' hsat' (fun _ h => h) (fun c hc => ?_) hopen
  rcases List.mem_append.mp hc with hcR | hcX
  · exact hr c hcR
  · exact hX c hcX

end Composition

end Inox.Rules
