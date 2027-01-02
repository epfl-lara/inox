/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamExtract
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Closed.ContainsAtomicTermListFree
import all Cpc.Proofs.Closed.Support
import all Cpc.Proofs.Common
import all Cpc.Proofs.Translation.EoTypeofCore
import all Cpc.Proofs.Translation.Inversions
import all Cpc.Proofs.TypePreservation.Common
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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
5. The open junctions with the roots that they leave free (`holds_openJunctionWithB_roots`), which
   a `FactRule` (`Inox.Rules.FactRule.ofHolds`) brings to the rules theorem.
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
  hI.2.1 _ hst ht hg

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

section Soundness

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
variable {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {assums : List Term}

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

set_option maxHeartbeats 1000000 in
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

/-- Computable recognizer for `OpenOr` (`equalLambdas`, `isFree`, `dispatch`) facts,
parameterized by extra true assumptions `X`. -/
def completeOrWithB (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  openOrTrueIn r (r.fresh.length + 1) (X ++ baseCtx r) (__eo_to_smt t)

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

/-! ## With the roots -/

section Composition

end Composition

end Inox.Rules
