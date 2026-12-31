/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The facts that follow from the steps before them

The rules `Enables` (but for the first rule of each target), `Typed`, `Holds`, `Congruence`,
`Unreachable` and `Dispatched` introduce no symbol: their clause is a fact `(=> A φ)`, which the
checker has to find true. The theorems of `Steps.lean`, `Typed.lean`, `Holds.lean`,
`CongruenceDefs.lean`, `Unreachable.lean` and `Dispatched.lean` find it under premises of many
shapes: a `StepChain` from `A` to `φ`, a `FailPath` of a failure, a clause that enables the `rest`
of an open disjunction, and so on.

`Chained C A φ` is one premise for all of them, on terms of any type: unit propagation over the
clauses `C` makes some term both true and false where `A` is true and `φ` false (`Chain`, which is
`UDerives` with the steps of `ugive` on false equalities of Booleans, `eqF_L` and `eqF_R`, and
on equalities with a Boolean constant, `eqT_const`, `eqF_const` and their symmetric ones; and
`UClash`). Where `C` are the clauses of the steps of the rules before the
fact, which `RuleChecker` checks while Inox runs (`checkChained`), this is "a chain of earlier
steps from the blocker to what the rule says".

* `clausesIT_of_chained`: `clausesIT` accepts `(=> A φ)` wherever `Chained C A φ` holds of
  clauses `C` of `clausesOfIT`, and `clausesIT_of_chained_steps` where `C` are those of steps of
  `r.fresh`, such as those of the rules before the fact.
* `Chained.mono`: more clauses keep a fact chained.
* The premises of the theorems of each kind are cases of `Chained`:
  `chained_of_stepChain` (the later `Enables` rules, `clausesIT_enables_cyclic`),
  `chained_typed_of_stepChain` (`clausesIT_typed`), `chained_holds_true` (`clausesIT_holds_true`),
  `chained_holds_subsumed_unit_{imp,eq,eq_symm}`, `chained_holds_subsumed_chain_{imp,eq}`
  (`clausesIT_holds_subsumed_*`), `chained_cong_true` (the `Congruence` of two quantifiers that
  hold, `(= true true)`), `chained_cong_bool_both` (`clausesIT_cong_bool_both_{true,false}`),
  `chained_unreachable_path`, `chained_unreachable_of_uderives`, `chained_unreachable_of_clause_not`
  (`clausesIT_unreachable_path`, `_of_uderives`, `_of_clause_not`), `chained_dispatched_of_stepChain`
  and `chained_dispatched_of_uderives` (`clausesIT_dispatched_*`), and `chained_of_uderives` for any
  of them stated with `UDerives`.

The steps are those that `RuleAcc.steps` reads, which makes steps of three of these kinds rather
than facts: a `Typed` rule `(=> g (= tp true))` of an open typing `tp`, which no rule defines,
defines it under `g` (`RuleAcc.typed`); a later blocker of an `Enables` target that doesn't depend
on the target, over the steps and the blockers of all the targets, joins the step of the target
(`RuleAcc.joined`, so that the steps keep an order); and the blocker `b` of a `Dispatched` rule
`(=> (not rest) (not b))` is a blocker of the last `rest` of the open disjunction, which no rule
defines (`RuleAcc.dispatched`): its fact is then chained by `(=> b end)` and the definitions of the
`rest`s between, as `chained_dispatched_of_stepChain` has it. `Read.clauses` (`Introduced.lean`)
allows that clause of the step, which is no clause of the certificate (`Dispatch`).

What `Chained` doesn't cover is the `Congruence` of two quantifier instances whose literals are
symbols (`(= q1 q2)`), which needs the definitions of both and congruence (`CongruenceDefs.lean`).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The literals that unit propagation derives from the clauses `C` and the literals `S`: those of
`UDerives`, the operand of a false equality with a Boolean constant, the first operand of a true
disjunction with `false`, and the premise of a true implication whose conclusion is false
(`ugive`). -/
inductive Chain (C : List SmtTerm) (S : List Lit) : Lit → Prop
  | base {l : Lit} : l ∈ S → Chain C S l
  | clause {c : SmtTerm} : c ∈ C → Chain C S (c, true)
  | notE {x : SmtTerm} {v : Bool} : Chain C S (.not x, v) → Chain C S (x, !v)
  | andT_L {x y : SmtTerm} : Chain C S (.and x y, true) → Chain C S (x, true)
  | andT_R {x y : SmtTerm} : Chain C S (.and x y, true) → Chain C S (y, true)
  | andF_L {x y : SmtTerm} : Chain C S (.and x y, false) → Chain C S (y, true) →
      Chain C S (x, false)
  | andF_R {x y : SmtTerm} : Chain C S (.and x y, false) → Chain C S (x, true) →
      Chain C S (y, false)
  | orF_L {x y : SmtTerm} : Chain C S (.or x y, false) → Chain C S (x, false)
  | orF_R {x y : SmtTerm} : Chain C S (.or x y, false) → Chain C S (y, false)
  | orT_L {x y : SmtTerm} : Chain C S (.or x y, true) → Chain C S (y, false) →
      Chain C S (x, true)
  | orT_R {x y : SmtTerm} : Chain C S (.or x y, true) → Chain C S (x, false) →
      Chain C S (y, true)
  | orT_false {x : SmtTerm} : Chain C S (.or x (.Boolean false), true) → Chain C S (x, true)
  | impT {k ψ : SmtTerm} : Chain C S (.imp k ψ, true) → Chain C S (k, true) →
      Chain C S (ψ, true)
  | impT_F {k ψ : SmtTerm} : Chain C S (.imp k ψ, true) → Chain C S (ψ, false) →
      Chain C S (k, false)
  | eqT_L {p ψ : SmtTerm} {w : Bool} : Chain C S (.eq p ψ, true) → Chain C S (p, w) →
      Chain C S (ψ, w)
  | eqT_R {p ψ : SmtTerm} {w : Bool} : Chain C S (.eq p ψ, true) → Chain C S (ψ, w) →
      Chain C S (p, w)
  | iteT {k a b : SmtTerm} {v : Bool} : Chain C S (.ite k a b, v) → Chain C S (k, true) →
      Chain C S (a, v)
  | iteF {k a b : SmtTerm} {v : Bool} : Chain C S (.ite k a b, v) → Chain C S (k, false) →
      Chain C S (b, v)
  | eqF_L {p ψ : SmtTerm} {w : Bool} : Chain C S (.eq p ψ, false) → Chain C S (p, w) →
      __smtx_typeof ψ = .Bool → Chain C S (ψ, !w)
  | eqF_R {p ψ : SmtTerm} {w : Bool} : Chain C S (.eq p ψ, false) → Chain C S (ψ, w) →
      __smtx_typeof p = .Bool → Chain C S (p, !w)
  | eqT_const {p : SmtTerm} {w : Bool} : Chain C S (.eq p (.Boolean w), true) →
      Chain C S (p, w)
  | eqT_const_symm {p : SmtTerm} {w : Bool} : Chain C S (.eq (.Boolean w) p, true) →
      Chain C S (p, w)
  | eqF_const {p : SmtTerm} {w : Bool} : Chain C S (.eq p (.Boolean w), false) →
      __smtx_typeof p = .Bool → Chain C S (p, !w)
  | eqF_const_symm {p : SmtTerm} {w : Bool} : Chain C S (.eq (.Boolean w) p, false) →
      __smtx_typeof p = .Bool → Chain C S (p, !w)

/-- Unit propagation makes a term both true and false, or `true` false, or `false` true. -/
def UClash (C : List SmtTerm) (S : List Lit) : Prop :=
  (∃ x, Chain C S (x, true) ∧ Chain C S (x, false)) ∨
    Chain C S (.Boolean true, false) ∨ Chain C S (.Boolean false, true)

/-- **The premise of the facts of the rules that introduce no symbol**: unit propagation over the
clauses `C` makes some term both true and false where `A` is true and `φ` false. -/
def Chained (C : List SmtTerm) (A φ : Term) : Prop :=
  UClash C [(__eo_to_smt A, true), (__eo_to_smt φ, false)]

theorem UDerives.toChain {C : List SmtTerm} {S : List Lit} {l : Lit} (h : UDerives C S l) :
    Chain C S l := by
  induction h with
  | base h => exact .base h
  | clause h => exact .clause h
  | notE _ ih => exact .notE ih
  | andT_L _ ih => exact .andT_L ih
  | andT_R _ ih => exact .andT_R ih
  | andF_L _ _ ih ihy => exact .andF_L ih ihy
  | andF_R _ _ ih ihx => exact .andF_R ih ihx
  | orF_L _ ih => exact .orF_L ih
  | orF_R _ ih => exact .orF_R ih
  | orT_L _ _ ih ihy => exact .orT_L ih ihy
  | orT_R _ _ ih ihx => exact .orT_R ih ihx
  | impT _ _ ih ihk => exact .impT ih ihk
  | eqT_L _ _ ih ihp => exact .eqT_L ih ihp
  | eqT_R _ _ ih ihψ => exact .eqT_R ih ihψ
  | iteT _ _ ih ihk => exact .iteT ih ihk
  | iteF _ _ ih ihk => exact .iteF ih ihk

/-- More clauses and more literals derive more. -/
theorem Chain.mono {C C' : List SmtTerm} {S S' : List Lit} (hC : C ⊆ C') (hS : S ⊆ S')
    {l : Lit} (h : Chain C S l) : Chain C' S' l := by
  induction h with
  | base h => exact .base (hS h)
  | clause h => exact .clause (hC h)
  | notE _ ih => exact .notE ih
  | andT_L _ ih => exact .andT_L ih
  | andT_R _ ih => exact .andT_R ih
  | andF_L _ _ ih ihy => exact .andF_L ih ihy
  | andF_R _ _ ih ihx => exact .andF_R ih ihx
  | orF_L _ ih => exact .orF_L ih
  | orF_R _ ih => exact .orF_R ih
  | orT_L _ _ ih ihy => exact .orT_L ih ihy
  | orT_R _ _ ih ihx => exact .orT_R ih ihx
  | orT_false _ ih => exact .orT_false ih
  | impT _ _ ih ihk => exact .impT ih ihk
  | impT_F _ _ ih ihψ => exact .impT_F ih ihψ
  | eqT_L _ _ ih ihp => exact .eqT_L ih ihp
  | eqT_R _ _ ih ihψ => exact .eqT_R ih ihψ
  | iteT _ _ ih ihk => exact .iteT ih ihk
  | iteF _ _ ih ihk => exact .iteF ih ihk
  | eqF_L _ _ hψ ih ihp => exact .eqF_L ih ihp hψ
  | eqF_R _ _ hp ih ihψ => exact .eqF_R ih ihψ hp
  | eqT_const _ ih => exact .eqT_const ih
  | eqT_const_symm _ ih => exact .eqT_const_symm ih
  | eqF_const _ hp ih => exact .eqF_const ih hp
  | eqF_const_symm _ hp ih => exact .eqF_const_symm ih hp

theorem UClash.mono {C C' : List SmtTerm} {S : List Lit} (hC : C ⊆ C') (h : UClash C S) :
    UClash C' S := by
  rcases h with ⟨x, ht, hf⟩ | h | h
  · exact Or.inl ⟨x, ht.mono hC (List.Subset.refl _), hf.mono hC (List.Subset.refl _)⟩
  · exact Or.inr (Or.inl (h.mono hC (List.Subset.refl _)))
  · exact Or.inr (Or.inr (h.mono hC (List.Subset.refl _)))

/-- More clauses keep a fact chained. -/
theorem Chained.mono {C C' : List SmtTerm} {A φ : Term} (hC : C ⊆ C') (h : Chained C A φ) :
    Chained C' A φ :=
  UClash.mono hC h

/-- A set of literals that is closed under `ugive` and holds `S` holds every literal of a chain. -/
theorem Chain.mem {C : List SmtTerm} {S R : List Lit} (hcl : UClosed C R) (hsub : S ⊆ R)
    {l : Lit} (h : Chain C S l) : l ∈ R := by
  have step : ∀ (t : SmtTerm) (v : Bool) (l' : Lit), (t, v) ∈ R → l' ∈ ugive R t v → l' ∈ R :=
    fun t v l' ht hl' => hcl (t, v) (List.mem_append_right _ ht) l' hl'
  induction h with
  | base h => exact hsub h
  | clause hc =>
    exact hcl (_, true) (List.mem_append_left _ (List.mem_map_of_mem hc)) _ (mem_ugive_self _ _ _)
  | notE _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andT_L _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andT_R _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andF_L _ _ ih ihy => exact step _ _ _ ih (by simp [ugive, known_of_mem ihy, mem_ugive_self])
  | andF_R _ _ ih ihx => exact step _ _ _ ih (by simp [ugive, known_of_mem ihx, mem_ugive_self])
  | orF_L _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | orF_R _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | orT_L _ _ ih ihy => exact step _ _ _ ih (by simp [ugive, known_of_mem ihy, mem_ugive_self])
  | orT_R _ _ ih ihx => exact step _ _ _ ih (by simp [ugive, known_of_mem ihx, mem_ugive_self])
  | orT_false _ ih =>
    have hk : known R (.Boolean false) false = true := by unfold known; simp
    exact step _ _ _ ih (by simp [ugive, hk, mem_ugive_self])
  | impT _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])
  | impT_F _ _ ih ihψ => exact step _ _ _ ih (by simp [ugive, known_of_mem ihψ, mem_ugive_self])
  | @eqT_L p ψ w _ _ ih ihp =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihp, mem_ugive_self])
  | @eqT_R p ψ w _ _ ih ihψ =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihψ, mem_ugive_self])
  | iteT _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])
  | iteF _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])
  | @eqF_L p ψ w _ _ hψ ih ihp =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihp, hψ, mem_ugive_self])
  | @eqF_R p ψ w _ _ hp ih ihψ =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihψ, hp, mem_ugive_self])
  | @eqT_const p w _ ih =>
    have hk : known R (.Boolean w) w = true := by unfold known; simp
    cases w <;> exact step _ _ _ ih (by simp [ugive, hk, mem_ugive_self])
  | @eqT_const_symm p w _ ih =>
    have hk : known R (.Boolean w) w = true := by unfold known; simp
    cases w <;> exact step _ _ _ ih (by simp [ugive, hk, mem_ugive_self])
  | @eqF_const p w _ hp ih =>
    have hk : known R (.Boolean w) w = true := by unfold known; simp
    cases w <;> exact step _ _ _ ih (by simp [ugive, hk, hp, mem_ugive_self])
  | @eqF_const_symm p w _ hp ih =>
    have hk : known R (.Boolean w) w = true := by unfold known; simp
    cases w <;> exact step _ _ _ ih (by simp [ugive, hk, hp, mem_ugive_self])

theorem clash_of_true_false {S : List Lit} (h : (.Boolean true, false) ∈ S) : clash S = true := by
  simp only [clash, List.any_eq_true]
  exact ⟨_, h, by unfold known; simp⟩

theorem clash_of_false_true {S : List Lit} (h : (.Boolean false, true) ∈ S) : clash S = true := by
  simp only [clash, List.any_eq_true]
  exact ⟨_, h, by unfold known; simp⟩

/-- `unitFact` accepts `(=> b φ)` wherever unit propagation clashes from `b` true and `φ` false. -/
theorem unitFact_of_uclash {C : List SmtTerm} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : UClash C [(b, true), (φ, false)]) : unitFact C (.imp b φ) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(b, true), (φ, false)]
  simp only [unitFact, hb, hφ, decide_true, Bool.true_and]
  rcases h with ⟨x, ht, hf⟩ | h | h
  · exact clash_of_mem (ht.mem hcl hsub) (hf.mem hcl hsub)
  · exact clash_of_true_false (h.mem hcl hsub)
  · exact clash_of_false_true (h.mem hcl hsub)

/-! ## The facts that are chained are accepted -/

/-- **`clausesIT` accepts every chained fact**, of any kind and on terms of any type, wherever the
clauses of the chain are clauses of `clausesOfIT`. -/
theorem clausesIT_of_chained {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {C : List SmtTerm} {A φ : Term}
    (hC : C ⊆ Inox.Rules.clausesOfIT r Rf typed X) (h : Chained C A φ)
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp A φ) = true :=
  clausesIT_of_unitFact (by rw [eo_to_smt_mkImp]; exact unitFact_of_uclash hA hφ (h.mono hC))

/-- The clauses of the steps `sts`, as SMT terms. -/
def stepClauses (sts : List Step) : List SmtTerm :=
  (sts.flatMap Step.clauses).map __eo_to_smt

theorem stepClauses_subset {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {sts : List Step} (hsts : ∀ st ∈ sts, st ∈ r.fresh) :
    stepClauses sts ⊆ Inox.Rules.clausesOfIT r Rf typed X := by
  intro c hc
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hc
  obtain ⟨st, hst, hφ⟩ := List.mem_flatMap.mp hφ
  exact mem_clausesOfIT (hsts st hst) hφ

/-- `clausesIT` accepts every fact that the clauses of steps of `r.fresh`, such as those of the
rules before it, chain. -/
theorem clausesIT_of_chained_steps {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {sts : List Step} {A φ : Term}
    (hsts : ∀ st ∈ sts, st ∈ r.fresh) (h : Chained (stepClauses sts) A φ)
    (hA : __smtx_typeof (__eo_to_smt A) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp A φ) = true :=
  clausesIT_of_chained (stepClauses_subset hsts) h hA hφ

/-! ## The premises of each kind are chains -/

section Kinds

variable {C : List SmtTerm}

/-- The literals that a fact starts from: its premise true and its conclusion false. -/
abbrev S0 (A φ : Term) : List Lit := [(__eo_to_smt A, true), (__eo_to_smt φ, false)]

theorem chain_A (A φ : Term) : Chain C (S0 A φ) (__eo_to_smt A, true) := .base (by simp)
theorem chain_φ (A φ : Term) : Chain C (S0 A φ) (__eo_to_smt φ, false) := .base (by simp)

/-- A fact whose conclusion unit propagation makes true where its premise is. -/
theorem chained_of_chain {A φ : Term} (h : Chain C (S0 A φ) (__eo_to_smt φ, true)) :
    Chained C A φ :=
  Or.inl ⟨_, h, chain_φ A φ⟩

/-- Any of the premises stated with `UDerives` from `A` true and `φ` false. -/
theorem chained_of_uderives {A φ : Term} {x : SmtTerm}
    (ht : UDerives C (S0 A φ) (x, true)) (hf : UDerives C (S0 A φ) (x, false)) :
    Chained C A φ :=
  Or.inl ⟨x, ht.toChain, hf.toChain⟩

theorem StepChain.chain {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {S : List Lit} {b c : Term} (h : StepChain r b c)
    (hb : UDerives (Inox.Rules.clausesOfIT r Rf typed X) S (__eo_to_smt b, true)) :
    Chain (Inox.Rules.clausesOfIT r Rf typed X) S (__eo_to_smt c, true) :=
  (h.uderives hb).toChain

/-- The later `Enables` rules (`clausesIT_enables_cyclic`). -/
theorem chained_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b c : Term} (h : StepChain r b c) :
    Chained (Inox.Rules.clausesOfIT r Rf typed X) b c :=
  chained_of_chain (h.chain (.base (by simp)))

/-- The `Typed` rules, `(=> b (= c true))` (`clausesIT_typed`). -/
theorem chained_typed_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term} (h : StepChain r b c)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Chained (Inox.Rules.clausesOfIT r Rf typed X) b (Inox.Extend.mkEq c (.Boolean true)) := by
  refine Or.inl ⟨__eo_to_smt c, h.chain (.base (by simp)), ?_⟩
  have hf := chain_φ (C := Inox.Rules.clausesOfIT r Rf typed X) b
    (Inox.Extend.mkEq c (.Boolean true))
  rw [eo_to_smt_mkEq] at hf ⊢
  exact Chain.eqF_const (w := true) hf hc

/-- The `Holds` rules of the literal `true` (`clausesIT_holds_true`). -/
theorem chained_holds_true {b : Term} : Chained C b (.Boolean true) :=
  Or.inr (Or.inl (chain_φ b (.Boolean true)))

/-- The `Congruence` of two quantifiers that hold, `(=> A (= true true))`. -/
theorem chained_cong_true {A : Term} :
    Chained C A (Inox.Extend.mkEq (.Boolean true) (.Boolean true)) := by
  have hf := chain_φ (C := C) A (Inox.Extend.mkEq (.Boolean true) (.Boolean true))
  simp only [eo_to_smt_mkEq] at hf
  exact Or.inr (Or.inl (Chain.eqF_const (w := true) hf rfl))

/-- The `Holds` rules of a literal `q` that an earlier one `p` subsumes by an implication
(`clausesIT_holds_subsumed_unit_imp`, and `_chain_imp` with `StepChain.uderives`). -/
theorem chained_holds_subsumed_unit_imp {b p q : Term}
    (himp : SmtTerm.imp (__eo_to_smt p) (__eo_to_smt q) ∈ C)
    (hp : UDerives C (S0 b q) (__eo_to_smt p, true)) : Chained C b q :=
  chained_of_chain (.impT (.clause himp) hp.toChain)

theorem chained_holds_subsumed_unit_eq {b p q : Term}
    (heq : SmtTerm.eq (__eo_to_smt p) (__eo_to_smt q) ∈ C)
    (hp : UDerives C (S0 b q) (__eo_to_smt p, true)) : Chained C b q :=
  chained_of_chain (.eqT_L (.clause heq) hp.toChain)

theorem chained_holds_subsumed_unit_eq_symm {b p q : Term}
    (heq : SmtTerm.eq (__eo_to_smt q) (__eo_to_smt p) ∈ C)
    (hp : UDerives C (S0 b q) (__eo_to_smt p, true)) : Chained C b q :=
  chained_of_chain (.eqT_R (.clause heq) hp.toChain)

theorem chained_holds_subsumed_chain_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term} (hp : StepChain r b p)
    (himp : SmtTerm.imp (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X) :
    Chained (Inox.Rules.clausesOfIT r Rf typed X) b q :=
  chained_of_chain (.impT (.clause himp) (hp.chain (.base (by simp))))

theorem chained_holds_subsumed_chain_eq {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b p q : Term} (hp : StepChain r b p)
    (heq : SmtTerm.eq (__eo_to_smt p) (__eo_to_smt q) ∈ Inox.Rules.clausesOfIT r Rf typed X) :
    Chained (Inox.Rules.clausesOfIT r Rf typed X) b q :=
  chained_of_chain (.eqT_L (.clause heq) (hp.chain (.base (by simp))))

/-- The `Congruence` of two Boolean quantifier instances that unit propagation makes both true or
both false (`clausesIT_cong_bool_both_{true,false}`). -/
theorem chained_cong_bool_both {b q1 q2 : Term} {w : Bool}
    (h1 : UDerives C (S0 b (Inox.Extend.mkEq q1 q2)) (__eo_to_smt q1, w))
    (h2 : UDerives C (S0 b (Inox.Extend.mkEq q1 q2)) (__eo_to_smt q2, w))
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool) :
    Chained C b (Inox.Extend.mkEq q1 q2) := by
  have hf := chain_φ (C := C) b (Inox.Extend.mkEq q1 q2)
  rw [eo_to_smt_mkEq] at hf
  have h := Chain.eqF_L hf h1.toChain hq2
  cases w
  · exact Or.inl ⟨_, h, h2.toChain⟩
  · exact Or.inl ⟨_, h2.toChain, h⟩

/-- The `Unreachable` rules of a failure along a path (`clausesIT_unreachable_path`,
`unitFact_unreachable`). -/
theorem chained_unreachable_path {b fails a : Term} {ψ : SmtTerm}
    (hnf : SmtTerm.not ψ ∈ C) (hdef : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt a) ∈ C)
    (hp : FailPath C (S0 b (.Apply (.UOp .not) fails)) ψ (__eo_to_smt a)) :
    Chained C b (.Apply (.UOp .not) fails) := by
  have hψ : UDerives C (S0 b (.Apply (.UOp .not) fails)) (ψ, false) :=
    .notE (v := true) (.clause hnf)
  have hfa : UDerives C (S0 b (.Apply (.UOp .not) fails)) (__eo_to_smt fails, true) :=
    .notE (v := false) (.base (by simp; rfl))
  exact chained_of_uderives (.eqT_L (.clause hdef) hfa) (hp.derives hψ)

/-- The `Unreachable` rules of a failure that unit propagation makes true where it holds
(`clausesIT_unreachable_of_uderives`). -/
theorem chained_unreachable_of_uderives {b fails : Term} {a ψ : SmtTerm}
    (hnf : SmtTerm.not ψ ∈ C)
    (ha : UDerives C (S0 b (.Apply (.UOp .not) fails)) (a, true))
    (hp : FailPath C (S0 b (.Apply (.UOp .not) fails)) ψ a) :
    Chained C b (.Apply (.UOp .not) fails) :=
  chained_of_uderives ha (hp.derives (.notE (v := true) (.clause hnf)))

/-- The `Unreachable` rules of a failure that a clause says doesn't hold
(`clausesIT_unreachable_of_clause_not`). -/
theorem chained_unreachable_of_clause_not {b fails : Term}
    (hnotC : SmtTerm.not (__eo_to_smt fails) ∈ C) :
    Chained C b (.Apply (.UOp .not) fails) :=
  chained_of_chain (by
    show Chain C _ (SmtTerm.not (__eo_to_smt fails), true)
    exact .clause hnotC)

/-- The `Dispatched` rules, `(=> (not rest) (not b))`, where a clause `(=> b' rest)` enables
`rest` and unit propagation makes `b'` true (`clausesIT_dispatched_of_uderives`). -/
theorem chained_dispatched_of_uderives {b b' rest : Term}
    (h : SmtTerm.imp (__eo_to_smt b') (__eo_to_smt rest) ∈ C)
    (himp : UDerives C (S0 (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) (__eo_to_smt b', true)) :
    Chained C (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b) :=
  chained_of_uderives (.impT (.clause h) himp) (.notE (v := true) (.base (by simp; rfl)))

/-- The `Dispatched` rules where a chain of steps leads from the blocker of the application to
`rest` (`clausesIT_dispatched_step`, `_chain`, `_of_enables_trans`, `_of_define`). -/
theorem chained_dispatched_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b rest : Term} (h : StepChain r b rest) :
    Chained (Inox.Rules.clausesOfIT r Rf typed X) (.Apply (.UOp .not) rest)
      (.Apply (.UOp .not) b) := by
  have hb : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      (S0 (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) (__eo_to_smt b, true) :=
    .notE (v := false) (.base (by simp; rfl))
  exact chained_of_uderives (h.uderives hb) (.notE (v := true) (.base (by simp; rfl)))

end Kinds

end Inox.Rules.Coverage
