/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Witness
public import Inox.Rules.Coverage.Refute
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Unreachable` rule and the failures of the query

An `Unreachable` rule under the blocker `b` states `(=> b (not fails))`, where `fails` is the failure
of a call or of an application that the steps define. Where the call is one of an expression `q` of
the query, the intended clauses hold `(not (failO .. q))` (`noFailClauses`, which `intendedX` holds
for every expression of `queryEv r`): the query is evaluated where it has a value.

`clausesIT_unreachable` proves that `clausesIT` covers the fact given any clause `(not φ)` of `X`
where `φ` is `fails` with the definitions of the steps that hold under `b` in place. With `φ` the
failure of an expression of the query, that is the link of the failure symbols of the certificate
with the failures of the query:

On the corpus no failure is literally the failure of its query expression: the failure of a call is
one disjunct of it. `clausesIT_unreachable_path` covers that case, by unit propagation
(`unitFact_unreachable`): `fails` is defined as `a` by a `Define` step, and `a` is a disjunct of the
failure `ψ` of the query expression along a path whose conditions are derived where `b` holds
(`FailPath`). On the 18 inputs of the corpus with `Unreachable` facts that the run reached, unit
propagation accepts all 32 facts that the checker covers, since it reads `(not x)` as known where
`x` is (`known`).

`clausesIT_unreachable_split` allows a failure that is a disjunction of the failures of several
calls, each refuted on its own where `b` holds, as a disjunct of a failure of the query
(`FailPath`) or by any other propagation (`Refuted`), by cases (`splitFact`). The gaps are then that `(not ψ)` is a clause of `X`, which
`noFailClauses` gives, and the path.

* `GapFailLink fresh b fails φ`: `fails`, with the definitions in place, is `φ`, the term `failO`
  gives for the expression with the failures of the calls that the certificate names
  (`TagEnv.call`). This is where the encoding of failures by Inox (`Templates.failures`) has to agree
  with `failO`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- `fails`, with the definitions of the steps that hold under `b` in place, is `φ`. -/
def GapFailLink (fresh : List Step) (b fails : Term) (φ : SmtTerm) : Prop :=
  substituted fresh b (.Apply (.UOp .not) fails) = .not φ

/-- `clausesIT` covers `(=> b (not fails))` given the clause `(not φ)` of `X`, where `φ` is `fails`
with the definitions in place. -/
theorem clausesIT_unreachable {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b fails : Term} {φ : SmtTerm} (hX : SmtTerm.not φ ∈ X)
    (hl : GapFailLink r.fresh b fails φ) (hs : GapSubstOk r.fresh b (.Apply (.UOp .not) fails))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt (Term.Apply (.UOp .not) fails)) = .Bool)
    (hφ : __smtx_typeof (SmtTerm.not φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  unfold GapFailLink at hl
  refine clausesIT_of_chain hs hb hf (by rw [hl]; exact hφ) ?_
  rw [hl]
  exact .clause (mem_clausesOfIT_X hX) .self

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined as `a`, and `a` is a disjunct of
the failure `ψ` of a clause `(not ψ)` of `X`, along a path whose conditions are derived where `b`
holds. -/
theorem clausesIT_unreachable_path {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails a : Term} {ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X) (hdef : Step.define fails a ∈ r.fresh)
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt a) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    have h := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
      (φ := Inox.Extend.mkEq fails a) rfl
    simpa only [eo_to_smt_mkEq] using h
  have hu := unitFact_unreachable (mem_clausesOfIT_X hX) hd hp hb hf
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` where `fails`, a constant, is defined as `a`, and `a` is
refuted by cases where `b` holds: a disjunction or conjunction of terms that propagation derives
false. -/
theorem clausesIT_unreachable_split {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails a : Term}
    (hdef : Step.define fails a ∈ r.fresh)
    (ha : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt a) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    have h := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
      (φ := Inox.Extend.mkEq fails a) rfl
    simpa only [eo_to_smt_mkEq] using h
  obtain ⟨s, T, hcs⟩ := hc
  have hu := splitFact_of_def hd ha hb hf (by intro x y; rw [hcs]; simp)
    (by intro x y; rw [hcs]; simp) (by rw [hcs]; simp)
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.or_true, Bool.true_or]

/-- The case of `clausesIT_unreachable_split` where each part of the failure is a disjunct of the
failure `ψ` of a query expression, whose clause `(not ψ)` is in `X`. -/
theorem refuted_of_failPath {C : List SmtTerm} {S : List Lit} {ψ x : SmtTerm}
    (hnf : SmtTerm.not ψ ∈ C) (hp : FailPath C S ψ x) : Refuted C S x :=
  .leaf (hp.derives (.notE (v := true) (.clause hnf)))

/-- `clausesIT` covers `(=> b (not fails))` whenever unit propagation derives some disjunct `a` of
a query failure `ψ` (with `(not ψ) ∈ X`) from `b` true and `(not fails)` false. This covers
chains of `Step.define`, `Step.defineGuarded`, and `Step.defineGuardedR` steps. -/
theorem clausesIT_unreachable_of_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {a ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X)
    (ha : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (a, true))
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ a)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hψ : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (ψ, false) :=
    .notE (v := true) (.clause (mem_clausesOfIT_X hX))
  have hu := unitFact_of_derives hb hf ha (hp.derives hψ)
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined under a guard `g` (implied by
`b` along a `StepChain`) as a disjunct `a` of a query failure `ψ`. -/
theorem clausesIT_unreachable_guarded_path {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g fails a : Term} {ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X) (hdef : Step.defineGuarded fails g a ∈ r.fresh)
    (hg : StepChain r b g)
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.imp (__eo_to_smt g) (.eq (__eo_to_smt fails) (__eo_to_smt a)) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq fails a)) rfl
  have ha : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (__eo_to_smt a, true) :=
    .eqT_L (.impT (.clause hd) (hg.uderives (.base (by simp)))) (.notE (v := false) (.base (by simp)))
  exact clausesIT_unreachable_of_uderives hX ha hp hb hf

/-- Symmetric variant of `clausesIT_unreachable_guarded_path` for `Step.defineGuardedR`. -/
theorem clausesIT_unreachable_guardedR_path {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g fails a : Term} {ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X) (hdef : Step.defineGuardedR fails g a ∈ r.fresh)
    (hg : StepChain r b g)
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.imp (__eo_to_smt g) (.eq (__eo_to_smt a) (__eo_to_smt fails)) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq a fails)) rfl
  have ha : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (__eo_to_smt a, true) :=
    .eqT_R (.impT (.clause hd) (hg.uderives (.base (by simp)))) (.notE (v := false) (.base (by simp)))
  exact clausesIT_unreachable_of_uderives hX ha hp hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined as `false`. -/
theorem clausesIT_unreachable_def_false {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hdef : Step.define fails (.Boolean false) ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.eq (__eo_to_smt fails) (.Boolean false) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    have hfalse : __eo_to_smt (Term.Boolean false) = .Boolean false := rfl
    simpa only [eo_to_smt_mkEq, hfalse] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkEq fails (.Boolean false)) rfl
  have hfls : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (.Boolean false, true) :=
    .eqT_L (.clause hd) (.notE (v := false) (.base (by simp)))
  have hu := unitFact_of_false hb hf hfls
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` directly when `(not fails)` is in `clausesOfIT`. -/
theorem clausesIT_unreachable_of_clause_not {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hnotC : SmtTerm.not (__eo_to_smt fails) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu := unitFact_of_derives hb hf (.clause hnotC) (.base (by simp))
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` directly when `(not fails)` is in `X`. -/
theorem clausesIT_unreachable_of_clause_not_X {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hX : SmtTerm.not (__eo_to_smt fails) ∈ X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_of_clause_not (mem_clausesOfIT_X hX) hb hf

/-- `clausesIT` covers `(=> b (not fails))` whenever `b` true and `(not fails)` false derive a
contradiction (in particular, when the blocker of a call with failing ground arguments clashes). -/
theorem clausesIT_unreachable_of_blocker_clash {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {x : SmtTerm}
    (ht : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (x, true))
    (hf' : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (x, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu := unitFact_of_derives hb hf ht hf'
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` whenever `b` derives `false` by unit propagation. -/
theorem clausesIT_unreachable_of_blocker_false {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hfls : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (.Boolean false, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu := unitFact_of_false hb hf hfls
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b (not fails))` whenever `b` derives some term `g` whose negation is in
`clausesOfIT` (such as a ground-argument failure clause). -/
theorem clausesIT_unreachable_of_blocker_not {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {g : SmtTerm}
    (hg : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (g, true))
    (hnotC : SmtTerm.not g ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_of_blocker_clash hg (.notE (v := true) (.clause hnotC)) hb hf

/-- `clausesIT` covers `(=> b (not fails))` whenever `b` derives some term `g` whose negation is in
`X`. -/
theorem clausesIT_unreachable_of_blocker_not_X {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {g : SmtTerm}
    (hg : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (g, true))
    (hX : SmtTerm.not g ∈ X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_of_blocker_not hg (mem_clausesOfIT_X hX) hb hf

/-- `clausesIT` covers `(=> b (not fails))` whenever the blocker `b` derives a disjunct `g` of a
query failure `ψ` (with `(not ψ) ∈ X`) along a `FailPath`. -/
theorem clausesIT_unreachable_of_blocker_failPath {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {g ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X)
    (hg : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] (g, true))
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ g)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_of_uderives hX hg hp hb hf

/-- Ground-argument call failure path: if a call's blocker `b` implies a failure literal `g` along
a `StepChain`, and `g` is a disjunct of a query failure `ψ` (with `(not ψ) ∈ X`) along a `FailPath`,
then `clausesIT` covers `(=> b (not fails))`. -/
theorem clausesIT_unreachable_ground_call {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g fails : Term} {ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ X) (hchain : StepChain r b g)
    (hp : FailPath (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.not (__eo_to_smt fails), false)] ψ (__eo_to_smt g))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_of_blocker_failPath hX (hchain.uderives (.base (by simp))) hp hb hf

/-- `clausesIT` covers `(=> b (not fails))` whenever `fails` itself is refuted by cases where `b`
holds, without needing `fails` to be an uninterpreted constant. -/
theorem clausesIT_unreachable_split_direct {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hf' : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)]
      (__eo_to_smt fails))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu : splitFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt b) (.not (__eo_to_smt fails))) = true := by
    simp only [splitFact, hb, hf, decide_true, Bool.true_and, refute_complete hf']
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.or_true, Bool.true_or]

end Inox.Rules.Coverage
