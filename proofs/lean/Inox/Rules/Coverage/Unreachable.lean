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
(`FailPath`) or by any other propagation (`Refuted`), by cases (`splitFact`), and
`clausesIT_unreachable_split_blocker*` allow case-splitting on a disjunctive *blocker* `b = b1 ∨ b2`
(`refuteUnder` / `BlockerRefuted`). The gaps are then that `(not ψ)` is a clause of `X`, which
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
    simp only [splitFact, hb, hf, decide_true, Bool.true_and, refuteUnder_of_refuted hf']
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.or_true, Bool.true_or]

/-- A right-nested `false`-terminated disjunction is refuted when every disjunct is refuted. -/
theorem refuted_orAll {C : List SmtTerm} {S : List Lit} :
    ∀ {xs : List SmtTerm}, (∀ x ∈ xs, Refuted C S x) →
      Refuted C S (xs.foldr .or (.Boolean false))
  | [], _ => .fls
  | x :: _, h =>
    .or (h x List.mem_cons_self) (refuted_orAll fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A right-nested `false`-terminated disjunction of disjuncts along `FailPath`s of a query failure
`ψ` (with `(not ψ) ∈ C`) is refuted. -/
theorem refuted_of_or_failPaths {C : List SmtTerm} {S : List Lit} {ψ : SmtTerm}
    {xs : List SmtTerm} (hnf : SmtTerm.not ψ ∈ C)
    (hp : ∀ x ∈ xs, FailPath C S ψ x) :
    Refuted C S (xs.foldr .or (.Boolean false)) :=
  refuted_orAll fun x hx => refuted_of_failPath hnf (hp x hx)

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined as a binary disjunction
`(.or x y)` and both disjuncts are refuted by cases under `b`. -/
theorem clausesIT_unreachable_split_or {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails a : Term} {x y : SmtTerm}
    (hdef : Step.define fails a ∈ r.fresh) (ha : __eo_to_smt a = .or x y)
    (hx : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] x)
    (hy : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] y)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split hdef (by rw [ha]; exact .or hx hy) hb hf hc

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined as a right-nested
`false`-terminated disjunction whose disjuncts are each refuted under `b` (e.g. failing ground-arg
calls). -/
theorem clausesIT_unreachable_split_orAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails a : Term} {xs : List SmtTerm}
    (hdef : Step.define fails a ∈ r.fresh) (ha : __eo_to_smt a = xs.foldr .or (.Boolean false))
    (hxs : ∀ x ∈ xs, Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] x)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split hdef (by rw [ha]; exact refuted_orAll hxs) hb hf hc

/-- Direct variant of `clausesIT_unreachable_split_orAll` without needing a `Step.define`
wrapper or uninterpreted-constant witness. -/
theorem clausesIT_unreachable_split_orAll_direct {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term} {xs : List SmtTerm}
    (hf_eq : __eo_to_smt fails = xs.foldr .or (.Boolean false))
    (hxs : ∀ x ∈ xs, Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] x)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split_direct (by rw [hf_eq]; exact refuted_orAll hxs) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `fails` is defined as a disjunction of terms
each appearing along a `FailPath` of a query failure `ψ` with `(not ψ) ∈ X`. -/
theorem clausesIT_unreachable_split_orAll_failPath {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails a : Term} {ψ : SmtTerm} {xs : List SmtTerm}
    (hX : SmtTerm.not ψ ∈ X)
    (hdef : Step.define fails a ∈ r.fresh) (ha : __eo_to_smt a = xs.foldr .or (.Boolean false))
    (hp : ∀ x ∈ xs, FailPath (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] ψ x)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split hdef
    (by rw [ha]; exact refuted_of_or_failPaths (mem_clausesOfIT_X hX) hp) hb hf hc

/-- `splitFact` unrolls two distinct defining equations `(= f mid)` and `(= mid a)` of `C` to
refute `f` when `a` is refuted by cases under `b`. -/
theorem splitFact_of_def2 {C : List SmtTerm} {b f mid a : SmtTerm}
    (hdef1 : SmtTerm.eq f mid ∈ C) (hdef2 : SmtTerm.eq mid a ∈ C) (hne : f ≠ mid)
    (ha : Refuted C [(b, true)] a) (hb : __smtx_typeof b = .Bool)
    (hf : __smtx_typeof f = .Bool)
    (hfo : ∀ x y, f ≠ .or x y) (hfa : ∀ x y, f ≠ .and x y) (hff : f ≠ .Boolean false)
    (hmo : ∀ x y, mid ≠ .or x y) (hma : ∀ x y, mid ≠ .and x y) (hmf : mid ≠ .Boolean false) :
    splitFact C (.imp b (.not f)) = true := by
  have hlen2 : 2 ≤ C.length := by
    have hneq : SmtTerm.eq f mid ≠ .eq mid a := fun h => by
      injection h with h1 _
      exact hne h1
    cases C with
    | nil => cases hdef1
    | cons c cs =>
      simp only [List.length_cons]
      rcases List.mem_cons.mp hdef1 with rfl | h1
      · rcases List.mem_cons.mp hdef2 with h2 | h2
        · exact absurd h2.symm hneq
        · have := List.length_pos_of_mem h2; omega
      · have := List.length_pos_of_mem h1; omega
  obtain ⟨k, hk⟩ : ∃ k, C.length = k + 2 := ⟨C.length - 2, by omega⟩
  have hmid : refute C [(b, true)] (k + 1) mid = true := by
    have hany2 : (C.any fun c => match c with
        | .eq p a' => decide (p = mid) && refute C [(b, true)] k a'
        | _ => false) = true :=
      List.any_eq_true.mpr ⟨_, hdef2, by simp [refute_complete ha]⟩
    simp only [refute]
    cases mid with
    | Boolean v =>
      cases v
      · exact absurd rfl hmf
      · simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hany2
    | or x y => exact absurd rfl (hmo x y)
    | and x y => exact absurd rfl (hma x y)
    | _ => simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hany2
  have hany1 : (C.any fun c => match c with
      | .eq p a' => decide (p = f) && refute C [(b, true)] (k + 1) a'
      | _ => false) = true :=
    List.any_eq_true.mpr ⟨_, hdef1, by simp [hmid]⟩
  have hrf : refute C [(b, true)] C.length f = true := by
    rw [hk]
    simp only [refute]
    cases f with
    | Boolean v =>
      cases v
      · exact absurd rfl hff
      · simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hany1
    | or x y => exact absurd rfl (hfo x y)
    | and x y => exact absurd rfl (hfa x y)
    | _ => simp only [refuteWith]; rw [Bool.or_eq_true]; exact Or.inr hany1
  simp only [splitFact, hb, hf, decide_true, Bool.true_and, refuteUnder_of_refute hrf]

/-- `clausesIT` covers `(=> b (not fails))` across a two-step `Step.define` chain
`fails = mid = a` where `fails` and `mid` are distinct uninterpreted constants and `a` is refuted
by cases under `b`. -/
theorem clausesIT_unreachable_split_def2 {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails mid a : Term}
    (hdef1 : Step.define fails mid ∈ r.fresh) (hdef2 : Step.define mid a ∈ r.fresh)
    (hne : __eo_to_smt fails ≠ __eo_to_smt mid)
    (ha : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(__eo_to_smt b, true)] (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc1 : ∃ s T, __eo_to_smt fails = .UConst s T)
    (hc2 : ∃ s T, __eo_to_smt mid = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd1 : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt mid) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef1
        (φ := Inox.Extend.mkEq fails mid) rfl
  have hd2 : SmtTerm.eq (__eo_to_smt mid) (__eo_to_smt a) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef2
        (φ := Inox.Extend.mkEq mid a) rfl
  obtain ⟨s1, T1, hcs1⟩ := hc1
  obtain ⟨s2, T2, hcs2⟩ := hc2
  have hu := splitFact_of_def2 hd1 hd2 hne ha hb hf
    (by intro x y; rw [hcs1]; simp) (by intro x y; rw [hcs1]; simp) (by rw [hcs1]; simp)
    (by intro x y; rw [hcs2]; simp) (by intro x y; rw [hcs2]; simp) (by rw [hcs2]; simp)
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.or_true, Bool.true_or]

/-! ## Case-splitting on disjunctive blockers (`refuteUnder` / `BlockerRefuted`) -/

/-- A right-nested `false`-terminated disjunctive blocker is refuted when every branch refutes `f`. -/
theorem blockerRefuted_orAll {C : List SmtTerm} {S : List Lit} {f : SmtTerm} :
    ∀ {bs : List SmtTerm}, (∀ b ∈ bs, BlockerRefuted C S f b) →
      BlockerRefuted C S f (bs.foldr .or (.Boolean false))
  | [], _ => .fls
  | b :: _, h =>
    .or (h b List.mem_cons_self)
      (blockerRefuted_orAll fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- `clausesIT` covers `(=> b (not fails))` whenever `BlockerRefuted` refutes `fails` under every
disjunctive branch of `b`. -/
theorem clausesIT_unreachable_split_blocker {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hb_ref : BlockerRefuted (Inox.Rules.clausesOfIT r Rf typed X) []
      (__eo_to_smt fails) (__eo_to_smt b))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu := splitFact_of_blocker hb_ref hb hf
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.or_true, Bool.true_or]

/-- `clausesIT` covers `(=> false (not fails))` directly via `splitFact`. -/
theorem clausesIT_unreachable_split_blocker_false {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hbf : __eo_to_smt b = .Boolean false)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split_blocker (by rw [hbf]; exact .fls) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `b` is a binary disjunction `b1 ∨ b2` and
`fails` is refuted under each branch independently. -/
theorem clausesIT_unreachable_split_blocker_or {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails : Term} {b1 b2 : SmtTerm}
    (hbor : __eo_to_smt b = .or b1 b2)
    (h1 : BlockerRefuted (Inox.Rules.clausesOfIT r Rf typed X) [] (__eo_to_smt fails) b1)
    (h2 : BlockerRefuted (Inox.Rules.clausesOfIT r Rf typed X) [] (__eo_to_smt fails) b2)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split_blocker (by rw [hbor]; exact .or h1 h2) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `b` is a right-nested `false`-terminated
disjunction `bs.foldr .or (.Boolean false)` and `fails` is refuted under each branch `b' ∈ bs`. -/
theorem clausesIT_unreachable_split_blocker_orAll {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails : Term} {bs : List SmtTerm}
    (hbor : __eo_to_smt b = bs.foldr .or (.Boolean false))
    (hbs : ∀ b' ∈ bs,
      BlockerRefuted (Inox.Rules.clausesOfIT r Rf typed X) [] (__eo_to_smt fails) b')
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt fails) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split_blocker (by rw [hbor]; exact blockerRefuted_orAll hbs) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `b` is a binary disjunction `b1 ∨ b2`, `fails`
(a constant) is defined by `Step.define fails a ∈ r.fresh`, and `a` is refuted by cases under `b1`
and under `b2` separately. -/
theorem clausesIT_unreachable_split_def_blocker_or {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails a : Term} {b1 b2 : SmtTerm}
    (hdef : Step.define fails a ∈ r.fresh)
    (hbor : __eo_to_smt b = .or b1 b2)
    (h1 : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(b1, true)] (__eo_to_smt a))
    (h2 : Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(b2, true)] (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt a) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkEq fails a) rfl
  obtain ⟨s, T, hcs⟩ := hc
  have hfo : ∀ x y, __eo_to_smt fails ≠ .or x y := by intro x y; rw [hcs]; simp
  have hfa : ∀ x y, __eo_to_smt fails ≠ .and x y := by intro x y; rw [hcs]; simp
  have hff : __eo_to_smt fails ≠ .Boolean false := by rw [hcs]; simp
  exact clausesIT_unreachable_split_blocker_or hbor
    (.direct (refute_of_def hd h1 hfo hfa hff))
    (.direct (refute_of_def hd h2 hfo hfa hff)) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `b` is a right-nested `false`-terminated
disjunction `bs.foldr .or (.Boolean false)`, `fails` (a constant) is defined by
`Step.define fails a ∈ r.fresh`, and `a` is refuted by cases under every `b' ∈ bs`. -/
theorem clausesIT_unreachable_split_def_blocker_orAll {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails a : Term} {bs : List SmtTerm}
    (hdef : Step.define fails a ∈ r.fresh)
    (hbor : __eo_to_smt b = bs.foldr .or (.Boolean false))
    (hbs : ∀ b' ∈ bs,
      Refuted (Inox.Rules.clausesOfIT r Rf typed X) [(b', true)] (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hd : SmtTerm.eq (__eo_to_smt fails) (__eo_to_smt a) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkEq] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkEq fails a) rfl
  obtain ⟨s, T, hcs⟩ := hc
  have hfo : ∀ x y, __eo_to_smt fails ≠ .or x y := by intro x y; rw [hcs]; simp
  have hfa : ∀ x y, __eo_to_smt fails ≠ .and x y := by intro x y; rw [hcs]; simp
  have hff : __eo_to_smt fails ≠ .Boolean false := by rw [hcs]; simp
  exact clausesIT_unreachable_split_blocker_orAll hbor
    (fun b' hb' => .direct (refute_of_def hd (hbs b' hb') hfo hfa hff)) hb hf

/-- `clausesIT` covers `(=> b (not fails))` where `b` is a right-nested `false`-terminated
disjunction `bs.foldr .or (.Boolean false)`, `fails` (a constant) is defined by
`Step.define fails a ∈ r.fresh`, and under each branch `b' ∈ bs`, `a` lies on a `FailPath` of a
query failure `ψ` with `(not ψ) ∈ X`. -/
theorem clausesIT_unreachable_split_def_blocker_failPath {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {b fails a : Term} {ψ : SmtTerm} {bs : List SmtTerm}
    (hX : SmtTerm.not ψ ∈ X)
    (hdef : Step.define fails a ∈ r.fresh)
    (hbor : __eo_to_smt b = bs.foldr .or (.Boolean false))
    (hbs : ∀ b' ∈ bs,
      FailPath (Inox.Rules.clausesOfIT r Rf typed X) [(b', true)] ψ (__eo_to_smt a))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hf : __smtx_typeof (__eo_to_smt fails) = .Bool)
    (hc : ∃ s T, __eo_to_smt fails = .UConst s T) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_unreachable_split_def_blocker_orAll hdef hbor
    (fun b' hb' => refuted_of_failPath (mem_clausesOfIT_X hX) (hbs b' hb')) hb hf hc

end Inox.Rules.Coverage
