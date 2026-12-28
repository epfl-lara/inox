/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Dispatched` rule

An application under the blocker `b` is dispatched to the lambdas that it may be, through an open
disjunction whose `rest` the blocker enables (`LambdaTemplates.instantiateApp`): a `Dispatched` rule
states `(=> (not rest) (not b))`, that the application is not reached where none of its lambdas is
dispatched. `clausesIT_dispatched` proves that `clausesIT` covers it wherever a clause `(=> b rest)`
enables `rest`, as an `Enables` step of `rest` with the blocker `b` does
(`clausesIT_dispatched_step`), by unit propagation (`Coverage.unitFact_enables`).

This module also covers the case where `b` implies another blocker `b'` that enables `rest`:
`clausesIT_dispatched_of_uderives`, `clausesIT_dispatched_chain`,
`clausesIT_dispatched_of_clause_chain`, `clausesIT_dispatched_of_imp`,
`clausesIT_dispatched_of_enables_trans`, `clausesIT_dispatched_of_define`,
`clausesIT_dispatched_of_define_symm`, `clausesIT_dispatched_andL`, `clausesIT_dispatched_andR`,
and `clausesIT_dispatched_of_fact`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- `clausesIT` covers `(=> (not rest) (not b))` where a clause of `clausesOfIT` enables `rest` under
`b`. -/
theorem clausesIT_dispatched {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b rest : Term}
    (h : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt rest) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true := by
  have hu := unitFact_enables h hr hb
  have he : __eo_to_smt (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) =
      .imp (.not (__eo_to_smt rest)) (.not (__eo_to_smt b)) := rfl
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, he, hu])

/-- `clausesIT` covers `(=> (not rest) (not b))` where an `Enables` step of `rest` has the blocker
`b`. -/
theorem clausesIT_dispatched_step {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b rest : Term} {bs : List Term}
    (hs : Step.enables rest bs ∈ r.fresh) (hb : b ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb' : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched (mem_clausesOfIT (φ := Inox.Extend.mkImp b rest) hs
    (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)) hr hb'

/-- `clausesIT` covers `(=> (not rest) (not b))` whenever a clause `(=> b' rest)` is in
`clausesOfIT` and unit propagation derives `b'` from `b` true and `rest` false. -/
theorem clausesIT_dispatched_of_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term}
    (h : SmtTerm.imp (__eo_to_smt b') (__eo_to_smt rest) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (himp : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(.not (__eo_to_smt rest), true), (.not (__eo_to_smt b), false)] (__eo_to_smt b', true))
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true := by
  have hrestF : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(.not (__eo_to_smt rest), true), (.not (__eo_to_smt b), false)] (__eo_to_smt rest, false) :=
    .notE (v := true) (.base (by simp))
  have hu := unitFact_of_derives hr hb (.impT (.clause h) himp) hrestF
  have he : __eo_to_smt (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) =
      .imp (.not (__eo_to_smt rest)) (.not (__eo_to_smt b)) := rfl
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, he, hu])

/-- `clausesIT` covers `(=> (not rest) (not b))` whenever a clause `(=> b' rest)` is in
`clausesOfIT` and `b` implies `b'` along a `StepChain`. -/
theorem clausesIT_dispatched_of_clause_chain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term}
    (h : SmtTerm.imp (__eo_to_smt b') (__eo_to_smt rest) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hchain : StepChain r b b')
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_of_uderives h
    (hchain.uderives (.notE (v := false) (.base (by simp)))) hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` whenever `b` implies some blocker `b'` along a
`StepChain` and an `Enables` step of `rest` has `b'` as a blocker. -/
theorem clausesIT_dispatched_chain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term} {bs : List Term}
    (hs : Step.enables rest bs ∈ r.fresh) (hb' : b' ∈ bs) (hchain : StepChain r b b')
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_of_clause_chain
    (mem_clausesOfIT (φ := Inox.Extend.mkImp b' rest) hs
      (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨b', hb', rfl⟩))
    hchain hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` when `(=> b b')` and `(=> b' rest)` are in
`clausesOfIT`. -/
theorem clausesIT_dispatched_of_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term}
    (h1 : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt b') ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (h2 : SmtTerm.imp (__eo_to_smt b') (__eo_to_smt rest) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_of_uderives h2 (.impT (.clause h1) (.notE (v := false) (.base (by simp))))
    hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` across two transitive `Enables` steps. -/
theorem clausesIT_dispatched_of_enables_trans {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term} {bs bs' : List Term}
    (h1 : Step.enables b' bs' ∈ r.fresh) (hb1 : b ∈ bs')
    (h2 : Step.enables rest bs ∈ r.fresh) (hb2 : b' ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_chain h2 hb2 (.enables_self h1 hb1) hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` when `b` is defined as `b'` and `b'` enables
`rest`. -/
theorem clausesIT_dispatched_of_define {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term} {bs : List Term}
    (hdef : Step.define b b' ∈ r.fresh)
    (hs : Step.enables rest bs ∈ r.fresh) (hb' : b' ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_chain hs hb' (.defineR_self hdef) hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` when `b'` is defined as `b` and `b'` enables
`rest`. -/
theorem clausesIT_dispatched_of_define_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term} {bs : List Term}
    (hdef : Step.define b' b ∈ r.fresh)
    (hs : Step.enables rest bs ∈ r.fresh) (hb' : b' ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_chain hs hb' (.define_self hdef) hr hb

/-- `clausesIT` covers `(=> (not rest) (not (and b1 b2)))` when `b1` enables `rest`. -/
theorem clausesIT_dispatched_andL {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b1 b2 rest : Term} {bs : List Term}
    (hs : Step.enables rest bs ∈ r.fresh) (hb1 : b1 ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt (Inox.Extend.mkAnd b1 b2))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest)
        (.Apply (.UOp .not) (Inox.Extend.mkAnd b1 b2))) = true :=
  clausesIT_dispatched_chain hs hb1 (.andL .refl) hr hb

/-- `clausesIT` covers `(=> (not rest) (not (and b1 b2)))` when `b2` enables `rest`. -/
theorem clausesIT_dispatched_andR {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b1 b2 rest : Term} {bs : List Term}
    (hs : Step.enables rest bs ∈ r.fresh) (hb2 : b2 ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt (Inox.Extend.mkAnd b1 b2))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest)
        (.Apply (.UOp .not) (Inox.Extend.mkAnd b1 b2))) = true :=
  clausesIT_dispatched_chain hs hb2 (.andR .refl) hr hb

/-- `clausesIT` covers `(=> (not rest) (not b))` when a `Step.fact (=> b b')` step implies a
blocker `b'` of `rest`. -/
theorem clausesIT_dispatched_of_fact {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' rest : Term} {bs : List Term}
    (hf : Step.fact (Inox.Extend.mkImp b b') ∈ r.fresh)
    (hs : Step.enables rest bs ∈ r.fresh) (hb' : b' ∈ bs)
    (hr : __smtx_typeof (SmtTerm.not (__eo_to_smt rest)) = .Bool)
    (hb : __smtx_typeof (SmtTerm.not (__eo_to_smt b)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp (.Apply (.UOp .not) rest) (.Apply (.UOp .not) b)) = true :=
  clausesIT_dispatched_chain hs hb' (.fact_self hf) hr hb

end Inox.Rules.Coverage
