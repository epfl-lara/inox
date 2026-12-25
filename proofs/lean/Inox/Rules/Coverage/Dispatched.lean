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

The gap is that the step enables `rest` under the blocker of the application itself, which is how
`instantiateApp` registers it (`registerAppBlocker`); a blocker that only implies it is not covered
by this theorem.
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

end Inox.Rules.Coverage
