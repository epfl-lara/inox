/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Witness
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

end Inox.Rules.Coverage
