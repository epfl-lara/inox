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
# The `SameLambda` and `LambdaEquality` rules

A `SameLambda` rule states `(=> start (= lambda representative))`, and a `LambdaEquality` rule
states the equality of two lambdas under a blocker, from the equalities of their closures. The
intended clauses hold the equalities of all pairs of lambdas that a query names (`lamEqClauses`,
`Certify.lamEqX`): `lamEqClause n1 n2 ts` is `impAll gs (= code1 code2)`, the conclusion itself where
`gs` is empty and `(=> (and g1 (and g2 .. true)) (= code1 code2))` otherwise, where `gs` are the
guards of the two lambdas and the equalities of the pairs of `ts` that differ.

`clausesIT_of_premises` proves that `clausesIT` covers any fact `(=> b φ)` given such a clause of `X`
whose conclusion is `φ` and each of whose premises unit propagation derives where `b` holds
(`unitFact_imp`, which knows a conjunction true from its sides), and `clausesIT_of_conclusion` the
case without premises. With the clause of the two lambdas of the fact, these are the coverage of
`SameLambda` and `LambdaEquality`.

Named gaps:

* `lamEqClauses` holds the clause of the pair of lambdas of the fact, with the list of pairs whose
  equalities the closures of the fact state (`mem_lamEqClauses`, proposed to the file that defines
  them).
* Each premise of that clause is derived by unit propagation where `b` holds: the guards of the two
  lambdas, which their blockers define, and the equalities of the pairs, which are the premises of
  the fact or the equalities of the closures.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- `clausesIT` covers `(=> b φ)` given a clause `(=> (and g1 (and g2 .. true)) φ)` of `X` each of
whose premises unit propagation derives where `b` holds and `φ` is false. -/
theorem clausesIT_of_premises {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term} {gs : List SmtTerm}
    (hX : SmtTerm.imp (gs.foldr .and (.Boolean true)) (__eo_to_smt φ) ∈ X)
    (hgs : ∀ g ∈ gs, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt φ, false)] (g, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  have hu := unitFact_imp (mem_clausesOfIT_X hX) (UKnown.foldr_and hgs) hb hφ
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers `(=> b φ)` given the clause `φ` of `X`. -/
theorem clausesIT_of_conclusion {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term} (hX : __eo_to_smt φ ∈ X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b φ) = true := by
  have hu := unitFact_of_derives (C := Inox.Rules.clausesOfIT r Rf typed X) hb hφ
    (.clause (mem_clausesOfIT_X hX)) (.base (by simp))
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hu, Bool.true_or, Bool.or_true]

end Inox.Rules.Coverage
