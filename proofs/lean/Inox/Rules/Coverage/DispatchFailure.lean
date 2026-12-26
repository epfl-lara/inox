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
# The `DispatchFailure` rule

Where the application `app` is dispatched to a lambda under the enabler `e`, Inox states that the
application fails, `fa`, exactly where the body of the lambda does, `fb`
(`LambdaTemplates.instantiateApp`): a `DispatchFailure` rule states `(=> e (= fa fb))`.

`clausesIT_dispatchFailure` proves that `clausesIT` covers it wherever the intended clauses `X` hold
the equation of the two failures, with the definitions of the steps in place, under a blocker `k`
that a chain of steps reaches from `e`: the clauses of the failures of the applications of codes
(`codeFailClauses`, from `lamCode_fails`) are such clauses. `clausesIT_dispatchFailure_same` proves
that it is covered with no clause at all where both failures are one term once the definitions of
the steps are in place.

The gap is `GapClause X k (substituted r.fresh e (= fa fb))`: that `codeFailClauses` gives the
equation of the failure of the application with the failure of the body of its lambda under a
blocker that `e` reaches.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- `clausesIT` covers `(=> e (= fa fb))` given a clause of `X` that equates the two failures, with the
definitions of the steps in place, under a blocker `k` that the steps reach from `e`. -/
theorem clausesIT_dispatchFailure {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {e k fa fb : Term} (hk : StepChain r e k)
    (hX : GapClause X (__eo_to_smt k) (substituted r.fresh e (Inox.Extend.mkEq fa fb)))
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_clause hk hX hs he hφ hφ'

/-- `clausesIT` covers `(=> e (= f f))` for any Boolean failure `f`. -/
theorem clausesIT_dispatchFailure_same {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {e f : Term}
    (he : __smtx_typeof (__eo_to_smt e) = .Bool) (hf : __smtx_typeof (__eo_to_smt f) = .Bool)
    (hff : __smtx_typeof (SmtTerm.eq (__eo_to_smt f) (__eo_to_smt f)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq f f)) = true := by
  have hh := hornFact_refl (C := Inox.Rules.clausesOfIT r Rf typed X) he hf hff
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  rw [hh]
  simp

end Inox.Rules.Coverage
