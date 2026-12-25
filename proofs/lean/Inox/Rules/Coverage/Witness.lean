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
# The `Witness` and `Unreachable` rules

A `Witness` rule of two functions `f1` and `f2` under the blocker `g` introduces its start by a
`Define` rule, `start = (and g (and (not (= f1 f2)) true))`, and states that, where it holds, the
functions differ at the witness arguments: `(=> start differ)`, or, where extensional equality
observes failures, `(=> start (or (not (= e1 e2)) (and (not e1) (not e2) differ)))`, where `e1`
and `e2` are the failures of the applications, which steps define, and `differ` is defined under
`start` (`Templates.instantiateWitness`). An `Unreachable` rule under a blocker `b` states that a
failure literal is false there, `(=> b (not fails))`, where `fails` is the failure of a call or of an
application, which a step defines.

Both are covered once a clause of the intended model, a clause of `X`, gives the conclusion with the
definitions of the steps in place, under a premise that a chain of steps makes true
(`clausesIT_of_clause`): for a witness, the clause of `witClausesV` of `f1` and `f2`, under
`(not (= f1 f2))`, which the `Define` of the start makes true (`clausesIT_witness`); for a failure,
the clause of `noFailClauses` of the expression whose call fails.

Named gaps:

* `GapClause X k ψ`: `X` has the clause `(=> k ψ)`, where `ψ` is the conclusion of the fact with
  the definitions in place (`substBindings`). For witnesses, this is the completeness of
  `witClausesV`: the compared functions are variables of the query, and their clause is the one
  that Inox's witness states once the failures of the applications are those of the variables.
  The certificates where the functions are counterexamples of a quantifier
  (`none-no-intensional-counterexamples`) have no such clause.
* `GapSubstOk g φ`: the definitions that hold where `g` does are some, and `φ` has no binder once
  they are in place.
* The blocker and the conclusion, also with the definitions in place, are Boolean terms.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- The conclusion `φ` of a fact under the blocker `g`, with the definitions that hold where `g`
does in place. -/
def substituted (fresh : List Step) (g φ : Term) : SmtTerm :=
  substN (substBindings fresh g) ((substBindings fresh g).length + 1) (__eo_to_smt φ)

/-- `X` has the clause `(=> k ψ)`. -/
def GapClause (X : List SmtTerm) (k ψ : SmtTerm) : Prop := SmtTerm.imp k ψ ∈ X

/-- The definitions that hold where `g` does are some, and `φ` has no binder once they are in
place. -/
def GapSubstOk (fresh : List Step) (g φ : Term) : Prop :=
  substBindings fresh g ≠ [] ∧
    substNB (substBindings fresh g) ((substBindings fresh g).length + 1) (__eo_to_smt φ) = true

theorem mem_clausesOfIT_X {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c : SmtTerm} (h : c ∈ X) : c ∈ Inox.Rules.clausesOfIT r Rf typed X := by
  unfold Inox.Rules.clausesOfIT
  exact List.mem_append_right _ h

/-- `clausesIT` covers a fact `(=> g φ)` once a chain of the clauses of `clausesOfIT` makes the
conclusion true under `g` with the definitions of the steps in place. -/
theorem clausesIT_of_chain {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g φ : Term} (hs : GapSubstOk r.fresh g φ)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh g φ) = .Bool)
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt g) (substituted r.fresh g φ)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g φ) = true := by
  have hh : hornFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt g) (substituted r.fresh g φ)) = true := by
    have hm := saturate_complete h
    simp [hornFact, hg, hφ', hm]
  have hsub : hornSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) (Inox.Extend.mkImp g φ) =
      true := by
    have hne : (substBindings r.fresh g).isEmpty = false := by
      cases h' : substBindings r.fresh g with
      | nil => exact absurd h' hs.1
      | cons _ _ => rfl
    simp only [Inox.Extend.mkImp, hornSubst, hne, Bool.not_false, hφ, decide_true, hs.2,
      Bool.true_and]
    exact hh
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hsub])

/-- `clausesIT` covers a fact `(=> g φ)` when `X` has a clause `(=> k ψ)`, where `ψ` is `φ` with the
definitions in place, and a chain of steps makes `k` true under `g`. -/
theorem clausesIT_of_clause {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g k φ : Term} (hk : StepChain r g k)
    (hX : GapClause X (__eo_to_smt k) (substituted r.fresh g φ)) (hs : GapSubstOk r.fresh g φ)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh g φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g φ) = true :=
  clausesIT_of_chain hs hg hφ hφ'
    (.clause (mem_clausesOfIT_X hX) (.imp .self (hk.derives (Rf := Rf) (typed := typed) (X := X))))

/-- The start of a witness: where the blocker `g` holds and the functions `f1` and `f2` differ. -/
def witnessStart (g f1 f2 : Term) : Term :=
  Inox.Extend.mkAnd g (Inox.Extend.mkAnd (.Apply (.UOp .not) (Inox.Extend.mkEq f1 f2))
    (.Boolean true))

/-- `clausesIT` covers the fact `(=> start φ)` of every `Witness` rule whose start a `Define` step
introduces as `witnessStart g f1 f2`, given the clause of `X` of the two functions. -/
theorem clausesIT_witness {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {start g f1 f2 φ : Term}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hX : GapClause X (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) (substituted r.fresh start φ))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  -- the `Define` of the start makes `(not (= f1 f2))` true where the start holds
  have hk : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) :=
    .clause (mem_clausesOfIT_one hdef (φ := Inox.Extend.mkEq start (witnessStart g f1 f2)) rfl)
      (.eqL (.andR (.andL .self)) .refl)
  exact clausesIT_of_chain hs hg hφ hφ' (.clause (mem_clausesOfIT_X hX) (.imp .self hk))

end Inox.Rules.Coverage
