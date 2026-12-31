/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Chains
public import Inox.Rules.Coverage.Unreachable
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The premise of the `Unreachable` facts

An `Unreachable` fact `(=> b (not fails))` says that the failure `fails` of a template that is no
body of a function or lambda doesn't hold where `b` does. Inox states it for the templates of
formulas, which a solution evaluates without failing: the query and the typings of free variables
(`InstanceOf.Expression`), the instances of counterexamples, whose value is `false`, and the typing
and quotient formulas of `TypeTemplates` and `QuotientTemplates`; and for a call whose ground
arguments fail to evaluate, whose blocker evaluation never reaches.

`FailChained sts N b fails` is its premise, once for all of them and for terms of any type: unit
propagation over the clauses of the steps `sts` and the no-failure clauses `N` makes a term both
true and false where `b` is true and `fails` true. The no-failure clauses are those that the
intended model holds, of `X`: for the query, `noFailClauses` (each `(not ψ)` where `ψ` is the term
`failO` of where an expression of the query fails), and for the calls and the code that give values,
`callNoFailClauses` and `codeNoFailClauses`, all of which `intendedX` has.

* `clausesIT_unreachable_of_failChained`: `clausesIT` accepts the fact wherever `FailChained` holds,
  with steps of `r.fresh` and no-failure clauses of `X`.
* The premises of the theorems of `Unreachable.lean` that unit propagation shows are cases of it:
  `failChained_path` (`clausesIT_unreachable_path`), `failChained_of_uderives`
  (`clausesIT_unreachable_of_uderives`), `failChained_of_clause_not` (`_of_clause_not_X`), and
  `failChained_of_blocker_not` (`_of_blocker_not_X`).

What `FailChained` doesn't cover: `clausesIT_unreachable` puts the definitions of the steps in place
in `fails` (`GapFailLink`), which may rewrite inside terms that are no Booleans, and the `_split`
theorems refute a failure by cases. Both say more than unit propagation does. The link that
remains for every source is that the failure that Inox builds for the template is the failure of
what it encodes: for the query, that `fails` and the definitions of the steps give `failO` of an
expression of the query (`GapFailLink`), with the failures `te.call` of the calls that the
certificate names.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The premise of an `Unreachable` fact `(=> b (not fails))`: unit propagation over the clauses
of the steps `sts` and the no-failure clauses `N` refutes `b` true and `fails` true. -/
def FailChained (sts : List Step) (N : List SmtTerm) (b fails : Term) : Prop :=
  Chained (stepClauses sts ++ N) b (.Apply (.UOp .not) fails)

/-- More steps and more no-failure clauses keep a fact chained. -/
theorem FailChained.mono {sts sts' : List Step} {N N' : List SmtTerm} {b fails : Term}
    (hs : sts ⊆ sts') (hN : N ⊆ N') (h : FailChained sts N b fails) :
    FailChained sts' N' b fails := by
  refine Chained.mono (fun c hc => ?_) h
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hc
    obtain ⟨st, hst, hφ⟩ := List.mem_flatMap.mp hφ
    exact List.mem_append_left _ (List.mem_map.mpr ⟨φ, List.mem_flatMap.mpr ⟨st, hs hst, hφ⟩, rfl⟩)
  · exact List.mem_append_right _ (hN hc)

/-- **`clausesIT` accepts an `Unreachable` fact under its premise**, of steps of `r.fresh` and
no-failure clauses of `X`. -/
theorem clausesIT_unreachable_of_failChained {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {sts : List Step} {N : List SmtTerm} {b fails : Term}
    (hsts : ∀ st ∈ sts, st ∈ r.fresh) (hN : N ⊆ X) (h : FailChained sts N b fails)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt (Term.Apply (.UOp .not) fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b (.Apply (.UOp .not) fails)) = true :=
  clausesIT_of_chained (fun _ hc => (List.mem_append.mp hc).elim (stepClauses_subset hsts ·)
    fun hc => mem_clausesOfIT_X (hN hc)) h hb hf

theorem mem_stepClauses_define {sts : List Step} {c a : Term} (h : Step.define c a ∈ sts) :
    SmtTerm.eq (__eo_to_smt c) (__eo_to_smt a) ∈ stepClauses sts :=
  List.mem_map.mpr ⟨Inox.Extend.mkEq c a, List.mem_flatMap.mpr ⟨_, h, List.mem_singleton_self _⟩, rfl⟩

/-- The premise of `clausesIT_unreachable_path`: `fails` is defined as `a`, a disjunct of the
failure `ψ` of a no-failure clause `(not ψ)`, along a path that holds where `b` does. -/
theorem failChained_path {sts : List Step} {N : List SmtTerm} {b fails a : Term} {ψ : SmtTerm}
    (hX : SmtTerm.not ψ ∈ N) (hdef : Step.define fails a ∈ sts)
    (hp : FailPath (stepClauses sts ++ N) (S0 b (.Apply (.UOp .not) fails)) ψ (__eo_to_smt a)) :
    FailChained sts N b fails :=
  chained_unreachable_path (List.mem_append_right _ hX)
    (List.mem_append_left _ (mem_stepClauses_define hdef)) hp

/-- The premise of `clausesIT_unreachable_of_uderives`: unit propagation derives a disjunct `a`
of the failure `ψ` of a no-failure clause. -/
theorem failChained_of_uderives {sts : List Step} {N : List SmtTerm} {b fails : Term}
    {a ψ : SmtTerm} (hX : SmtTerm.not ψ ∈ N)
    (ha : UDerives (stepClauses sts ++ N) (S0 b (.Apply (.UOp .not) fails)) (a, true))
    (hp : FailPath (stepClauses sts ++ N) (S0 b (.Apply (.UOp .not) fails)) ψ a) :
    FailChained sts N b fails :=
  chained_unreachable_of_uderives (List.mem_append_right _ hX) ha hp

/-- The premise of `clausesIT_unreachable_of_clause_not_X`: `(not fails)` is a no-failure
clause. -/
theorem failChained_of_clause_not {sts : List Step} {N : List SmtTerm} {b fails : Term}
    (hX : SmtTerm.not (__eo_to_smt fails) ∈ N) : FailChained sts N b fails :=
  chained_unreachable_of_clause_not (List.mem_append_right _ hX)

/-- The premise of `clausesIT_unreachable_of_blocker_not_X`: `b` derives a term `g` whose
negation is a no-failure clause, so that `b` doesn't hold. -/
theorem failChained_of_blocker_not {sts : List Step} {N : List SmtTerm} {b fails : Term}
    {g : SmtTerm} (hX : SmtTerm.not g ∈ N)
    (hg : UDerives (stepClauses sts ++ N) (S0 b (.Apply (.UOp .not) fails)) (g, true)) :
    FailChained sts N b fails :=
  chained_of_uderives hg (.notE (v := true) (.clause (List.mem_append_right _ hX)))

end Inox.Rules.Coverage
