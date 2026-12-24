/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# `coveredITX`, reading the certificate once

`coveredITX r Rf typed X t` asks of a fact `t` whether the lemmas cover it, and computes
along the way what depends only on the certificate: the facts of the sources, the paths of the
steps (`pathsI`), the clauses of `clausesOfIT`, which ask `baseCovIT` of every fact, and what the
entailment computes from them. A check that asks it of every fact computes these once per fact,
so that it costs the square of the number of facts, each time with the paths computed again.

`coverITX` computes them once, the clauses only when a fact needs them (`Thunk`),
and `CoverIT.covers` asks of a fact what `coveredITX` does (`coverITX_covers`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- What `coveredITX` reads from the certificate alone. -/
structure CoverIT where
  /-- the facts of the sources -/
  src : List Term
  /-- `reachedIT` -/
  reached : Term → Bool
  /-- `enablesI` -/
  enables : Term → Bool
  /-- `queryIT` -/
  query : Term → Bool
  /-- what the entailment computes from the clauses of `clausesOfIT` -/
  clauses : Thunk EntailCache
  /-- the clauses of `clausesOfIT`, along which `Coverage.hornFact` follows chains -/
  chains : Thunk (List SmtTerm)
  /-- the definitions of the constants of the paths -/
  defs : List (SmtTerm × SmtTerm)

/-- `coveredITX`, given what it reads from the certificate. -/
def CoverIT.covers (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        (c.clauses.get.entailedBy (__eo_to_smt t) ||
          (guardedSubstC r.fresh c.clauses.get t ||
            (typedFn r.fresh c.defs r.baseLits (guardedSubstC r.fresh c.clauses.get) t ||
              (plainSubstC r.fresh c.clauses.get t ||
                (Coverage.hornFact c.chains.get (__eo_to_smt t) ||
                  (Coverage.hornSubst r.fresh c.chains.get t ||
                    Coverage.unitFact c.chains.get (__eo_to_smt t))))))))))

/-- What `CoverIT.covers` asks first: all but the chains of clauses and the unit propagation. -/
def CoverIT.coversFirst (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        (c.clauses.get.entailedBy (__eo_to_smt t) ||
          (guardedSubstC r.fresh c.clauses.get t ||
            (typedFn r.fresh c.defs r.baseLits (guardedSubstC r.fresh c.clauses.get) t ||
              plainSubstC r.fresh c.clauses.get t))))))

/-- What `CoverIT.covers` asks last: the chains of clauses and the unit propagation, which read all
the clauses again for each fact. -/
def CoverIT.coversChain (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  Coverage.hornFact c.chains.get (__eo_to_smt t) ||
    (Coverage.hornSubst r.fresh c.chains.get t || Coverage.unitFact c.chains.get (__eo_to_smt t))

theorem CoverIT.covers_eq (c : CoverIT) (r : TermSteps) (t : Term) :
    c.covers r t = (c.coversFirst r t || c.coversChain r t) := by
  simp only [covers, coversFirst, coversChain, Bool.or_assoc]

/-- What `coveredITX r Rf typed X` reads from the certificate. -/
def coverITX (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) : CoverIT :=
  let src := Sources.sourceFacts r
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let r0 := fun φ => p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ ||
    (Rf.isEmpty && p.bodyInst D S J φ) || (Rf.isEmpty && p.bodyInst2 D S J φ)
  let subR := (substituted r).filter fun q => r0 q.2
  let reached := fun t => r0 (__eo_to_smt t) || subR.any (fun q => decide (q.1 = t))
  let ep := pathsOf r
  let sc := startCands r
  let tg := semTargets r
  let enables := fun t => cyclicFactP r ep sc tg t
  let qs := queryEv r
  let Qs := Inox.Instantiate.quantifiers r.query
  let iq := fun t => p.instQuery D S Γ qs Qs Rf typed t ||
    typed && p.orFailQuery D S Γ qs Qs (((funEqs r).filter fun e => e.refs.isEmpty).map fun e => (sigOf e, bodyOf e))
      ((extend r.base r.fresh).map __eo_to_smt) t
  let subQ := (substitutedE r ++ foldedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && iq q.2.2
  let query := fun t => iq t ||
    subQ.any (fun q => decide (q.1 = t)) || p.assumedQuery D S Γ qs Rf.isEmpty (__eo_to_smt t)
  let cov := fun t => src.contains t || reached t || enables t || query t
  let chains : Thunk (List SmtTerm) := Thunk.mk fun _ =>
    (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter cov).map __eo_to_smt ++ onlyClauses r ++
      exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
      substClauses r cov ++
      asmClauses p D S Γ qs Rf.isEmpty ++ X
  { src, reached, enables, query
    clauses := Thunk.mk fun _ => entailCache [] chains.get r.baseLits
    chains
    defs := p.defs }

theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

theorem baseCovIT_fun (r : TermSteps) (Rf : List Refinement) (typed : Bool) :
    baseCovIT r Rf typed = fun t => (Sources.sourceFacts r).contains t ||
      reachedIT r Rf t || enablesI r t || queryIT r Rf typed t := rfl

theorem coverITX_covers (r : TermSteps) (Rf : List Refinement)
    (typed : Bool) (X : List SmtTerm) (t : Term) :
    (coverITX r Rf typed X).covers r t = coveredITX r Rf typed X t := by
  simp only [CoverIT.covers, coverITX, thunk_get_mk, guardedSubstC_eq, plainSubstC_eq,
    entailCache_entailedBy, coveredITX, reachedIT, reachedIT0, enablesI, queryIT, clausesIT,
    clausesOfIT, baseCovIT_fun, Bool.or_assoc]

end Inox.Rules
