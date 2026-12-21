/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Typed

/-!
# `coveredIX` and `coveredITX`, reading the certificate once

`coveredITX r Rf Rr typed Ra X t` asks of a fact `t` whether the lemmas cover it, and computes
along the way what depends only on the certificate: the facts of the sources, the paths of the
steps (`pathsI`), the clauses of `clausesOfIT`, which ask `baseCovIT` of every fact, and what the
entailment computes from them. A check that asks it of every fact computes these once per fact,
so that it costs the square of the number of facts, each time with the paths computed again.
`coveredIX` does the same with `clausesOfI` and `baseCovI`.

`coverITX` and `coverIX` compute them once, the clauses only when a fact needs them (`Thunk`),
and `CoverIT.covers` asks of a fact what `coveredITX` does (`coverITX_covers`), `CoverI.covers`
what `coveredIX` does (`coverIX_covers`).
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
  /-- what the entailment computes from the clauses of `clausesOfIT`, and `refClausesI` -/
  clauses : Thunk (EntailCache × List SmtTerm)
  /-- the definitions of the constants of the paths -/
  defs : List (SmtTerm × SmtTerm)

/-- `coveredITX`, given what it reads from the certificate. -/
def CoverIT.covers (c : CoverIT) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        (c.clauses.get.1.entailedBy (__eo_to_smt t) ||
          (guardedSubstC r.fresh c.clauses.get.1 t ||
            (typedFn r.fresh c.defs r.baseLits c.clauses.get.2 t ||
              plainSubstC r.fresh c.clauses.get.1 t))))))

/-- What `coveredITX r Rf Rr typed Ra X` reads from the certificate. -/
def coverITX (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (X : List SmtTerm) : CoverIT :=
  let src := Sources.sourceFacts r
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let r0 := fun φ => p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ ||
    p.refined D S J Rr φ || p.refinedA D S Γ J Ra φ ||
    (Rf.isEmpty && p.bodyInst D S J φ) || (Rf.isEmpty && p.bodyInst2 D S J φ)
  let subR := (substituted r).filter fun q => r0 q.2
  let reached := fun t => r0 (__eo_to_smt t) || subR.any (fun q => decide (q.1 = t))
  let ep := pathsOf r
  let sc := startCands r
  let tg := allTargets r
  let enables := fun t => cyclicFactP r ep sc tg t
  let qs := queryEv r
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  let subQ := (substitutedE r ++ foldedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs Rf typed q.2.2
  let query := fun t => p.instQuery D S Γ qs Qs Rf typed t ||
    subQ.any (fun q => decide (q.1 = t)) || p.assumedQuery D S Γ qs Rf.isEmpty (__eo_to_smt t)
  let cov := fun t => src.contains t || reached t || enables t || query t
  { src, reached, enables, query
    clauses := Thunk.mk fun _ =>
      (entailCache []
        ((extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter cov).map __eo_to_smt ++ guardedTrueD r ++
          exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
          substClauses r cov ++ witClausesV r D S Γ true ++
          fieldClauses r Rf typed ++ refClausesI r Ra ++ asmClauses p D S Γ qs Rf.isEmpty ++ X)
          r.baseLits,
        refClausesI r Ra)
    defs := p.defs }

theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

theorem baseCovIT_fun (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) :
    baseCovIT r Rf Rr typed Ra = fun t => (Sources.sourceFacts r).contains t ||
      reachedIT r Rf Rr Ra t || enablesI r t || queryIT r Rf typed t := rfl

theorem coverITX_covers (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (X : List SmtTerm) (t : Term) :
    (coverITX r Rf Rr typed Ra X).covers r t = coveredITX r Rf Rr typed Ra X t := by
  simp only [CoverIT.covers, coverITX, thunk_get_mk, guardedSubstC_eq, plainSubstC_eq,
    entailCache_entailedBy, coveredITX, reachedIT, reachedIT0, enablesI, queryIT, clausesIT,
    clausesOfIT, baseCovIT_fun, Bool.or_assoc]

/-- What `coveredIX` reads from the certificate alone. -/
structure CoverI where
  /-- the facts of the sources -/
  src : List Term
  /-- `reachedI` -/
  reached : Term → Bool
  /-- `enablesI` -/
  enables : Term → Bool
  /-- `queryI` -/
  query : Term → Bool
  /-- what the entailment computes from the clauses of `clausesOfI` -/
  clauses : Thunk EntailCache

/-- `coveredIX`, given what it reads from the certificate. -/
def CoverI.covers (c : CoverI) (r : TermSteps) (t : Term) : Bool :=
  (c.src.contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (c.reached t ||
      (c.enables t || (c.query t ||
        (c.clauses.get.entailedBy (__eo_to_smt t) ||
          (guardedSubstC r.fresh c.clauses.get t || plainSubstC r.fresh c.clauses.get t)))))

/-- What `coveredIX r X` reads from the certificate. -/
def coverIX (r : TermSteps) (X : List SmtTerm) : CoverI :=
  let src := Sources.sourceFacts r
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let reached := fun t =>
    let φ := __eo_to_smt t
    p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ
  let ep := pathsOf r
  let sc := startCands r
  let tg := allTargets r
  let enables := fun t => cyclicFactP r ep sc tg t
  let qs := queryEv r
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  let query := fun t =>
    p.instQuery D S Γ qs Qs [] false t || p.assumedQuery D S Γ qs true (__eo_to_smt t)
  let cov := fun t => src.contains t || (reached t || enables t || query t)
  { src, reached, enables, query
    clauses := Thunk.mk fun _ =>
      entailCache []
        ((extend r.base r.fresh ++ r.facts.filter cov).map __eo_to_smt ++ guardedTrueD r ++
          exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
          substClauses r cov ++ witClausesV r D S Γ true ++ X) r.baseLits }

theorem baseCovI_fun (r : TermSteps) :
    baseCovI r = fun t => (Sources.sourceFacts r).contains t ||
      (reachedI r t || enablesI r t || queryI r t) := rfl

theorem coverIX_covers (r : TermSteps) (X : List SmtTerm) (t : Term) :
    (coverIX r X).covers r t = coveredIX r X t := by
  simp only [CoverI.covers, coverIX, thunk_get_mk, guardedSubstC_eq, plainSubstC_eq,
    entailCache_entailedBy, coveredIX, reachedI, enablesI, queryI, clausesI, clausesOfI,
    baseCovI_fun, Bool.or_assoc]

end Inox.Rules
