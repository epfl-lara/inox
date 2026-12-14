/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.ModelCheck

/-!
# The check of the clauses of the instances against their sources

`TermSteps.instanceFacts` (`Inox/Instances.lean`) decides that the clauses of an instance hold in
every model of the defining equations (`Good`), using the equations at any arguments. The intended
model of a solution only satisfies the equation of a function at the arguments where its call
gives a value (`GoodOn okCallV`, `Bridge/Agreement.lean`), so the reached theorem only keeps the
clauses that it verifies without the equations.

This check is `verify` with each use of a defining equation justified by the instance's source:
the instance of the equation of a function at the arguments `us` is used only where the call
`f us` gives a value, which the start of an `Unfold` instance gives. In the intended model
(`Inox/Rules/Model.lean`) the start `st` of an `Unfold` instance of a template whose source is the
call `c0` holds exactly where `c0` gives a value. So where the literals `K` make `st` true:

- `c0` gives a value;
- so does each call that the body of `c0`'s function reaches under `K`, at `c0`'s arguments
  (`reachesW` of `Inox/Reach.lean`, which `called_of_call` proves sound).

`Inox/Sources/Sound.lean` proves that the clauses that it accepts hold in the intended models.
-/

namespace Inox.Sources

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Rules

/-- The body of the defining equation `e` reaches the call `c`, under the literals `K`, at the
arguments of the call `c0` of `e`'s function: `c0` is `e`'s left side with its arguments for the
parameters, and `c` is a call that evaluation of the right side goes through, with these
arguments for the parameters. -/
def bodyReaches (e : Equation) (K : List (SmtTerm × Bool)) (c0 c : SmtTerm) : Bool :=
  match __eo_to_smt e.term with
  | .eq lhs rhs =>
    let w := substSmt (bindParams e.params (smtArgs c0))
    paramsB e.params (smtArgs c0) && noBinder lhs && noBinder rhs && decide (w lhs = c0) &&
      reachesW w K c true rhs
  | _ => false

/-- The call `c` gives a value where the literals `K` have their values, in a model where the
calls of the starts `starts` that are true give values: `K` makes a start true, and `c` is its
call or a call that the body of its function reaches. -/
def startedCall (eqs : List Equation) (starts : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  starts.any fun q => known K q.1 == some true &&
    (decide (c = q.2) || eqs.any fun e => bodyReaches e K q.2 c)

/-- `φ` is an instance of one of the defining equations `eqs` whose call gives a value where the
literals `K` have their values (`startedCall`). -/
def eqInstS (eqs : List Equation) (starts : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (φ : SmtTerm) : Bool :=
  match φ with
  | .eq lhs _ => startedCall eqs starts K lhs && eqInst eqs φ
  | _ => false

/-- `verify`, where an instance of a defining equation is used only where its call gives a value
(`eqInstS`). -/
def verifyS (eqs : List Equation) (starts : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) :
    SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnder (fun K' => verifyS eqs starts K' q) K p
  | φ => red K φ = .Boolean true || eqInstS eqs starts K φ || congEq K φ || setSplit K φ ||
      clash K

/-- The clause `c` holds, under the literals `K`, once the definitions `σ` are substituted in it
and in the starts. -/
def srcClauseB (eqs : List Equation) (starts : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (σ : List (SmtEval.native_String × SmtType × SmtTerm))
    (c : Term) : Bool :=
  substB σ (__eo_to_smt c) &&
    verifyS eqs (starts.map fun q => (subst2 σ q.1, subst2 σ q.2)) K (subst2 σ (__eo_to_smt c))

/-- The starts whose meaning the intended model gives: those of targets of `Enables` steps, with
no binder in them or in what the definitions put in their place. -/
def semStarts (r : TermSteps) (σ : List (SmtEval.native_String × SmtType × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  (startCands r).filter fun q => (allTargets r).contains q.1 && substB σ q.1 && substB σ q.2

/-- The clauses of the instances that hold in the intended models, given the base clauses and the
definitions of their local symbols that are clauses of the fresh-symbol steps: `instanceFacts`,
with the defining equations of the functions at the calls that the starts give values to. -/
def sourceFacts (r : TermSteps) : List Term :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  let K := r.baseLits
  let eqs := funEqs r
  r.instances.flatMap fun (defs, cs) =>
    let σ := ((defs ++ r.typingCalls).filter ctx.contains).filterMap defBinding
    cs.filter (srcClauseB eqs (semStarts r σ) K σ)

/-- Of the facts: how many `sourceFacts` accepts, how many of those `instanceFacts` doesn't accept
without the equations (`inst0` of the reached check), and how many `instanceFacts` accepts with the
equations that `sourceFacts` doesn't. -/
def sourceStats (r : TermSteps) : Nat × Nat × Nat :=
  let src := Std.HashSet.ofList (sourceFacts r)
  let none := Std.HashSet.ofList ({ r with equations := [] } : TermSteps).instanceFacts
  let all := Std.HashSet.ofList r.instanceFacts
  ((r.facts.filter src.contains).length,
    (r.facts.filter fun t => src.contains t && !none.contains t).length,
    (r.facts.filter fun t => all.contains t && !src.contains t).length)

end Inox.Sources
