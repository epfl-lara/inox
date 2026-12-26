/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Theorem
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
# An accepted certificate: the query has no solution, whatever the calls of the program

`no_solution_of_covered` of `Inox/Source.lean` assumes `Total`: every call of the program gives a
value. The models of a solution only satisfy the defining equation of a function on the arguments
where its call gives a value (`goodOn_calls`), so a certificate has to use the equations on such
calls only. It does: an instance of an equation is guarded by the activation literal of its call,
which holds only if a blocker of a path to the call does (`Step.Only` of `Inox/Extend.lean`), and
a blocker holds only where evaluation takes its path. This module checks it, and proves the
theorems without `Total` (`Inox/Reached/Theorem.lean`).

The check, `reachedCheckU`:

- `guardedCalls` collects the pairs of an activation literal and a call that it guards
  (`Paths.guards`): the literal has blockers, and for each of them, evaluation goes through the
  call (`reachedBy`) under the literals that the blocker makes known, with the definitions of the
  constants they mention (`closeK`) and what the base makes known. Evaluation goes through a call
  when a base clause reaches it (`reaches` of `Inox/Reach.lean`), or when the body of a call
  already guarded, whose guard is known, reaches it with the arguments of that call for its
  parameters (`reachesBody`); where the check takes lambdas as the closures of their bodies,
  `guardedCallsL` adds the calls that the body of a lambda reaches at an application of its
  dispatcher that evaluation goes through (`reachesLam`);
- `reachedCoveredT` accepts a fact that holds without the defining equations (`TermSteps.covered`
  with no equation), or that is an instance of a defining equation guarded by the literal that
  guards its call (`guardedEq`), or that states an assumption that the body of a guarded call
  goes through, such as its precondition, or that a divisor of it is not zero, under literals
  that make the guard of the call true (`Paths.assumed`, with the bodies read with their
  assumptions, `bodyOf`), or the same of an expression of the query (`Paths.assumedQuery`, with
  the query read with its assumptions, `TermSteps.query`), as it is or once the definitions of
  the local symbols of its instance are in place, or that is an instance of a universal
  quantifier that the query assumes (`Paths.instQuery`), or that follows from the clauses of the
  steps and the facts that it accepts otherwise (`entailedBy` of `Inox/Entailed.lean`);
- `apart`: no fresh symbol is a function of the program or a variable of the query, so that
  reinterpreting one keeps the models where the calls and the variables agree.

The models are those of `Agrees`: the calls of the program and the variables of the query have
their values. The intended model of a solution is one, the steps keep them, and each fact that
the check accepts holds in those that satisfy the clauses of the steps (`holds_reachedCovered`):
by induction along `guardedCalls`, a guard that holds implies that its call gives a value
(`inv_calls`), by `called_of_reaches` and `called_of_call`, and the assumptions that the call
goes through hold (`assumed_of_call`).

`inox-check` doesn't run this check: like `sourceCheck`, it is defined over the semantics, in the
verification package.
-/
