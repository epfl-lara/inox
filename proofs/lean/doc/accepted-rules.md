# Which clauses of Inox the checker is proved to accept

The rules theorems say that what the checker accepts holds. This page is about the converse: for
each kind of `Rule` of `unrolling.RuleKernel`, whether a theorem says that the checker accepts the
clause that Inox builds, for terms of any types. [`coverage.md`](coverage.md) says instead which
kinds the checker has a case for.

All kinds without a template are read back: `ruleClauses_kernel`
([`Coverage/Read.lean`](../Inox/Rules/Coverage/Read.lean)) gives the clauses of a printed rule from its
arguments, but for `Outside` with bags, which the checker refuses. The theorems below are in
[`Inox/Rules/Coverage/`](../Inox/Rules/Coverage). They say that `clausesIT` or `coveredITX` accepts one
fact, under the premises in the last column. That Inox meets these premises where it applies the rule
is not proved for any kind.

| Kind | Theorem | What it assumes, or what is missing |
|---|---|---|
| `Define`, `Hypothesis`, `Root` | none | That `ruleSteps` makes a step of the clause, and that the step is fresh (`stepsFreshB`) where Inox introduces each literal once, before its uses |
| `Enables` | none | The same for the first clause of a target; that the later ones (`cyclic`) are covered, and those that follow from a definition (`Derived`) |
| `Outside` | none | The same, for sets that don't mention the element. Bags are refused |
| `Congruence` | none | That the premises, as literals, make the equality of the results known (`congB`, or the congruence of `entailedFrom`). For two quantifiers, the literals of the instances also need their definitions |
| `Decreases` | none | With `unless`: that its symbol is a root (`unconstrained`). Without: the order of a function that a lambda captures |
| `Holds` | none | That the literal of the quantifier instantiated before has the meaning of the one that it subsumes. For the literal `true` the clause is `true` |
| `Typed` | `clausesIT_typed` | A chain of steps from the blocker to the typing (`StepChain`), which the unrolling of each type has to give |
| `Unreachable` | `clausesIT_unreachable`, `_path`, `_split` | That the failure is one of an expression of the query, on a path whose conditions the blocker gives (`FailPath`). Nothing on the blocker of a call whose ground arguments fail |
| `Witness` | `clausesIT_witness` | The clause of `witClausesV` for the two functions (`GapClause`), which counterexamples of quantifiers don't have |
| `Dispatched` | `clausesIT_dispatched_step` | That the blocker of the application itself enables `rest`, and not one that it implies |
| `DispatchFailure` | `clausesIT_dispatchFailure`, `_same` | That `codeFailClauses` has the equation of the two failures (`GapClause`) |
| `SameLambda`, `LambdaEquality` | `clausesIT_of_premises`, `clausesIT_of_conclusion` | That `lamEqClauses` has the clause of the pair, and that its premises are derived. Nothing on the intensional equality of different bodies |
| `Unfold`, `Instance` of an expression | `coveredITX_role` | That the clause has one of the roles of `Role` once the meanings are in place, and that the literals decide what the role reads (`GapUnknown`, `GapSubstStable`). Not covered: refined results of uninterpreted calls, typings of fields that a `Define` unrolls |
| `Unfold` of the templates of captures, quotients and values of ground calls | none | Which clauses these templates have by role, and which of them need rules of their own |
| `Instance` of an axiom | none | That `axiomB` or `queryIT` accepts the instance on any terms of the types of the quantifier |
| `Instance` of a counterexample | none | That its definitions are steps, and that `cxsOk` accepts the counterexample |

One more statement is missing for all kinds: that the check of all the facts (`coverAll`) succeeds
where each fact is accepted by such a theorem.
