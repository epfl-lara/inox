# The clauses of templates: where the premise holds

Branch `template-clauses` (from `proof-gaps` 443cf0e18), module `Inox/Rules/Coverage/Generated.lean`.

`GenClause K φ` states the clauses that the generator makes, once the meanings that the check puts
in place are in place (`subst2 (instSubst r defs)`), with what their roles read of the literals of
each operand of their guards (`Guarded`): the connectives (`if-expr` then/else, `and`/`or` last and
short circuit), the failures, the paths and local definitions, the typings (`holds`, `nested`,
definitions up to the reduction), and any clause under a guard that the base literals refute.
`GenClause.role` gives each its `Role`, and `coveredITX_genClause` covers every instance clause in
`GenClause`. `coveredITX_genEquation` and `coveredITX_genEquationUnder` cover the equations of the
bodies of functions and lambdas where the call gives a value under the guard (`eqInstS`), and
`coveredITX_genTrue` the clauses that reduce to true (`root no-failure`). The premises left are what
the role reads under the guard: `Inox.known` of the terms that it reads (which `Consistent` and
`Makes` give), `GapUnknown`, and the Boolean typing.

## Counts on the 509 regression certificates (Inox with #814)

Driver: `GenCount.lean` here (a Boolean copy of the premises, not proved equal to them), compiled
with `compiled-checker/build.sh` against the proof-gaps-8203a001a build, over every clause of every
`Unfold`, `Instance` and `Counterexample` rule, 200 s per file. "Source check" is whether
`Sources.srcClauseB` accepts the clause.

| | Clauses |
|---|---|
| meet a premise of `Generated.lean` (all also pass the source check) | 12,700 |
| pass the source check only | 36 |
| refused by the source check | 4,776 |
| all | 17,512 |

By tag, the cases that the premises cover are those of the connectives, the failures, the paths,
the local definitions, the typings (`type-*`), `function body` and `lambda body` where the call gives
a value, `merge-calls`, `function rank`, and `root no-failure`.

The 36 that pass the source check only: `root holds` 19, `uninterpreted-call` typings 7,
`type-set-type assumption` 4, `root no-failure` 2, and one each of `assume failure`,
`forall instance`, `type-adttype guarded`, `typing holds`.

## The clauses that the source check refuses

By tag: `root holds` 1,035 (the template of the query, whose root is the query itself), `lambda
body` 731 and `function body` 598 (calls that no start gives a value), `forall body` 368 and
`forall instance` 120 (instances of quantifiers), `typing result` 340 and `typing holds` 308,
`if-expr then` 240 (under the blocker of an instance whose meaning is no step), then fewer than 170
of each other tag.

Which other part of the coverage takes them, measured on the 210 files that the slower run finished
(1,207 clauses): `clausesIT` (unit propagation over the clauses, the chains of "rules without
templates") 524; not facts at all (steps) 150; `reachedIT` 37; `queryIT` 9; none of these branches
with `Rf = []`, `typed = false`, `X = []`: 487, mostly `lambda body` (134), `forall body` (115) and
`typing holds`/`typing result` (144), which `coverAll` covers by entailment from the clauses before
them (`follows`), or the checker's own refinements.

So the general causes are: (1) the template of the query, whose clauses are the query (`Root`,
`queryIT`); (2) bodies of calls and lambdas at instances that no start gives a value, which hold by
the chains of steps rather than by the source; (3) instances of quantifiers (`Instance` of axioms and
counterexamples, `queryIT`, `axiomB`); (4) typings whose meaning is a step's symbol, not a term of the
template (`Typed`, `StepChain`); (5) clauses under blockers whose meaning isn't a step, so that the
meanings aren't in place.

## Which part of the full check accepts them

Measured with the checker's own coverage (`withCovered`: the clauses `X` of the intended model,
`coveredITExtFirst`, the tags), on the 209 of 234 regression files that reach the coverage stage:
of 5,120 facts of `Unfold`, `Instance` and `Counterexample` rules, `sourceFacts` takes 3,692. Of the
other 1,428, the first of these that holds:

| Part | Clauses | Lean premise |
|---|---:|---|
| unit propagation over `clausesOfIT` (`unitFact`) | 977 | `Chained`, `coveredITX_of_chained` |
| the other entailments of `clausesIT` (`CoverIT.clausesB`) | 264 | |
| the tags (`TagCache.all`) | 111 | |
| entailment from the clauses near the fact (`NearTab.follows`) | 67 | |
| none of these (`lamFactsB`, `follows`, ...) | 9 | |

By tag (unit / other entailments / tags / near):

| Tag | All | `unitFact` | `clausesB` | tags | near |
|---|---:|---:|---:|---:|---:|
| `typing result` | 273 | 241 | 13 | | 19 |
| `lambda body` | 234 | 202 | 31 | | 1 |
| `typing holds` | 221 | 120 | 95 | | 4 |
| `forall body` | 180 | 62 | 13 | 102 | 2 |
| `function body` | 109 | 108 | | | 1 |
| `uninterpreted-call function-typing` | 66 | 46 | 19 | 1 | |
| `type-set-type assumption` | 66 | 12 | 54 | | |
| `root holds` | 60 | 45 | 10 | | 4 |
| `type-adttype guarded` | 40 | 25 | 15 | | |
| `uninterpreted-call result-typing` | 35 | 33 | 2 | | |
| others | 144 | 83 | 12 | 8 | 36 |

So bodies of calls and lambdas that no start gives a value, and clauses under blockers whose meaning
is no step, are chains of the clauses of the steps and of `X`: one premise of any type and tag,
`Chained C A φ` with `C ⊆ clausesOfIT`, covers 108 of 109 function bodies and 202 of 234 lambda
bodies, and most typings. What is left for other premises is the other entailments of `clausesIT`
(264, mostly `typing holds` and set assumptions) and the quantifier bodies that the tags take (102).
