# A model of the template generator

`Inox/Rules/Coverage/Generator.lean` is a model of `TemplateGenerator.mkExprClauses` of the Scala code
(`genClauses` for the templates of expressions, `genBody` for those of the bodies of functions). It
reads the source of a template as Logos reads it (`SmtTerm`), with the assumptions and the
variables of lets marked, and gives the clauses in the syntax of the certificates, so that they can
be compared with the printed ones as they are. It is one function over all terms: what it doesn't
model yet is kept as it is and listed (`Clauses.outside`). What it needs of the program (which terms
are calls, the definedness of partial operations, the fresh symbols) is a parameter (`Ops`).

## The test against the certificates

The driver (`template-generator/T.lean` in the project files, compiled with
`compiled-checker/build.sh`) runs the model on the source of each instance of the 234 regression
files (Inox with #814): the instantiated source expression of each `Instance` of an expression, and
the defining equation of the function of each `Unfold` at its call, with the instance's blocker. A
printed clause counts as reproduced where a generated clause is equal to it once the fresh symbols
of the model are named as the instance names them.

First run (January 1, 2027): 10,767 of the 19,431 clauses of these instances are reproduced; 10,769
once the arguments of applications are read too, and the same after the cases of partial operators
and of let values were made definitions of their own (`recOp`, `letBound`).

| Tag | Reproduced |
|---|---|
| `let definition` | 1,984 / 1,994 |
| `function body` | 1,589 / 1,834 |
| `if-expr then-path`, `else-path` | 1,318, 1,324 / 1,369 |
| `if-expr then`, `else` | 1,206, 1,184 / 1,369 |
| `root holds` | 584 / 641 |
| `and short-circuit`, `path`, `last` | 362, 202, 224 / 459, 459, 332 |
| `or short-circuit`, `path`, `last` | 99, 91, 85 / 101, 101, 95 |
| `assume failure`, `failure-path` | 125, 157 / 167, 175 |
| `division failure` | 8 / 9 |
| `function rank` | 0 / 2,343 |
| `adtselector failure`, `definition` | 0, 0 / 377, 226 |
| `adt definition` | 0 / 359 |
| typings (`typing holds`, `type-*`) | 18 / 1,000 or so |
| instances whose template the driver doesn't find | 1,904 clauses |

Later runs: 13,102 once the ranks of calls were modeled (`function rank` 2,333 / 2,343); 14,026 with
the guards of selectors, which need no case of their own (a selector on a sort of more than one
constructor, of another constructor than the one it is applied to, is guarded by the tester), and
with the bodies of functions generated on their parameters and then instantiated, as Inox does,
rather than on the arguments (`function body` 1,814 / 1,834); 14,125 with the constructions of
sorts with an invariant (`recCons`: the construction is bound to a fresh symbol that the path
defines as it, and, unless the facts hold the guard, the failure of the invariant of that symbol is
a clause; `adt failure` 103 / 127, `adtselector failure` 330 / 377); 14,541 with quotients
(`adt definition` 105 / 359, `adtselector definition` 110 / 226, `if-expr then`, `else` 1,304,
1,280 / 1,369). A construction of a quotient is bound to a fresh symbol (`abs`) defined as the
class of the construction (`Ops.classOf`, an application of a free function) and of the meaning of
the construction, which the path then keeps (`St.builds`); a read of the representative of a value
(`quotRep`, `quotientRepresentation`) is that construction where the value is the symbol of one,
and otherwise a representative read once per path and value (`rep`, `St.reads`), of the meaning of
the value, which is defined by a symbol of its own (`q`) unless a symbol. The representative has no
printed clause: the model defines it by its meaning under the path (tag `repTag`, left out of
`Clauses.all`), which is the step that the checker adds for it (`addDefinitions`). An equality of
values of a quotient (`Ops.quotEq`) is a fresh symbol (`qe`) defined as the equality of the values
and, in a second clause, as the call of the equivalence (`Ops.eqvCall`) on their representatives,
read as above (`Ops.repSel`): 14,596 clauses, `equals definition` 11 / 47, `quotient-equality`
7 / 47. The rest of these share representatives across instances, as Inox does for the
representations without variables (`closedQuotients`), which a model of one instance doesn't see.

What is left of the expression generator needs the typings (uninterpreted calls, `function path`,
`typing-by-truth`, which a thread of their own models), or is of calls that Inox merges
(`merge-calls`) and of quantifiers (`forall`).

The rest are the cases that the model doesn't cover yet: the guards of selectors and of
constructors with invariants, the ranks of calls, uninterpreted calls, typings, quantifiers and
merged calls.

## Quantifiers

The `Forall` case (`recForall`) is Inox's: the assumptions that `liftAssumptions` lifts out of the
quantifier hold on the path, and each conjunct of its body (`forallConjuncts`: under partial functions,
a conjunct holds where those before it that may fail do) is a quantifier of the variables it keeps,
whose template is registered (`Clauses.quants`, with its path, its polarity and its literal). At the
polarity `true` the conjunct is `true`; at `false` it is the literal `inst` of the instances of its
template; at none, it is the literal of the negative template, and a literal `neg-inst` equal to it
(`forall`/`negated-instance`) is the path of the positive one. A conjunct that keeps no variable is
what `rec` makes of it. Assumptions take Inox's three cases: a quantified condition under partial
functions leaves its failure literal free on its path (`assumption-holds`), a polarized one has a path
where it fails too (`assumption-fails`), and the others fail where the condition doesn't hold.

`genQuant` is the template of an instance of a quantifier (`QuantificationTemplate`): the clauses of
its body under the blocker `start`, and `(=> start (=> dom p))` (`forall`/`body`), or where negative
`(=> start (= inst (=> dom p)))` (`forall`/`instance`), with `p` or `(or p fails)` where its evaluation
may fail. An instance of an axiom is the template at the arguments of a matcher under the blocker of
the matcher, and a counterexample is the negative template at fresh values: both are `genQuant` at
the view of the instance, as the instances of bodies are `genBody`.

The literals that no clause of a template defines, the literals of the instances and the failure
literals that Inox leaves free, get a guarded definition as their meaning, which isn't printed
(`meantTag`, as the representatives read have `repTag`): the checker reads their meanings as their
definitions. For a failure literal the model stores this meaning first, as the failure of the source
condition: Inox stores it last, as that of its encoding at the polarity `false` where the condition is
polarized, which its paths mention, so that the encoding and the literal would depend on each other.

`Free` now looks into the bodies of quantifiers (`bodiesOf`), since the generator reads their conjuncts.
What is proved (`GeneratorPaths`, `GeneratorLevels`, `GeneratorBridge`): the cases keep the paths of
blockers and the ranks of the steps and of the meanings, and so does `genQuant`, at any matcher and
blocker, where the literal of its instances is the template's (`genQuant_paths`, `genQuant_ranked`,
`genQuant_orderedBy`). The steps that the checker reads off a counterexample (`RuleAcc.counterexample`,
which takes the first definition of each constant that the instance makes, paths included) are not
linked to the model yet.

## Positive blocks

`PositiveBlocks.lean` asks that the steps that depend on each other are positive (`BlocksPositive`).
Measured on the 508 certificates (`template-generator/P.lean`), 16 have blocks of several steps (52
blocks; 11 once the loops are cut), and all are positive but those of one certificate,
`tip/Instantiation.scala-0`, which the checker doesn't accept for another reason (its input isn't
linked). There, the literal of a quantifier is defined by its instance under a blocker, `(=> b (= q
(forall …)))`, and the blocker is the path on which an assumption whose condition mentions the
literal doesn't fail, `(= b (and s (not fail)))` with the failure `fail` meaning `(and s (not (and
(not q) …)))`: the literal occurs negatively in the definition of the blocker of its own
instance, and the guard of that instance is in the block.

With guarded definitions of propositions on cycles read as plain ones too (`cyclicReps`), that
certificate has no block left, and its steps have an intended model: of the 276 certificates with
steps (the regression ones and the 42 of quotients), it is the only one that changes.

## What is proved of the model

`GeneratorPaths.lean`: for every fuel, each case of the generator gives a term that mentions no
blocker, and it defines paths only as `(= b (and g c))` with `b` and `g` blockers and `c` free of
blockers (`ok_gen`, `genClauses_paths`, `genBody_paths`).

`GeneratorLevels.lean`: **the steps of an instance are ranked** (`genClauses_ranked`,
`genBody_ranked`). The steps are read as the checker reads the clauses of an instance
(`RuleAcc.inst`): the first guarded clause `(=> g (= c rhs))` of each symbol `c` that the instance
makes, in the order in which the generator stores them, and the definition of each path. The rank
of a symbol is when the generator stores its meaning, which it does after its definitions. The step
of a symbol mentions another symbol that the instance makes only if that symbol's meaning was
stored before: the symbols of the instance have an order. What the proof needs of the program
(`Good2`): the blockers are constants, named as blockers whatever their sort, the fresh symbols are
numbered, those named `b` are blockers and the others aren't, and the definedness condition of an
operation mentions only what the operation does. The expression and the start mention no symbol
that the instance makes, and the expression no blocker.

For that, the cases where a conjunction or a disjunction runs out of fuel or of operands now define
its symbol too, as the others do (`andChain`, `orChain`); no instance reaches them.

`GeneratorBridge.lean`: **the checker reads the model's steps, and they have an order**. Whatever
the order of the clauses of the instances, the steps that `RuleAcc.inst` adds are those that
`stepsOf` reads off their translations (`inst_steps`): each constant that the instances make, that
no rule introduces and that no earlier step has, gets the step of its first clause
`(=> g (= c rhs))`, and every other clause is a fact. For the guarded clauses of the model these are
`guardedSteps` (`guardedSteps_eq`), and clauses that define no symbol of the instance add none,
wherever they are (`stepsOf_filter`). So each constant has one step (`inst_once`), and for
instances one after the other, each making its own symbols and the earlier ones mentioning none of
the later ones', the ranks of each instance (`genClauses_orderedBy`, `genBody_orderedBy`) join into
an order of all their steps (`orderedBy_join`, `inst_leveled`): the steps are `Acyclic`, so
`Leveled` (`Leveled.of_acyclic`). The steps of the instances need no positive case of `Leveled`:
a call reaches another instance through its `Enables` steps, not through these.

The constants that the checker reads as the instances' own (`RuleEnv.own`: the witnesses that
differ, the probes and `ownDefs`) need only be among those that the instances make: the steps of
fewer symbols are those of the model that are of them (`stepsOf_sub`, `OrderedBy.of_sub`). Since
`ownDefs` takes only constants that one clause mentions, each has one definition, and then the
order of the printed clauses doesn't matter (`OrderedBy.of_members`, `inst_leveled_unique`): the
clause-order problem found earlier doesn't arise in the checker, and the printing stays as it is.
What the checker needs of the printing otherwise: a clause whose translation defines an own
constant is printed as `(=> g (= c rhs))` of a constant, and the printed clauses are the model's.

The rank clauses of a body (`rankClauses`, `genBodyRanked`): `(=> b (or (> self r) diverges))` for
each call that evaluating the body reaches (`bodySites`: the calls of each guarded clause under its
guard, of each path under its guard, and of the result under the start) of a function that calls
the body's function back. On the regression certificates, with the rank of each function and its
callers read off the certificate, the model gives 2,333 of the 2,343 printed rank clauses (13,102
of 19,431 clauses in all). The checker reads them as facts.

**The meanings are ranked too** (`MRanked`, `genClauses_mranked`, `genBody_mranked`): the meaning
that the generator stores for a symbol mentions another symbol that the instance makes only if a
meaning of that symbol was stored before. So where a symbol has one meaning, the symbols of the
instance that its meaning mentions have their first meanings before it (`MRanked.lt`): the
definitions `(= c meaning)` of the symbols of one meaning, which `termStepsOfW` adds as steps
(`addDefinitions`), have an order (`meaningSteps_acyclic` in `GeneratorBridge.lean`, for the definitions that are the
model's meanings). The order of the first meanings also orders the guarded steps
(`Ranked.orderedBy_first`, `firstMeaning_lt_of_idxOf`), so one rank per instance covers both
kinds. Still to link: that `Checked.defined` holds the model's meanings, and that these steps keep
levels across instances together with the steps of the other rules.

**The steps across instances.** `leveled_of_groups` (`GeneratorLeveled.lean`) joins groups of steps,
each an instance printed from the model, a group with an order or one with levels, into `Leveled`
once the loops of the calls are cut, where no step of a group mentions a symbol of a later one
(`groupsInOrderB`). Inox's own steps don't come in such groups: over the regression files, the
groups of the rules have no order in 55 of 293, because the instance of the query defines a blocker
under which the instance of a quantifier defines a symbol that the query's instance mentions in turn.
The steps themselves have an order in all but 2 of them. So the check is of the steps, one by one:
`stepOrder` sorts them in rounds, each round the steps that mention no symbol of the rest (or are
`Enables` steps of calls, which the cut takes out), and `stepsInOrderB` checks that the rounds take
them all and that the result is in order as groups of one. `leveled_of_stepsInOrderB` gives
`Leveled` from it, with no premise on groups. Since the steps of 2 of these files have loops that
no order breaks (steps that depend on each other positively), the check that the checker runs is of
levels: `stepLevels` gives the steps levels in rounds (the steps that mention none of the rest, or
else the block that one step reaches, of the fewest steps, which mentions no other step of the rest),
and `stepsLeveledB` checks them against `LoopsLeveled` (`loopsLeveled_of_levelsB`: each step that
isn't cut mentions no symbol of a higher level, and one of its own level only where it introduces a
Boolean and mentions its level positively, `posStepB`). `leveled_of_stepsLeveledB` gives `Leveled`.
What the model proves stays the reason the levels hold inside an instance; the levels across
instances are checked, not proved. Ported to `RuleChecker` and run over the 293 regression files
that reach a refutation, `stepsLeveledB` holds in 291; the 2 others have lambdas with two steps,
which the steps that `addDefinitions` returns don't have: `addDefinitions_pairwise` shows that they
are each of their own symbol where the steps of the rules are and each symbol has one sort (the
premises of `addDefinitions_fresh`), and `leveled_addDefinitions` gives `Leveled` of them from the
check alone.
