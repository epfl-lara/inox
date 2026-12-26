# The rules of the unrolling

The script of a certificate has clauses that the unrolling of Inox added: the unfoldings of
functions, the instances of quantifiers, the applications of function values and so on. The proof
checks that they don't ask more than the input does. Each fact of the certificate is shown to hold
in a model that a solution of the input gives, the intended model, so that a refutation of the
script shows that there is no solution. This page describes that part of the checker, in
`Inox/Rules/`, `Inox/Reached/` and `Inox/Certify/`.

## The theorems

`certify_sound` ([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean)) says that where `certify`
accepts a certificate, its input, as `readInput` reads it, has no solution (`InputSolution`).
`certify_sound_intended` is the same theorem at the oracle `Oracle.intended`, where only the
soundness of Logos and the typing of its evaluation are assumed. [not-proved.md](not-proved.md)
lists the hypotheses.

`certify` ([`Inox/Certify/Check.lean`](../Inox/Certify/Check.lean)) has several arms. Some decide
from the input alone that it has no solution (`inputWhy`). The others accept the certificate
(`accept`), link its query with the input, and check the rules (`linkedWhy`):

1. `Link.choose` computes the link, which relates the variables and functions of the query to
   those of the input. `linkedCheck` checks it ([input.md](input.md), [lowering.md](lowering.md)).
2. `choicesOf` gives the readings of the steps that the rules can take: what each target of an
   `Enables` step means, which functions never get stuck, and which counterexamples are ones.
3. `rulesCheck` checks one of these readings.

`linkedWhy_sound` composes these checks with the rules theorem, `no_input_solution_rules`
([`Inox/Certify/Rules.lean`](../Inox/Certify/Rules.lean)).

## What `rulesCheck` checks

- `closedCheck`: the derived clauses of the steps follow from their definitions, and every
  assumption of the proof is a clause of the steps.
- `intendedCheck`: the targets of the `Enables` steps are distinct, and the steps can be
  introduced block by block, so that the intended model exists.
- `apart`: the symbols that the steps introduce are not functions or variables of the input.
- `cxsOk` or `cxAllsCheck`: the counterexamples of the quantifiers of the query are ones, or are
  vacuous.
- `coverAll`: each fact is covered by a rule (`coveredITExt`), or follows from the clauses of the
  steps, the facts before it and the clauses that are known to hold in the intended models.

A certificate that trusts a step is accepted only if what the step trusts holds in every model
(`trustOk`), so every fact is checked.

## The intended model

A script has more symbols than the variables and functions of the input: blockers, local values of
instances, targets of `Enables` steps, literals of `Define` and `Hypothesis` steps, skolems,
witnesses and representatives of lambdas. The intended model
([`Inox/Rules/Model.lean`](../Inox/Rules/Model.lean)) gives them their meanings for a solution:

- the variables and the calls of functions of the program have their values in the solution
  (`Agrees`);
- a target of `semTargets` holds exactly where each call of an instance that it starts gives a
  value, and any other target holds where one of its blockers does (`StartMeans`);
- every other symbol is what its step makes it (`Step.Only`): a defined symbol is its definition,
  and a `Hypothesis` literal is false. A Boolean symbol that is defined under a guard is true where the
  guard is false, unless a fact says that it is false there, as for the value of a conjunction whose
  first operand is false (`falseElses`, `strictDefs`);
- a call without a value has a value of the type of its result, where there is one
  (`withDefaults`, [`Inox/Defaults.lean`](../Inox/Defaults.lean)): the solver says of the results
  of calls that they are of their types whether or not the calls have values.

`Intended` is the set of these models. Every model of the base clauses where the calls and the
variables agree with a solution extends to one of them.

## The rules that cover facts

`coveredITExt` is the disjunction of the following rules, each with a theorem that the facts it
accepts hold in the intended models.

| Rule | The facts it accepts |
|---|---|
| `coveredITX` | the clauses of the instances by their sources (`sourceFacts`), the instances of axioms (`axiomB`), what the lemmas of the paths decide (`reachedIT`: unreachable calls, guarded equations, assumptions of calls, instances of bodies), `Enables` facts (`enablesI`), the instances of the quantifiers of the query (`queryIT`), and what follows from all of these (`clausesIT`) |
| `extraRulesB` | `Dispatched`, `SameLambda` and `Witness` facts |
| `bodyInstNI`, `enablesEqB` | instances of bodies with quantifiers, and `Enables` facts whose calls are reached up to equalities |
| `openJunctionB` | the completeness assumptions of the refutation about open conjunctions and disjunctions |
| `equalityI` | symmetry, transitivity and reflexivity of the equality functions that `eqLawsCheck` shows to be equivalence relations (`eqIdsOf`) |
| `lamFactsB` | the facts about lambdas ([below](#the-rules-about-lambdas-inoxruleslamrulelean-inoxcertifylambdaslean)) |
| `factRulesWithB` | invariants of datatypes, assumptions, root facts, calls of uninterpreted functions and unreachable paths ([below](#remaining-fact-families-inoxrulesfactruleslean)) |
| `tagI` | facts that one of the checks of `tagCheckList` accepts: `noFailCheck`, `callNoFailCheck`, `refFactCheck`, `forallBodyCheck` and `allInstCheck`, tried by the tag of the clause first |

The kinds of the facts that the certificates have, and what covers them, are listed in
[coverage.md](coverage.md).

## The clauses that hold besides

`coverAll` can use clauses that no step or fact states but that hold in the intended models:

- `intendedX`: what is known of the calls of uninterpreted functions and of the types of terms
  (`typedAppsX`, `typsXD`), the equations of calls that have values (`callEqs`), the failures of
  the applications of codes (`codeFailClauses`), selections from constructors and constant maps
  (`selClauses`, `constSelects`), the witnesses (`witClausesV`), and the types of the results of the
  applications of function values that have none (`dfltClauses`,
  [`Inox/Certify/FailDefaults.lean`](../Inox/Certify/FailDefaults.lean)).
- `silentX`: the Boolean functions that the solver declares but that neither the query nor the
  program has, such as the ones that say where an application fails, are read as false
  ([`Inox/Rules/Silent.lean`](../Inox/Rules/Silent.lean)). The constants at which the solver instantiates
  quantifiers have the value of a term of the query of their sort (`choiceTerm`), which is of the type of
  the parameter where the query says so: Inox also adds such an instance where the constant isn't.
- `lamFailX`: an application of a lambda fails where its body does (`lamFailClauses`), and has the value of
  its body, where the certificate unfolds it to another term (`lamBodyClauses`,
  [`Inox/Rules/LamBodyClauses.lean`](../Inox/Rules/LamBodyClauses.lean)): a lambda of the solver compares
  function values where that of the input compares their applications.

## The rules theorem, once

Every rules theorem has the same hypotheses on the certificate, the program and the query, and
the theorems differ only in the facts they cover and in the models they are about.
[`Inox/Rules/Ctx.lean`](../Inox/Rules/Ctx.lean) states them once:

- `RulesCtx` bundles the shared hypotheses: the soundness of Logos and of the oracle, the typings
  of the program and of the environment, the acceptance of the certificate and the checks of its
  steps, `intendedCheck`, and that the base clauses, the equations, the paths and the query are
  the translations of the program and of the query.
- A `FactRule` is a family of facts: the models it is about (`Good`), that the fresh symbols of
  the steps keep them (`keeps`), the facts it covers (`covers`), and that these hold in the
  intended models it is about (`sound`). `FactRule.ofHolds` makes one of a check whose facts hold
  in every intended model, `FactRule.or` and `FactRule.any` combine them, and
  `FactRule.restrict` narrows one to the models of a predicate.
- `no_agreeing_model_of_rules C R` is the rules theorem: no model where the calls and the
  variables agree with a solution, and that `R` is about, satisfies the base clauses, given that
  the facts that `R` doesn't cover hold.

The rules that `coveredITX` combines are one such rule, `ruleIT`. A new family of facts is one more
`FactRule` from its soundness lemma, not one more theorem with the shared hypotheses.

## The rules about lambdas (`Inox/Rules/LamRule.lean`, `Inox/Certify/Lambdas.lean`)

The dispatcher of a function type applies a function value that the script knows only by its code.
What a rule needs of a code is what its applications do, which `LamCode` states of a lambda of the
query with its parameters, its body and the variables that it captures:

| Rule | What it needs of the code | Theorem |
|---|---|---|
| Unfold of an application, and the conditions of the `assume`s of the body | the applications of the code run the body (`LamCode.Runs`) | `lamCode_runs` |
| Any fact under a guard where the body goes through an assumption that is false, such as a divisor that is zero there | the same, so that evaluation doesn't get there (`lamUnreachRule`) | `lamCode_runs` |
| DispatchFailure | they fail exactly where the body does (`LamCode.FailsAs`) | `lamCode_failsAs` |
| LambdaEquality, equal captured variables give equal lambdas | the two codes are then one (`LamsSame`) | `lamCodes_same` |
| LambdaEquality, the lambdas are compared by their closures | equal codes have equal captured variables (`LamsApart`) | false in general, see below |

`lamCodesOf` computes the lambdas of an input whose codes the link relates to the script, and
`lamTab_means` shows that they have these properties in every intended model of the linked program,
at parameters, results and captured variables of any type. `holds_lamFactsB` concludes that every
fact that `lamFactsB` covers holds, and the list of rules of an input (`coveredITExt`) has it.
Nothing is assumed of the graph of function values.

The link reads a function value of the query in one of two ways, as an integer code or as a closure
that applies the graph (`mkClo`), and the theorems are of both (`Inox/Joined/LamRuns.lean`).

What is false, and what the checks ask instead:

- **The lowered body may have a value where the body of the input has none.** The lowering of
  `let x = 1 / 0 in y` is `y`. `reflB` (`Inox/Joined/Reflect.lean`) checks that each part of the body
  that can have no value is read by the lowered body, so that the two fail together.
- **An application to an integer that stands for no function value fails**, where the body may
  ignore its argument. The rule of failures is for arguments of types without function values
  (`lamArgsB`, `Inox/Joined/ArgKinds.lean`): the primitive types, tuples, and datatypes, recursive
  ones included.
- **Different lambdas may have one code.** `y => y + 1` and `y => 1 + y` are one function, so a graph
  may answer them alike. The rule that compares lambdas by their closures is `lamApartRule`, a rule of
  its own with `LamsApart` as its premise.

The table starts from every lambda equation of the certificate (`lamEqs`), whether the query reads
the code of the lambda as an integer or as a function value.

**The lambdas that the bodies of functions create.** The value of such a lambda is that of a function
symbol at the values that it captures, which are the arguments of an instance of the function
(`liftCodesOf`). They have the same properties, by the same theorems, at any captured terms that
stand for values of the input (`capTermB`). For a captured function value this is a condition: the
term is an integer of the script, an integer that no function value has as its code is possible, and
the applications of a lambda that captures it are then not those of its body. The check takes

- the variables of function values of the input, and of the lambdas that the link knows
  (`capCodeB`);
- calls of functions of the input that always give a value (`classOf`, `Inox/Joined/Valued.lean`),
  such as a composition of functions, at arguments that it takes. A call that may give no value is
  excluded, since the script says nothing of such a call;
- constants that a step of the certificate defines as such a term, such as another lambda that the
  same body creates. The rules ask for these definitions as a guard of the lambda.

The lambda may capture variables that lets of the body bind, of any types. The query passes the
function symbol the arguments of the instance only, so the link reads the lambda with these lets
around it (`Link.ld`), and the function stands for the closure that the lambda has with the values of
the lets (`letsFn`, `Inox/Joined/LetVals.lean`). The theorems are:

- values of the same codes give the lets values of the same codes, or none (`let_val`), so the
  function is one of the codes of the arguments (`letsFn_code`);
- the applications of the lambda are those of the lambda with the lets at the front of its body,
  whether the lets have values or not (`letsFn_apply`). This asks that no let binds or reads a
  parameter of the lambda (`letsIn`).

A lambda that the body of another lambda creates is the function symbol of its own captures, among
which are the parameters of the outer one. The certificate names no such lambda, so the checker finds
it by the definition of the function (`Inox.liftNested`, `Inox.nestedDefs`), and the link by the
equation of the outer lambda (`nestedLams`). The lambdas that a lambda of a constraint creates are
read in the same way: the outer one is a constant of the query, which the checker matches with a lambda
of the constraints (`Inox.queryCall`), and the inner ones are functions of the constants of the query
and of the parameters that they capture (`queryLifted`).

**Operations that Inox makes lambdas.** An operation of the body of a lambda that may fail, such as
`(mod x y)`, is a lambda of its own in the script, `(lambda ((v Int)) (mod v y))`, applied to the
operands that have a variable of the lambda around it. So the body of the input is compared with these
applications in the places of the operations (`opBodies`). `applyOps_vals` (`Inox/Joined/LamBeta.lean`)
states that the two bodies have the same values, wherever the operation is and whether the
evaluation reaches it or not, so that both the unfoldings and the failures transfer. The operations are
divisions, applications of function values and calls of uninterpreted functions.

**The bodies that Inox simplified.** Inox simplifies the functions and the constraints of the input
before it unfolds them, so a lambda of the script may have another body than that of the input:
`m + a + a` is `(+ m a a)`, and a local function is replaced by its lambda. The certificate gives the
steps, and `simpBodies` (`Inox/Joined/LamSteps.lean`) takes those that are in the body of the lambda,
or in the lets around it, each where its check accepts it. The unfolding needs one direction: wherever
the application of the lambda of the input has a value, that of the lambda with the simplified body
has the same value (`runTo_of_simpBodies`). Where the result is of a primitive type or a tuple, the
steps may also change the bodies of the function values that the body makes on the way
(`ext_stepResTy`). The rule of failures needs the other direction, which the steps have that keep the
results both ways (`runTo_of_simpBodiesRev`).

A step may also be at any position of the body, inside of the arguments of calls and of other lambdas,
with the types of the variables and the conditions around it (`lamStepAt`, on the same `stepIn` as the
steps of the constraints, see [input.md](input.md)). The body type checks where its variables have the
types that their kinds in the query tell (`bodyTys`), and its values must be of a type without functions
and propositions (`sameValTy`), as those are then the same and not only up to the bodies of function
values (`vr_same`). For the other direction, the step back from the result gives the body
(`lamStepBack`).

**Which applications the facts may speak of.** An unfolding holds where evaluation goes through the
application. `lamCalls` (`Inox/Rules/LamReach.lean`) follows the evaluation through the bodies of
lambdas: from the calls that it goes through, an application of a known lambda adds the calls of the
body at its arguments, so an application inside the body of a lambda, or of the result of a call, is
covered too.

**Bodies that the solver simplified.** The equation of a lambda that a function creates is that of the
instance, where captured values may have been folded in: a lambda that captures one value twice, or a
value that is also a literal of its body, can't be read back from it. The certificate has the
equation of the function that lifts the lambda (`TermSteps.lifts`), and `liftLams` reads the body
from there, and from the instance where the two differ.

**Lambdas that are equal.** Two lambdas of one body are equal where the terms that they capture are
(`lamPairs_eq`, [`Certify/LamPairs.lean`](../Inox/Certify/LamPairs.lean)): the two bodies are compared
after the simplification of the input, up to the names of variables, and the pairs of captured terms are
those that this match pairs. Where the results are function values or hold some, and the input doesn't compare
functions by their results (`resOkB`), the bodies are compared as the input has them, without the
simplification. A lambda whose body has a term of the variables that it captures alone, such
as `2 * c` in `x => 2 * c + x`, has the code of the lambda that captures the value of this term
(`LamSrc.lift_coded`, [`Certify/LamHoles.lean`](../Inox/Certify/LamHoles.lean)), so two lambdas may also be
equal where they capture other variables, or where one has a literal in the place of a variable of the
other: `x => x + 3`, and `x => x + n` where `n` is 3. The terms may also be in lambdas of the body, at any depth
(`nestOk_same`, [`Certify/LamNest.lean`](../Inox/Certify/LamNest.lean)): evaluation then gives closures that
capture other values, which are of one class as their results are (`csame_of_at`,
[`Joined/SameAt.lean`](../Inox/Joined/SameAt.lean)). The lambdas that are compared are those of the query and
those that a clause names by a call of the function that lifts them (`lamNamesOf`). Logos reads some operations with their units, `(* a b)` as
`(* a (* b 1))`, which the comparison takes into account (`unitT`,
[`Rules/Units.lean`](../Inox/Rules/Units.lean)).

**Lambdas that only apply a function.** `x => g(x)`, where the lambda captures `g`, has the results of `g` and
fails where `g` does, so the two have one code (`LamSrc.etas_eq`,
[`Certify/LamEta.lean`](../Inox/Certify/LamEta.lean)), whatever the program compares functions by. The body may be
such an application only once simplified.

**Functions that return function values.** The applications of the codes that a dispatcher returns are
those of another dispatcher, that of the type of the result (`Link.resCode`, `Link.wr`), to any depth
of currying. Inox types such a result where it types the function value and its arguments
(`codeTy_res`).

**Partial functions.** The theorems ask that every question of the evaluation is decided (`Decides`),
which holds of every program (`decides`, by `Inox.Complete.good_of_detC`), so the rules cover the
programs whose functions may not terminate.

## Steps that depend on each other (`Inox/Rules/Blocks.lean`, `Inox/Rules/Arrange.lean`)

- **One meaning per target.** A target of an `Enables` step means that the calls that it starts give
  values, or that one of its blockers holds (`StartMeans`). `semTargets` picks which: the first
  where its blockers reach its calls, and the second elsewhere, such as for the target of an
  instance of a quantifier, which starts no call.
- **Blocks.** Steps that depend on each other are introduced together: `blocksOf` groups the steps
  whose symbols earlier steps mention, and `extend_sat_block` gives the targets with a semantic
  meaning theirs, and every other symbol of the block, a Boolean, its value in the least fixed point
  of the definitions and of the disjunctions of blockers. `blockMonoB` checks that these are
  monotone in the symbols of the block. A step alone is a block of its own, as before.
- **The steps as arranged.** `arranged` gives a target that means its blockers all of them, those of
  the clauses `(=> b c)` that a later `Enables` rule adds included, and puts the steps that then
  depend on each other next to each other. `Inox/Rules/Model.lean` holds of any steps that have the
  assumptions of the proof as clauses (`closedCheck`), so that nothing relies on the arrangement.
- **Equality-aware `Enables` (`Inox/Rules/CycleBlock.lean`):** `enablesEqB` closes call arguments
  under chains of equalities and bounded `Apply` congruence in `p.under b` (`eqClose`, `termEqAltsK`,
  `callEqAlts`), proved sound in `Intended G O P D S Γ env r` (`holds_enablesEqB`).

## Remaining fact families (`Inox/Rules/FactRules.lean`)

- **Guarded ADT invariants & recursive field refinements:** `adtInvFunOkB` (via `pureRefPredB`,
  `symInvLeafOkB`, and `symInvOkB`) recognizes computable ADT invariant functions verified sound
  by `adtInv_sound`, and `AdtInvsOk` packages verified invariant pairs alongside constructor
  `Refinement` chains. `collectTypedTerms` and `adtFactsUnder` harvest guarded ADT invariants and
  constructor/selector subfield refinement facts along reached terms (`collectTypedTerms_sound`,
  `adtFactsUnder_sound`).
- **Assumptions, root facts, uninterpreted calls and unreachable paths:** `pathContextClauses`
  collects the clauses without binders that hold along the path of a fact: the root clauses and
  definitions of the steps, the equations of the calls that the path reaches, the assumptions of
  the query and of bodies (`assumeQueryFactsUnder`, `assumeBodyFactsUnder`), the failures
  (`failsAtTermsIn`) and the invariants of datatypes (`adtFactsUnder`). `factTermB` then proves the
  fact from them, or shows that its path can't be reached (`unreachPathB`)
  (`factTermB_sound`).
- **The rule:** `factRulesWithB` and `factRulesB` are sound in `Intended G O P D S Γ env r`
  (`holds_factRulesWithB`, `holds_factRulesB`), and `ruleFacts` makes them a `FactRule` (see
  [the rules theorem, once](#the-rules-theorem-once)).

