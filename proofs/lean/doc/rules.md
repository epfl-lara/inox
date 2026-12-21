# The rules of the unrolling, one soundness lemma per kind

The plan for proving the rules of the unrolling sound kind by kind, rather than recognising the
facts of each certificate. `Inox/Rules/` holds what is done of it.

## The claim

The README of the certificates (`src/main/scala/inox/solvers/certificates/README.md`) and
`unrolling/RuleKernel.scala` say what the unrolling relies on: **every clause of the script holds
under the intended interpretation of every solution**, where a blocker holds iff evaluation reaches
the path it guards and a call term is the value of the call. Each of the 17 kinds of `RuleKernel` says why its clauses hold under that
interpretation, in one sentence.

The Lean checker doesn't prove that sentence per kind. It proves it for 4 kinds by construction
(`Define`, `Hypothesis`, `Root`, `Outside` are fresh-symbol steps), for 2 in every model
(`Congruence` and `Decreases`), and for the other 11 it recognises the
individual facts that a certificate has (`reachedCoveredT`, 30 recognisers and clause families,
below), and leaves the rest to `TrustedFacts`. A recogniser looks at the
terms of one fact and rebuilds, from the shapes of the clauses around it, what the template's
source already says: which path a blocker guards, which call or assumption it reaches.

The direct route:

> **Theorem (rules).** Let `σ` be a solution of the query, and `M σ` the intended model of `σ`
> extended to every symbol of the script by its meaning. If every template's clauses are those of
> its source (`sourcesCheck`, the check of `Sources.scala`, on terms) and every rule passes the check of its
> kind (`kindCheck`), then every assert of the script holds in `M σ`.

With `no_model_of_accept`, the query has no solution. Trust is only what the kinds need of the
solution and the program, as named hypotheses that the link already discharges (below), and the facts of rules that fail their kind check, counted as today.

## The intended model, extended to the script's symbols

`doc/bridge.md` ("The intended model") gives `M σ` on the variables and the functions: `Agrees`
of `Reached/Steps.lean`. The script has more symbols: blockers, local values of instances, Enables
targets, literals of `Define` and `Hypothesis`, skolems, witnesses, representatives of lambdas,
unconstrained symbols. Today each is any value that its clauses allow (`Step.Only`), and facts must
hold in all such models. Here each gets one value, its meaning:

| Symbol | Meaning in `M σ` | Read from |
| --- | --- | --- |
| a local value `v` of instance `I` (result of a subexpression, nested call, constructor) | its meaning term at `I`'s arguments, evaluated in `M σ` | `Meanings.meanings` (exists), checked by `sourcesCheck` |
| a local blocker `b` of `I` at path `π` | `start I ∧ cond π`, its definition `(and p c)` evaluated in `M σ` | the source's blocker definitions `(= b (and p c))`, merges `(= (or b1 ..) m)` |
| the start of instance `I` (an Enables target, a Root) | semantic: for a `function`/`definition` source, the call gives a value (`Called` of `Reach.lean`, at the values of `I`'s arguments); for an `expression` source, the expression is `Ok true` | the template of the rule |
| `Define` literal | its value under its guard, as now | the rule |
| `Hypothesis` literal | `false`, as now | the rule |
| skolems of a `Counterexample` instance, `Outside` element | as now (`skolem_extends`, `outside_extends`) | the rule |
| `Witness` arguments `ws` | a distinguishing input of `f1`, `f2` where they differ, anything otherwise | the rule (new: a step, not a fact) |
| `SameLambda` representative | the lambda's value | the rule (already a step) |
| an invariant symbol `inv$T` declared without a body | the program's invariant of `T` (the `invariants` of the lowering witness) | `(lowering (invariants ..))` |
| a typing symbol (`tp!k`, typing functions) | `has_type` of its value at its type, not `true` | the template's `where` meanings |
| unconstrained symbols (`rest`, `diverges`, open typings) | the meaning their junction states (`rest` of a dispatch: true) | `(unconstrained ...)` and `OpenJunctions` |

The start of an instance is the one symbol whose meaning is semantic rather than a term: it is
what the call or expression evaluates to, not the disjunction of its first enablers as
`Step.Only` has it today. Everything else is defined by a term over earlier symbols, in the order
of the steps, so `M σ` is well defined without a fixed point, and a cycle of Enables rules is no
problem. Today the second Enables rule of a target is a fact that nothing covers (coverage.tsv,
`Enables`), because the target only means the disjunction of its first blockers. Under the
semantic start it holds by the Enables lemma like the first one.

All the reachability reasoning moves into one lemma, the Enables lemma:

> **Lemma (Enables).** For an Enables rule `(=> b c)`, where `b` is a local blocker of instance
> `J` on path `π` of `J`'s source, and `c` the start of instance `I`: if `J`'s start holds in `M σ`
> and so do `π`'s conditions, then `I`'s start holds. The check (`enablesCheck`) is that `I`'s
> source is the call or expression that `J`'s source reaches on `π`, at `I`'s arguments.

Proof: `called_of_reaches` and `called_of_call` (`Reach.lean`, exist) on `J`'s own source term,
with the path's literals as `K`, and `Mono` for fuel. It replaces the `Paths` / `guardedCalls` /
`reachedBy` / `closeK` machinery of `Reached/Check.lean`, which finds the same paths by matching a
fact's terms against every equation of the program, rather than reading them from the template
the fact comes from.

## The source check

`Sources.scala` checks that each template's clauses are those of its source, on the text, with a
normaliser of its own. Porting that text-level check as is would leave a 600-line normaliser to
prove sound against nothing. The Lean checker already has each template's source as a Logos term
(`Checked.sources`, `lambdaSources`, `expressions`, read into `TermSteps.equations` and `query`),
read back to the semantics (`back`, `sourceCheck`), and the meanings of the local symbols
(`Meanings.lean`, `Checked.defined`). So the source check is written on terms, as
`Inox/Sources/Check.lean`, following the clause shapes of `Sources.scala` (blocker definitions,
merges, values on a path, assumptions on a path, the call's value, `(=> start t)`,
`(=> fail start)`), with the reasoning on paths done by `reachesW`/`assumesW` of `Reach.lean` on
the template's own source instead of `Logic.simplify`. Its theorem, in `Inox/Sources/Sound.lean`:

> **Theorem (source).** If `sourceClausesCheck T = true`, then for every instance `I` of `T`, in
> a model where `I`'s arguments have values, its local symbols their meanings and its start its
> semantic meaning, each clause of `I` holds.

Its proof is the agreement theorem (`Bridge/Agreement.lean`) and `called_of_call` along the
source, plus: an assumption reached with `Ok` holds (it would be `Stuck` otherwise), a branch's
value is the value of the branch the path takes, and substitution commutes with evaluation
(`eval_subst`, exists). Where the Lean and Scala checks disagree on a corpus template, that is a
finding to look at, not a reason to copy the normaliser.

## The 20 statements

Each kind gets `Inox/Rules/<Kind>/Check.lean` (what `kindCheck` asks beyond `ruleClauses`) and
`Inox/Rules/<Kind>/Sound.lean`, one lemma of the shape

```lean
theorem <kind>_sound (hk : kindCheck r src ρ = true) (hσ : Solution σ) (hyps : <its hypotheses>) :
    ∀ t ∈ ρ.clauses, __smtx_model_eval (M σ) (__eo_to_smt t) = .Boolean true
```

and `Inox/Rules/Table.lean` dispatches by kind name, as the tag table and `Steps/Table.lean` do.

| Kind | Statement: in `M σ`, the clauses hold because | Hypotheses (owner) | Replaces |
| --- | --- | --- | --- |
| Define | the literal is its value under its guard | none | `define_*_extends` (kept) |
| Enables | `b` true means `J`'s start and `π`, so `I`'s call is reached in an `Ok` evaluation (lemma Enables) | none | `enables_extends`; the uncovered cyclic Enables facts; `guardedTrue` |
| Hypothesis | the literal is false | none | `hypothesis_extends` (kept) |
| Root | the query holds (`σ` is a solution); a free variable's typing holds of a typed solution | typed solution for typing roots | `root_extends` (kept) |
| Unfold | theorem source at the call's instance: the start means the call has a value, so its body's clauses hold | none for the fragment; RaOk/SetOkN for refined calls (link) | `unfoldB` outside the fragment, `guardedEq`, `Paths.assumed`, `Paths.refined`, `Paths.bodyInst`, `bodyInst2`, `Paths.lamEq`, `Paths.lamClos`, `substituted`, `substitutedE`, `foldedE`, `guardedSubst`, `plainSubst`, `valueClauses`, `substClauses`, `instanceFacts`/`verify` (kept as a fast path), `closFailClauses`, `closValClauses`, `closHoldClauses`, `closCallClauses`, `lamClauses` |
| Instance (expression) | theorem source at the expression's instance: the query holds, a typing holds of a typed value, closures are their values where created | typed solution, RaOk, SetOkN (link) | `Paths.assumedQuery`, `Paths.refinedA`, `typedFn`, `fieldClauses`, `refClauses`, `setCoveredByN`, `predEq`, `exhaustClauses` |
| Instance (axiom) | the quantification holds where its path is reached, so each instance on matched terms holds, or fails as `failure` says | none | `Paths.instQuery`, `instE` |
| Instance (counterexample) | skolems chosen as the counterexample where the quantifier is false | none | `skolem_extends` (kept), `cxInst` |
| Typed | `blocker` reaches a free value `w`, which a typed solution makes of its type, so `has_type w T` is true | typed solution; RaOk/SetOkN for refined components (link) | `typedFn`, the typing tags of the tag table that are typings of free values |
| Holds | the quantification is reached in a position that must hold (a conjunct of the query, an assumption) on the way to `Ok true`, so it holds | none | the clauses of `Holds` that today come only inside instances (`instQuery`) |
| Unreachable | `literal` is the blocker of a call whose ground arguments fail (a call that gives a value has arguments with values), or a failure of a template that isn't a body (a solution doesn't fail) | none | `Paths.unreach`, `Paths.failsAt` |
| Decreases | `diverges` is true where a call doesn't return, and ranks are evaluation depth; captured functions before lambdas by size, under intensional equality only | none | the unconstrained-`diverges` root step (kept); `ordClauses` for captures |
| Congruence | evaluation is a function of its operands, and functions respect the equalities they're given | equality laws (below) | `congB` (kept) |
| Outside | as now | none | kept |
| Witness | `start` means `f1 ≠ f2` where they need a witness; under extensional equality distinct functions differ on some input, which `ws` is (a step) | extensional function values (`AppExts`, link) | `witClausesV`, `WitsV`, `WitOk` |
| Reflexivity, Symmetry, Transitivity (no longer emitted: the solvers compare the values of quotients) | `eq` means the type's equality, an equivalence relation | equality laws (below) | `reflClauses` for Reflexivity through a dispatcher (proved, no law assumed); nothing yet for Symmetry and Transitivity |
| Dispatched | `rest` means the caller is a function value not yet found; an application reached has a function value, so `rest` is true or the blocker false | none | the unconstrained-`rest` root step (kept) |
| DispatchFailure | an application dispatched to a lambda evaluates its body, so it fails iff the body does | none | `closFailClauses`, `lamClauses` (their failure half) |
| SameLambda | as now (a step) | none | kept |
| LambdaEquality | intensional: lambdas are equal iff body and closures are; otherwise equal closures and body give equal lambdas | intensional or extensional function equality as the program says (`fe`) | `lamEqClauses`, `LamSame`, `lamNe`/`lamApp` special theorems in part |

Plus one that isn't a rule: the **completeness assumptions** of the refutation (`OpenJunctions`,
`AssumedComplete.Always`: `reads`, `equalLambdas`, `typedResults`). Each is an assert, so it needs
the same lemma: the junction's `rest` meaning is what the assumption says in `M σ`. Three
statements, in `Inox/Rules/Complete/`.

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

The kinds of the base theorem are a rule, `ruleIT` (`coveredITX`). A new family is one more `FactRule` from its soundness lemma (`holds_…`), not
one more theorem with the shared hypotheses.

## What this changes

- New: `Inox/Sources/{Check,Sound}.lean`, `Inox/Rules/Model.lean` (`M σ`), the Enables lemma, `Inox/Rules/<Kind>/{Check,Sound}.lean`, `Inox/Rules/Table.lean`, and one theorem
  `no_solution_of_rules` beside `no_solution_of_reachedTr`, with `TrustedFacts` over the facts
  whose rule fails `kindCheck`, counted as today. Its hypotheses are those the link already
  discharges (typed solution, RaOk, SetOkN, AppExts) plus the equality laws.
- Unchanged: `Accept`, `Checker` (`ruleClauses`), `Terms`, the fresh-step framework (it stays for
  the existing theorems), the final theorem families. The final theorem picks which script
  theorem the final theorem composes with.
- Retired once `no_solution_of_rules` covers what `reachedCheckU` covers: the recognisers in the
  last column. Not before.
- Emitter: nothing. The source, the meanings (`where`), the `made` symbols
  and the unconstrained symbols are all recorded already. If `sourcesCheck` finds a template whose
  clauses aren't those of its source, that's an emitter bug to fix in Inox, not a checker case.

## Open questions

1. **Equality laws (decided: a stated condition `EqLaws P`).** This question and `EqLaws` are about
   the certificates before quotients (`IsQuotient`), whose values the solvers compare with their own
   equality: the three equality kinds are gone, and what the solver assumes of quotients is stated
   in `semantics.md` (Admissible programs). `RuleKernel` said "the equality rules assume that custom equalities are
   equivalence relations, and Congruence that functions respect them. Nothing checks either."
   The semantics (`semantics.md`, Equality) calls the sort's equality function, so nothing in the
   semantics makes it an equivalence. Reflexivity, Symmetry, Transitivity and Congruence on custom
   equalities can only be proved under that as a hypothesis. The proposal is a named condition of the
   theorem, `EqLaws P`, like the `SetRefs` conditions (true of structural equality, which is proved;
   for custom ones it's what Stainless's `@law`s on `equals` state), counted in `inox-solution`
   only for certificates that use a custom equality. The alternative is no custom equalities in
   these four kinds, leaving their facts trusted.
2. **One model instead of all models.** Today a fact must hold in every model of the clauses
   before it (`Holds Good`), which is why the cyclic Enables facts and the witnesses can't be
   proved. The kinds theorem proves the asserts in the one model `M σ`. That is the README's
   statement and enough for `no_model_of_accept`, but it means `no_solution_of_rules` is a new
   script theorem, not new cases of `reachedCoveredT`. 

## Order of work

1. `Inox/Rules/Model.lean`: `M σ` and the semantic meaning of starts.
2. `Inox/Sources/Check.lean`: the source check on terms, run on the corpus to confirm every
   template passes (measured, but not as the goal: a failure is an emitter bug or a gap in the port).
3. `Inox/Sources/Sound.lean` and the Enables lemma.
4. The kinds that only need the Enables lemma and the source theorem: Unfold, Instance, Enables,
   Unreachable, Holds, DispatchFailure, Dispatched.
5. The kinds with solution hypotheses: Typed (with `SetOkN`), Witness,
   LambdaEquality, then the equality kinds after question 1.
6. `no_solution_of_rules` and its trust counter.

### Status

- `Inox/Rules/Means.lean`: the semantic meanings of the targets of `Enables` steps (`SemOnly`,
  `StepsSemOk`, `no_good_model_of_accept_sem`). The intended model needs no construction of its
  own: the models where the calls and the variables agree (`Agrees`) are the ones the lemmas are
  about, and a target means that each call that it guards gives a value (`callMeans`).
- `Inox/Rules/EnablesCheck.lean` and `Inox/Rules/Enables.lean`: the Enables rule for calls,
  cycles included. Each `Enables` step is checked with the steps before it (`enablesSemAll`), and
  `no_agreeing_model_of_accept_calls` concludes that no agreeing model satisfies the base, given
  the facts in the models where the targets mean their calls. `enables_fact_sem` covers an
  `Enables` fact `(=> b c)` of a target that holds where its calls do.
- The targets have mixed meanings (`mixMeans`): a target that a cyclic fact `(=> b c)` names
  (`cycTargets`) means its calls, and any other means its blocker, so its step keeps `Step.Only`
  (`OnlyNC`) for the paths of `Reached`. The top-level theorems take `RulesGood` and trust the facts
  outside `coveredMix`, which adds the cyclic facts that `cyclicFactB` shows when `enablesCheck`
  holds (`no_agreeing_model_of_accept_rules`); inox-solution counts them the same way. On
  answers-main this removes every trusted Enables fact but those of refined-boolean-results #5,
  where `enablesCheck` fails.
- `Inox/Rules/Equality.lean`: the equality rules under `EqLaws` (two parameters of one type;
  reflexive and transitive up to the translation of values, symmetric). `symmetry_fact_sem`
  proves a `Symmetry` clause from the start of the equality's template, which guards its call;
  `transitivity_eval` and `reflexivity_eval` need the calls' arguments to be values of their type.
  A `Reflexivity` rule has no blocker, so its clause holds where the equality's call at its
  terms gives a value. The certificates apply the equality symbol of a type, a variable of the
  query that its template defines as the closure of the type's equality function, through a
  dispatcher, which these lemmas don't recognize. `reflClauses` (`Inox/Reached/ReflCheck.lean`)
  covers those `Reflexivity` facts instead, from the body of the closure: `reflFact_sound`
  (`Inox/Reached/Steps.lean`) proves them where the body calls a function that `reflFns` shows
  reflexive, with no law assumed.
- `Inox/Rules/Typed.lean`: generalizes `Inox/Rules/Kinds.lean` and `Inox/Rules/Theorem.lean` in
  the intended model to arbitrary field refinements `Rf`, result refinements `Rr`, application
  refinements `Ra`, typed queries (`typed`, `AdtOk`), `bodyInst`/`bodyInst2` (when `Rf = []`),
  `substituted`/`substitutedE`/`foldedE` wrappers, `fieldClauses`, `refClausesI`, `typedFn`, and
  extra clauses `X` that hold in the intended models, and proves
  `no_agreeing_model_of_rulesITK_nf` through the rule `ruleIT`.

### Next: Unfold of lambda applications

What the corpus trusts now is mostly Unfold facts of lambda templates. In tip Closures2.scala-2,
177 of the 187 trusted facts are `(=> start (= (dyn λ x) body))` (tag `lambda body`) and the
conditions of the `assume`s of such bodies (tag `assume holds`). The lambdas' equations are in
`r.lambdas`, but `lamsOf r` keeps none of them:

- in the reading without hints of function values, no signature is a dispatcher (`app = false`),
  so the codes are integers that nothing relates to closures;
- 8 of the 11 codes are not variables of the query: they are closures that the bodies of the
  program create, which `LamClos` (a variable of `Γ` that is a closure) can't state;
- bodies that apply function values read as calls of the dispatcher, which `infer` and `tr` don't
  type.

The lemma to prove instead: a code symbol of a lambda template means the code (`funCode`) of the
closure that evaluation creates at the lambda's site. In the models where the calls agree, the
dispatcher at that code is the application of the closure (`CallsOk`, its dispatcher part). So
where the template's start holds, which means the application is reached and gives a value, its
body clause holds, and so do the conditions of the `assume`s that the body evaluates on the way.
This needs the meaning of the code symbols as a step meaning (`Means.lean`), and the dispatcher
model of function values (the intended dispatchers), which another thread proves.

#### Status of the lambda Unfold work (lambda-code-closures)

`lamsOf` and the `clos*Clauses` now prove the body clauses of the lambdas created by the query
itself, including bodies that apply other lambdas (`lamApp`), lambdas whose codes are variables of
the query (`LamCap`: such a variable is the value of its lambda), bit-vector arguments and
function-valued fields. On tip Closures2.scala-2 this leaves 55 uncovered facts (from 187), on
Closures2.scala-3 93 (from 189). What remains is one gap, seen two ways:

- lambdas created by function bodies (`diff`, `intersection` in Closures2-2: `lambda!7`, `lambda!9`,
  made by the `Unfold` steps of those functions), whose bodies read the arguments of the instance
  (`lt!1`, `(intersection!0!0 lt!1 …)`);
- applications of function values reached through fields of sets (`(f!55 set123)` in
  Closures2-3).

Both apply a function value that the SMT side knows only by its code. A code says nothing of how
its value applies unless the coding does: under the extensional coding equal codes apply alike
(`Inox/Extensional.lean`), under the classes coding equal codes are equivalent closures, which
apply alike only by a version of `apply_respects` (`Inox/Equivalent.lean`) for `fapply`.

The plan, by the meanings of `Inox/Rules/Means.lean`:

1. `AppInj`: function values of a dispatcher's type with equal codes have the same results under
   `fapply`, a named hypothesis needed only where these clauses are used; it holds of the
   extensional coding. (Later: discharge it for the classes coding by porting `apply_respects`.)
2. The start of a lambda-application template means that the application is reached and gives a
   value (`callMeans` already reads dispatcher applications: `Called` takes `SRes`'s `fapply`
   case); `enablesSemB` must see the application through the equalities that make its callee a
   code (`lt!0 = diff(…) = fun1(lambda!7, …)`).
3. The code symbols that a step makes mean the codes of the closures that evaluation creates at
   the lambda's site, with the instance's arguments for the function's parameters.
4. Under its start, a body clause holds: the application gives a value, by `AppInj` the closure of
   the site gives it, and its body, read with the instance's arguments in place of the parameters
   (a substitution lemma), has that value in the model.

#### The lemmas of the lambda rules (`Inox/Rules/LamUnfold.lean`)

Each lemma says that the clause of its rule holds in a model where the code of each lambda is
that of its closure (`LamAt`) and the dispatchers and failure functions are as `CallsOk` says.

| Rule | Lemma | Hypotheses on the coding | Status |
|---|---|---|---|
| Unfold, of a lambda application | `lam_unfold` | `AppInj`: equal codes give values with equal codes | builds; `AppInj` for the classes coding is the port of `apply_respects` to `fapply` (separate thread) |
| DispatchFailure | `lam_fails`: the failure function at the code is true iff the body has no value | none | builds |
| Dispatched | none needed: `rest` is the unconstrained root symbol, `true` in the intended model, which makes `(=> (not rest) (not blocker))` hold | none | by meaning |
| LambdaEquality, equal closures give equal lambdas | `lam_eq_ext` (via `ev_clo_agree`): closures of one lambda that give its free variables the same values are equivalent, so of one class | none (`FunCodes.same`) | builds |
| LambdaEquality, intensional | `lam_eq_int` (equal codes: captured variables have values of one class), `lam_ne_int` (lambdas that don't match have different codes), in `Inox/Rules/LamEquality.lean` | `CodeSame`, proven for the coding by classes (`codeSame_classes`) | builds; rests on matches composing and reversing (`Inox/PairTrans.lean`) |

`AppInj` and `CodeExt` are stated by eventual values (some fuel), the form that the codings can
give: the extensional coding identifies closures with the same eventual values, and the classes
coding gives equivalent, not equal, results.

#### Steps that depend on each other (`Inox/Rules/Blocks.lean`, `Inox/Rules/Arrange.lean`)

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

#### Function-body lambda sites (`Inox/Rules/BodyLam.lean`)

- `BodyLamSpec` models lambda closures created inside `Unfold` instances of an enclosing
  function equation `fnEq ∈ funEqs r` under start literal `start` and call `call`
  (`argTerms := smtArgs call`), binding formal parameters to `argTerms` via `CapSite.caps` while
  outer query variables `Γ` fall back to their SMT constants via `capTerm`.
- Under `Intended G O P D S Γ env r M`, `bodyLamSpec_env_of_start` (and
  `bodyLamSpec_params_env_of_start`) uses `called_of_start` to recover typed semantic argument
  values matching `argTerms`, producing environments satisfying `EnvTy`, `SiteEnvOk`,
  `SiteTysOk`, and `CapVarsOk`.
- `bodyLamSpecs` and `bodyCapSites0` provide computable environment-free capture-site extraction
  (`lamCapI_skel_eq` proves `lamCapI` invariance in `site.env`), yielding `holds_bodyLamCap`
  under `FunCodes.classes`.

#### Remaining fact families (`Inox/Rules/FactRules.lean`)

- **Guarded ADT invariants & recursive field refinements:** `adtInvFunOkB` (via `pureRefPredB`,
  `symInvLeafOkB`, and `symInvOkB`) recognizes computable ADT invariant functions verified sound
  by `adtInv_sound`, and `AdtInvsOk` packages verified invariant pairs alongside constructor
  `Refinement` chains. `collectTypedTerms` and `adtFactsUnder` harvest guarded ADT invariants and
  constructor/selector subfield refinement facts along reached terms (`collectTypedTerms_sound`,
  `adtFactsUnder_sound`).
- **Assumptions, root facts, uninterpreted calls, & unreachable paths:** `pathContextClauses`
  assembles `noBinder` facts along `p := pathsI r` under `K` from `baseCtx`, `p.defs`,
  `substituted`/`foldedE`, unfolded `funEqs` equations (`eqInstOfCall?`), query/body assumptions
  (`assumeQueryFactsUnder`, `assumeBodyFactsUnder`), `failsAtTermsIn`, `adtFactsUnder`,
  `rrFactsUnder` (including unguarded equality-reached `rrEqDirectClauses`), and `raFactsUnder`.
  `unreachPathB` (`clashKB` / `unreachWithCtxB` deriving `false`) and `goalWithCtxB` (supporting
  `eqClose` and `termEqAltsK`) drive bounded path-sensitive peeling in `factTermWithFuelB` /
  `factTermB` (`factTermB_sound`).
- **The rule:** `factRulesWithB` and `factRulesB` are sound in `Intended G O P D S Γ env r`
  (`holds_factRulesWithB`, `holds_factRulesB`), and `ruleFacts` makes them a `FactRule` (see
  [the rules theorem, once](#the-rules-theorem-once)).

