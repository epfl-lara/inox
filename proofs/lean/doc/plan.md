# Plan, status and next steps

The state of the work on the Lean proofs. This page changes with every merge into this branch; the last
section lists the changes. [What is not proved](not-proved.md) says in detail what the theorems leave out.

Last update: January 2, 2027, 11:56 (Zurich).

## The goal

1. **Soundness.** If the checker accepts a certificate, the original Inox query has no solution, for
   inputs over every type.
2. **The converse.** The checker accepts every certificate that Inox can produce.

Both are meant for all types at once: a definition or lemma takes a type or a kind as a parameter, and a
case for integers alone counts as a gap. The regression certificates measure progress; they are not the goal.

## The design

The proof has one statement and one pipeline.

1. **Read.** `readInput` gives the problem: the program, the variables and the constraints. The kinds, the
   simplification steps and the names in a certificate are hints that nothing trusts.
2. **Simplify and encode.** Each step maps a solution to a solution. Bags are such a step.
3. **Link.** One relation between the values of the input and those of the query, by recursion on the type,
   gives a model of the query from a solution.
4. **Cover.** Each fact of the script holds in this model by a rule, or follows from facts before it.
5. **Conclude.** Logos shows that the query has no model, so the problem has no solution.

What the theorems assume is listed in [What is not proved yet](not-proved.md#what-the-theorems-assume). One of these premises is on
the input's own functions, `AssumptionsAlike`: what they assume about function values holds alike of values that give the
same results. Nothing is needed where they assume nothing about function values (`asmsAlike_of_fixed`). For the others it
is enough that no recursion reaches the assumptions, which `asmsChecked` decides, and with partial functions, that what the assumed quantifiers range over ends (`AssumedEnds`). The premise asks
only about assumptions that match one of the program's under the type bindings where they are evaluated (`AsmFrom`).

## The pull requests

| Pull request | Content | Status |
|---|---|---|
| 1 | An accepted certificate rules out every solution of the original query | Merged upstream (#813, #814) |
| 2, 3 | Quotients, one semantics of admissible function values, bags, maps with finitely many keys, and much of the converse | Merged upstream (#815 to #833) |
| Next | What `main` still lacks, see below | `twenty-seventh-batch`, with all batches before it, on top of `main`; built and measured, and `proof-gaps` is at it; the twenty-eighth is being collected on `twenty-eighth-batch` |

## Status

`main` at `13d8f3979` holds the tree that joined the lines of work, and more of the converse. It is the base of all
work from now on; `proof-lines-merged`, `proof-lines-next` and `encoder-join` are no longer continued. A comparison of the
declarations of about 600 branches with `main` leaves six pieces that it lacks:

| Piece | Branch | Status |
|---|---|---|
| Uninterpreted functions without parameters in definitions; steps of the simplification in bodies of predicates | `uninterpreted-constants-in-bodies` | In the first three batches, with bodies that have assumptions and bindings, and constants inside nested lambdas |
| Quantifiers over disjunctions of propositions | `quantified-disjunctions-main` | Main (#832) accepts the axiom of a witness function at plain types. The branch covers any disjunction and type parameters: to be merged with main's cases into one |
| Arguments at which two function values differ | `function-value-witnesses` | In the first two batches |
| Inputs with bags and quotients: more encoded inputs accepted, invariants that are always true, comparisons of such bags | `encoded-input-results`, and an arm on the encoded input | The comparison of bags (`quotient-arm-encoded`) is in the first batch, bags of quotients in the third; more encoded inputs, quantifiers over bags and guarded interpretations under partial functions in the fourth |
| The rules that introduce symbols are accepted, a faster search, the marks of lambdas that the solver makes | `introducing-steps-accepted`, `compute-types-once`, `quotient-made-lambda-marks-main` | In the first two batches |
| Normal forms of maps with finitely many keys | `finite-key-normal-forms-bridge` | Main (#832) has equality by normal forms where keys are infinitely many or all covered. The branch has the tables for finite keys and their lowering: to be put on main's lemmas |

### Checks

| Commit | Full build | Regression certificates proved | Quotient certificates accepted |
|---|---|---|---|
| `1f0d6f607` | Passes, 6,013 modules, no `sorry` | 399 of 444 (27 refused, 18 in files that take over 200 seconds) | not measured |
| `3faa6377c` | Passes, 6,023 modules, no `sorry` | 399 of 444 | not measured |
| `823e319e7` | Passes, 6,057 modules, no `sorry` | 402 of 444 (29 refused, 13 in files that take over 200 seconds) | 4 of 42 |
| `19dcbe01a` | Passes, 6,060 modules, no `sorry` | 403 of 444 (28 refused, 13 in files that take over 200 seconds) | 4 of 42 |
| `a40b2f226` | Passes, 6,064 modules, no `sorry` | 403 of 444 (27 refused, 14 in files that take over 200 seconds) | 37 of 42 |
| `1819c60db` | Passes, 6,096 modules, no `sorry` | 466 of the 509 newer ones (see below) | 39 of 42 |
| `8890836ac` (`proof-lines-merged`) | Passes, 6,106 modules, no `sorry` | 466 of 509 | 39 of 42 |
| `14f1cc54e` (`proof-lines-next`) | Passes, no `sorry` | 470 of 509: five more, one lost | 39 of 42, the same ones |
| `13d8f3979` (`main` of epfl-lara) | Passes, no `sorry` | 471 of 509: two more, one lost | 39 of 42, the same ones; one needs 73 seconds |
| `42fb91af6` (first batch) | Passes, no `sorry` | 471 of 509, the same ones | 39 of 42, the same ones |
| `c0b0e81f1` (second batch) | Passes, no `sorry` | 472 of 509: `Weird` is new, none lost | 39 of 42, the same ones |
| `19c48877d` (third batch) | Passes, no `sorry` | 474 of 509: both of `domain-bag-with-refined-elements` are new, none lost | 39 of 42, the same ones |
| `e8f320f55` (fourth batch) | Passes, 9,676 modules, no `sorry` | 480 of 509: all five of `expressions/bags` and `reads-of-nested-collections` are new, none lost | 40 of 42: `lamq` is new |
| `af013f136` (fifth batch) | Passes, 9,684 modules, no `sorry` | 481 of 509: `dependent-not-lucky`, lost since `14f1cc54e`, is proved again, none lost | 40 of 42, the same ones |
| `29f8537ac` (sixth batch) | Passes, 9,721 modules, no `sorry` | 493 of 509: all twelve of `extensional-lambdas-on-functions-and-abstract-values` are new, as their check now takes 55 seconds; none lost | 40 of 42, the same ones |
| `f869c5e9f` (seventh batch) | Passes, 9,729 modules, no `sorry` | 493 of 509, the same ones | 40 of 42, the same ones |
| `94e8b8af1` (eighth batch) | Passes, 1,310 modules of Inox compiled one by one, without `Closed` | 494 of 509: `extensional-total-functions-in-a-stream` 1 is new, none lost; the twelve of `extensional-lambdas-on-functions-and-abstract-values` took 66 seconds in this measurement, over the limit | 40 of 42, the same ones |
| `a1405f95d` (ninth batch) | Passes, 9,783 modules, no `sorry`, without `Closed` | 494 of 509: the twelve above take 57 seconds again; none lost against the seventh batch | 40 of 42, the same ones |
| `029828c7a` (tenth batch) | Passes, 9,808 modules, no `sorry`, without `Closed` | 494 of 509, the same ones: the twelve above were accepted in a second run, in 54 seconds, after they passed the limit in the first | 40 of 42 |
| `0c65bd93a` (eleventh batch) | Passes, 9,848 modules, no `sorry`, without `Closed` | 494 of 509, the same ones, with the repair `9650a13de` of one definition of `Terms`; without it, `quantifiers-over-bodies-with-lambdas` 5 and `Predicate-0` are lost | 40 of 42, the same ones |
| `8203a001a` (twelfth batch) | Passes, 9,869 modules, no `sorry`, without `Closed` | 494 of 509, the same ones, in one run: the twelve of `extensional-lambdas-on-functions-and-abstract-values` take 47 seconds | 40 of 42 |
| `d11ca66cc` (thirteenth batch, `proof-gaps-built`) | Passes, 9,871 modules, no `sorry`, without `Closed` | 494 of 509, the same ones: the twelve above passed the limit in the measurement, beside a compilation, and are accepted in 51 seconds on their own | 40 of 42, the same ones |
| `4500e65b3` (fourteenth batch) | Passes, 9,885 modules, no `sorry`, without `Closed` | 493 of 509: `flatmap-is-associative` is lost, which the fifteenth batch repairs; the twelve above take 44 seconds | 40 of 42 |
| `ec9f83886` (fifteenth batch) | Passes, 9,921 modules, no `sorry`, without `Closed` | 493 of 509: `flatmap-is-associative` and `sort-preserves-content-2` are back, `commutative-rotate-associative` and its version on integers are lost (see the changes) | 40 of 42; `QuotientExtra-higher` 31-21 and `b6`, which are outside this set, are accepted again |
| `f8dca8ead` (sixteenth batch) | Passes, 9,983 modules, no `sorry`, without `Closed`, which compiles against a Logos whose soundness is an axiom | 495 of 509: both of `commutative-rotate-associative` are back, none lost; the best so far | 42 of 42 for the first time, and `QuotientExtra-higher` 31-21, `b6` and `QuotientUserLaw` 30-1, which are outside this set |
| `7b10fc585` (seventeenth batch) | Passes, 10,015 modules, no `sorry`, without `Closed`, which compiles against a Logos whose soundness is an axiom | 495 of 509, the same ones: 13 of them, in `extensional-lambdas-on-functions-and-abstract-values` and `sort-preserves-content-2`, passed the limit in the measurement and are accepted in a run without it. The machine was slower: the sixteenth checker needs 66 and 77 seconds for them now, and this one 63 and 69 | 42 of 42, and all of the seven inputs outside this set, with `b1`, `b3`, `b4` and `b5` |
| `da1d65661` (eighteenth batch) | Passes, 10,052 modules, no `sorry`, without `Closed`, which compiles against a Logos whose soundness is an axiom | 495 of 509, the same ones: `sort-preserves-content-2` passed the limit in the measurement and is accepted in 59 seconds on its own. The twelve of `extensional-lambdas-on-functions-and-abstract-values` take 47 seconds, down from 63 | 42 of 42, and the three outside this set, and four more inputs with bags |
| `4e4ee5557` (nineteenth batch) | Passes, 10,121 jobs, no `sorry`, without `Closed`, which compiles with its new statement against a Logos whose soundness is an axiom | 495 of 509: `Instantiation-0` is new, and `lambda-under-a-let-of-a-function` is lost (see the changes); `sort-preserves-content-2` is accepted in 60 seconds on its own | 42 of 42, and the same seven outside this set |
| `1242ac205` (twentieth batch) | Passes, 10,186 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 496 of 509 within a minute each: `lambda-under-a-let-of-a-function`, `sort-preserves-content-2` and `Formulas-1` are in, and `Instantiation-0` takes 75 seconds now. CI's check on terms gives the same 505 | 42 of 42, and all 7 others. Generated quantifiers: 88 of 88 under partial functions, 87 of 88 under total ones, as Inox gives no proof of one. Nested quantifiers: all 88 of the first inputs (76 before) |
| `1b7c329d5` (twenty-first batch) | Passes, 10,228 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each: `Instantiation-0` is fast again, none lost. All 144 inputs with nested quantifiers are accepted (101 before) | 42 of 42, and the 7 extra ones |
| `c1a5525dc` (twenty-second batch) | Passes, 10,281 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each, the same ones. CI's check on terms gives 505, with the 3 known failures. 132 of the 144 inputs with nested quantifiers: 12 under partial functions are lost (see the changes), which the twenty-third batch repairs | 42 of 42, and the 7 extra ones |
| `3a8b6a428` (twenty-third batch) | Passes, 10,323 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each, the same ones. CI's check on terms gives 505, with the 3 known failures. All 144 inputs with nested quantifiers are accepted again | 42 of 42, and the 7 extra ones |
| `63d5dca16` (twenty-fourth batch) | Passes, 10,345 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each, the same ones. CI's check on terms gives 505, with the 3 known failures. All 144 inputs with nested quantifiers | 42 of 42, and the 7 extra ones |
| `20040ca7c` (twenty-fifth batch) | Passes, 10,357 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509, the same ones: `Formulas-1` went over the limit of a minute in the measurement, and is accepted in 58 seconds next to the checker of the twenty-fourth, which takes 60. CI's check on terms gives 504 in time, with the 3 known failures. All 144 inputs with nested quantifiers | 42 of 42, and the 7 extra ones |
| `38c095f71` (twenty-sixth batch) | Passes, 10,364 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each, the same ones. CI's check on terms gives 505, with the 3 known failures. All 144 inputs with nested quantifiers | 42 of 42, and the 7 extra ones |
| `281e7e524` (twenty-seventh batch) | Passes, 10,379 jobs, no `sorry`, the usual three axioms; the statement of `certify_sound` is the one of the nineteenth batch | 497 of 509 within a minute each, the same ones; sort-preserves-content-2 now takes 55 s instead of 39 s. CI's check on terms gives 505, with the 3 known failures. All 144 inputs with nested quantifiers | 42 of 42, and the 7 extra ones |

The CI also checks the order of the symbols on its own, with certificates of the newest Inox. There, the ninth and tenth batches refuse four that `main`
accepts, as a blocker joined the step of its target although it depends on it through a symbol that an instance defines. The eleventh batch repairs this. The
same check on the set of 509 accepts 505; the other files are `intensional-nullary-lambda`, `domain-set-with-refined-elements` (a step that
the checker only trusts) and `Instantiation`, as before.

The regression certificates have 60 seconds for each file.

The quotient certificates are a second set, measured since December 24. An earlier checker accepted 21 of them.
`823e319e7` lost 17 of these: under partial functions the reading didn't ask that the lowering
gets stuck where an input with quotients does, which the link of quotients needs. `82d6d3eea` repaired it.

`certify_sound_closed`, the theorem without assumptions on Logos, passes at `82a8bcbb8` and `1f0d6f607`. Its
check takes over three hours on GitHub, almost all of it for the proofs of Logos themselves. It is run again before a pull
request, and when the version of Logos or the statement of the theorem changes, not at every merge.

## Next steps

1. Get CI and `certify_sound_closed` through on the pull request. Against a Logos whose soundness is an axiom, `Closed.lean` compiles
   with the new statement.
2. Prove that the symbols of Inox have levels (`Leveled`): each step mentions no symbol of a higher level than its own, and those of its own level only positively. This is all that the
   check of the intended model asks of what the steps depend on (`intendedCheck_arranged_of_leveled`, eighteenth batch), in the place of an order. The later `Enables` rules of targets that don't mean their calls
   are accepted too, without a chain (`clausesIT_laterEnables`). The premises of those of the starts of calls (`OnlyChained`), of `Holds` (`HoldsCx`), `Unreachable` and `Congruence` (`CongCx`) are stated and proved sufficient (see below).
3. Interpretations of uninterpreted functions may have quantifiers, also for inputs with bags (`BagInterpsOk`), where they are
   instances of functions of the coverage; the interpretations of guarded functions still have to be pure.
4. Put the quantifiers over disjunctions on what #832 merged, with one definition. Use in the checker what #832 proved on its own so far and no batch uses: keys of any
   type next to quotients (`RepKindsA`), and erased evaluation of closures (`feval_erasedAt`). The closures are done (seventeenth batch). For the keys, the quotient core
   is general (nineteenth batch): map shapes carry a key type, and the lowering relates key types by any relation that keeps counts. The checker still accepts only integer,
   real and string keys next to quotients, and the port stops there, since no certificate needs more; what the rest would take is in `not-proved.md`. `RepKindsA` and the
   `AShape` shapes of `AllKeys`, which nothing used, are deleted; git keeps them if that port is taken up.
5. Finish the converse: that Inox meets the premises of the acceptance theorems, see below.
6. Change the semantics, in one round: a lambda has a type only where it captures variables of declared types (`lambda-captures-declared`), which should
   also give the declared types of the captures of quotients; building a value of a datatype requires its invariant to hold where that
   is a proposition; and functions may assume well-founded propositions about function values (done, `assumptions-about-function-values`).
   The check that no recursion reaches them is proved on that branch, for the sixteenth batch. The weaker premise is in the sixteenth batch too. Next: that the assumptions of a typed program are typed at each instance.
7. Under total functions, an uninterpreted function whose refined result applies a function parameter is refused next to bags. The guard of its results then
   calls a closure that may call the function again, so the proof needs an argument why that ends (`notes/function-parameter-guards.md` on `unint-result-calls`).
8. Take up the certificates that are still refused, and the clean-up.

### What the converse still needs

For each kind of rule there are theorems that the checker accepts its clauses under premises
([Which clauses of Inox the checker is proved to accept](accepted-rules.md)), and `coverAll` accepts a certificate whose
facts each meet these. That Inox meets the premises is not proved for any kind. What is missing, in the order in which
the parts depend on each other:

1. **The order of the symbols** (`InOrder`): each symbol comes after those that the other arguments of its step mention. Inox breaks
   it where a function has to differ from a lambda that calling it makes, and the theorems need less: `LoopsCut` ([`Loops.lean`](../Inox/Rules/Coverage/Loops.lean))
   leaves out what the blockers of calls mention, and suffices for steps of any kind ([Where Inox breaks it](accepted-rules.md#what-premises-the-others-need)).
   `RuleChecker` checks it in the tests, also for the steps of counterexamples and of local definitions, and it holds on all the suites.
   It is not proved of Inox. Since the eighteenth batch the theorems
   need less again: levels instead of an order (`Leveled`, [`Levels.lean`](../Inox/Rules/Coverage/Levels.lean)), which a model of the template generator can give by when it makes each symbol.
2. **The rules without a template** (`Enables`, `Holds`, `Typed`, `Congruence`, `Unreachable`, `Dispatched`): each premise is a chain of earlier
   steps from the blocker to what the rule says, which `Chained` ([`Chains.lean`](../Inox/Rules/Coverage/Chains.lean)) states for all
   these kinds at once, with `clausesIT_of_chained`. `RuleChecker` checks it, and the solver has no such chain for most of these
   facts when Inox applies them ([Where Inox has no chain](accepted-rules.md#where-inox-has-no-chain)). The checker now reads
   `Typed` rules of open typings as definitions, the blocker of a `Dispatched` rule as one of the last `rest` of its dispatch,
   and later blockers of an `Enables` target that don't depend on it as blockers of its step: no `Typed` fact remains, and
   every `Dispatched` fact and all but the recursive later `Enables` are chained at refutation. For
   `Unreachable`, `FailChained` ([`UnreachableChained.lean`](../Inox/Rules/Coverage/UnreachableChained.lean)) states a chain that also uses
   the clauses that rule out failures; it leaves out refutations by cases, and failures that rest on the definitions of steps.
   For `Congruence`
   of two instances of counterexamples, `CongCx` ([`CongruenceCx.lean`](../Inox/Rules/Coverage/CongruenceCx.lean)) states the premise over the
   steps that define them, and `HoldsCx` that of `Holds`; the checker decides both (`congCxB_iff`, `holdsCxB_iff`), and the test suites need neither.
3. **The templates** (`Unfold` and `Instance`): the clauses are those of the generator for the body, at the arguments. The
   premise is that the lowering of the body gives the same clauses up to the definitions of its local symbols.
   `GenClause` ([`Generated.lean`](../Inox/Rules/Coverage/Generated.lean)) states it for the connectives, the failures,
   the typings and the local definitions, `coveredITX_genEquation` for the equations of the bodies, and
   `coveredITX_genClause` covers every clause that meets it: 12,700 of the 17,512 clauses of the instances of the
   regression certificates do, and all but 36 of the others are refused by the check of the sources too. Those are
   covered by other kinds: the template of the query, instances of quantifiers, typings, bodies at calls that no start
   gives a value.
4. **The counterexamples and the axioms**, which rest on both. Each counterexample of the query is justified on its own (`cxQueryB`), by the base clauses or by a
   quantifier that the query assumes, at any type, and that one is needs no premise: the checker drops those that it can't justify (`cxsOk_choicesOf`). What is
   left for counterexamples is that their steps have levels with the others (part 1), and that the facts of their instances are covered (part 3).

5. **The link and the reading of the input.** Parts 1 to 4 are about the rules. A certificate also passes the checks of the simplification, of the
   lowering and of the types, and few of these have a converse so far: [What a certificate passes](accepted-checks.md) lists every
   check with what is proved. The largest open ones are that the link that the checker chooses names everything that a lowered expression uses, and that the query
   reads back as the expressions that the input lowers to.

A premise that `RuleChecker` checks while Inox runs is tested on every input of the test suites, before it is proved.

### Regression certificates that are still refused

The set is of an Inox with #814: 509 certificates, of which the twelfth batch proves 494. The others:

| Certificates | Why | Where |
|---|---|---|
| `extensional-total-functions-in-a-stream` 1 | The input isn't linked (the second one is now proved) | Open |
| `BinarySearchTreeQuant2` (2) | One needs an invariant with quantifiers; in the other, a predicate quantifies over refined values | Invariants with quantifiers |
| `Tutorial-0` | The input isn't linked: steps under propositional connectives and quantifiers | It needs two changes of the semantics, which are to be decided |
| `MergeSort2` (2), `split-preserves-content` | The input isn't linked, which the check says after about three minutes | `MergeSort2` needs uninterpreted constants of generic types in the encoding of bags; `split` needs results that are tuples bound by a `let`, and functions at abstract sorts. In progress |
| `PARSING/regression001` | A datatype with a map whose keys are of a type with finitely many values: it is read since the twelfth batch, but the input isn't linked | The link |
| `recursive-predicate-query` | A query that is a call of a recursive predicate: the query is accepted (`qchain`), but a predicate whose body calls a predicate is refused (`peqCheck` checks it with `pinfer … false`), and Inox keeps the calls of recursive predicates only (`FormulaSimplifier.inlines`) | Recursive predicates, to be decided |
| `ground-subexpressions-are-normalized-like-variables`, `intensional-nullary-lambda`, `hof-captures` 3 and 4, `Lambdas3` | Rightly refused: they rest on equality by syntax, on instances that may fail, or pass a proposition as a Boolean | Nothing to do |

### Inputs with quotients that are still refused

Still to do:

| Input | Where |
|---|---|
| Datatypes that hold functions, and lambdas that capture datatypes and collections, next to quotients | Partly in `main`; that the captures are of their declared types should follow once lambdas that capture propositions have no type |

Can follow:

- asserted quantifiers over sets, bags and maps that hold values of quotients, or over quotients whose representations hold some:
  the guard that says that these are their own classes would quantify over the elements of the collection;
- maps with keys of finite types next to quotients (`quotient-key-counts`).

Refused by design: a function that returns the representative itself, since it gives different results for
equal arguments.

## Changes

- **January 2, 2027, 11:56.** More in the twenty-eighth batch: the generator's model reads quantifiers as the certificates print them (`asForall`), takes any budget for refinements with calls (`budget_cost`) and has
  the refinements of refined Boolean results in `inoxOps` (`Refs`); and dispatchers take data that holds function values and quotients (`RepEqual.lean`). The last changes what the theorem assumes of the function values
  of variables (`linkI` under `InputRead.CongruentValues`): for functions on functions, or on data that holds functions, it asks related results on related arguments (`CongruentArgsAt`), which follows from what it asked before
  (`CongruentAt.args`). Found on the way: a body with any quantifier is outside of the theorem on the generator today, since `TameAt` refuses each one. What is being worked on in the model, each by one
  thread: quantifiers in bodies (`TameQ`, then the calls in the templates of quantifiers), the search for the templates of quantifiers in certificates, quotient sorts in `inoxOps` (representatives and classes), refinements
  with calls where branches are merged, and refinements with binders.
- **January 2, 2027, 11:16.** Joined the twenty-eighth batch: `KeptWays` (`accepted-premises`: conditions and arguments are asked to be kept only on the way to each call), sets, tuple selections and applications in
  invariants of data types (`rich-invariant-reads`), and refinements of the elements of sets unfolded next to quotients (`refinements-set-element-unfoldings`). The likely cause of the slower check of
  sort-preserves-content-2 is that `callReached` and `settledCalls` (`Rules/LamRule.lean`) look each condition up in all definitions; the thread that added this has been asked to confirm and repair it. Next in the generator's
  model: quantifiers, which the certificate writes as `¬∃¬` and the model doesn't recognize yet (`model-forall-form`), and a budget for refinements with calls from the order of the declarations.
- **January 2, 2027, 11:09.** The twenty-seventh batch is built and measured (`281e7e524`): see [Checks](#checks). Nothing is lost. Beyond what the entries below name, it has: refinements of constructor fields next to quotients (`Joined/RefHolds.lean`), nested merged calls in the checker (`reachedMergedN`), calls whose arguments are let variables (`SiteR.view_of_kept`, with the open premise `SiteAReplaced`), refinements with calls in the generator's model up to a budget, and tidy results asked of function values only at typed arguments (`TArgs`). The checker is slower on one large certificate (55 s instead of 39 s); the cause is being looked for. The twenty-eighth batch starts with `KeptWays`, which asks that conditions are kept only on the way to each call.
- **January 2, 2027, 09:28.** The repair of `KeptConds` is in the twenty-seventh batch (`kept-conds`, `merge-site-accept`), and the build continues with it. `CallHyp.enablesSemBP_of_checkOn` needs no
  premise on kept conditions; `MergedSitesOk` does still, through `siteAIsSite_of_kept`, and its lemmas are to be restated for the sites up to lets (`SiteA`) next.
- **January 2, 2027, 09:11.** Joined the twenty-seventh batch: lambdas in the bodies of functions that capture a bag (`functions-on-bags`); variables of data that hold both function values
  and quotients (`nested-quantifier-instances`); and the first step for functions that return records with bags: the encoded type gets an invariant that its bags have
  no absent keys (`Inox/TidyInv.lean`, `records-drop-at-constructors`), one level deep for now. The one build of the batch has started; the repair of `KeptConds`
  joins it when its thread has merged it with the rest of the generator's model.
- **January 2, 2027, 08:51.** The twenty-sixth batch is built and measured (`38c095f71`): see [Checks](#checks). Nothing is lost. The twenty-seventh batch has, in the generator's model, quotient equalities
  without the exclusion that the theorem had (`quotient-equality-generator`) and calls in terms of declared types (`model-truth-quotients`), and refined variables whose
  predicates mention other variables, next to quotients (`refinements-next-to-quotients`). The premise `KeptConds` is repaired on `kept-conds`, which its thread joins with these.
- **January 2, 2027, 07:29.** Joined the twenty-sixth batch: what the checker reads now names the template of each instance and the values of its symbols (`template-instances`), so that
  the theorem on the generator can look at each template once; lambdas that apply captured functions to what they read from quotients
  (`nested-quantifier-instances`); and in the generator's model, sites of calls that templates take from declarations, and the kept conditions, which can't hold for most bodies
  with calls, are no premise of `CallHyp.enablesSemBP_of_checkOn` itself any more: the lemmas under `MergedSitesOk` still need a placeholder for them (`SiteAIsSite`), until the
  origins of conditions are repaired (`merge-site-accept`). The one build of the batch has started.
- **January 2, 2027, 07:21.** Joined the twenty-sixth batch: sites of calls that a template takes from declarations, such as the refinement of a result type (`MSite.decl`, `model-truth-quotients`). What
  the generator's model still leaves out, in the order of work: the repair of `KeptConds`; quotient equalities in the proofs on reach, lets and reruns; calls in the
  refinements of results typed by truth (`truthPlain`), which also need a rule of the checker; calls in the bodies of quantifiers, which the model excludes
  everywhere (`TameAt`), and which nobody works on until the repair of `KeptConds` is in, as both change the same proofs.
- **January 2, 2027, 07:07.** Joined the twenty-sixth batch: the definitions of negated instances are read again where a failure is strict (`bst-certificate-25`). Its thread ran the 144 inputs
  with nested quantifiers, all accepted, and has 6 of 504 facts of `BST-0` left, 12 before.
- **January 2, 2027, 07:04.** Joined the twenty-sixth batch: the first part of quotient equalities in the generator's model, for any quotient sort (`quotient-equality-generator`; the proofs on
  reach, lets and reruns still leave them out through `Hyp.noQuotEq`), and sites below replaced lets (`site-repl`). Not built together yet.
- **January 2, 2027, 07:04.** The twenty-fifth batch is built and measured (`20040ca7c`): see [Checks](#checks). Nothing is lost. The twenty-sixth batch starts, with assumed quantifiers
  over datatypes whose invariants read the components of tuples in their fields (`assumed-quantifier-invariants`).
- **January 2, 2027, 06:37.** Joined the twenty-fifth batch: the proofs for calls typed by truth in the generator's model, whose refinements may have neither calls nor lets yet
  (`truthPlain`). The one build of the batch has started. Nobody works yet on `STLCTerms-3`, where the checker should take the simplified body of a function
  for its equation when the certificate marks the lets of its definitions.
- **January 2, 2027, 06:25.** Found by the thread on the reach of calls: a premise of `CallHyp.enablesSemBP_of_checkOn`, the kept conditions (`KeptConds`), can't hold for a body with a call
  below a true condition, as in a branch of a conditional (`not_keptConds`, on `accepted-premises`). So the theorem is vacuous for most bodies with calls. The
  repair, which has started, records with each group of conjuncts what the generator knew when it made it. Nothing of the soundness theorem depends on this.
- **January 2, 2027, 06:17.** Joined the twenty-fifth batch: next to quotients, variables of datatypes that hold function values, lambdas that capture or build values of quotients, and
  lambdas that capture equal ones (`nested-quantifier-instances`); in the generator's model, calls typed by truth (`model-truth-quotients`), which its theorem covers once
  refinements without calls are allowed, and then those with calls.
- **January 2, 2027, 05:24.** Joined the twenty-fifth batch: failures of applications next to quotients, where functions may have no value (`nested-quantifier-instances`); lambdas that put a
  bag they build into a data value, and constants that are data next to bags (`functions-on-bags`); calls typed by truth that the query assumes, and merged calls split on the
  disjunction of their blocker, in the generator's model (`merge-reach-sites`, `merge-site-accept`). The files where these meet compile; the whole batch isn't built yet.
  On certificates made with the current Inox, the check of the generator's model finds all 15 merged instances that the model covers (measured by its thread).
  Handed out: quotient equalities and calls typed by truth in the model of the generator, which its theorem still leaves out, and the premises that
  `CallHyp.enablesSemBP_of_checkOn` still has.
  A known gap: functions that return records with bags of refined elements are refused. Two ways to rebuild these records failed; the one left encodes such variables with
  their elements erased and the refinement as a guard on the keys of the bag, which needs changes in Scala and in the proof.
- **January 2, 2027, 04:57.** The twenty-fourth batch is built and measured (`63d5dca16`): see [Checks](#checks). Nothing is lost. The twenty-fifth batch starts.
- **January 2, 2027, 04:13.** Joined the twenty-fourth batch while it builds: negated quantifiers over a quotient with an invariant, and functions that apply a function argument next to
  quotients (`nested-quantifier-instances`). Repaired a clash of two definitions named `AtomR`, the only failure of the build so far.
- **January 2, 2027, 03:07.** Joined the twenty-fourth batch: functions that build a quotient with an invariant next to quantifiers, refinements of input variables next to quotients,
  and typing symbols of sets, tuples and datatypes built from class calls (`nested-quantifier-instances`). The one build of the batch has started.
- **January 2, 2027, 03:02.** Joined the twenty-fourth batch: nested and sibling quantifiers around function values, with 20 more inputs of its thread's suites accepted
  (`function-value-witnesses-eleventh`); results with an invariant for functions that take bags, and invariants of constructions decided by linear arithmetic
  (`functions-on-bags`); instances at counterexamples that agree up to true and false operands (`bst-certificate`); and in the generator's model, lets bound to existing
  symbols (`lets-bound-symbols`, `lets-callfree`) and the check of merged calls with their meanings (`merge-reach-sites`, `merge-site-accept`). Not built together yet.
- **January 2, 2027, 02:59.** The twenty-third batch is built and measured (`3a8b6a428`): see [Checks](#checks). The 12 inputs with nested quantifiers that the twenty-second lost are back,
  and nothing else is lost. The twenty-fourth batch starts.
- **January 2, 2027, 01:41.** Joined the twenty-third batch while it builds: lets in the generator's model (`lets-tame-accept`, through `merge-reach-sites`), with calls in let values, sites in
  replaced variables, fresh let symbols, and no let left in what the generator makes. The `sorry` is closed. Left out are lets whose value the generator may return as
  an existing symbol (`mayConst`: `let x = y`, some conjunctions, implications and quantifiers), which a thread works on.
- **January 2, 2027, 01:29.** Joined the twenty-third batch: the repair for the 12 lost inputs with nested quantifiers (`bst-certificate`), which tries the instance with the
  definitions in place after the other forms instead of first. Its thread ran the checker interpreted: the 12 are accepted, and so are the 111 of the 144 that had finished. Two
  congruences of `BST-0`, which isn't accepted yet, are not found in this order; the next batch gets them. The one build of the batch has started.
- **January 2, 2027, 00:57.** Joined the twenty-third batch: calls that Inox merges from the branches of a conditional, without the premise on reruns of the generator (`merge-reach-sites`).
  What the generator makes twice of the same argument is now shown to agree (`CallHyp.argRunHyp`), and `CallHyp.enablesSemBP_of_checkOn` needs only the check on
  the certificate, the kept conditions and calls, and `MergedSitesOk`. Its thread compiled the 245 modules of this part.
- **January 2, 2027, 00:32.** The files of the generator's model compile after the merges into the twenty-third batch. `lets-tame-accept` isn't in it: its `GeneratorReach` still has a
  `sorry`, which its threads are closing.
- **January 2, 2027, 00:16.** Joined the twenty-third batch: in the generator's model, calls merged from the branches of conditionals with the checker's reach of them
  (`merge-site-accept`), and lets whose values may have calls (`lets-goesw-bridge`); closed arguments of predicates evaluated with shared tables
  (`functions-on-bags`); and functions that return tuples with bags of refined elements (`tuples-with-dropped-bags`). The one build of the batch waits for the repair of the strict definitions.
- **January 2, 2027, 00:15.** The twenty-second batch is built and measured (`c1a5525dc`): see [Checks](#checks). The repair of the strict definitions
  brings back 12 of the 24 lost inputs with nested quantifiers. The other 12, all where functions are partial, have one cause: the instance of a quantifier at a counterexample whose
  body may fail is no longer covered. The thread of `bst-certificate` repairs it for the twenty-third batch, where the 144 must all be accepted again. If that isn't possible, the
  strict definitions are taken out.
- **January 1, 2027, 23:44.** Started the twenty-third batch: functions that build a quotient with an invariant, and a negated quantifier over sets of quotients that a
  function states (`nested-quantifier-instances`), and quantifiers over tuples whose function
  component has a condition that calls it (`functions-on-bags`).
- **January 1, 2027, 22:55.** Joined the twenty-second batch: the repair of the strict definitions, which now only take the symbols of instances at counterexamples
  (`bst-certificate`), and what the checker repeats for every fact read once (`functions-on-bags`, which its thread measured as 8 to 20% faster on slow
  certificates). The second build of the batch has started.
- **January 1, 2027, 22:53.** Joined the twenty-second batch: the checker computes once what the lambdas of the query share (`Certify/LamShare.lean`,
  `function-value-witnesses-tenth`).
- **January 1, 2027, 22:39.** First build of the twenty-second batch (`76db3c4ce`): it passes, 10,278 jobs, no `sorry`. Against the twenty-first, no regression certificate is lost
  (`Formulas-1` takes about 67 seconds alone with both, so it falls on either side of the limit of a minute), and all 42 with quotients and the 7 extra ones are accepted.
  But 24 of the 144 inputs with nested quantifiers are lost, most likely by the strict definitions that `trueElses` adds (`bst-certificate`), which are being repaired. The batch is
  not released before that. Joined: merged calls reached through the cases of their blocker (`template-calls-reach`). Also in the batch since the last note: the quantifier
  steps for bags (`bag-quantifier-steps`), and tuples with refined components next to bags (`functions-on-bags`).
- **January 1, 2027, 20:57.** Joined the twenty-second batch: a second reading of the clauses marks every let, for the rules of the templates only, so that the
  link reads what it read before (`lets-marked-for-templates`, `markLets`). Its thread measured the same verdicts on all 509 certificates. The one
  build of the batch has started; the quantifier steps for bags (`bag-quantifier-steps`) join while it runs.
- **January 1, 2027, 20:53.** Joined the twenty-second batch: quantifiers over sets and tuples of quotients, in the input and in functions, with their
  counterexamples and instances (`nested-quantifier-instances`). Not covered yet: a negated quantifier over sets of quotients that a function states,
  variables of a tuple that holds a set of quotients, and quantifiers over maps of quotients.
- **January 1, 2027, 20:39.** Joined the twenty-second batch: quantifiers in the bodies of quantifiers that fail, quantifiers over conjunctions, and functions
  applied to lambdas in the bodies of quantifiers (`function-value-witnesses-tenth`, with `InputRead.decided`). Its thread found that Inox gave a wrong UNSAT for nested
  quantifiers, as an inner parameter was encoded as the outer one; the fix is #839 on the fork. Certificates of three nested quantifiers from before
  that fix may rightly be refused.
- **January 1, 2027, 20:28.** Joined the twenty-second batch: calls in the conditions of assumptions and under lets are reached (`lets-asm-reach`,
  `GeneratorConds`), and guarded definitions are read once for each blocker (`template-calls-reach`). The quantifier steps for bags (`bag-quantifier-steps`) are
  ready, and are being put on the other work on bags.
- **January 1, 2027, 20:19.** Joined the twenty-second batch: the instances of quantifiers whose calls the query shows to have values (`quantHeads`,
  `functions-on-bags`).
- **January 1, 2027, 19:36.** Joined the twenty-second batch: typing symbols whose type is one of the link up to renamed bound variables, at scalar and
  datatype kinds too (`refined-fn-input-typings`). `Inox.CrossKind` is now in the list of modules of the library, without which a clean build fails.
- **January 1, 2027, 19:29.** Joined the twenty-second batch: functions whose results are of quotients, where functions are total, on the first-order link
  (`quotient-laws-first-order`); lambdas over bags next to quantifiers over functions, and functions of records that hold bags (`functions-on-bags`);
  and congruences whose two instances agree once definitions are put in place (`CxSide`, `bst-certificate`). Still to come: quantifiers over sets and
  tuples of quotients, and merged calls in the generator's model.
- **January 1, 2027, 19:19.** The twenty-first batch is built and measured (`1b7c329d5`): see [Checks](#checks). The twenty-second starts
  with the merge of more on quantifiers over quotients (`nested-quantifier-instances`), guarded definitions whose guards hold (`template-calls-reach`),
  captured bags and constructions with invariants (`functions-on-bags`), and the reading of failures at counterexamples (`bst-certificate`). The modules
  that ran the semantics (`Run`, `RunLe`, `RunEq`), which nothing imports, are removed there.
- **January 1, 2027, 18:06.** First build of the twenty-first batch (`e0ed5a350`): it passes, but the checker accepted only 470 of the 509
  regression certificates within 60 s (496 before). The marks on all lets keep lets in the query, which the link with the input expects inlined, so
  they are out of the batch again (`74bb2044` reverted). All 42 quotient certificates and all 144 inputs with nested quantifiers (101 before) were
  accepted with that build. Joined: functions whose results are of quotients, where functions are total (`e2b00dc19`). Building again.
- **January 1, 2027, 16:41.** Joined the last piece of the twenty-first batch, the marks on all lets whose bindings are named
  (`twenty-first-lets`), and started the one build of the batch. The certificates with lets are not measured with these marks yet.
- **January 1, 2027, 16:37.** Joined the twenty-first batch: functions on bags, whose representations the checker compares as the solver
  builds them (`functions-on-bags`). Its thread compiled about 300 modules after the merge and had all 49 certificates with quotients
  accepted. Only the marks on all lets are still to join before the one build.
- **January 1, 2027, 16:34.** Joined the twenty-first batch: instances of quantifiers at variables of the query of any type whose typing
  reads no variable, such as sets, maps, reals and strings (`instances-any-type`). The quantifier steps for bags and exact sums move to a later
  batch: their certificates are refused for another reason (`varsWhy`). Still to join before the one build: marks on all lets, and functions on bags.
- **January 1, 2027, 16:09.** Joined the twenty-first batch: quantifiers in the branches of conditionals, and those whose body at the
  counterexample is evaluated with other expressions (`function-value-witnesses-tenth`); quantifiers over quotients that functions state
  (`nested-quantifier-instances`); the sites under negated literals reach the check (`template-calls-reach`); and quantifiers over functions whose
  results are of quotients, where functions are partial (`quotient-function-quantifiers`; the total case follows).
- **January 1, 2027, 16:08.** Joined the twenty-first batch: for certificates with lambdas, the checker tries the first way to link each reading
  before all the others (`first-way-first`, `Certify/Quick.lean`), and accepts exactly what `certify` accepts (`isSome_certifyFirst`).
  Its thread measured `Instantiation-0` at 2.2 s instead of 83 s, and no changed verdict on 100 other certificates with lambdas.
  Still to join before the one build: marks on all lets, functions on bags, and the quantifier steps for bags and exact sums.
- **January 1, 2027, 16:00.** Joined the twenty-first batch: the calls of the branches of a conditional are merged only where that makes no
  cycle of definitions (`generator-merge-calls`), in the model (`coneOk`) and in Scala (`TemplateGenerator.withoutCycle`). Before, such
  a cycle left an instance without levels, and the checker refused the certificate. The two Scala changes to the template generator run on CI alone in the
  draft PR #837, with a third that stores the clauses of merged calls after those of the branches, also joined here; the regression certificates that they change are to be written anew once it passes.
- **January 1, 2027, 15:47.** Joined the twenty-first batch: expressions of the query that are calls of predicates, under assumptions or
  not (`query-predicate-calls`). The link accepts them too, where a proposition of the input is lowered to them (`pqOk` with `qchain`).
  Also the simplification of unfolded quotient equations under their hypotheses (`quot-eqv-unfold`).
  Not built yet. Still to join before the one build: marks on all lets, functions on bags, the quantifier steps for bags and exact
  sums, and the time of `Instantiation-0` (see the later entries).
- **January 1, 2027, 15:14.** Joined the twenty-first batch: the equations of the query and the safety of its quantifiers read back (`eqCheckP_of`, `safeB_reads`, `quantSafe`), and classes of quotients
  that are equal by one unfolding of their equivalence (`EqvUnfold`). Also in: the model of quantifiers in templates
  (`genQuant`), a check on certificates that their rows are the ones of the model (`printedCheck`), and the order of the symbols of typing clauses (`typeClauses_ranked`), for which Inox now defines the
  blocker of a constructor before the checks of its fields. Still to come: the marks on all lets, queries that are calls of predicates, and the time of `Instantiation-0`.
- **January 1, 2027, 15:11.** The full build of the twentieth batch passes, and `proof-gaps` moves to it. Besides what the entries below list: functions whose bodies the query can't say are linked by the graph of
  their calls, calls without a value under partial functions, and quantifiers that fail anywhere in a constraint (`WitDiffs`, `NamedExists`); types of variables read from the input
  have the ones that the checks want (`readInput_readsVars`); and printed propositions and quantifiers read back (`ReadBackProps`, `ReadBackPreds`). In the twenty-first batch so far:
  counterexamples of types with reals or functions inside (the thread's checker accepts all 144 inputs), and more ways to reach the calls of templates.
- **January 1, 2027, 12:49.** Also in the twentieth batch: the checker drops quantified variables of function types that have values, such as `Int => String`, as Inox does (`truthCheckA`); `genericB`
  has no fixed depth any more; `addDefinitions` never gives a symbol two steps, so that its steps have levels wherever `stepsLeveledB` holds (all 293 files of the Scala check, for the twenty-first
  batch); and the terms of the query read back (`readBack`), up to quantifiers and assumption marks. Lambdas that read captured bags joined at 13:29, with the
  model of Inox's typing templates. Only the repair of the lost certificate is still to come before the build.
- **January 1, 2027, 11:59.** One premise of `certify_accepts` is gone: the checker keeps only the guards of quantifier instances that are typing symbols of the link (`guards_choicesOf`), instead of
  refusing a certificate with others. Joined the twentieth batch: nested quantifiers over function values and reals (the thread's checker accepts all 88 inputs), calls of functions that build bags next to
  function values, and the binary search tree certificate. Quotients with invariants, and more inputs whose bags the query never mentions, joined after that. So did the first theorems that typed inputs pass `genericB`,
  `funTysOk`, `typedCheck`, `fnTCheck` and `perLinkOk`, with what they still assume in [What a certificate passes](accepted-checks.md). Still to
  join before its one build: lambdas that capture bags and the repair of the lost certificate.
- **January 1, 2027, 11:48.** The converse has its statement from the top: `certify_accepts` says which premises are enough for `certify` to accept a certificate, each of which is a row of
  [What a certificate passes](accepted-checks.md). In the twentieth batch so far: every call of a template's body is reached at its `Enables` step (`enablesSemBP_of_printed`), contradictory paths are found through
  connectives, functions whose bodies the query never types, comparisons of bags over abstract sorts, what the arguments of predicates assume, and a simpler lowering of quotient keys (about 1,500 lines less).
- **January 1, 2027, 11:39.** The full build of the nineteenth batch passes, and `proof-gaps` moves to it. New: instances of nested quantifiers (76 of 88 inputs; those left are at
  functions and reals), all 88 generated inputs with quantifiers under partial functions (83 before; under total functions still 87 of 88, as Inox gives no proof of one), quantified interpretations next to bags (`BagInterpsOk` in place of `BagInterpsPure` in
  `certify_sound`), arguments at which two function values differ under quantifiers, conditionals on propositions, maps with keys of any type next to quotients, more bags of functions, and
  the first theorems that the link accepts typed inputs. One regression certificate is lost: constants that only the templates' script declares are now declared for the
  definitions too, and the variable of a let was taken for one. For the converse, the model of the template generator now reaches every call of a body, with the blocker of its step.
  The twentieth batch is being collected on `twentieth-batch`.
- **Measured the same day:** grouping the steps by instance gives no order in 55 of 293 files, as two instances can define symbols for each other, although the steps themselves have levels.
  So that the steps of a certificate have levels is to be checked step by step while Inox runs, and not derived from the order of its instances.
- **January 1, 2027, 09:32.** A new page lists every check that a certificate passes, with what is proved to pass it ([What a certificate passes](accepted-checks.md)), and
  `rulesCheck_accepts` puts the part of the rules together. The list shows that the converse of the link was missing from this plan: it is part 5 now.
  Function arguments of calls next to bags (`functions-on-bags`) are merged into the nineteenth batch.
- **January 1, 2027, 09:30.** The check that the counterexamples are ones is proved to hold of every certificate, as the checker drops those that it can't justify. So
  counterexamples need no premise of their own any more in the converse.
- **January 1, 2027, 09:19.** The full build of the eighteenth batch passes, and `proof-gaps` moves to it. No certificate is lost. New: inputs whose functions take or hold functions next to
  bags, uninterpreted functions that return functions, the conditions that the body of a predicate assumes, typings of datatype values at any depth, the
  simplification of constraints under negations and disjunctions, and a model of the template generator whose instances are proved to
  make symbols with levels. The slowest proof is split and takes two minutes, not eight. The nineteenth batch is being collected on `nineteenth-batch`: first, conditionals on propositions.
- **January 1, 2027, 07:42.** The checker is proved to accept every later `Enables` rule of a target that doesn't mean that its calls give values, which were three quarters
  of those without a chain of steps.
- **January 1, 2027, 07:39.** The symbols of the steps need no order any more, only levels. The checker finds the blocks of steps that depend on each other by a
  shorter algorithm, which is proved right and gives the same blocks on all certificates. The typings of datatype values at any depth are merged.
- **January 1, 2027, 07:23.** The full build of the seventeenth batch passes, and `proof-gaps` moves to it. No certificate is lost. New: functions may assume propositions about
  function values, measures of any shape, quantifiers over sets (three more of the samples), erased evaluation of closures, comparisons of bags under lets, and bodies that assume negated quantifiers.
  The eighteenth batch is being collected on `eighteenth-batch`.
- **January 1, 2027, 06:58.** Eighteenth batch, first change: steps that depend on each other only positively have an intended model, also where the cut of
  the loops leaves no order.
- **January 1, 06:00.** The full build of `seventeenth-batch` is running. New in it: the counterexamples of the query are justified in two ways, which hold at every type; the third, for integers alone, is removed with about 200 lines
  of proof, and no certificate needs it (495 of 509, 42 of 42, 84 of 87 and 83 of 88, measured with the sixteenth batch without it). Merged: a second reading of certificates that keeps lets around assumptions
  (`bag-eq-cover`), witnesses at lambdas that capture variables of existential quantifiers (`function-value-witnesses-tenth`), function bodies that assume negated quantifiers (`negated-quantifier-assumptions`), and the
  removal of 650 lines on erased evaluation that `erasedOfAt` replaces. For the eighteenth batch: functions on bags (`functions-on-bags`), nested quantifiers, functions with quantified bodies, recursive functions that return sets, and
  quotient keys of any type. The last is larger than a change of types: maps next to quotients with Boolean or bit-vector keys are tables, which the link of quotients doesn't handle yet.

- **January 1, 05:36.** The checker decides the premises of `Congruence` and `Holds` for instances of counterexamples of quantifiers, at any types (`cxFactCheck`, with `congCxB_iff` and
  `holdsCxB_iff`: it accepts exactly the facts whose premise holds). So every kind of rule without a template now has a check for its stated premise. `seventeenth-batch` also has the witnesses of quantifiers over sets
  (`set-witnesses`), and the repaired proof of closures that hold propositions. The files that these change compile, but for the witnesses of sets, which their branch built. Two threads start: on the
  premise that interpretations next to bags have no quantifiers (`BagInterpsPure`), and on quotient keys of any type (`RepKindsA`).

- **January 1, 05:04.** `seventeenth-batch` starts, on the sixteenth. Merged, and not built together yet: the check of assumptions about function values under partial functions and with uninterpreted functions (one proof of it
  is being adapted to the new rule for building datatype values), and recursive functions that decrease a list of measures (`recursive-measures`). For the converse, `enablesMeant_cut` proves of steps whose loops are cut what the check of the intended model asks of
  their `Enables` steps, from their shape alone. The cut is therefore no longer tied to what it leaves out (`CutFree` is gone), so the checker may cut loops that it refused before.
  Queries that assume a quantifier with a nested one that can be false are refused; the Collections work takes this, and adds nested quantifiers to the generated inputs, which had none.
- **January 1, 04:54.** The sixteenth batch passes the full build, and loses nothing: 495 of the 509 regression certificates, all 42 quotient certificates, and the generated quantifiers as measured before (84 of 87 under total functions, 83 of 88 under
  partial functions). `certify_sound` rests on `propext`, `Classical.choice` and `Quot.sound` only. `proof-gaps` moves to it. The seventeenth batch starts with the check of assumptions about function values under partial functions, for
  uninterpreted functions and for quantifiers over datatypes with an invariant (`assumptions-about-function-values`), and then takes functions on bags and maps over finite keys in datatypes (`functions-on-bags`), and sets.
- **January 1, 03:50.** The checker of `sixteenth-batch` is measured before its proofs are built. All 42 quotient certificates are accepted for the first time. It accepts 84 of the 87 generated
  inputs with quantifiers under total functions (80 before) and 83 of 88 under partial functions (77 before): only sets are left. Of the regression certificates, both about the associativity of
  `commutative-rotate` are back; `flatmap-is-associative` and `empty-countable-instance` were lost in this measurement and are repaired since. The first ran for minutes, as the certificate was read first with only the facts that its
  proof uses, and a fact that needs another one was searched for without an end: inputs without quotients or bags are now read with all the facts first. Merged since: guarded definitions in loops, chained clauses in the checks of
  instances, the last refused quotient certificate (`QuotientUserLaw` 30-1), and a corrected premise. In the fifteenth batch, `AssumptionsAlike` asks about every list of interpretations, also such that make
  an assumption depend on itself. For inputs whose functions assume something about function values it may then hold of nothing. It now asks only about the given interpretations and
  the encoded input, and nothing where `asmsChecked` accepts the input, for now under total functions. What is merged upstream doesn't have this premise.
- **January 1, 01:56.** `sixteenth-batch` starts, on the fifteenth. Merged so far, not built together yet: one meaning of the starts of calls (`laterStarts` in place of `openStarts`) and the weaker
  premise on assumptions (`assumptions-about-function-values`); steps whose facts no proof uses are left out (`function-value-witnesses-tenth`); quantifiers over function values read the failures of codes
  (`quantifier-function-values-15`); a datatype value is built only where its invariant holds, also where that is a proposition (`datatype-prop-invariants`); and witnesses of quantifiers over sets (`set-witnesses`, which accepts no
  more inputs yet). The checker is built and measured first, then the proofs, once. Still to come: chained clauses in the checks of instances, guarded definitions, functions on bags and maps over finite keys in datatypes.
- **January 1, 01:33.** The fifteenth batch passes the full build. It accepts 80 of the 87 generated inputs with quantifiers under total functions (68 before) and 77 of
  88 under partial functions (64 before). Of those left, all but two are at sets and function values, which two threads take; the others are a map and a pair in a premise that may
  get stuck. Two regression certificates are lost: an instance of the associativity law isn't covered with either meaning of the starts of calls
  that the checker tries (`openStarts`). The sixteenth batch is to have one meaning in their place, where a target of a step of its own means that one of its blockers holds, and the calls that
  all of its blockers reach have values too. It also starts with the weaker premise on assumptions (`AsmAt`). `proof-gaps` stays at the thirteenth batch until both certificates are back.
  The check of CI on terms accepts the same 505 as before.
- **January 1, 00:27.** `fifteenth-batch` also has the proof that assumptions which no recursion reaches hold alike (`asmsAlike_of_plan`), and the repair of two quotient
  certificates that the fourteenth batch refused (`quotient-certificates-kept`). For the converse, `blocksMeant_of_fresh` and `intendedCheck_of_fresh` reduce the check of the
  intended model to the freshness of its blocks, for steps in any order: what the targets that mean their calls need holds by their choice. The rule that a lambda captures only variables of
  declared types needed repairs in the encoding of closures, the default functions and the evaluation of typed terms; the full build is at about 9,000 of 9,921 modules. The sixteenth batch starts with
  a weaker premise on assumptions (`AsmAt`) and with one meaning of the targets of `Enables` steps instead of two that are tried.
- **December 31, 23:15.** The fourteenth batch passes the full build. It accepts 68 of the 87 generated inputs with quantifiers under total functions (61 before) and
  64 of 88 under partial functions (62 before). It loses one regression certificate, `flatmap-is-associative`: the literals that start calls on their own no
  longer meant that these calls give values, which that proof needs and others do better without. The checker now tries both meanings (`openStarts`), so
  `fifteenth-batch` takes its place. It also holds functions that assume propositions about function values, lambdas that may only capture variables of declared types,
  functions that return propositions, quantifiers named by a Boolean, and default values of generic datatypes. Its full build is running.
- **December 31, 22:15.** On `quantifier-named-bool`: the instance that shows that a quantifier named by a false Boolean holds is covered at every type
  of its parameter, under partial and total functions, by the instances of the quantifiers that the query assumes (`allInstCheck`), with no new rule: these are
  also taken where the query evaluates their bodies (`evalWits`), such as at the counterexample of the quantifier that the query names false, and with the
  typings of the terms that the instances bring in (`instGrounds`), which make false the conditions under which an instance may have no value. The proof is
  unchanged, as any terms are sound instances and the typings hold of any terms. `HoldsCx` stays proved sufficient and unused. On the 294 inputs of
  `feature_matrix.py`, 221 are proved where 205 were, with none lost and the same time: all 16 `quantifier-named-false` inputs that are linked, at
  integers, Booleans, reals, strings, bit vectors, tuples, datatypes and maps. The other six are not linked (functions, instances, sets), which other threads take.
- **December 31, 21:58.** The targets that mean their calls do so in steps of any order (`semTargetsP_meant`), which replaces a statement that no longer held
  once facts could add blockers. The input on which two counterexamples seemed to introduce each other has an order after all: `RuleChecker` unfolded the literal of a nested
  quantifier, and is repaired. `fifteenth-batch` collects what comes next: function values with recursion (`function-value-witnesses-tenth`), the tables of maps with
  finitely many keys (`finite-key-normal-forms-bridge`), and notes on guards that apply functions. Still to join it: assumptions about function values, lambdas that
  capture propositions, and invariants that are propositions.
- **December 31, 21:38.** The full build of `fourteenth-batch` is running, with everything that is ready: the variables that stand for the parameters of a
  quantifier have values of their types whether it holds or not (`instParams`), at the kinds of their datatypes (`wctxD`), so its instances are covered at
  datatypes and maps too; the faster rule check of quotients (`quotient-rule-speed`); and the instance clauses that chain through others (`coveredITX_of_chained`).
  Four threads take the rest of the quantifiers: sets, function values, those named by a Boolean, and generic datatypes.
- **December 31, 21:05.** The thirteenth batch is merged upstream (#833), and `fourteenth-batch` is on main again. All checks of the pull request passed; the build of the
  closed theorem on the proofs of Logos, of the same Lean files, is still running.
- **December 31, 20:49.** On `fourteenth-batch`: quantifiers of the input at every type of their variables, measured with one generated input for each place of a
  quantifier and each type (`feature_matrix.py`). The variables of the query that witness a quantifier have values also where the quantifier holds, and the query
  reads such a quantifier as its instance there (`instHeld`), so quantifiers that are premises or parts of disjunctions are lowered like those that are asserted. Quantifiers
  in an equality with a Boolean are assumed too (`trueParts`, `evOf`). With total functions,
  61 of the 87 inputs are accepted. Also merged: the premises of the clauses of typings and of bodies (`template-clauses`), functions that recurse on a smaller integer
  (`function-value-witnesses-tenth`), and the repair of the quotient checks for floating-point keys (`fp-key-count`). Not compiled as a whole yet.
  Not covered yet: parameters of refined types in `instHeld`, sets that are witnesses, the instance that shows that a quantifier named by a false Boolean holds
  (`HoldsCx` is proved sufficient, no check decides it), and quantifiers over sets and functions that fail under partial functions.
- **December 31, 19:22.** On `fourteenth-batch`: each counterexample of a quantifier is accepted for its own reason, where all had to have the same one. The files that the
  batch changes compile one by one; targets in a block of one step mean their blockers, so `EnablesMeant` of steps in order needs less (`semTargetsP_ordered`).
- **December 31, 18:55.** The pull request is open on the fork, with the thirteenth batch. `fourteenth-batch` holds, not compiled yet as a whole: clauses of templates
  (`template-clauses`), function values of total functions and with recursion through datatypes (`function-value-witnesses-tenth`), floating-point numbers as finite
  keys, constants of the steps of the rule reader, and exact admission of encoded functions. Lambdas next to quotients under total functions (`captured-tenth`)
  join it once they are merged with `loose-quotient-fnvars`. It is built once more is ready, best together with the change of the semantics (step 6).
- **December 31, 18:53.** The thirteenth batch passes the full build; no certificate of the two sets is lost. It covers calls of functions that assume
  quantifiers from inside other functions and lambdas, characters as keys of maps, and, for the converse, that the `Enables` steps mean what the check asks
  where the steps are in order. It is what the next pull request holds. Equality by syntax (`intensional`) stays outside the semantics.
- **December 31, 17:10.** The twelfth batch passes the full build; no certificate of the two sets is lost. It covers maps whose keys are Booleans or bit-vectors,
  asserted quantifiers over quotients, bags over calls whose type arguments the encoding erases, function variables with refined results next to quotients, lambdas that capture
  fields and results of calls, lets in the constraints that hold, and definitions of values in blocks of the rules. Merges of maps over
  Booleans and bit-vectors are still refused.
- **December 31, 15:43.** The eleventh batch passes the full build; no certificate of the two sets is lost, with a repair of the condition under which the body of a
  quantifier fails. It covers function values of datatypes, streams and several type parameters, lambdas that capture sets of bags, tuples and values of
  quotients, assumptions in the bodies of quantifiers that fail, refined results of uninterpreted functions next to quotients, uninterpreted functions without
  parameters that may have no value, and steps on quantified variables of datatypes. The twelfth batch is being built.
- **December 31, 13:47.** The tenth batch passes the full build, and no regression or quotient certificate of the two sets is lost. It covers quantifiers over
  disjunctions of propositions, quantifiers and refined results next to quotients, laws of bags derived from the bodies of functions, bag inputs whose lets
  are encoded, and uninterpreted functions over sets of bags. For the converse, the loops through blockers are cut.
- **December 31, 12:20.** The ninth batch passes the full build, with main and #832 in it; no certificate is lost. It covers the arguments at which function
  values differ for any body of the lambdas, invariants next to quotients, representations of calls that may fail, refined functions of contracts
  under total functions, and part of the generic uninterpreted functions next to bags. `tenth-batch` holds eight more branches, not compiled yet.
- **December 31, 10:50.** The eighth batch compiles, with one more certificate. The full build of the ninth is running.
- **December 31, 10:25.** `ninth-batch` holds main with #832, which was merged this morning; only one table of the documentation had a conflict. Not compiled
  yet.
- **December 31, 10:05.** `ninth-batch` also holds invariants of sorts next to quotients, under one more assumption for invariants that read
  representations: they don't tell the members of a class apart (`InvsRead`). Both checkers read which calls can't fail where a
  representation is defined twice.
- **December 31, 09:25.** `ninth-batch` starts from `eighth-batch` with the witnesses at which function values differ, for any body of the
  lambdas. The checker then also reads a certificate with templates added for the functions that have none (`certificatesOf`), so the
  main theorems ask what they assume of bags (`BagInterpsPure`) and of types of closures for each certificate read. Not compiled yet.
- **December 31, 08:26.** `eighth-batch` also holds the premises of the recursive `Enables` and of `Holds`. In the test suites, 243 `Enables` facts are left
  whose premise isn't checked; the Lean checker accepts all that occur in the regression certificates.
- **December 31, 07:32.** On `eighth-batch`, not compiled as a whole yet: extensional equality of datatypes that come back to themselves through functions,
  and the order of the symbols, which is now checked for all kinds of steps and proved to be enough once the loops through blockers are cut.
- **December 31, 07:01.** The seventh batch passes the full build; both sets of certificates give the same answers. It covers functions that take, return or
  compare sets of quotients, calls that Inox evaluates to lambdas, lets anywhere in the bodies of quantifiers, and results of uninterpreted
  functions refined by a predicate on the arguments. The premise of `Congruence` is stated for the converse.
- **December 31, 04:56.** The sixth batch passes the full build and proves twelve more certificates, those of
  `extensional-lambdas-on-functions-and-abstract-values`, whose check is now fast enough; none is lost. It also covers lets in the bodies of quantifiers,
  lambdas that Inox makes of the bodies of other lambdas, and function values with flat results next to quotients. For the converse, `Typed` and
  `Dispatched` are read as steps, and the premise of `Unreachable` is stated.
- **December 31, 03:42.** The fifth batch passes the full build. `dependent-not-lucky` is proved again, and none is lost. It also covers lambdas
  that take functions, lets around quantifiers, quantifiers over instances whose body may get stuck, and bags of tuples in function
  values. For the converse, `Typed` and `Dispatched` are now read as steps on `sixth-batch`, which leaves none of them without a reason.
- **December 31, 02:12.** The fourth batch passes the full build. It proves six more certificates, all of bags that are encoded as
  quotients or through their terms, and accepts one more certificate with quotients; none is lost. Four branches are ready for the fifth.
- **December 31, 00:31.** The third batch passes the full build and proves two more certificates, those of bags whose elements are
  of a refined type; none is lost. The check of `mapSum` on a stream with quotients, which took over seven minutes, takes 18 seconds. The
  encoding work is merged with it on `encoded-arm-on-gaps`, not compiled yet.
- **December 30, 23:04.** The second batch passes the full build and proves one more certificate, `Weird`; none is lost. The third
  batch is merged and its build is running: bags of quotients, bodies of predicates with assumptions and bindings, and
  constructions in lambdas over quotients.
- **December 30, 21:47.** The first batch passes the full build. No certificate is lost, and a certificate of an input that
  compares bags is accepted for the first time. The second batch is merged and its build is running.
- **December 30, 20:41.** `proof-gaps` also holds the comparison of bags and the arguments at which two function values differ; its
  full build is running. The page says what the converse still needs.
- **December 30, 19:46.** The base is now `main` of epfl-lara at `13d8f3979`. Its full build passes, and it proves 471 of the 509
  regression certificates. The pieces that it lacks are collected on `proof-gaps`.
- **December 25, 08:54.** The full build of `14f1cc54e` passes, with the encoding of bags, maps with finitely many keys, bags of
  quotients and lambdas that the solver makes. Five more regression certificates are proved and one is lost, so `proof-lines-merged`
  stays. The next batch is merged with the repair.
- **December 25, 07:02.** `encoder-join` holds eight finished branches with their repairs, and three more; its full build is running. The
  step that was open in it, solutions of inputs whose uninterpreted functions have refined results next to bags, is now a
  check that refuses these inputs.
- **December 25, 04:41.** The full build of `8890836ac` passes, and `proof-lines-merged` moves to it. No certificate is lost. New: refined results
  of curried functions over quotients, lambdas of queries that capture tuples, and more calls in compared function values. The
  branches that encode bags and restrict maps with finitely many keys are merged with it on `encoder-join`, with five other finished
  branches, and are compiling.
- **December 25, 03:33.** The next batch is merged and its full build is running.
- **December 25, 03:25.** The full build of `1819c60db` passes, and `proof-lines-merged` moves to it. No certificate is lost, and two more are
  proved. New: the check of quotients covers the inputs that the common branch had lost, quantifiers over sets and maps in
  the bodies of functions, sets of functions as arguments of witnesses, and division of literals.
- **December 25, 00:55.** The regression certificates are now those of a newer Inox, and the refused ones are listed with their
  reasons. The quotient work moves onto the common branch, apart from quotients in bags.
- **December 25, 00:40.** The full build of `a40b2f226` passes, and `proof-lines-merged` moves to it. No certificate is lost in either
  set. New: quantifiers over any type in the bodies of functions, datatypes that hold functions as arguments of
  witnesses, lambdas that the solver makes up, and one check that compares functions of any type in place of
  1,600 lines for lambdas of one integer.
- **December 24, 23:05.** The next batch is merged and its full build is running. The list of quotient inputs that are still
  refused is added.
- **December 24, 23:06.** The full build of `19dcbe01a` passes: one more certificate is proved, none of the regression
  certificates is lost. A second set of certificates showed that most quotient inputs were refused since the
  batch before; this is repaired, and the set is now measured at every build.
- **December 24, 21:55.** The check of the closed theorem no longer runs at every merge.
- **December 24, 21:30.** The files that the new batch touches check one by one up to the rules; the full build is
  running.
- **December 24, 21:05.** The full build of `823e319e7` passes: `proof-lines-merged` moves to it. Three more
  certificates are proved, none is lost, and measuring all of them takes less than half the time. The next batch is merged and under
  repair.
- **December 24, 20:20.** Page added. Since `3faa6377c`, the branch has gained lambdas as arguments, lambdas under
  partial functions, comparisons of functions by their results, and collections in function values.
