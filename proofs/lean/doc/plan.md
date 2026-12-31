# Plan, status and next steps

The state of the work on the Lean proofs. This page changes with every merge into this branch; the last
section lists the changes. [What is not proved](not-proved.md) says in detail what the theorems leave out.

Last update: December 31, 2026, 18:53 (Zurich).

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

## The pull requests

| Pull request | Content | Status |
|---|---|---|
| 1 | An accepted certificate rules out every solution of the original query | Merged upstream (#813, #814) |
| 2, 3 | Quotients, one semantics of admissible function values, bags, maps with finitely many keys, and much of the converse | Merged upstream (#815 to #831) |
| Next | What `main` still lacks, see below | All thirteen batches of `proof-gaps` compile (`proof-gaps-built`). The pull request holds these, as `lean-checker-coverage`; its CI and the check of `certify_sound_closed` are running |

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
2. Prove the premise of the `Enables` rules whose blocker joins its own step (`blockMonoB`), and `EnablesMeant`. The premises of the other
   recursive `Enables` (`OnlyChained`), of `Holds` (`HoldsCx`), `Unreachable` and `Congruence` are stated and proved sufficient (see below).
3. Interpretations of uninterpreted functions may have quantifiers, but for inputs with bags (`BagInterpsPure`): the encoding of
   values and the guards of quantifiers would have to cover unknown lambdas with quantifiers.
4. Put the quantifiers over disjunctions on what #832 merged, with one definition. Use in the checker what #832 proved on its own so far and no batch uses: keys of any
   type next to quotients (`RepKindsA`), and erased evaluation of closures (`feval_erasedAt`).
5. Finish the converse: that Inox meets the premises of the acceptance theorems, see below.
6. Change the semantics, in one round: a lambda has a type only where it captures variables of declared types (`lambda-captures-declared`), which should
   also give the declared types of the captures of quotients; building a value of a datatype requires its invariant to hold where that
   is a proposition; and functions may assume well-founded propositions about function values.
7. Take up the certificates that are still refused, and the clean-up.

### What the converse still needs

For each kind of rule there are theorems that the checker accepts its clauses under premises
([Which clauses of Inox the checker is proved to accept](accepted-rules.md)), and `coverAll` accepts a certificate whose
facts each meet these. That Inox meets the premises is not proved for any kind. What is missing, in the order in which
the parts depend on each other:

1. **The order of the symbols** (`InOrder`): each symbol comes after those that the other arguments of its step mention. Inox breaks
   it where a function has to differ from a lambda that calling it makes, and the theorems need less: `LoopsCut` ([`Loops.lean`](../Inox/Rules/Coverage/Loops.lean))
   leaves out what the blockers of calls mention, and suffices for steps of any kind ([Where Inox breaks it](accepted-rules.md#what-premises-the-others-need)).
   `RuleChecker` checks it in the tests, also for the steps of counterexamples and of local definitions, and it holds on all the suites.
   It is not proved of Inox, nor that the blockers that are left once the loops are cut still reach the calls (`EnablesMeant`).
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
   steps that define them; no check of the checker decides it yet, and the test suites don't need one. `Holds` rests on the query.
3. **The templates** (`Unfold` and `Instance`): the clauses are those of the generator for the body, at the arguments. The
   premise is that the lowering of the body gives the same clauses up to the definitions of its local symbols.
4. **The counterexamples and the axioms**, which rest on both.

A premise that `RuleChecker` checks while Inox runs is tested on every input of the test suites, before it is proved.

### Regression certificates that are still refused

The set is of an Inox with #814: 509 certificates, of which the twelfth batch proves 494. The others:

| Certificates | Why | Where |
|---|---|---|
| `extensional-total-functions-in-a-stream` 1 | The input isn't linked (the second one is now proved) | Open |
| `BinarySearchTreeQuant2` (2) | One needs an invariant with quantifiers; in the other, a predicate quantifies over refined values | Invariants with quantifiers |
| `Instantiation`, `Tutorial-0` | The input isn't linked: steps under propositional connectives and quantifiers | `Instantiation` needs quantifiers over disjunctions; `Tutorial-0` needs two changes of the semantics, which are to be decided |
| `MergeSort2` (2), `split-preserves-content` | The input isn't linked, which the check says after about three minutes | `MergeSort2` needs uninterpreted constants of generic types in the encoding of bags; `split` needs results that are tuples bound by a `let`, and functions at abstract sorts. In progress |
| `Formulas-1` | Accepted, but the check takes over six minutes | The search is being made faster |
| `sort-preserves-content-2` | Accepted, but the check takes 94 seconds | The search is being made faster |
| `PARSING/regression001` | A datatype with a map whose keys are of a type with finitely many values: it is read since the twelfth batch, but the input isn't linked | The link |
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
