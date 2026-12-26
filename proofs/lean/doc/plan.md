# Plan, status and next steps

The state of the work on the Lean proofs. This page changes with every merge into this branch; the last
section lists the changes. [What is not proved](not-proved.md) says in detail what the theorems leave out.

Last update: December 25, 2026, 07:02 (Zurich).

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
| 2 | Quotients: sorts compared by an equivalence that the program gives, in the lowering, the link and the rules | On this branch; the remaining gates are to be settled |
| 3 | One semantics of admissible function values (maps with function keys, sets of functions), and the converse | The semantics is on this branch; the converse is in progress |

## Status

| Piece | What it adds | Status |
|---|---|---|
| Merge of the lines of work | One tree with quotients, joined semantics, bags and polymorphic functions | Done, and kept up to date in batches |
| Joined semantics | One semantics of admissible function values | On this branch |
| Typed values, quantifiers | Quantifiers in connectives and over refined types | On this branch |
| Collections in function values | Sets and maps of any type inside lambdas | On this branch |
| Lambdas under partial functions | Function values that may not terminate | On this branch; captured numbers and nested lambdas continue on `partial-lets` |
| Quotients | Quotient sorts in the link and the lowering | On this branch; functions and datatypes next to quotients continue |
| Bags | Functions, contracts, datatypes and polymorphism next to bags, bags of quotient values | On `encoder-join`, which compiles; inputs guarded by refined results of uninterpreted functions are refused for now |
| Maps with finitely many keys | A corrected comparison of maps in the semantics | On `encoder-join`, which compiles; equalities of maps with such keys continue |
| Converse: reading | Every printed input is read back | On this branch |
| Converse: well-typed inputs | A checker that names why an input isn't well typed for the lowering | On this branch, proved sound |
| Converse: steps and rules | Every simplification step and every clause that Inox records is accepted | In progress |
| Clean-up | Input page, coverage page, stale names, dead code | Not started |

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

The quotient certificates are a second set, measured since December 24. An earlier checker accepted 21 of them.
`823e319e7` lost 17 of these: under partial functions the reading didn't ask that the lowering
gets stuck where an input with quotients does, which the link of quotients needs. `82d6d3eea` repaired it.

`certify_sound_closed`, the theorem without assumptions on Logos, passes at `82a8bcbb8` and `1f0d6f607`. Its
check takes over three hours on GitHub, almost all of it for the proofs of Logos themselves. It is run again before a pull
request, and when the version of Logos or the statement of the theorem changes, not at every merge.

## Next steps

1. Compile the next batch on `encoder-join`: steps in the bodies of definitions (`collections-in-function-values`), calls of
   predicates in assumptions (`prop-not-assume`), the reading of maps with finitely many keys (`finite-key-maps-merged`), faster
   searches (`faster-lambda-and-value-searches`), and the repair of the certificate that `14f1cc54e` lost:
   number 8 of `quantified-collection-instances`, an equality of two maps. `LK.weak` forgot the type of the keys of a map, which the
   comparison of maps now asks for, so no equality of maps was lowered.
2. Measure both sets at that build. `proof-lines-merged` moves only if neither loses any.
3. Merge the inputs that are guarded by what the program assumes (`guarded-input-solutions`, `refined-args-on-encoder`), which build on the
   encoder's branch. Until the guarded interpretations are proved to keep the solutions, `encoder-join` refuses inputs with bags,
   under total functions, whose uninterpreted functions have refined results (`unguarded` in `BagInput/GuardedLinked`).
4. Close the inputs with quotients that the pull request needs (see below), and prepare it.
5. Finish the converse: the steps of the simplification, then the rules.
6. Take up the certificates that are still refused, and the clean-up.

### Regression certificates that are still refused

The regression certificates so far were of an Inox from before quotients, which encoded bags differently. A set of
December 23 replaced them: of its 433 certificates, `a40b2f226` proves 406 and `1819c60db` proves 408. The set in use from now on is
of an Inox with #814 and has more inputs: `14f1cc54e` proves 470 of its 509 certificates with 60 seconds for each file. The others:

| Certificates | Why | Where |
|---|---|---|
| `quantified-collection-instances` 8 | Lost at `14f1cc54e`, see above | Repaired in the next batch |
| `expressions/bags` (5), `domain-bag-with-refined-elements` (2), `reads-of-nested-collections` (2), `split-preserves-content`, `MergeSort2` (2) | The current encoding of bags isn't linked in these inputs | The threads on bags |
| `BinarySearchTreeQuant2` (2) | Calls of predicates in assumptions, invariants with quantifiers | `prop-not-assume`, and a question of design |
| `Tutorial`, `Weird`, `Instantiation` | Steps of the simplification in bodies, under assumptions, propositional connectives and quantifiers | `collections-in-function-values` |
| `extensional-lambdas-on-functions-and-abstract-values` (12), `sort-preserves-content-2`, `Formulas-1` | The check takes too long | The search is being made faster |
| `PARSING/regression001`, from the older set | A datatype with a map whose keys are of a type with finitely many values | The encoder |
| `extensional-total-functions-in-a-stream` (2) | No rule for datatypes that come back to themselves through the result of a function | To be started on this build |
| `ground-subexpressions-are-normalized-like-variables`, `intensional-nullary-lambda`, `hof-captures` 3 and 4, `Lambdas3` | Rightly refused: they rest on equality by syntax, on instances that may fail, or pass a proposition as a Boolean | Nothing to do |

### Inputs with quotients that are still refused

Needed for the quotients pull request:

| Input | Where |
|---|---|
| Datatypes that hold functions, and lambdas that capture datatypes and collections, next to quotients | `quotient-certify-captures`; the captures widen what the theorem assumes of quotients, which is to be decided |

Can follow the pull request:

- refined results of functions next to quotients;
- invariants of sorts that hold quotients or have type parameters;
- asserted quantifiers of several parameters whose body calls functions on quotients;
- maps with keys of finite types next to quotients (`quotient-key-counts`).

Refused by design: a function that returns the representative itself, since it gives different results for
equal arguments.

## Changes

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
