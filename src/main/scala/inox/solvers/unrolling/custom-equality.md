# Custom equality and quotient sorts

This note explains how the unrolling procedure encodes and reasons about quotient sorts
(`ast.Definitions.IsQuotient`). It complements [`README.md`](README.md), and documents the logic in
`QuotientTemplates.scala`, `TemplateGenerator.scala`, `FunctionTemplates.scala`, and the check
loop of `UnrollingSolver.scala`.

## 1. Semantics and assumptions

A sort flagged with `IsQuotient(eqv)` represents the quotient of its representation type `R` by the
equivalence predicate `eqv`. `ADTSort.quotient` retrieves the function definition of `eqv`, and
`ADTSort.representation` retrieves the representation field. `Symbols.ensureWellFormedSort`
enforces the shape of the sort and the signature of its equivalence:

- the sort has a single constructor (written `abs` below) with a single field (written `rep`) of
  some type `R`;
- `eqv` has the same number of type parameters as the sort;
- `eqv` takes two parameters of type `R` (instantiated with `eqv`'s type parameters);
- `eqv` returns `Boolean`, or a refinement of `Boolean` (`{ r: Boolean | ... }`, used by the
  collection encoders to state quantified equivalences alongside executable bodies).

In the semantics (`proofs/semantics.md`) and the evaluator (`evaluators/RecursiveEvaluator.scala`),
two quotient values are equal iff their representations are equivalent:

```scala
abs(r1) == abs(r2)   <==>   eqv(r1, r2)
```

This equality propagates through tuples, algebraic datatypes, sets, bags, and maps
(`ast.TypeOps.reachesQuotient`, `RecursiveEvaluator.keysByValue`, and
`RecursiveEvaluator.structurallyEqual`). In addition, `abs(q.rep) == q` holds for every value `q`,
and `abs(r).rep` evaluates to `r`.

The unrolling procedure identifies equivalence classes directly with the underlying SMT solver's
own equality. As a result, quotients can serve as elements of sets and bags, keys of maps, and
arguments to functions and datatypes, inheriting SMT congruence, reflexivity, symmetry, and
transitivity without unfolding custom equality axioms.

This encoding rests on an **unchecked contract** on the program (stated in
`ast.Definitions.IsQuotient` and `proofs/semantics.md`):

- `eqv` evaluates to a Boolean on all representations, is reflexive, symmetric, and transitive, and
  holds on equal representations.
- **Representation independence**: every read `q.rep` may return any member of `q`'s equivalence
  class, independently of every other read, without changing a result up to the equality of the
  sort.

Function congruence alone is not enough for representation independence: a function with no
quotient parameters may construct two equivalent values, store them in a map, and distinguish them
by reading their representations back, while the solver equates the two values. It is sufficient
that every read of a representation is passed only to functions and constructor fields that give
equal results (or equivalent ones for a representation) on equivalent representations and equal other
arguments, and whose preconditions and invariants hold of every member of a class or of none.

Inox does not check these obligations. Where they fail, the generated clauses are inconsistent:
for example, if a quotient represents unordered integer pairs and a function reads the first field
of `q.rep`, then `f(abs((1, 2)))` evaluates to `1` and `f(abs((2, 1)))` evaluates to `2`, while
`abs((1, 2)) == abs((2, 1))` forces them to be equal. Front-ends discharge these obligations (as
Stainless does with the laws of its quotient classes), and Inox's own theory encoders satisfy them
by construction (see §6 and `proofs/lean/Inox/Quotient/{Bag,Set,Real}Quotient.lean`, with
sufficiency proved in `proofs/lean/Inox/Quotient/Reflexive.lean`).

## 2. Values and representations

In the underlying solver, a quotient sort `Q` is emitted as an ordinary datatype with one
constructor `abs(rep: R)`. Its terms play two roles:

- **Representations**: raw constructions `abs(r)` of the datatype.
- **Classes**: equivalence classes of `eqv`, each represented by the construction of one canonical
  member (its *representative*).

A first-order uninterpreted function `abs_Q: Q -> Q` (`TemplateGenerator.quotientClass`, backed by
`quotientFunctions`) maps a representation to the representative of its class:

- **Built values** (`TemplateGenerator.mkExprClauses`, `ADT` case). A program construction
  `abs(r)` is encoded as a fresh variable `a` defined by `a = abs_Q(abs(r))` and registered via
  `QuotientValue(a, built = true)` with representation `abs(r)`. The association `a -> abs(r)` is
  recorded in `quotientBuilds` for the current template. If all variables in `abs(r)` are in
  `uninterpretedSubst` (a closed construction), `a` is reused globally from `closedQuotients` so
  repeated quantifier instantiations do not introduce new terms on every round. If the sort carries
  a `HasADTInvariant`, guarded constructions add a failure check asserting the invariant on `a`.
- **Free values** (`TemplateGenerator.mkTypeClauses`, `ADTType` case under `FreeGenerator`). A
  value introduced without a construction—such as a free variable, a collection read, or the result
  of applying a free function—is constrained to be its own representative: `q == abs_Q(q)`. It is
  registered via `QuotientValue(q, built = true)` with both `rep = q` and `abs = q`, so it is
  registered once regardless of how many times it is typed. When `mkTypeClauses` recurses into the
  representation field of a quotient, `state.representations` tracks the sort's identifier so nested
  occurrences are not wrapped in `abs_Q` again (halting unfolding) and instead register
  `QuotientResult`.

The interaction between `TemplateGenerator`, `FunctionTemplates`, and `QuotientTemplates` uses
nine `TemplateInstantiator` markers defined in `TypeTemplates.scala` and dispatched in
`TypeTemplates.instantiateType` to methods updating `QuotientTemplates.QuotientState`:

| Marker | Registration method | What it records in `QuotientState` |
|---|---|---|
| `QuotientValue(abs, built)` | `registerQuotientValue` | Registers `abs` (with representation `rep`) in `values` / `aliases` (and `built` when `built` is true), self-relates it if `eqv` is non-quantifying, queues pairs in `waiting`, and relates eagerly if either side is in `held`. |
| `QuotientRead(rep)` | `registerQuotientRead` | Defines the read `rep` of `q.rep` immediately if `q` is known to be built or branched, or queues it in `reads` for the next generation. |
| `QuotientResult(abs)` | `registerQuotientResult` | Records that call (or nested free value) `abs` is built from representation `rep` in `built`. |
| `QuotientBranch(abs, total)` | `registerQuotientBranch` | Records a conditional branch `(blocker, rep, total)` for `abs` in `branches`. |
| `QuotientTerm(rep)` | `registerQuotientTerm` | Records a call's canonical representation term `rep_f(args)` in `terms` and equates existing/future reads in `builtReads` to it. |
| `QuotientHeld(fields)` | `registerQuotientHeld` | Aliases field selections `container.field` of non-quotient constructors to their quotient field values in `same`. |
| `QuotientFields(fields)` | `registerQuotientFields` | Records quotient-typed fields of a representation in `fields` and eagerly relates fields of *other* quotient sorts via `registerQuotientHolds`. |
| `QuotientHolds(values)` | `registerQuotientHolds` | Adds values of *other* quotients held deeper inside a representation to `held` and eagerly relates them to existing values of their types. |
| `QuotientCompared(other, pol)` | `registerQuotientComparison` | Records an explicit comparison of two values (at polarity `pol`) in `compared`, and propagates it to `merged` partners. |

## 3. Reading representations

In the underlying solver, a quotient value `q` produced by `abs_Q(abs(r))` is an unconstrained
datatype value until tied (see §5), so the solver cannot read `q.rep` directly from `q`. At the
same time, under representation independence, any member of `q`'s equivalence class yields the same
program result. Reading the representation `r` that `q` was built from therefore matches the
evaluator and leaves `eqv` folded.

Reads are handled by `TemplateGenerator.quotientRepresentation`, `QuotientReadTemplate`, and
`QuotientTemplates.registerQuotientRead` / `readQuotient`:

- **Same template (`quotientBuilds`)**: if the expression `e` was built in the current template,
  `ADTSelector` and `IsConstructor` operate directly on the recorded representation `r` without
  emitting a read symbol or a `QuotientRead`.
- **Deferred resolution (`QuotientRead`, `quotientManager.state.reads`)**: otherwise,
  `quotientRepresentation` introduces a fresh variable `v`, marks it in `readRepresentations`, and
  emits `QuotientRead(v)`. (If `e` is not already a variable, a helper symbol `q = e` is defined
  so calls inside `e` are unfolded.) If `builtFrom` or `branchesOf` already knows `e`'s
  representation, `readQuotient` defines `v` immediately. Otherwise the read is queued in
  `quotientManager.state.reads` at `nextGeneration(currentGeneration)` so calls registered in the
  current generation unfold first and may expose `QuotientResult` or `QuotientBranch`. While a read
  is pending, `quotientManager.satisfactionAssumptions` asserts `!b` on its blocker so no model
  relies on an undefined read.
- **Built value (`QuotientReadTemplate(tpe, built = true)`)**: asserts `v == r` under the guard.
- **Conditional branches (`QuotientBranch`)**: in `TemplateGenerator.mkExprClauses` (`IfExpr`),
  when branches produce built quotient values (or nested `QuotientBranch` terms), each branch
  registers `(blocker, rep, total)` on the conditional's result symbol, where `total` holds iff
  every branch builds a quotient value. Reading `v` asserts `v == r` under `blocker && branchBlocker`
  for each branch. If `!total`, the remaining case falls back to
  `QuotientReadTemplate(tpe, built = false)` under `blocker && !b1 && ... && !bn`.
- **Function call results (`QuotientResult`, `QuotientTerm`)**: in `FunctionTemplates`, when a
  call's body returns a built quotient value or a `QuotientBranch`, the template re-targets those
  markers to the call term. Under partial functions (`modes.partialFunctions && !neverFails`), this
  registration is guarded by `!fails` so a call that may fail is not defined by two conflicting
  branch instances. In addition, if the call returns a quotient and none of its parameter types
  mention any quotient (`TemplateGenerator.mentionsQuotient`), `quotientCallRepresentation` emits a
  `QuotientTerm` tying reads of the call to a first-order function `rep_f(args)`, ensuring that
  calls on equal arguments share the same representation.
- **Containers and nested quotients (`QuotientHeld`, `QuotientFields`, `QuotientHolds`)**:
  - A non-quotient constructor containing quotient fields registers `QuotientHeld`, aliasing
    `container.field -> value` in `state.same` so `builtFrom` and `branchesOf` follow selections
    like `Cons(abs(x), t).head` back to `abs(x)`.
  - A quotient construction whose representation has quotient fields registers `QuotientFields`.
    When that representation is read (including unique fields of a total `QuotientBranch`),
    `state.same` aliases the selected field of the read to the original field value.
  - Values of *other* quotients held inside a representation—either directly via `QuotientFields`
    or deeper via `QuotientHolds` (for example, elements stored inside an encoded set tree)—are
    added to `state.held` and related eagerly to every registered value of their type, because the
    enclosing quotient's equivalence may compare them on terms reached only during unfolding.
- **Unknown or free value (`QuotientReadTemplate(tpe, built = false)`)**: asserts `v == q` (reading
  the representative itself) and types `q` under `FreeGenerator` so its representation satisfies its
  sort invariants and field refinements.
- **Shared read symbols (`Templates.quotientReadSymbols`)**: during `Instantiation.freshSymbols`,
  if the target value of a `QuotientRead` is already bound outside the template (for example, a
  closed quotient value captured by a quantifier), every instantiation reuses the same symbol for
  `v` instead of allocating a fresh one per instance, preventing matcher loops.
- **Type checks and quantifier matchers**: in `TemplateGenerator.mkTypeClauses`, `ContractGenerator`
  and `MembershipGenerator` check a quotient value through a `QuotientRead` (while keeping the
  original term in refinement predicates so `builtFrom` can locate it). In
  `QuantificationTemplates.calleeMatchers`, `v.rep` on a quotient variable `v` counts as a variable
  argument so quantifiers match functions that read representations.

## 4. Relating quotient values

### Self-relation

When `registerQuotientValue` registers a new value `a` of a quotient whose equivalence does not
quantify (`!quantifyingEquivalence(eqv.id)`), it immediately unfolds `QuotientPairTemplate` on
`(a, a)`:

```scala
a == a   <==>   eqv(a.rep, a.rep)
```

Proofs that two representations are equivalent (for instance, lists sharing an arbitrary tail) often
rest on unfolding `eqv(r, r)`. For quantifying equivalences, self-relation is skipped because the
quantifier holds trivially between a value and itself.

### Explicit comparisons and polarity

`TemplateGenerator.mkExprClauses` intercepts two forms (unless `relatingQuotients` or
`plainQuotientEqualities` is set):

- A direct call `eqv(e1.rep, e2.rep)` on two values of the same quotient type is rewritten to
  `e1 == e2`.
- An equality `e1 == e2` at a quotient type introduces `qe = (e1 == e2)`, reads `e1.rep` and
  `e2.rep` once (so quantified bodies do not emit duplicate reads at each instance), asserts
  `qe == eqv(e1.rep, e2.rep)` under `pathVar` (with `plainQuotientEqualities = true`), and records
  `QuotientCompared(e2, known)`.

An equivalence is classified as quantifying (`quantifyingEquivalence(id)`) in two cases:

- `FormulaSimplifier.inlines(id)` is true (a non-recursive function whose body contains a `Forall`
  outside assumptions; the simplifier keeps equalities of such quotients intact instead of inlining
  them); or
- `refinedQuantifier(id)` finds a return type of the form `{ r | r == forall xs. p }`.

When `eqv` quantifies and the equality's polarity `pol` is known, `known = Some(pol)` is passed to
the call encoding (`polarizedCalls` for inlined/unfolded calls, `typingByTruth` for refined return
types) so quantifiers are instantiated positively or skolemized negatively, rather than both.

### Lazy pairwise relations in halves

Instead of eagerly unfolding `QuotientPairTemplate` for every pair of registered values of a
quotient type, `registerQuotientValue` appends `(b1, b2, QuotientPair(tpe, a1, a2))` to
`state.waiting`. (Values in `state.held` are the exception and are related eagerly in both
directions.)

When a pair needs to be related, `QuotientTemplates` unfolds one direction at a time using
`QuotientHalfTemplate(tpe, equal)`, which always encodes at positive top-level polarity:

- `equal = true`: `if (a1 == a2) eqv(a1.rep, a2.rep) else true`
- `equal = false`: `if (a1 == a2) true else !eqv(a1.rep, a2.rep)`

This avoids quadratic blowup on unrelated pairs and keeps quantifying equivalences at a known
polarity.

### Pointwise repair

When `eqv(r1, r2)` quantifies at its top (`quantifiedEquivalence` matches `forall xs. p(r1, r2, xs)`
either from an inlined `Forall` body or from a `refinedForall` return type), unfolding the full
`equal = true` half creates a quantified axiom that matches at every read. `QuotientPointTemplate`
instead instantiates the implication at a specific tuple of points `xs`:

```scala
if (a1 == a2) p(a1.rep, a2.rep, xs) else true
```

It is used in two places:

- **In `modelQuotients` (`violatedAt` / `pointInstance`)**: for an equated pair, `violatedAt`
  collects closed subterms of the model representations matching each quantified variable's type
  and evaluates `p` on up to 64 candidate tuples. If a tuple falsifies `p`, only that point
  instance is asserted; if every candidate satisfies `p`, nothing is asserted; if the model does not
  determine the answer, it falls back to `QuotientHalfTemplate(tpe, true)`.
- **In `equatedQuotients` (`pointInstanceAt`)**: proof checks cannot mention arbitrary model
  values, so `equatedQuotients` gathers `matcherArguments` whose model values falsify `p` and
  asserts up to 4 new point instances per round.

## 5. The solver loop and representative ties

### ModelCheck and representative ties

`UnrollingSolver.modelCheck` runs with `satisfactionAssumptions`, witness equalities, and
`directTies`—optimistic literals asserting `blocker ==> (a == abs(r))` via `Rule.Hypothesis` (built
by `untiedQuotients`):

1. If a check with non-empty `directTies` returns UNSAT, the solver re-checks without `directTies`.
   If it is still UNSAT, `directTies` are restored; if it becomes SAT, the blamed ties (those in
   the unsat core, or all if no core is available) are added to `refutedTies` and removed from
   `directTies`. Thus no UNSAT answer ever depends on `directTies`.
2. On `SatWithModel(model)`, three quotient steps run in order before witnesses, the finite range
   check, and `Validate` (looping back to `ModelCheck` whenever clauses or new direct ties are
   added):
   - **`tieQuotients(model, evaluable = true)`**: ties built values of quotients whose equivalence
     is not inlined first, so `modelQuotients` can evaluate `eqv` on their representations.
   - **`relateQuotients(Some(model))`** (`QuotientTemplates.modelQuotients`): for each active pair
     in `waiting`, determines whether the model equates or separates the two values—structurally if
     `structuralValues(pair.tpe)` holds, or via `modelEqual` (`mkEquals(a1, a2)`) for types containing
     collections, functions, or type parameters. For non-structural types, `modelEqual` only trusts
     `true` when the two evaluated values also have the same structure (`valueOf`); otherwise both
     halves are added once per pair, because SMT-LIB models evaluated via the evaluator compare
     quotients with `eqv` rather than solver equality. It skips halves already recorded in `halves`,
     covered by an active `compared` blocker, or already satisfied by evaluating `eqv` on the
     model's representations (for non-inlined equivalences). Remaining `equal = true` halves use
     `violatedAt` / `QuotientPointTemplate` when possible, falling back to `QuotientHalfTemplate`.
   - **`tieQuotients(model, evaluable = false)`**: ties built values of quotients whose
     equivalence is inlined before model extraction.

Built values appear in models as their class representative `abs_Q(abs(r))`. Refutations never need
that representative to be equivalent to `r` (such a representative exists), but model extraction and
validation do:

- **Fast path (`untiedQuotients`, `directTies`)**: assumes `blocker ==> (a == abs(r))`, keeping
  `eqv` folded. For evaluable structural quotients, only one built value per equivalence class
  without an already free or tied member needs a tie, preferring one whose `r` already matches the
  class in the model.
- **Fallback (`refutedTies`, `modelTies`, `QuotientTieTemplate`)**: once a direct tie is refuted
  (for example, when two distinct representations belong to the same class), `modelTies` allocates
  a fresh representative `z`, registers `z` as its own representation, and unfolds
  `QuotientTieTemplate`:

  ```scala
  z == a && (z == abs(r) || eqv(z.rep, a.rep))
  ```

### ProofCheck

In `UnrollingSolver.proofCheck`:

- **Without a model (`proofCheckWithoutModel`)**: if the check is SAT, `relateQuotients(None)`
  unfolds all waiting pairs and re-runs `ProofCheck` if any clauses were added.
- **With a model (`proofCheckWithModel`)**: on `SatWithModel(model)` (when not a lucky model):
  1. **`equatedQuotients` and `forcedQuotients`**: for quantifying equivalences, active equated
     waiting pairs are repaired at broken `matcherArguments` terms (`pointed`). For non-quantifying
     equivalences, each active equated waiting pair without an `equal = true` half or active
     `compared` entry gets a distinctness literal `ne <=> (a1 != a2)`. The solver re-checks under
     `refutationAssumptions ++ literals`. If SAT, those equalities were arbitrary; if UNSAT,
     `forcedQuotients` unfolds `QuotientHalfTemplate(tpe, true)` for the forced pairs (from the
     unsat core, or all), records them in `state.merged`, and propagates existing `compared`
     relations across merged values (since the solver chains its own equalities, not equivalences).
  2. **`FunctionTemplates.quotientCongruences`**: if `equatedQuotients` / `forcedQuotients` added
     no clauses, looks for pairs of active unfolded calls to the same non-equivalence function whose
     arguments differ only at non-quantifying quotient types and whose results differ in the model.
     For those differing arguments, it unfolds the `equal = false` half
     (`a1 != a2 ==> !eqv(a1.rep, a2.rep)` unless already compared) so the solver can deduce argument
     equality and apply congruence.
  3. If either step added clauses, `ProofCheck` runs again; otherwise unrolling continues.

## 6. Theory encoders built on quotients

Three theory encoders in `solvers/theories/` reuse `IsQuotient` rather than defining custom
equality axioms:

| Encoder | Used by | Representation and invariant | Equivalence |
|---|---|---|---|
| `RealEncoder` | Princess | `fraction(num, denom)` with `denom > 0` (`fraction_inv`) | `fraction_eq`: cross-multiplication |
| `BagEncoder` | cvc5, Princess | `Tree[T]` (`Node`, `Elem`, `Leaf`) with non-negative counts (`BagInvariant`) | `BagEquals`: executable key-wise check with return type `{ res \| res == forall x. get(x, b1) == get(x, b2) }` |
| `SetEncoder` | Princess | `Tree[T]` (`Sum`, `Elem`, `Leaf`) | `SetEquals`: executable inclusion check with return type `{ res \| res == forall y. contains(s1, y) == contains(s2, y) }` |

`BagEquals` and `SetEquals` are executable so the evaluator can run them directly, while their
refined return types expose the quantified equivalence through `refinedQuantifier` for
`QuotientHalfTemplate`, `QuotientPointTemplate`, and `typingByTruth`. Because these functions are
`exactlyTyped`, their bodies remain deferred until a model needs them. Collection operations build
trees from their operands' trees and read multiplicities or memberships from those trees directly.

## 7. Why a datatype sort instead of an uninterpreted sort

An alternative encoding would declare a separate uninterpreted sort `U_Q` for the abstract quotient
values, together with `abs_Q: R -> U_Q` and a choice function `rep_Q: U_Q -> R`. Inox instead reuses
the datatype `Q = abs(rep: R)` itself with `abs_Q: Q -> Q` projecting representations onto canonical
representatives.

**Pros of reusing the datatype `Q`:**

- **Model extraction out of the box.** Free variables, elements of sets, keys of maps, and fields of
  datatypes already decode directly to `ADT(abs, tps, Seq(r))` for `RecursiveEvaluator`. With an
  uninterpreted sort `U_Q`, backend models (especially array models for sets and maps) would return
  opaque atoms `@U_Q!k`, requiring extraction to intercept every atom, evaluate `rep_Q(@U_Q!k)`, and
  ensure `rep_Q` satisfies the invariants and refinements of `R`.
- **No separate inverse function `rep_Q`.** The datatype selector `.rep` serves directly as the
  inverse: free values satisfy `q == abs_Q(q)` so `FreeGenerator` automatically types `q.rep`, and
  reading an unknown or free value in `QuotientReadTemplate` is simply `v == q`.
- **Optimistic `directTies` fast path.** Because raw constructions and representatives share one
  sort, `untiedQuotients` can assume `a == abs(r)` as a hypothesis literal and keep `eqv` folded
  whenever a class has a single built member, falling back to `QuotientTieTemplate` only when that
  assumption is refuted.
- **Quotient-agnostic backends.** Z3, cvc4/cvc5, Princess, and Vik already encode every `ADTType`
  via `declareStructuralSort` (Inox even encodes `TypeParameter` as a one-constructor datatype over
  `Int` for the same model-extraction reason), so no backend needs support for a new sort kind.
- **Direct model-equality inspection.** When `R` is structural (`structuralValues`), comparing two
  decoded datatype values in the model immediately tells `modelQuotients` whether the solver
  equated them, without extra equality queries.

**Cons and trade-offs:**

- **Princess function-model extraction.** Princess cannot extract values of uninterpreted functions
  returning datatypes (such as `abs_Q`), which causes some model-finding tests in `QuotientSuite`
  to be skipped on Princess.
- **Representative tying is still needed.** Because `abs_Q(abs(r))` can evaluate to an arbitrary
  datatype value in a model, built values must still be tied via `directTies` or `modelTies` before
  extraction. An uninterpreted sort `U_Q` would have the same requirement (tying
  `rep_Q(abs_Q(r))` to `r`), without the `directTies` shortcut.

## 8. Guarantees and limits

- **Proof soundness.** Relative to the unchecked contract in §1 (and terminating definitions as in
  [`README.md`](README.md)), UNSAT answers are sound: pick one canonical member per equivalence
  class and interpret `abs_Q` as mapping each representation to its class's canonical member.
  Neither `directTies` nor the distinctness literals in `proofCheckWithModel` are assumed in any
  UNSAT answer.
- **Model soundness.** Before a model is extracted or validated, active waiting pairs are checked
  and related by `modelQuotients`, and built values' representatives are tied to their
  representations by `tieQuotients`. `QuotientSuite` checks these properties across unrolling
  option combinations.
- **Unchecked obligations.** If `eqv` is not an equivalence or a function/operation distinguishes
  equivalent representations, the encoding can become inconsistent (see §1).
- **Pair tracking cost.** `state.waiting` stores pairs quadratically in the number of registered
  values of each quotient type. Lazy halves and model filtering avoid unfolding unneeded pairs,
  except for values in `state.held`, which are related eagerly.
- **Bounded pointwise repair.** For quantifying equivalences, `violatedAt` checks at most 64 tuples
  of closed subterms from the model representations, and `equatedQuotients` asserts at most 4
  broken matcher argument tuples per round.
- **Underlying solver limits.**
  - cvc5 does not support maps whose default value holds a quotient (constant maps must be literals).
  - Princess stalls on free sets of quotient values, cannot extract values of free functions at
    datatype results such as `abs_Q`, and may give up on models of nonlinear encoded reals.
- **Certificates.** The Scala and Lean certificate checkers verify quotient rules
  (`proofs/lean/doc/rules.md`), and `proofs/lean/Inox/Quotient/` proves both representation
  independence (`Reflexive.lean`) and the encoder quotients (`BagQuotient.lean`,
  `SetQuotient.lean`, `RealQuotient.lean`). The end-to-end Lean input link (`certify_sound`) covers
  quotients under the hypothesis `InputRead.QuotientsAssumed` (for representations of primitive
  values, and datatypes, tuples, and sets of these), while representations containing function values
  or maps are not lowered yet (`proofs/lean/doc/lowering.md`, `proofs/semantics.md`).
