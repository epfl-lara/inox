# The lowering as one theorem: where it stands and what is left

This note records the state of the lowering proof designed in [lowering.md](lowering.md): which
inputs the total lowering function `lower` (`Lowered/Lower.lean`) relates to the query through
`Lowers` (`Lowered/Relation.lean`) and so through `lower_solution` (`Joined/Applications.lean`),
which it still rejects, and the plan to cover the rest. The goal is the whole language with no
added trust: an input that `lower` rejects falls back to `no_input_solution_lowered`, which trusts
its lowering (`LowerTrusted`, see [not-proved.md](not-proved.md)).

## What is proved

- `lower` is a function of the input, and `LowerSound` proves that what it returns is related to
  the input by `Lowers`. `lowers_eval` (`Lowered/LowersEval.lean`) proves that related expressions
  evaluate to related values, and `lower_solution` turns this into: every solution of the input
  gives a model of the query.
- Function values and function variables, with parameters and results of every type:
  type-checked closures, tuples, sorts with type arguments, reals, strings, chars, unit,
  bit-vectors, floats and rounding modes.
- Sets and maps, up to the order of their elements. Their stored element types are erased.
  Function variables can return sets and maps of primitive values, type parameters and
  datatypes, which are read back in a canonical order. Sets of primitive elements and maps with
  integer or real keys and primitive values can be parameters.
- Maps read member by member (`.mmap`), keys that are sets included: lookups, updates, merges and
  equality (`mapeq_mmap`, `Lowered/MapEq.lean`). Their lowered results leave out lone entries
  mapped to the default, so maps with the same lookups lower to the same list.
- Equality of every kind whose equality the lowering keeps (`eqLK`, `Lowered/Kinds.lean`):
  - primitive values, characters, unit, strings
  - values of uninterpreted sorts, and of datatypes whose equality is kept
  - sets and maps of element kinds whose equality is kept
  - tuples of such kinds, nested ones included

  One rule (`eqKept`) lowers these, and `eqK_of` (`Lowered/EqKinds.lean`) proves once, by
  induction on the kind, that such values compare as their lowerings do.

The full build has no `sorry`.

## What the lowering still rejects

Forms that never reach `lower`, because another part of the pipeline handles them:

- Propositions (`PropAnd`, `PropOr`, `PropImplies`, `PropNot`, `PropEquals`, `PropIf`,
  `PropAssume`), quantifiers (`Forall`) and `Error`: the conjunct lowering in
  `Lowered/Conjuncts.lean` (`lowerProp`, `lowerHolds`, `lowerForall`, `lowerFails`).
- Bags and the extensional forms (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`): the encoders
  replace them before the lowering (see [input.md](input.md)).

Equalities that `lower` rejects:

1. **Signed bit-vectors, floats and rounding modes.** The semantics compares these values
   structurally, and their lowerings (unsigned bit-vectors) are injective encodings. So adding
   `.sbv`, `.fp` and `.rm` to `eqLK` needs only one case each in `eqK_of`.
2. **Datatypes with an equality of their own** (`sort_equality`). The semantics calls the sort's
   equality function. Plan: lower the equality to a call of the lowered equality function, and
   prove that the call compares related values alike, as for other function invocations.
3. **Closures.** The semantics gets stuck on `value_eq` of closures, so `Equals` of two closures
   never evaluates and there is nothing to relate. Equality of function values is what the
   extensional forms express, and those are encoded before the lowering.

Elements and keys of kinds outside `EK`: sets and maps can hold only element kinds of `EK`
(primitive values, uninterpreted sorts, datatypes, sets). Sets and maps of strings, chars, unit,
tuples or maps, and maps as set elements, are rejected. Plan: extend `EK` with these kinds and
reuse `eqK_of` for their comparisons, since `EK.ok` already plays the role that `eqLK` plays for
equality.

Mismatched or ill-typed inputs (for example an `Equals` of operands of different kinds, a `MapApply`
of a value that isn't a map, or a character literal out of range) are rejected on purpose. They
don't evaluate, or they evaluate only where the lowering doesn't need to relate them.

## Clean-ups

- Fold the per-kind equality rules (`eqWrap`, `eqData`, `eqConv`, `eqSetM`, `eqMapM`) into `eqKept`,
  so that `lower` and the checker use one rule for every equality of a kept kind. This adds no
  coverage but removes four evaluation cases.

## Order of work

1. Signed bit-vectors, floats and rounding modes in `eqLK` (small).
2. More element kinds in `EK` (strings, chars, unit, tuples, then maps), one kind at a time.
3. Datatypes with an equality of their own.
4. The clean-up of the per-kind equality rules.

Related work happens elsewhere: quantifiers over more binder types, and input gates for map
parameters.
