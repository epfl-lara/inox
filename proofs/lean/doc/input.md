# The input and the encoders

A certificate carries the input that Inox was given, what the encoders make of
it, the steps that simplify each constraint, and the script that the solver
answered. This document says what the checker checks and proves between the
input and the script, module by module, and what it leaves out.

The short version:

- The checker checks that each encoded constraint is what the encoders make of
  its constraint, and proves that the encoded program evaluates as the input
  does, for a fragment ([Encoders](#the-encoders)). The final theorem trusts
  none of the encoders (below).
- It checks the steps that simplify a constraint and proves that they refine
  it ([Simplification steps](#the-steps-of-the-simplification)).
- It proves what the bridge needs of function values: their codes, their
  dispatchers, their failures, their orders
  ([Function values](#function-values)).
- It relates the input after its steps to the query that Logos reads, and
  proves that a solution of the input gives one of the query, so that
  `no_input_solution_rules` says that the input has no solution
  ([Lowering](#the-lowering-of-the-input-to-the-query)).

**The encoders in the final theorem.** A certificate comes from cvc5, whose
encoders are `propositions`, `bags` and `map-merge` (the others are Princess's),
and the final theorem trusts none of them:

- `propositions` changes no term, only the types of propositions, which become
  Booleans. The lowering reads the constraints of the input as they are, with
  their propositions ([Props.lean](../Inox/Props.lean)).
- `map-merge` makes a merge of maps the call of the encoder's function. The
  lowering relates the merge of the input to that call, which evaluates to the
  merge (`MergeFn.merge_ok`), so the theorem is about the input with its merges.
- `bags` is the one whose encoding the theorem goes through: a solution of the
  input gives one of the encoded input (`BagInput.solution_encoded`), so that
  the input has no solution where the encoded one has none. The elements may be
  of any type that both inputs define as the coverage reads them, bags of
  bags among them, and the input may have functions, function values,
  uninterpreted functions and datatypes of its own (`BagInput.varsOf`,
  `BagInput.admCheck`). The encoded input is linked with the query as any
  other (`bagsWhy`, `varsWhy`), or, where its constraints compare bags or have
  sets or maps of them, as an input whose quotients are those of the encoder
  (`encodedWhy`, `Certify/EncodedQuots.lean`): what the solver assumes of
  quotients is proved of these from the laws of the encoding
  (`encodedQuotsOk`), and nothing is assumed. Inputs whose encoding the checks
  refuse get no theorem.

What is left of the encoders is the inputs with bags whose encoding is refused. The sources of the
templates are another matter: nothing relates the encoded constraints to them
(see [What is not proved yet](not-proved.md)).

## The encoders

### The check ([`Encoders.lean`](../Inox/Encoders.lean))

A port of
[`Encoders.scala`](../../src/main/scala/inox/certificates/Encoders.scala). The
checker checks, as the Scala checker does, that

- each encoded constraint of the certificate's input is what the encoders that
  the certificate names make of its constraint, and
- the body of each function of the source definitions is what they make of its
  definition in the input, before the simplifications that the certificate
  gives.

It doesn't check the encoders themselves.

### The datatype of bags ([`Bags.lean`](../Inox/Bags.lean))

For the encoder of bags, `Bags.lean` proves the parts of the missing theorem
that are about the datatype alone, over the semantics of `semantics.md`:

- a call of the encoder's `get` evaluates to the multiplicity of the element
  (`get_eval`);
- what the encoder makes of the empty bag, of an addition, a union, a
  difference and an intersection encodes the bag that the semantics gives for
  the operation (`enc_empty`, `enc_add`, `enc_union`, `enc_difference`,
  `enc_intersection`);
- a multiplicity is the call of `get` (`enc_get`);
- the equality of the datatype, the encoder's `equals`, on the encodings of two
  bags is the equality of the bags (`enc_equal`).

They assume that the program defines `get`, `equals` and the constructors as
the encoder does, which the checker checks for `get` and the constructors, and
that the elements have an equality that is an equivalence. `BagNames.lean`
checks all of these definitions in a program (`bagsCheck`), each with its own
names, such as the type parameter of each function and the variable of the
quantifier of `equals`, which it reads from the definition of `get`
(`namesOfGet`, of the `get` among the definitions that the `encoders` witness
gives for the encoder of bags) rather than from the names Inox gives them.

An encoding determines its bag only up to the order of the entries and which of
two equal elements the bag holds (`rel_bag_same`, in
[`BagOrder.lean`](../Inox/BagOrder.lean)). `BagOrder.lean` also defines when
values, and the questions that the semantics asks the oracle, are equal up to
this (`BagEq`, `QBag`), and the statement that an oracle doesn't tell them apart
(`Oracle.RespectsBags`). Soundness doesn't imply that statement, and no theorem
assumes it yet.

The solver compares the encoder's bags with their own equality, and relies on it
being an equivalence that the encoder's functions respect.
[`BagLaws.lean`](../Inox/BagLaws.lean) proves this: every tree whose multiplicities are zero
or more encodes a bag (`tree_enc`), the encoder's `equals` is an equivalence on
these trees (`equals_equivalence`), `get` and the nodes of the operations respect
it (`get_congr`, `node_congr`).

[`BagTyping.lean`](../Inox/BagTyping.lean) relates the types of both sides, for any type of the
elements, such as a refinement. A value of the type of the trees is a tree of
values of the type of the elements, where the datatype has no constructors but
those of the encoder (`tree_of_typed`, `OnlyTrees`), and encodes a bag of elements that the tree
has (`tree_enc_keys`). The other way round, the encoding of a bag of the type
is of the encoder's datatype (`has_type_bag`).

### Encoded programs ([`Encoded.lean`](../Inox/Encoded.lean))

`Encoded.lean` puts these together for programs.

**The relation.** The values of the input relate to those of the encoded
program by their kinds (`Rel`):

- integers, booleans and the other primitive values are the same;
- a bag relates to its encoding, whose keys relate to its elements;
- values of the sorts of the program and tuples relate field by field, and sets
  and maps element by element;
- two functions relate when the body of one is what the encoder makes of the
  body of the other and the variables that they keep have values that relate.

**The theorem.** `encodes_eval` proves, by induction on the fuel, that when an
expression evaluates to a value in the program of the input, what the encoder
makes of it evaluates, with enough fuel, to a value that relates to it in the
encoded program.

**The elements of bags.** An input may have bags of several types of elements,
such as `Bag[BigInt]` and `Bag[Bag[BigInt]]`. The types of elements are numbered,
and each has its own relation (`R i`), equality (`E i`), type (`T0 i`) and kind
(`elemKind i`). The kind `bag i` is that of the bags of the elements `i`, which may
themselves be of a kind with bags, such as `bag j`, `set (bag j)`, or a sort whose
fields are of these. Elements that hold bags aren't the same in both programs: they
relate, and the encoded program compares them by calling the encoder's `equals`,
with more fuel than the input needs (`KeyRel`). In a function with type
parameters, a type parameter is of the elements that the call instantiates it with
(`Encodes` takes the types of elements of the context, `Te`, and the signature
gives each function at the elements it is called at). A lambda with type parameters is encoded once, in the
signature of the functions whose kinds don't mention them (`polySig`), and its closures have the encoding that
their types make of it (`lamPolyEnc`).

**What it covers.**

- Variables, literals, the arithmetic of integers (sums, differences,
  products, quotients, remainders, moduli and negations), comparisons,
  equalities, connectives, conditionals, lets, assumptions and errors.
- The bag operations above and multiplicities, where integers may be the
  elements of bags when the elements are integers. A bag of one element has
  any multiplicity: a positive literal, a literal that isn't positive (the
  empty bag, whose encoding keeps the element with the multiplicity 0), or an
  expression that the encoder tests, and replaces by 0 where it isn't positive. The type of the elements
  of a bag literal is that of the elements of the encoding, or a refinement of
  it, whole or of the components of a tuple (`Refines`), which the value of the
  literal doesn't keep. A bag of several
  elements is printed as the unions of the bags of its elements that no later
  element overrides (`bagUnions`), and the encoder encodes it as that print,
  so that the operations above cover it.
- Bags of any values without functions: of integers, booleans, the other
  primitive values (units, characters, reals, strings, bit-vectors,
  floating-point numbers and rounding modes), of type parameters, of tuples, sets, maps and
  bags of such values, and of the values of the sorts of the program whose fields
  are of these kinds, with and without type arguments. Values of the kind of the
  elements `i` are elements `i`, and the other way round (`BagKind`, `kindR`,
  `relK`). The kind of a primitive value tells which type it is of (`PrimC`), as
  the comparison of values of two of them is stuck.
- The operations of sets and maps, whose elements, keys and values may hold bags,
  and the inclusion of sets in others, which the encoders keep. Their results
  relate where their operands do, as the operations only compare elements and
  keys, which are equal in the encoded program when they are in the input
  ([`SetOps.lean`](../Inox/SetOps.lean)).
- The merges of maps, which the encoder of merges makes calls of its function.
- The operators on primitive values, which the encoders keep: the literals of
  characters, of the unit, of floating-point numbers and of rounding modes,
  the arithmetic and the comparisons of reals and bit-vectors, the bitwise
  operations, shifts and casts of bit-vectors and their conversions from and
  to integers, and all the operations, comparisons and tests of floating-point
  numbers. `PrimOp.lean` lists them (`PrimOp`) and proves that each is a
  function of the values of its operands alone (`primOp_cong`), of the kind
  of its result (`primOp_has`), so that one rule of `Encodes` covers them all.
  The divisions of reals and of bitvectors and the casts of bitvectors between
  signed and unsigned have rules of their own.
- Tuples, and the constructors, selectors and testers of the sorts of the
  program, at any type arguments for sorts with type parameters, whose fields
  have the kinds of these, and may hold bags.
- Calls of the functions of the program, whose bodies in the encoded program
  are what the encoder makes of their bodies in the input (`Funs`), at each of the
  types of elements that they are called at, and at other types, where the body is
  checked at the kinds of these.
- Lambdas and applications.
- Quantifiers over integers, booleans, elements and sorts whose fields are of
  these or refinements of these by predicates on integers, which both programs
  define as the input does. [`Typing.lean`](../Inox/Typing.lean) proves that
  their values are typed alike in both.
- Refinements whose predicates call functions of the program, such as
  `{ x: BigInt | pre(x) }`, at the top of the type of a parameter as in the
  arguments of its sorts (`List[{ x: BigInt | pre(x) }]`), in the values of its
  maps and in the fields of the sorts, where the bodies of these functions are
  the same in both programs and call only such functions (`Sig.calls`). The
  predicates combine integer arithmetic (with negation), comparisons,
  conjunctions, disjunctions, implications, negations, conditionals,
  assumptions, constructor tests, field selections and such calls
  (`CallExpr`). A field selection reads the same field in both programs on
  values whose constructors, through their fields, are those of the sorts of
  the quantifiers (`Good`, `DCtor`), which are the values of the types of
  these sorts in both programs (`has_type_bad_det`).
  [`CallPred.lean`](../Inox/CallPred.lean) proves that such a predicate
  evaluates alike in both programs, asking no question (`pred_wf`,
  `pred_same`), and `Typing.lean` proves that the values of the types whose
  refinements have predicates of a class with these two properties are typed
  alike in both (`PureTy`, `PredWF`, `PredSame`).
- Quantifiers over sorts without type parameters that have invariants, where
  the invariant is a function of the program that the certificate gives as
  the invariant of the sort (`datatype-invariant`, `invs`), whose body is what
  the encoder makes of the body in the input, and which calls functions of the
  program such as recursive ones. Its calls then hold alike of the values of
  the sort in both programs (`InvCalls`, `inv_wf`, `inv_same`), and
  `Typing.lean` proves that the values of such sorts are typed alike in both
  (the second part of `PredWF` and `PredSame`). The fields of such a sort may
  be of sorts applied to the elements.
- Quantifiers over the other primitive types (units, characters, reals,
  strings, bit-vectors, floating-point numbers and rounding modes), as
  parameters and as fields of sorts (`PrimTy`), whose values are typed alike
  in any program.
- Quantifiers over tuples of these types, as parameters, in the arguments of
  sorts and as fields of sorts.
- Quantifiers over bags of any of these types, or of refinements of them by the
  predicates above, over sets and maps that hold bags (`set_alike`,
  `map_alike`), and over tuples of these and of the other types. The parameter of the encoded quantifier is of the encoder's
  datatype (`ParamKind`). Each bag of the type relates to a value of the datatype of the
  same type of elements, and each value of the datatype to a bag
  (`bag_alike`), so that both quantifiers have the same truth (`params_alike`).
- Quantifiers over sorts whose fields hold bags, at any type arguments. The encoders
  change the types of the fields, so that the sort isn't the same in both programs. Its
  values are related by induction on their size, as those of a field may be of the sort
  itself (`sort_below` in [`SortTyping.lean`](../Inox/SortTyping.lean)). The reader makes
  these sorts elements of bags (`rangesOf`), which `elemOfCheck` checks
  ([`ElemCheck.lean`](../Inox/ElemCheck.lean)).
- Quantifiers over refinements of these types by predicates on the bags, such as
  `{ b: Bag[BigInt] | multiplicity(1, b) > 0 }`. The encoder changes these
  predicates, so they are checked as encodings themselves
  (`Sig.refine`, `predsCheck`). A predicate and its encoding have the same truth where
  each has a value where the other does, whatever the oracle answers
  (`pred_alike` in [`Refined.lean`](../Inox/Refined.lean)), so that the types have values that
  relate (`refine_alike`). They may call functions of the program that have values
  where their encodings do.
- Quantifiers over dependent tuples of these types (`SigmaType`), such as
  `(a: BigInt, b: { b: BigInt | pre(a) && b > 0 })`, whose components may
  have refinements whose predicates mention the earlier components, of the
  class above (`SigOk`, `sigCheck`). A predicate is then evaluated where the
  earlier components are bound (`PredWF` and `PredSame` take these bindings,
  `pre`), and a value of such a type is related as the tuple of its
  components (`pureKind`). Elsewhere, the predicates of refinements mention
  their own variable only (`predVars`).
- Quantifiers over sets of integers, booleans, primitive values and their
  refinements (`FlatTy`), whose elements are pairwise distinct scalar values
  in any program, so that a set is typed alike in both; and maps whose keys
  and values are of these types, whose keys are distinct alike.
- Quantifiers whose bodies don't use their parameters, of types that have
  values in any program, such as functions to integers.
- The connectives, conditionals and equalities of propositions, whose
  operands are propositions or Boolean expressions that are encoded so. An
  operand may also be a call of a function whose body is a quantifier, whose
  truth is that of the proposition that it evaluates to (`TruthKind`, `kind_truth`).
- Calls of uninterpreted functions without type arguments or at the elements,
  whose interpretations in the encoded program are what the encoder makes of
  their interpretations in the input.

**Equalities.** The operations that compare values (equalities, and those of
sets and maps) are covered for operands of every kind. Where values hold
functions, `value_eq` gives no answer for them, in either program, and Inox
compares them extensionally instead: with `ExtEquals`, and with
`ExtElementOfSet` and `ExtSubsetOf` for sets that hold functions. Two functions
are equal there when they give equal results on all arguments of their type.
[`Compare.lean`](../Inox/Compare.lean) shows that two values are extensionally
equal in the input exactly where their encodings are in the encoded program
(`ext_alike`). The encoded program has more arguments to compare functions on
than the encodings of arguments of the input: other representations of the same
bags. The bodies of functions that are made of total operations give results
there too, and equal ones on equal bags, so that these arguments distinguish no
functions that are equal in the input. The conditions are that the functions
that are compared take arguments without functions, and that the lambdas of the
input are made of total operations where they are compared next to bags.

**Fuel.** An encoding with operations of bags may need more fuel than its
expression, as the encoder calls its own functions. That matters nowhere in the
theorem: each instance of a quantifier holds with a fuel of its own, so the
bodies of quantifiers, lambdas and functions may have operations of bags. The
theorem still bounds the fuel of an encoding without such operations by that of
its expression, which its converse ([`EncodedBack.lean`](../Inox/EncodedBack.lean))
needs. `Sig.flatFns` says that no lambda has such operations in its body, where
an application has that bound too.

**What it assumes.**

- The definitions of the encoder, with the invariant of the datatype of the
  trees, and no other constructors of its datatypes.
- Sorts of the program without equalities, and without invariants other than
  those the certificate gives.
- Values of other type parameters than that of the elements on which both
  programs have the same equality.
- The function of the encoder of merges of maps in the encoded program, whose
  body calls an uninterpreted function that the program interprets as the
  merge at the type arguments that the merges resolve to (`Sig.mergeTys`).
- Types of elements without functions. Those that quantifiers range over, as the
  type of the parameter or as what a call instantiates a type parameter with, may
  hold bags, sets, maps and tuples of these, and values of sorts whose fields are of
  any of these types, also of the sort itself (`ElemOf`, `SortsOf`, `Base.typed`).
- Where such a sort has an invariant, or the types of its fields are refined by
  predicates: whether a value is of the sort depends on their truth, which has to be
  the same in both programs ([`SortTyping.lean`](../Inox/SortTyping.lean)). It is where
  they are Booleans made of total operations and calls of functions of these, without
  quantifiers over the types of elements (`Sig.bare`, `inv_alike`, `ref_alike`). Where
  the sort has type parameters, they also build no lambdas and quantifiers, so that they
  depend on type parameters only by the types that these stand for
  ([`TypeFree.lean`](../Inox/TypeFree.lean)).

These hypotheses don't contradict each other: [`BagBase.lean`](../Inox/BagBase.lean)
gives the relations of the elements and their equality that `Base` is about,
for any numbered types of elements without functions (`base_exists`), also where bags
hold elements that hold bags in turn. The relation of the elements `i` refers to
that of others, so it is built in stages, by the depth of the values
([`BagStages.lean`](../Inox/BagStages.lean)), and the equality of the input is an
equivalence on them ([`ValueEq.lean`](../Inox/ValueEq.lean)).

**What it doesn't cover yet.** Bags of values that hold functions, whose equality
the semantics doesn't define, predicates of refined types of bags that call
uninterpreted functions, quantifiers over values of sorts whose fields hold bags
where the invariant of the sort or a predicate of the type of a field is not as above,
or where the refined type is inside the type of the field, as in a list of refined values,
or its predicate reads other fields, and quantifiers over other values.

### An encoding of every typed expression ([`TypedEncoder.lean`](../Inox/TypedEncoder.lean), [`TypedEncodes.lean`](../Inox/TypedEncodes.lean))

A solution of the input may hold any function value that type checks, so each needs a
counterpart in the encoded program. `enc` is an encoder of its own for the expressions that type
check (`type_of`), and `kindOf` gives the kind of the values of every type. `enc_encodes` shows
that what `enc` makes of an expression of the type `T` relates to it by `Encodes` at the kind of
`T`, with `cl = true`, so that the encoding evaluates only where the expression does. Where a bag
of one element has a multiplicity that isn't a positive literal, `enc` binds the element to a
variable before it tests the multiplicity, so that an element that fails makes the encoding fail
too. A multiplicity calls `get` on the element and then on the tree of the bag, for the same reason:
evaluation goes through the arguments of a call in order.
A bag of several elements adds each element after the first by binding the bag so far, the
element and its multiplicity to variables and setting the multiplicity of the element in the tree
(`snocs`, `Encodes.snoc`).
Where the encoder has a function for merges of maps (`EncCfg.merge`), `enc` makes a merge the call
of that function at the encoded types of the keys and the values (`mergeTys`), which
`Encodes.mapMerge` relates to the merge at any `cl`: where the call evaluates, so does the merge
(`encodes_back`).

**What it assumes.**

- A signature that describes the program (`Fit`): the kinds of the fields of constructors, of the
  selectors, the invariants of sorts, and the parameters and results of the instances of functions that the expression
  calls, either at types of elements (`Sig.funs`) or at their own type arguments
  (`Sig.funsAt`); the types of elements of bags and their kinds, also of sorts with type
  arguments; functions whose bodies have values where their encodings do (`Sig.total`,
  `Sig.totalFns`); the encoder's function for merges, that of the signature (`Sig.merge`).

**What it doesn't cover** (`gapFree`): quantifiers and the other propositions, whose subterms
`type_of` doesn't type, assumptions of propositions, which have no encoding with `cl = true`,
merges of maps where the encoder has no function for them, and types that mention the datatype
of the encoder.

**Which bags it takes** (`bagsOk`): the configuration names the types of elements whose bags the
encoder takes (`EncCfg.elemOk`), and `Fit` describes the elements of bags only at these. `bagsOk`
checks, in the contexts that `type_of` gives the subexpressions, that the elements of the operands
of the operations on bags and the types of bag literals pass `elemOk`. The rule of typing that
asks the elements of bags to have an equality (`bag_elem_type`) is to replace this check.

### The encodings of typed expressions type check ([`TypedEncTyping.lean`](../Inox/TypedEncTyping.lean), [`EncTypeLaws.lean`](../Inox/EncTypeLaws.lean))

`enc_typed` shows that what `enc` makes of an expression of the type `T` type checks in the
encoded program at `encTy N T`, in the encodings of the context and of the substitution of type
parameters (`encParams`), with instances `gt'` of the encoded program, and that the type of the
expression is erased (`enc_typed_lt`). The bags of the encoding are values of `Bag(tree)`, whose
sort has an equality, and the encoding calls `get` and builds trees at the types of the elements of
the bags that the expression builds or reads: the type checker asks those to have an equality
(`bag_elem_type`, which is `eq_type`), so the theorem asks nothing of the other types.

**What it assumes.**

- The encoded program defines the encoder's datatypes (`HasBags`, `HasSort`, `HasWrap`).
- What it gives the input (`TypesFit`): the constructors of the input with the encodings of their
  fields, the selectors and the invariants of their sorts at the encoded type arguments, the same
  sorts with an equality (`sort_has_equality`, `eq_sorts`), and instances of the functions of the
  input at the encoded type arguments, of the encoded parameters and results.
- The instances of the encoder's function for merges of maps, where it has one, at the encoded
  types of the keys and the values, of a set and two maps of these and a map of these (`merge`).
- What it gives the encoder's trees, at the types of elements with an equality: the selector
  `tree` of `Bag`, the instances of the invariant of the trees and of `get` at the types `U` that
  the encoding annotates its calls and constructions with (`tysE`), and the sort of the trees among
  those with an equality. Instances are monomorphic and finite in number, so they are given at the
  types that the encoding uses only.
- The encoder's configuration: the types of the elements of trees are those of the elements once
  substituted and erased (`elemOp`, and `Refines` for literals), and the variables that it binds
  are fresh.

It doesn't cover the gaps of `gapFree`, as `enc_encodes`.

### What the two programs give the typing of encodings ([`TypesFitCheck.lean`](../Inox/TypesFitCheck.lean))

`enc_typed_insts` is `enc_typed` without type parameters to substitute, with `TypesFit` and the
instances of the encoded program derived from finite conditions on the input and the encoded
program (`ProgFit`), which a check decides: the constructors and sorts of the input are those of the
encoded program, with the encoded fields, and the constructors of each of the input's sorts are the
encodings of the input's; the sorts with an equality are kept; the encoder's datatypes and its
functions `get` and `inv` are defined as the encoder does, with distinct names of fields; the elements
of bags in the fields and results of the input have an equality; the functions of the input have no
type parameters and functions of the same names, without type parameters, of the encoded types in the
encoded program; and some instances `G0` of the encoded program, one of each function of the input
among them, are accepted by `instances_ok`. For instances `gt` of the input that `instances_ok`
accepts, `value_insts` builds those of the encoded program: `get` and `inv` at the types of elements
that the encoding uses (`bagIs`, whose bodies type check by `getBody_typed` and `invBody_typed`),
`G0`, and a copy of an instance of `G0` for each instance of `gt`, at the encoded type arguments.

**Limits.** Functions of the input with type parameters, and substitutions of type parameters in
the expression (as for closures whose environments bind type parameters), are not covered.

### An encoding of every value that checks ([`ClosureEncodes.lean`](../Inox/ClosureEncodes.lean), [`ValueEncodes.lean`](../Inox/ValueEncodes.lean))

A closure that `has_type` admits at a type of functions is admissible, so it checks
(`value_checks`): its body type checks in the context of the types of the values that it captures
(`value_type`, `captured_ctx`), and each of these values checks in turn. `closure_rel` and
`closure_value_rel` relate such a closure by `Rel`, at the kind of its type, to the closure with the
encoded parameters, what `enc` makes of its body and encodings of its captured values.
`value_rel` gives every value that checks an encoding, by induction on the value: closures as
above, bags the encodings of their entries, and the other values component by component.
`admitted_rel` is the same for a value admitted at a type.

**What it assumes** (`Ann`), beyond `value_checks`: the types that sets, maps and datatypes carry
don't mix bags with the datatypes of the encoder; the type that a bag carries is that of its
elements in `T0`, and its entries are distinct and of positive multiplicities, as `has_type` asks; the bodies of closures have no gaps, in a
signature that fits the program (`Fit`) and type bindings that relate (`TysAt`); and propositions,
the values of quantifiers, relate. Values of type parameters relate to themselves at their kinds.

### Quantifiers over functions next to bags ([`FnApply.lean`](../Inox/FnApply.lean), [`FnAdmit.lean`](../Inox/FnAdmit.lean), [`BagInput/QuantFns.lean`](../Inox/BagInput/QuantFns.lean))

A quantifier over functions ranges over the closures that the oracle admits (`Oracle.admits`), and
those of the encoded program are more than the encodings of functions of the input. So the solution of
the encoded input is one for another oracle, `encOracle`: at what the encoder makes of a type of
functions that quantifiers range over or that functions take (`exactFns`), it admits the closures equivalent
to an encoding of a function of the input, of this type or of one that refines it (`EncodesFn`,
`FnFits`). At the other types whose values may hold functions of these types (`Held`), such as functions that return
one, it admits none, as nothing would relate these functions. It answers all else as the given oracle does.

- `encOracle` has the laws of the oracle (`encOracle_sound`, `encOracle_answered`,
  `encOracle_respects`, `encOracle_extCoherent`), and a solution of the input stays one, because the
  truth of a constraint only reads the answers about its own program ([`AnswersAt.lean`](../Inox/AnswersAt.lean)).
- `oneWay_of` relates the values of the types that quantifiers range over in both directions, given that
  each function of the input has an encoding that checks (`FnsForward`) and that the encoded functions take
  typed arguments to typed results (`Keeps`). They relate up to the names of the variables of closures
  (`RelE`). `fnsWayCheck` decides the shape of the types, and a function of the encoded program
  that returns a literal relates to one of the input (`Rel.const`, [`ConstFns.lean`](../Inox/ConstFns.lean)).
- A function of the input is of a type of functions where its encoding is of the encoded type (`fn_back` in
  [`FnBack.lean`](../Inox/FnBack.lean)), and `fnTy_admits` ([`FnTyAdmits.lean`](../Inox/FnTyAdmits.lean)) gives
  by induction on the types that functions may take functions, which take functions in turn.
- The certificate refutes the encoded input for each oracle that admits the closures of its lambdas.
  `varOracle_admitsLams` ([`BagInput/ExactLams.lean`](../Inox/BagInput/ExactLams.lean)) says that `varOracle`
  does, as each of these closures relates to one of a lambda of the input
  ([`LambdaBack.lean`](../Inox/LambdaBack.lean)). `exactLamsCheck` decides what it takes of the lambdas: those of a
  type that the encoder makes of one of `exactFns` are encodings, and the values of the others hold no functions
  (`otherLamsCheck`).
- Applying a function that `varOracle` admits gives only functions that it admits (`varOracle_resAdm`), as its values
  encode those of a function of the input, which are typed (`varOracle_typed`). The function itself may be of no type
  without refinements: where functions are total, one that takes positive integers may not terminate at others. So evaluation of the encoded program makes no other
  functions than those of the lambdas.

**Next to assumptions** ([`EncodesTruth.lean`](../Inox/EncodesTruth.lean), `truthCheck` in
[`Input.lean`](../Inox/Input.lean)). Where functions have contracts, the encoder's propositions are encoded with
the converse, and a quantifier encoded with the converse may not range over these types of functions. The
converse of determination (`detC_back`) asks that the input's typing of the parameters of quantifiers be
determined (`HypsB`), and it isn't at these types: the typing admits every closure (`TypingWF`), and a closure
whose body assumes a proposition that nothing determines, such as one that reads whether this closure is of
the type, neither is nor isn't of it ([`FnTyping.lean`](../Inox/FnTyping.lean)). Total functions and
determined assumptions of the program's functions don't change this: the quantifier ranges over all the
closures, not over the program's functions, and under total functions the typing of a closure reads whether
it terminates, so the truth of its assumptions (`fn_typeDet` in [`FnTyDet.lean`](../Inox/FnTyDet.lean) is
for bodies without them). So where the quantifier's truth is only read, as in a constraint, under
conjunctions, disjunctions, implications, negations, equalities and conditions of propositions, and in the
bodies of other quantifiers there, it is encoded without the converse, and only its body with it
(`TruthEnc`): a truth there is never the value of a proposition, so the converse never reads it, and the
truth of the encoding follows from that of the input (`truthEnc_truth`, `encodes_truth_at`). In the bodies
of functions and lambdas, in arguments, and in propositions that are passed on or compared, such a
quantifier stays refused.

### Variables that hold functions next to bags ([`BagInput/VarFns.lean`](../Inox/BagInput/VarFns.lean), [`BagInput/CheckInput.lean`](../Inox/BagInput/CheckInput.lean))

Where no quantifier ranges over functions and no function takes any, only the functions that the variables of a
solution hold need encodings, in one direction: `VarsFwd` says that each value of the type of a variable has one.
These types are functions of first-order arguments, tuples, sets and maps of these whose types mention no bags,
and datatypes that hold such functions, recursive ones included (`PosTy`, `foPosTyCheck`). No oracle is restricted
then (`exactFns` is empty): `varOracle` admits every closure of the encoded program. Where functions take functions,
`varOracle` is the restricted oracle of the previous section.

A function may give values of a datatype that holds functions, also of the one that holds the function, such as
a stream with a function for its tail (`dataSorts_pos` in [`DataResults.lean`](../Inox/DataResults.lean)).
The encoded values that relate to typed results are typed, by induction on what a typing needs (`needs_induct`
in [`Needs.lean`](../Inox/Needs.lean)), and results are the same where their encodings are, by induction on
the depth at which the semantics compares them. `dataSorts` are the datatypes of the coverage that these cover.

Two encodings of a set may hold distinct elements where the set of the input holds them once, so the elements
of the encoded set are distinct only because equality gives the same answer on related values, functions
included (`distinct_rel` in [`CollPos.lean`](../Inox/CollPos.lean)).

The checker reads a variable of a tuple whose components have refinements, dependent ones included, as one of the
tuple of the components without them, and the refinements as a constraint of the input. Such a tuple is among the
types of the variables too (`tupleReadings` in
[`BagInput/CheckInput.lean`](../Inox/BagInput/CheckInput.lean)).

**Datatypes that functions take.** A function may take values of a datatype that holds functions, such as
`Box[T](f : T → T)`. `SortsArg` ([`BagInput/VarFns.lean`](../Inox/BagInput/VarFns.lean)) is what the proofs take of such a
datatype: its values and their encodings correspond in both directions, are the same where these are, with the same
answers, and its typing is determined. `argSorts_of` ([`BagInput/ArgSorts.lean`](../Inox/BagInput/ArgSorts.lean))
shows it of the datatypes that `argLayers` finds, one layer after the other, as the functions in their fields may take
values of others. Invariants and predicates on the fields are allowed, and so are refinements in the types of the
functions that they hold, as in `Box(f : {x : Int | 0 < x} → {y : Int | 0 < y})`. Such a function may be of no type
without the refinements, but its values at arguments of the wider types are of the wider type, so it is the same as
another exactly where their encodings are (`insts_same` in [`SortSame.lean`](../Inox/SortSame.lean)).

**Refined types.** The types of variables, of what quantifiers range over, and of the parameters and results of
functions may have refinements at any depth, dependent types of functions and of tuples included (`RefTy` in
[`RefTypes.lean`](../Inox/RefTypes.lean)):

- a value of such a type has an encoding (`refTy_enc` in [`RefColl.lean`](../Inox/RefColl.lean)), which is what
  variables need, and the values correspond in both directions (`refTy_det` in
  [`RefTyDet.lean`](../Inox/RefTyDet.lean)), which is what quantifiers need. `RefEnc` and `RefDet` state the two;
- a function whose parameters are refined may be of no type without the refinements, so its typing follows from that
  of its encoding (`ref_fn_back`, `ref_pi_back` in [`RefBack.lean`](../Inox/RefBack.lean));
- the coverage takes the predicates of these types with their encodings from the certificate (`refPreds`), and
  the encoded constraints assume them of the variables (`varRefs` in [`VarRefs.lean`](../Inox/VarRefs.lean));
- datatypes may be at type arguments with refinements, such as `List[{x : Int | 0 < x}]`. Those without functions
  are typed at the wider type arguments too (`adt_mono` in [`RefMono.lean`](../Inox/RefMono.lean)): `refInsts`
  finds them, and takes an invariant whose truth depends only on the type arguments without their
  refinements. Those that hold functions may be of no wider type (`fnInsts_enc`, `fnInsts_det` in
  [`FnInsts.lean`](../Inox/FnInsts.lean)): `encInsts` and `detInsts` find these. Datatypes may be mutually
  recursive;
- a tree that encodes a bag may keep keys of multiplicity 0, which needn't satisfy the refinement of the elements.
  The values of the input have tidy encodings, without such keys (`Tidy` in [`Tidy.lean`](../Inox/Tidy.lean)), and a
  bag whose encoding is typed is of its refined type (`resBag_back` in [`ResBag.lean`](../Inox/ResBag.lean)). A
  function that gives bags of refined elements may compute trees with such keys, so variables that are such
  functions aren't covered yet.

The checks:

- `checkVars` decides from the certificate that the definitions and the lambdas of the input have
  encodings that type check, that the types of the values of the elements of bags are those of the
  coverage, and that the interpretations of merges of maps are typed. `varsChecks` names each check.
- The values of the elements that quantifiers range over are typed in the encoded program where they relate to
  typed values and check: `elemsCheck` ([`BagInput/Owned.lean`](../Inox/BagInput/Owned.lean)) decides that their types
  are of `PairTy` ([`PairTy.lean`](../Inox/PairTy.lean)), which includes datatypes with an invariant or with fields
  whose types predicates refine, sets, maps and bit vectors (`elems_pair`).
- `no_solution_of_checkVars` then says that the input has no solution where the encoded input has none.
- `varsOf` computes what `checkVars` takes from a certificate (`lamsCertOf` encodes the lambdas), and
  `no_solution_of_varsOf` states the theorem whatever the interpretations of the input.

**Uninterpreted functions.** `Inox.Joined.readInput` reads an uninterpreted function without type
parameters that no definition calls as a variable that holds a function. Those that definitions call stay
in both programs, and `varsOf` covers their interpretations at the types of `unintKinds`. `unintsAsVars`
([`BagInput/UnintVars.lean`](../Inox/BagInput/UnintVars.lean)) writes the certificate so for the reading
of what the encoder makes of the input, so that these functions are covered as variables are. Nothing is
trusted of the rewritten certificate: the checks compare what is read of it with the input.

**In the certificate check.** `varsWhy` ([`Certify/Check.lean`](../Inox/Certify/Check.lean)) is the arm of
`certify` for these inputs: `varsOf` and `admCheck` ([`BagInput/Linked.lean`](../Inox/BagInput/Linked.lean)) accept
the input, and the encoded input is linked with the query. `admCheck` computes that evaluation keeps closures
admissible in the input and in the encoded input: their bodies type check generically, the certificate lists the
lambdas of the encoded one, the types of the coverage are closed under the semantics in both, and the equality of
the bags of the encoder type checks at its type parameter. `no_solution_of_admCheck` then asks of the oracle only
what that of the semantics gives.

Where quantifiers range over functions or functions take functions (`exactFns`), the oracle of the encoded input
admits only encodings at the types of these functions, so an admissible closure needn't be admitted there. The link
with the query then uses only what holds of this oracle:

- the oracle has the closures of these types that it doesn't admit as opaque (`Oracle.Opaque`), so that evaluation
  still keeps every closure admitted or opaque (`keepsAdmitted_varOracle`), and what it says of a type of functions is
  known only where it has no opaque closures (`Oracle.TypingWF`, `Oracle.NoOpaque`, `varOracle_typing`);
- it admits the closures of the lambdas of the encoded input that encode one of the input (`admEntries`,
  `InputRead.exact`, `InputRead.admLams`, `InterpsOk.lams`). So a lambda is of its type where Inox types the values
  that it captures (`lamAdm`, `lamAdm_admitted` in [`LamTyped.lean`](../Inox/Joined/LamTyped.lean)). Inox simplifies
  the encoded input, which makes `b => P(3, Bag(..))` of the encoding of `b => { val d = b ++ c; P(3, d) }`. This lambda is
  no encoding, and nothing is known of its closures: a quantifier is instantiated with the lambda that it comes from;
- a lambda in the body of a function captures the arguments of a call of that function. These have their types where
  they are variables of the input, or expressions of such variables whose values are data (`termTy`, `termTy_spec` in
  [`Certify/Witnesses.lean`](../Inox/Certify/Witnesses.lean));
- the checks that would need any other closure to be admitted, such as a default value of a type of functions, are off.

Functions have to be total there, as partial functions leave open whether an admissible closure is typed, and the
oracle of the input has to admit the closures of its own lambdas (`admitsTypedB`).

Under total functions, `ResultsRefined` asks the results of an interpretation to have the refinement of the type of
its result at every argument of the types of its parameters without their refinements. Where that refinement reads
parameters of types with refinements or bags, `resultsRefCheck` can't show it of the encoded interpretation. There,
`guardCheck` ([`BagInput/GuardCheck.lean`](../Inox/BagInput/GuardCheck.lean)) checks that the refinement of the
encoded type encodes that of the input and type checks in both programs, and the encoded interpretation checks the
refinement of the encoded type on its result (`guardedBody`, `interp_rel_guard`). `no_solution_of_admCheck` asks the
interpretations of the input to check the refinement of their type in the same way (`GuardsOk`), and
`no_solution_of_admCheck_any` ([`BagInput/GuardedLinked.lean`](../Inox/BagInput/GuardedLinked.lean)) applies it to
interpretations renamed apart that do (`guardInterps`). These give the results of the given ones at every argument,
which `GuardTransfer` states of the typing and of the solutions; it is a hypothesis of
`no_solution_of_admCheck_any` for now.

**Limits.** Next to bags, these inputs are refused:

- variables that are functions whose results hold bags of refined elements, also in the fields of datatypes;
- bags of functions;
- where quantifiers range over functions or functions take functions, a refinement of the result of an uninterpreted
  function that applies a parameter that is a function (`guardNoFn`), and functions that merge maps whose equations
  assume the typing of the constant that they apply (`Link.mergeTyped`);
- types of functions with refinements that mention type parameters, in the functions of the input that have some;
- where the input compares functions, lambdas in functions with type parameters whose parameters have kinds that
  mention these type parameters, or have types that mention them and kinds that are compared (`lamTyOk`), and
  lambdas with type parameters in the types of their own parameters (`lamPolyCheck`): at an instance, their
  closures would be compared at other types than those of the lambda;
- sorts with an equality of their own that have type parameters or function fields;
- inputs whose encoded program doesn't count the values of each type as the input counts those of
  the type it encodes (`countsCheckP`, [`CountsEnc.lean`](../Inox/CountsEnc.lean)): both must
  unfold as many sorts, and each sort must be counted by neither program, or by both with the same
  type parameters and constructors, in the same order, whose fields in the encoded program are the
  encodings of those of the input. Maps over finite keys compare key by key, so the two programs
  must count their keys alike (`map_eq_count`, [`MapKeysEq.lean`](../Inox/MapKeysEq.lean));
- merges of maps whose keys or values aren't primitive values, type parameters or plain first-order
  types, which no certificate has (`mergeKeyTy` in
  [`BagInput/MergeTyped.lean`](../Inox/BagInput/MergeTyped.lean): tuples, sets and maps of these,
  and datatypes, with or without type parameters, of sorts without an invariant or an equality of
  their own whose fields are of these, `PlainTy.plainTy` and `FoTy`). What merges ask of keys is a
  typing that Inox decides and an equivalence that the equality of the semantics decides (`KeyEq`),
  and of values a typing that Inox decides and an equality that holds of each value and itself
  (`ValEq`); the instances are `keyEq_key`, `keyEq_plain`, `valEq_key` and `valEq_plain`. In total
  programs, where the results of the merge are checked at the arguments that closures check (`TCV`),
  Inox types those keys and values (`keyOk_of_tcv`, `plainOk_of_tcv`), and `TCV` keeps the keys of
  sets and maps distinct as the semantics compares them (`setOkE_of_tcv`, `mapOkE_of_tcv`), so these
  merges are covered there too (`mergeInterp_refined`). Keys can't be bags or hold functions, as the
  type of a merge asks first-order keys (`fo_type`). The other keys and values can't reach a
  certificate: the typing of a map whose keys or values have a typing of their own to check (values
  that hold functions or bags, which are values of the encoder's sort with an invariant in the
  encoded input, values of sorts with invariants, and sets) unrolls into a map whose default is a
  fresh variable, which Inox's target for cvc5 can't encode (`Cannot encode map with non-constant
  default value`), so cvc5 answers `unknown` on these inputs, with merges or without. The samples of
  `bag-elements/map-merges` on the branch `scratch-bag-element-samples` show it, next to bags and in
  total programs;
- in the check of the functions of the input (`interpsTypedCheck` with `mergeWide`), the types of keys
  and values of merges other than primitive types and type parameters are also their own encodings,
  mention no bag, and their sorts have the arities of the signature, so that the merge relates to itself
  (`mergeAdm_encoded`, `rel_mergeFn`);
- merges of maps at type arguments with type parameters (`mergeTysCheck`): the encoded input
  interprets the uninterpreted function of merges at the type arguments of `CSig.mergeAt` only, as
  `lookup_interpretation` compares type arguments exactly, while `Encodes.mapMerge` relates a merge in
  every type environment, since the bodies of functions with type parameters are taken at any type
  arguments (`fit_of_poly`). Merges of the constraints at type parameters of the input are evaluated
  without type bindings, so they would be covered by a relation that knows the environment binds none of
  their type parameters; merges in bodies of functions with type parameters would need the type
  arguments the functions are called at (`CSig.funsAt`, which the checks ask to be empty). Both reach
  certificates next to bags (`p_decl` and `p_fun` of `bag-elements/map-merges`);
- contracts of functions whose parameters are of types with functions, and, where `bagsWhy` reads
  them (`contractsCheck`), whose results are of types with bags or functions (the encoded input drops
  these contracts; see below);
- lambdas with type parameters are taken from one entry of a certificate at the substitution `[]`
  (`lamsPolyCheck`, `lamPolyEnc`, `lamsEnc_of_checks` in
  [`LamsPoly.lean`](../Inox/BagInput/LamsPoly.lean)), where their bodies have no quantifiers, the kinds
  of the signature don't mention their type parameters (`sigFixed`), and the bags of their types whose
  elements mention them have elements of the coverage. Where the input compares functions (`cmpArgs`),
  the types of their parameters don't mention their type parameters and their bodies have no lambdas: at
  a substitution, a kind such as `.other A` can become one of the functions that are compared, whose
  arguments `ArgTyAt` asks for at every type bindings (`KSub.FitsCmp`). What this takes of
  the typing of their bodies under substitutions, in the input and in the encoded program, is a
  hypothesis (`LamSubst`);
- functions with type parameters whose bodies have elements whose types mention them (`polyPlain`
  fails), such as bags of a type parameter: the entries of their instances need the types of those
  elements exactly, so refined type arguments aren't covered. Functions with type parameters whose
  elements don't mention them are taken at any type arguments (`fitCheckP`, `fit_of_poly`), where the
  instances have as many type arguments as their functions have type parameters (`ArityOk`, which
  `instances_ok` doesn't check yet). Where the input compares functions (`cmpArgs`, whose kinds are fixed
  by `polyOk`), the bodies of functions with type parameters have no lambdas, for the same reason as for
  lambdas with type parameters;
- uninterpreted functions with type parameters are taken at the elements of their entries in the
  signature (`unintsAtCheckP`, `unints_sigOf_poly` in [`UnintsPoly.lean`](../Inox/BagInput/UnintsPoly.lean)),
  where the input interprets them at the types of these elements; functions with type parameters don't
  call them at elements that mention their own type parameters (`polyOk_unint`);
- in total programs, uninterpreted functions whose results have refinements that read parameters of types with
  refinements or bags, where `guardCheck` fails: the refinement has quantifiers or lambdas, `encodesCheck` doesn't
  accept its encoding, the type of the result is a bag, functions are called at type arguments (`CSig.funsAt`),
  the encoded input declares the function more than once, or a parameter or the base of the result holds
  functions or propositions (`guardNoFn`): the guard would then apply closures, whose results under the answers of the oracle
  that evaluation asks may differ from those under its own, or a sort of the input has an equality of its own
  (`sortsNoEq`), which could call the interpretations, so that the equality of values with them would not be that
  with the guarded ones, or, where a guard is used, a function of the input assumes a proposition (`funsNoAsm`),
  whose answers would be questions on different programs, or the queries, the uninterpreted functions, the variables and the contracts aren't of the classes
  of types that the agreement of evaluation across the interpretations reads (`queryGuardOk`, `fieldsClassCheck`,
  `unintClassOk`, `varsClassOk`, `contractsClassOk`);
- partial functions together with assumptions of propositions: whether an assumption that recursion goes
  through holds may be undetermined, and answers may then differ on two trees of one bag. A function that
  assumes it has a value on one tree only, so it isn't congruent in the encoded program, while it is in the
  input. Where functions are total, a function that type checks has a value everywhere (`terminates_at`).

### Reading a certificate's input ([`Input.lean`](../Inox/Input.lean))

`Input.lean` reads the definitions and the constraints of a certificate's input
and what the encoders make of them as expressions of the semantics (with
[`Reading.lean`](../Inox/Reading.lean)), and decides whether each encoded expression is
what the encoder makes of its expression (`encodesCheck`, proven sound in
[`EncodesCheck.lean`](../Inox/EncodesCheck.lean)).

`covers_encoded` states the theorem for a certificate: where the constraints
that are covered all evaluate to `true` in a program that has the functions of
the input, so do their encoded terms in a program that has their bodies after
the encoders and defines the encoder's datatypes as the encoder does, on values
of the free variables that relate.

How the input is read:

- **Sorts of parameters.** The sort of a parameter of a quantifier or of a
  lambda is read with its refinements. A tuple or a function sort with a named
  component is the dependent type that Inox reads it as (`SigmaType`,
  `PiType`), but for a sort of the elements of bags in which no component
  depends on another, which is a tuple of refined types (`readElemTy`). A
  predicate may have comparisons, arithmetic, equalities, connectives,
  assumptions, calls, applications and selections of components of tuples
  (`readPure`). A parameter whose sort has a refinement that isn't
  read is refused, where reading the sort without it would state the theorem of another
  input.
- **Uninterpreted sorts.** The sorts that no definition declares are read as
  type parameters, whose values are their own, one for each integer.
- **Floating-point numbers** are read as Inox prints them. A literal
  `(fp #bS #bE #bM)` is the `FPLiteral` of its bits. `(_ to_fp e s)` with a
  rounding mode is an `FPCast`, as is `(_ to_fp_unsigned e s)`, whose operand
  is an unsigned bit-vector, and without one an `FPFromBinary`. SMT-LIB leaves
  the conversion of NaN, of the infinities and of the numbers out of range to a
  bit-vector unspecified, so Inox prints `FPToBV` as a `let` of the number,
  whose body gives NaN `0` and saturates the others around `fp.to_sbv` or
  `fp.to_ubv`: that whole form, and only it, is read as the `FPToBV`
  (`fpToBVOf`).
- **Bit-vectors** are read as Inox prints them, where the signedness of the
  operator is that of its operands: `bvslt` and `bvult` are both `LessThan`,
  `bvsrem` and `bvurem` both `Remainder`. An extraction of the low bits is a
  `BVNarrowingCast`, and an extension a `BVWideningCast` to the width of its
  operand, which the sort of a variable, the digits of a literal or the
  operations around it give (`widthOf`), and the extension. `bv2nat` of an
  unsigned bit-vector is a `BVToInt`, and so is the conditional that Inox
  prints for the integer of a signed one `x` of `w` bits,
  `(ite (bvslt x #b0…0) (- (bv2nat x) 2^w) (bv2nat x))` (`signedToIntOf`):
  `bv2nat` of a term known to be signed (`signedOf`) isn't read. `(_ int2bv w)`
  is a signed `IntToBV`, which Inox marks `:unsigned` where it isn't.
- **Bags.** A variable of a bag is read at its sort (`Bag A`), and
  `(bag.singleton e n)` is the bag literal of the one element `e` with the
  multiplicity `n`, whose type of elements is read off its encoding: the links don't relate bags
  to the encoder's trees in the query, so that a constraint with bags gets a theorem
  only through the encoding of the bags.

The constraints of the corpus that it doesn't cover compare functions that take
functions, or have quantifiers over functions or over propositions. The encoders
change nothing in them.

The types of the elements of bags are those of the types of the variables, of the
bodies of the functions at each of their instances, and of the types that these
hold (`elemsOf`, `instsOf`). A function with type parameters is checked once at each
type of elements that the input calls it at.

### Solutions of an input with bags ([`BagInput.lean`](../Inox/BagInput.lean))

`check` decides that a solution of the input gives one of the encoded input
(`solution_encoded`). Both programs define the signature of the coverage as
`Coverage.encoded` assumes, which [`Programs.lean`](../Inox/BagInput/Programs.lean) checks
(`programsCheck`): each constructor and sort of the signature is one of both programs, with the same
fields (`ctorsIn`, `sortsIn`); the sorts that may be in elements of bags have no fields of function
types, whose equality is undefined, and the others may (`foOf`, `foCtors`); each function is defined in the input with its body and in the encoded
input with its encoded body, and the types of the elements of bags in its body resolve to those of the
elements where its type parameters are bound to the types it is called at (`resolvesTo`,
`funsCheck`, `funsIn_of`). The input has no uninterpreted functions: the theorems are about each of
their interpretations, which the encoded input would need the encodings of. The functions that predicates call are then defined in both
(`Coverage.funs`). The encoded input may have the encoder's function of merges of maps, whose body
calls the uninterpreted function of merges (`mergeCheck`): the solution of the encoded input is of the
interpretations of that function as the merge at the type arguments of the merges (`mergeInterps`,
`encodedInterps`), which are those that `Encodes.mapMerge` asks the merges to resolve to
(`Sig.mergeTys`, `MergeIn`, `mergeIn_of`), here two types without type parameters
(`mergeTysCheck`, `CSig.mergeAt`, which the coverage fills with the merges of the encoded constraints
and bodies). These interpretations are typed at the types of the uninterpreted function
(`mergesTypedCheck`, `mergesTyped_of_check` in [`BagInput/MergeTyped.lean`](../Inox/BagInput/MergeTyped.lean))
where the keys and values are of the types that merges take (see the limits above). Under total
functions, their results hold no functions and are of the type of the result at all arguments as
closures check them, as `InputRead.CallsTyped` asks (`callsTyped_merges` in
[`BagInput/InterpCalls.lean`](../Inox/BagInput/InterpCalls.lean)); `varsWhy` asks the same of all
the interpretations of the encoded input, where their results are of first-order types
(`callsTyped_of_foResults`), or of types whose function values have typed results
(`fnResultsCheck`, `callsTyped_of_closed` in [`BagInput/FnResults.lean`](../Inox/BagInput/FnResults.lean)):
the types that the results reach, as parts of values and results of functions, resolved in their
environments, form a finite list (`fnResultTys`, `closedTysB`) where each type of function values has
a total result type without refinements, whose type-checked closures give results of it, or total
parameter types without refinements, at which `has_type` gives the results their type (`resOk`). The encoded input assumes the contracts of its functions
that encode those of the input ([`BagInput/ContractsBags.lean`](../Inox/BagInput/ContractsBags.lean),
[`BagInput/ContractsKeeps.lean`](../Inox/BagInput/ContractsKeeps.lean)):
`keepContract` keeps a contract of a function without type parameters of the coverage, total and
without assumptions, of a contract of the input of the same function. The parameters of the input are
of types of compared arguments (`ArgTy`: bags, sets, maps and tuples of elements of the coverage and
of pure types) and those of the encoded input of their encodings (`ArgBase`, `ParamsEnc`); the
result is of a pure type, the same in both (`PureBase`); and the refinements of the types of the
input encode to those of the encoded input (`RefsEnc`, `paramsEncCheck`, `refsEncCheck`). `bagsWhy`
drops the other contracts (`keptContracts`) and checks that all those left are kept
(`contractsCheck`). These hold where those of the input do (`contractsHold_of_keep`): the closures of
the two bodies relate (`Encoded.Rel.closure`); arguments of the encoded parameters are equivalent to
some that relate to arguments of the parameters of the input (`paramsEnc_back`, from `arg_alike`),
whose refinements hold in both (`holds_enc_iff`); the encoded function at these has the results of
the function of the input, up to equivalence (`contract_of_relE`); and those that relate to results
of the type of the input are of the encoded type (`refsEnc_pair`), so the contract of the input gives
that of the encoded input (`contract_enc_bags`). The same check (`unintInterpsCheck`) keeps them next
to uninterpreted functions, under the oracle of the encoded input (`allInterps_typed`), and there also
those whose results are of types of compared arguments whose bags hold elements that the coverage
owns, or of types of `foPosTyCheck`, which may hold functions, without refinements (`ResBase`,
`resultBaseCheck`): evaluation keeps closures admissible in the encoded program
(`Keeps`, which `VarKeeps` gives), the closure of the encoded function is admissible, its body being
pure and of the type of its result (`admCheck`), and so are its arguments, of the encodings of
compared arguments (`paramsEnc_tuple`), so its results are admissible (`keeps_result`); and an
admissible value that relates to a typed value of the input is of the encoded type (`resBase_pair`,
from `arg_pairC` and, for functions, `foPos_enc`), so the contract of the input gives that of the encoded input
(`contract_enc_core`). The
types of its variables are those that quantifiers may range over (`ParamKind`), so
that each value of a variable relates to a value of the encoded type
(`param_alike`), with the relation of elements that `base_exists` gives. The values
of the types of the encoded input, which has the encoder's datatypes, are also of these types as the
bridge types them (`OfTy`), which [`Typed.lean`](../Inox/BagInput/Typed.lean) proves for any
sorts whose fields have no functions (`ofTy_of_typed`).

### The encoder of a coverage ([`BagInput/Fit.lean`](../Inox/BagInput/Fit.lean))

`enc_encodes` needs a configuration of the encoder and a signature that describe the program
(`Fit`). A coverage has a finite table of the elements of bags, but a function of the input may
build bags of any type in its body, so the elements are extended by an enumeration of all types
(`tyCode`, from `Countable Ty`): the elements of the coverage keep their numbers, and those of
every other type that doesn't mention the datatype of the encoder and whose values have no
functions (`okTy`) are numbered past them (`elemsAt`); the encoder takes the bags of these
(`elemOkOf`), so that the elements of every bag it takes satisfy what `base_exists` assumes of
all elements. `sigOf C` is the signature of the coverage
with these elements, of the kinds of their types, where quantifiers don't range, and with the
functions without type parameters at every type argument, as `type_of` doesn't check the arity of
calls. `K_of C` numbers bags so (`bagOf`), gives the trees the erased types of the elements, the
kind of the integers to type parameters, and type parameters to the sorts of `C.sig.pctors`. The
values of such a sort, as `Box[T]` with a field `Bag[T]`, are of the kinds of its type arguments and,
after these, of the bags in its fields that depend on them (`EncCfg.inner`, `argKinds`, `innerElems`).

`fitCheck C R0` says that the constructors and functions of the input are those of the
signature of the coverage, with the kinds that `K_of C` gives their types, that the invariants of
its sorts are functions of the signature, that the elements of the coverage are of the kinds of
their types, and that so are the types of functions that quantifiers range over (`fnKinds`).
`fit_of` gives `Fit` from it and from `elemsOk`, for every list of instances that the program
accepts, and `tysAt_nil` the types of the elements of an environment without type bindings.

`base_sigOf` ([`BagInput/FitBase.lean`](../Inox/BagInput/FitBase.lean)) gives what
`Coverage.encoded` assumes of the elements of bags (`Base`) in `sigOf C`, with the elements
`elemsAt C` of the kinds `κOf C`, from what `base_of` takes in the signature of the coverage. The two
signatures differ in the kinds of the elements past those of the coverage, which the coverage reads
as elements, and in the functions. The typings of elements, the encodings of sorts and the
invariants and predicates of their fields carry over where their kinds mention only the elements of
the coverage and have no functions (`belowCheck`, `elemOf_move`, `sortsOf_move`,
`BaseCore.restrict`). `coverCheck_base_sigOf` gives it where `coverCheck` holds, for a coverage
without predicates of refined types.

`progFitCheck` ([`BagInput/ProgFitCheck.lean`](../Inox/BagInput/ProgFitCheck.lean)) decides
what the typing of encodings needs of the input and of the encoded program (`ProgFit`), given the
instances `G0` of the encoded program that it asks for, and `progFit_of` gives `ProgFit` from it and
`bagsCheck`. It reads `instances_ok`, which isn't computable, so `G0` and that part of the check
are for now hypotheses of the theorems rather than a check that runs.

**What it doesn't cover yet.**

- Closures whose environments bind type parameters, such as those that a generic function
  returns: `Fit` takes the types of the elements of all closures at once, but `TysAt` reads them
  in the environment of each. This is the first limit to remove.
- Comparisons of functions (`cmpArgs`).

### Inputs that the encoders keep ([`Unchanged.lean`](../Inox/Unchanged.lean))

The encoders change an input only where it has bags or merges of maps. A
certificate names the definitions that they made (`encoderSymbols`). Where they
made none, and the body of each function and each constraint are read as the
same expression before and after them (`unchanged`), the encoded program is
that of the input, and each encoded constraint has the truth of the constraint
(`unchanged_encoded`). This has no conditions on the types and the operations of
the input. Each constraint of the corpus is covered by it or by
`covers_encoded`.

`explicit` first gives the calls of uninterpreted functions that are printed
with the sort of their result, such as `((as p Bool) w)`, their type arguments,
which are those that make the sorts of the parameters those of the arguments.

An input that has both bags and quantifiers over functions is not covered: the
encoded program has more definitions, and so more functions, than that of the
input. For quantifiers over functions of bags, the theorem
would be false: a function of the encoded program can select the tree that a bag
was built with, and so give different results on two equal bags.

The elements of bags whose values in the encoded program are typed wherever they
relate to typed values and pass the encoded program's checks (`value_checks`)
are decided by `ownCheck` and `elemsCheck`
([`BagInput/Owned.lean`](../Inox/BagInput/Owned.lean)), for the types of
`Checked` ([`BagOwned.lean`](../Inox/BagOwned.lean)): integers, booleans, unit,
rounding modes, characters, reals, strings, type parameters, tuples, bags of
quantified elements, and sorts without invariants whose fields no predicate
refines. Bit vectors, floating-point values, sets and maps are not among them:
the checks don't fix their widths, annotations or distinct elements.

## The steps of the simplification

### Terms that only have one value ([`ClosedEval.lean`](../Inox/ClosedEval.lean))

A constraint that never holds needs no link with the query (`InputRead.isFalse`,
[`Joined/Never.lean`](../Inox/Joined/Never.lean)). Besides the connectives,
`neverIs` evaluates the terms of the constraint in the checker (`ceval`), also
those that call functions and compute with function values and constructions of
any types. It keeps what is known of each value: nothing, a literal, a closure
with what is known of the variables that it captures, or a construction with
what is known of its fields. Every value that the semantics gives, with any
fuel, is one that `ceval` represents (`ceval_sound`), so a term that it
evaluates to `false` never holds, whatever its variables, its assumptions and
the steps of the simplification.

### Steps in the bodies of predicates ([`TruthSteps.lean`](../Inox/Joined/TruthSteps.lean))

The body of a function is lowered after its steps, which keep its value. A function that the query has as
a predicate, defined for its truth, is asked less: its steps only have to keep the truth of the body
(`predPairOk`, `Link.predSb`). Where the body gives a proposition, itself or in the branches of its
conditionals, under its assumptions and in its lets (`truthStep`), Inox may then also

- merge, reorder and simplify the propositions of connectives, quantifiers included (`propLogic`),
- rename the variables that they bind, and
- unfold the calls in them, of predicates too.

The predicate may call itself, and what it calls is lowered by the same check. So a step may not make
these calls need more fuel: it keeps the truth of the body at each level of the truth of quantifiers, and
the body after it is evaluated, or its proposition read, with less fuel or with the same (`TruthTo`,
[`TruthTo.lean`](../Inox/Joined/TruthTo.lean)). `PolLow.sound`
([`PolLink.lean`](../Inox/Joined/PolLink.lean)) follows by induction on the fuel of the reading and then on
that of the evaluation. A call that takes the place of the body of its function takes more fuel, and is
only a step of the constraints.

A proposition of the query only has to be false where
that of the input is: one that is never false (`neverFails`,
[`NeverFails.lean`](../Inox/Joined/NeverFails.lean)) is lowered where it has to hold only. The assumptions of
a body are lowered as propositions as well, and its lets are left out where nothing reads them or where the
body is their variable alone.

A constraint may join such a call with quantifiers that the query negates, as `p(x) ==> forall y. q(y)`
does. At the top of the constraint, where nothing is compared as a function value, these quantifiers are
lowered at their witnesses, as those of a constraint without calls are (`Link.topLeaf`,
[`Foralls.lean`](../Inox/Joined/Foralls.lean)).

### Function values that are equal, or differ ([`ExtEval.lean`](../Inox/Joined/ExtEval.lean))

Where functions are compared by their values, comparisons of function values, and of data and sets
that hold them, may decide a constraint against the input (`InputRead.extFalse`,
[`Joined/ExtInput.lean`](../Inox/Joined/ExtInput.lean)), for functions of any types:

- Two functions differ (`differ`) where one has a value at an argument that the other doesn't have
  there, or both have values that differ. The arguments that are tried are a few values of the types
  of the parameters (`samples`): integers, reals and bit-vectors around the literals of the two bodies,
  Booleans, short strings, constant functions, and tuples and constructions of these. The results may be functions or data in turn.
- Two functions are equal (`alike`) where their results are, whatever their arguments are, or where
  they are the same up to the names of their parameters, once the scalars that they capture are their
  values, and have results of a first-order type.
- Constructions of a sort with an equality of its own, a quotient, are equal or differ as that
  equality evaluates at their fields (`quotEq`).

`extDec` decides a constraint by these under any connectives, and `extDec_sound` states that the
constraint has no other truth. A difference that shows only at an argument that isn't tried, or an
equality that takes reasoning about the bodies, isn't found.

A step of a simplification that makes a proposition `true` or `false` holds too where `extDec` finds the
proposition to be this literal (`InputRead.stepEv`, `stepEv_refines` of [`Joined/Read.lean`](../Inox/Joined/Read.lean)),
also inside of a constraint that the rest of it doesn't decide.

So does a step of an equality between function values, or tuples and data that hold them, that changes the
body of a lambda and keeps its results (`extStep` of [`Joined/ExtStep.lean`](../Inox/Joined/ExtStep.lean)),
also in the lambdas inside of it. An operand may also become the lambda that it evaluates to, as `add(1)`
becomes `x => x + 1` where `add(k)` is `x => x + k` (`lamTo` of
[`Joined/ExtCall.lean`](../Inox/Joined/ExtCall.lean)). These steps rest on `ext_same` of
[`Joined/ExtSame.lean`](../Inox/Joined/ExtSame.lean): values that are the same up to the results of the
functions that they hold, however deep, are equal alike, whatever the types of these functions' arguments
are. So does a step that finds an operand equal to itself up to the names of the parameters of its lambdas
(`sameOperands`).

The lambda may also stand deeper: in the arguments of calls and applications, the fields of constructions,
the elements and entries of collections and the values of lets, wherever the term around it is one of the
language, as in `f(add(1)) == f(x => x + 1)` (`operandStep`). The two terms then have the same results, or
results that hold functions with the same results, which are equal alike
([`Joined/ExtArg.lean`](../Inox/Joined/ExtArg.lean)). The same steps are read in conditions, assumptions
and connectives, and in any Boolean term of the constraint (`boolStep`).

### Steps that keep the values ([`Simplified.lean`](../Inox/Simplified.lean))

`Simplified.lean` checks the steps that the certificate records of the
simplification of each constraint, also in the bodies of quantifiers, for these
rules:

| Rule | What a step may do |
| --- | --- |
| `logic` | Three-valued propositional reasoning over the atoms of the subterm that the step rewrites, under the facts of the path to it, once the variables of its lets are their values, and where a quantifier of a double negation is one of what it negates. Also sums and products that are grouped in another way, as in `(+ m a a)` for `(m + a) + a`, of integers, reals and bit-vectors (`Steps/Assoc.lean`). |
| `select` | The selection of a field of a construction is the argument of the field, and that of a component of a tuple that is constructed is the component. |
| `bind` | A let of a subterm that the term always evaluates, to a variable that it doesn't mention. |
| `expand` | A variable is the value of its let. |
| `arith` | A product with a factor `0` is `0`, a sum with an operand `0` is the other, terms of integers that are the same polynomial of the terms inside of them are equal however these are grouped (`Steps.Poly.polyCheck`), and an equality with itself is `true`, of an expression of a primitive type, or of a variable of a datatype or of a type of tuples whose fields or components have no function values (`noFnTy`). |
| `evaluate` | A ground term of literals, arithmetic, comparisons, conditionals, concatenations of strings and operations on floating-point numbers is its value. Two lambdas of an integer are different where their bodies are different values at an integer, and equal where their bodies are the same up to the names of their parameters. |
| `eta` | The construction of the fields of a variable of a datatype is the variable. |
| `tuple` | The tuple of the components of a variable of a type of tuples, in their order, is the variable (`tupleEtaCheck`). |
| `unused` | A quantifier of a ground body, over parameters whose types have values, as integers, booleans and functions into them do, is the body. |

It proves that what the steps rewrite a constraint into refines it: wherever
the constraint has a value, what it becomes has the same
(`stepsApply_refines`).

In the body of a lambda that is compared, where only `logic` and `select` steps
are taken, a step must keep the result of what it rewrites, whether a value,
stuck or out of fuel (`equivCheck`, four-valued, and `rewriteAt_equiv`), since
comparing a function that diverges diverges.

### Steps that keep the values up to closures ([`Closures.lean`](../Inox/Closures.lean))

`Closures.lean` checks the steps that keep the values up to closures with the
same results:

- a call with literal arguments to a construction of lambdas is that
  construction where the parameters of the call are the arguments;
- a lambda or a set of lambdas is its renaming;
- the application of a lambda to a literal or a variable is a let of it;
- a closure is in a set of closures where it is equal to one of them;
- a tester of a construction is a literal;
- a conditional on a literal is its branch.

Rules of their own, such as the conditional on a literal of the encoder of bags,
the assumption on the caller of an application, which becomes one on the
application (`lift`), or an equality of literals of a primitive type, which is
its value, and the identities of the arithmetic of bit-vectors and reals, such
as a sum with `0`, of an operand whose value is normalized (`fold`), an
assumption of `true`, which is its body (`logic`), an equality of a variable
whose value is primitive with itself, which is `true` (`arith`), or the application of a
lambda of one parameter, which is the let of the parameter (`beta`), or a set
of elements, which is their insertions in the empty set, and a step that reads
as the term it rewrites, as the certificate prints sets, bags and maps of elements
(`matchers`), are in the modules of [`Steps/`](../Inox/Steps/Table.lean), one per family of
rules, each a check with the proof that it refines (`StepCheck`); the table of
`Steps/Table.lean` gives them by the name of their rule, and `Closures.lean`
takes a step where its own check or that of the table accepts it.

These are taken through comparisons, negations, selectors, testers,
applications, memberships, insertions, conditionals, lets, implications,
assumptions, conjunctions, disjunctions, the bodies of quantifiers and the
fields of constructions of sorts without invariants. Next to sorts with an
equality of their own, such as quotients, the fields may only change up to
closures in constructions that no such equality reads (`FieldEq`): of sorts
without one, of no or several fields. Where functions aren't
compared, they are also taken in the values of lets and the bodies of lambdas,
where a variable bound to a lambda of a ground body is that lambda. In the body of
a let, a variable bound to a lambda, also one that captures variables, is that
lambda, as long as no let in between binds a variable of it (`letFacts`).
Where they are compared by their values, `select` and `logic` are also taken
in the bodies of the lambdas of extensional equalities, under the connectives of
propositions, where the step keeps the results both ways (`revCheck`) and both
bodies are without calls, applications, quantifiers or closures: on those,
the fuelled evaluator is the semantics' (`feval_eval`), so the closures of the
two bodies have the same results at the same arguments and the equality holds
or fails alike. `evaluate` of an extensional equality of two lambdas that are
the same up to the names of their parameters, of integers or Booleans, whose
bodies have integers or Booleans as values, is `true`, which the oracle
determines (`lamEq_det`) ([`LamBodies.lean`](../Inox/LamBodies.lean)).

Under a quantifier, the facts of a step include the types of the parameters and
the conditions around the position ([`ParamFacts.lean`](../Inox/ParamFacts.lean)).
Under partial functions a quantifier skips the instances that get stuck, so a
step in its body must also keep stuckness (`StuckG`). It does in three cases:

- what it rewrites never gets stuck (`noStuck`): literals, bound variables,
  lambdas, and lets, constructions, selections, applications of lambdas and
  calls of these;
- its result gets stuck where what it rewrites does (`keepsStuck`): a selection
  from a construction whose other arguments never get stuck, and the
  application of a lambda;
- both have the same results (`revCheck`, and `boolTermEquiv` between terms
  whose values are Booleans, as told from the types of variables and from the
  bodies of the functions and lambdas that they apply).

`logic` is also taken at a proposition of a constraint under what holds around
it: the conjuncts before it in a conjunction, the negations of the disjuncts
before it in a disjunction, the premises of its implications and the conditions
of its conditionals. The step is followed where the proposition and what it is
rewritten to agree at each assignment of truth values to their atoms, at most
seven, that makes the propositions around it true, as for a disjunct
`(not (member f s))` that another conjunct makes false
([`PropContext.lean`](../Inox/PropContext.lean)).

At the positions of propositions, where a step only needs to keep whether the
proposition holds or fails, `Closures.lean` also takes the checks of the second
table of `Steps/Table.lean` (`truthTable`, `TruthRefines`): a quantifier over
parameters whose types have values, floating-point numbers included, of a body
of literals, arithmetic, comparisons, connectives of Booleans, operations of
sets, strings, bit-vectors, tuples and constructors, lets, calls and
applications that doesn't read them, is its body (`drop-variables`, and
`unused` where the body isn't ground), and a quantifier over parameters of
primitive or tuple types that drops those its body doesn't read is the
quantifier over the others (`Steps/DropPart.lean`); the assumption of `p` on
such a quantifier of a chain of assumptions `q1`, ..., `qn` on `b`, where the
`qi` are of that fragment and don't read the parameters, is the assumption of
`p` and of `q1`, `q1 => q2`, ... on the quantifier of `b`
(`lift-assumptions`); a quantifier over `x` and parameters `xr` of a quantifier
over parameters `qs`, where `xr` and `qs` are of primitive or tuple types, `xr`
have values and the names are apart, of a body of that fragment, is the
quantifier over all of them (`merge`); and, under a quantifier, the universal
quantifiers of an operand of a conjunction, of the last operand of a
disjunction and of the right-hand side of an implication are lifted into it one
after the other, renamed apart, where the other operands are of that fragment
(`prenex`). The last two rest on one lemma, `qext` of `Steps/Quant.lean`: a
quantifier over more parameters holds or fails as the first one does, where
the new ones have no say in its body.

It proves that

- the equality compares such values alike (`ext_same`), where the sorts have no
  equalities of their own;
- a term that reads closures only through these operands has related values
  where they are related (`fl_ext`);
- so what the steps rewrite a constraint into refines it up to closures
  (`stepsApplyX_refines`).

### Steps in the arguments of calls ([`Joined/StepCtx.lean`](../Inox/Joined/StepCtx.lean))

A step may rewrite the body of a function value that a term passes to a call, a
constructor or a let, as in `twice(\y. y + 0, x)`. The function value before the
step and the one after are then different closures, whose bodies differ by a step.
What the call gives for them differs at most by such closures again: the
evaluation after the step follows the one before it, operation by operation, with
values that are related in this way (`VR`). This holds at all types, also for
sets, bags and maps of function values and for datatypes with an equality of
their own, because the terms type check, and evaluation doesn't compare function
values (sets and bags keep all those that are added to them).

- [`Joined/StepIn.lean`](../Inox/Joined/StepIn.lean) takes a step at any position
  of a term (`stepIn`), with the types of the variables and the conditions there.
- [`Joined/SimVal.lean`](../Inox/Joined/SimVal.lean) relates the values, and
  `SimEval.lean`, `SimOps.lean`, `SimOpsN.lean` and `SimView.lean` follow equality,
  applications and all operations.
- [`Joined/SimStep.lean`](../Inox/Joined/SimStep.lean) proves it of all terms
  (`run_step`): where the term before the step has a value, the one after has a
  related one, and, if the step keeps this at its own position, where the term
  before gets stuck, the one after does.
- `StepCtx.lean` starts from the constraint: it keeps the types of the variables
  under its connectives, quantifiers and lets, and takes the step in the Boolean
  term that it reaches (`stepK`, `stepK_refines`). The rule keeps the value of the
  term that it rewrites (`oneWay`), this term type checks, and so does the Boolean
  term after the step.

Where functions are partial, the instances of a quantifier that get stuck don't
count, so a step in its body must keep them, unless there are none (`unstuck`).
The step then also keeps what gets stuck at its own position (`stepRoot`): its
rule gives the same results in both directions (`revCheck`), the term that it
rewrites never gets stuck (`noStuck`, `valued`), or the result keeps what may get
stuck in it (`keepsStuck`). Instances that diverge need nothing: they are neither
instances that hold nor ones that fail, before the step, so the constraint has no
value to keep.

A step of an operation of arithmetic may have operands of any kind, such as calls. `stepRoot` takes it
with variables of their types in their places (`operandStep`,
[`Joined/ArithOperands.lean`](../Inox/Joined/ArithOperands.lean)): arithmetic evaluates all of its
operands before anything else, so where one of them has no value, neither term has one.

Inox evaluates a ground call in one step, also where it returns a lambda or data that holds some, as
`f(3)` to `\y. y + 3`. The closures before and after have other parameters and capture other variables,
so no check relates them where the call is an argument of another one. `callSteps`
([`Joined/CallSteps.lean`](../Inox/Joined/CallSteps.lean)) gives the steps in between: the unfolding, the
values of the lets in the places of their variables, the branch of a conditional, and the values of
ground terms. It does so too for a simplification of a let that puts its value into its body. `stepXC`
checks each of these steps, so nothing needs to be proved of `callSteps`. It gives two other kinds of steps
too. A quantifier that comes out of an operand of a connective of propositions may make this the connective
of Booleans, `(or (p x) (forall y. (r x y)))` into `(forall y. (or (p x) (r x y)))`, which needs the types of
the operands: these are negated twice first and have the shape of Booleans then, and lose the negations after
(`prenexSteps`). And a step in an operand may use what the operands before it say, as `(r x y)` is false in
the second operand of `(or (r x y) q)`: the operand is that of a conditional on them while the step is taken
(`pathSteps`).

A let around a quantifier is read with the value of its variable in the places of the variable
(`quantLets`, [`Joined/InlineLets.lean`](../Inox/Joined/InlineLets.lean)), since the query names the
quantifier. A literal of the query about such a name says what the constraints say of the quantifier:
`signs` ([`Joined/TruthVars.lean`](../Inox/Joined/TruthVars.lean)) collects the quantifiers that hold,
or fail, wherever a proposition does. Applications of function values whose results are propositions
are propositions, too (`appliesProp`, [`PropRead.lean`](../Inox/PropRead.lean)).

A let may also be in the body of a quantifier, around another one, as in `∀w. let x = f(w) in ∀z. p`, where the
body may have several lets, and may be under connectives or in further quantifiers. `openLetsAt`
([`Joined/BodyLets.lean`](../Inox/Joined/BodyLets.lean)) reads the constraint without all of these lets. A step of
the simplification may put the value of one let in another. `stepsOpenXC` then checks the steps between the terms
without the lets, where such a step changes nothing. Under
partial functions, an instance whose value of `x` gets stuck doesn't count, and without the let nothing
gets stuck, so the value may not get stuck. `callsRun`
([`Joined/NeverStuck.lean`](../Inox/Joined/NeverStuck.lean)) finds this of calls too, also where the functions
are recursive.

Two checks at the position of a step in a term go by no rule of values alone:

- `byCases` in [`Joined/SplitCheck.lean`](../Inox/Joined/SplitCheck.lean)
  compares two terms of any type by the results of their conditions: `true`,
  `false`, stuck or divergent. It evaluates the connectives, conditionals,
  assumptions and lets of both terms from left to right, and tells the results of
  a condition apart only when it needs them. The conditions under a let have its value
  in the places of its variable, where they can take it (`bindIn`). The types of the variables exclude
  some of them (`possRes`): a condition that always has a value is not stuck and
  doesn't diverge, and a test for the only constructor of a sort is not `false`.
- `unfoldCheck` in [`Joined/UnfoldStep.lean`](../Inox/Joined/UnfoldStep.lean)
  replaces a call of a function without type parameters by its body under lets of
  the parameters. Both have the same results, function values included.

A step at the position of a proposition also goes by the cases of its conditions:
`propCases` in [`Joined/SplitProp.lean`](../Inox/Joined/SplitProp.lean) evaluates
the connectives of propositions as `byCases` does those of values. Its atoms are
the conditions whose values are Booleans and the other propositions, such as
quantifiers, which hold, fail, or do neither. So negations move through
conjunctions and disjunctions of any length. Where all functions are total,
`stepC` takes the rules of propositions that need this too (`truthCheck`).

Propositions also hold and fail alike where they match up to the names of the variables that they
bind, whatever the types of their terms (`alphaLets` in
[`Joined/UnfoldProp.lean`](../Inox/Joined/UnfoldProp.lean)), and a call of a proposition does as the
body of its function at the type arguments (`unfoldAt`), in both directions (`matchCheck`).
`stepC` takes a step at any position, inside of a term too, where the constraints before and after it
match so. The value of a let may also take the places of its variable in the bodies of quantifiers,
which then capture other variables (`inlineProp` in
[`Joined/InlineLets.lean`](../Inox/Joined/InlineLets.lean)).

A variable has values of its type at all types but those of propositions
(`ctxTy`), so sets, bags and maps of any elements are among them: the elements of
a value that Inox types are values of type-checked function values and data
themselves (`tcv_of_parts` in
[`Joined/TcvOfTyped.lean`](../Inox/Joined/TcvOfTyped.lean)).

The step may use the conditions of the conditionals, assumptions, implications,
conjunctions and disjunctions around it, and the values that the lets around it
bind, those inside of the term (`PathH`, `dropPath`) and those outside of it. The
rule `logic` takes the ones from outside of a let or a lambda only where they say
something of the atoms of the step, directly or through other conditions
(`outerFacts` in [`Simplified.lean`](../Inox/Simplified.lean)), as its cost is
exponential in the atoms. Where functions are partial, the body of a
quantifier that isn't a proposition must be one that never gets stuck
(`unstuck`), because a step in an argument may turn a body that gets stuck into
one that diverges.

In the body of a quantifier, the lets around it are known where their values are
literals, variables or selections of these, which are the same with any fuel
(`plainTerm` in [`ParamFacts.lean`](../Inox/ParamFacts.lean)).

A step that changes a function value inside of a term that doesn't type check
(`tcE`) is left out: a term with a call of an uninterpreted function with type
arguments, or with a lambda whose body is a proposition. A call of an
uninterpreted function without type parameters has the type that the input
declares (`stepGt`), as in a model whose interpretations are of the types of
their functions (`stepGt_sub` in
[`UnintInstances.lean`](../Inox/Joined/UnintInstances.lean)).

### Steps in the bodies of the definitions ([`Joined/BodySteps.lean`](../Inox/Joined/BodySteps.lean))

Inox simplifies the body of a function before it lowers it, and the certificate
records the steps as those of a constraint. The program of the input keeps the
definition as it is, and the theorems are about that program. The steps are
used where a definition is compared with the equation of the query that it is
lowered to (`funCheck`): the equation may be that of the body, or of the body
after its steps (`bodySimp`).

The simplified body stands for the definition (`BodyTo`, `bodySimp_to`): at
every call, whatever the types of the parameters and of the result, it has the
value of the definition where that has one, with the same fuel and whatever the
truth of the quantifiers that are decided. The induction on the fuel that
relates the calls of the input to those of the query (`lowers_both`) then goes
through the simplified body. Under `PartialFunctions` a definition that gets
stuck must stay stuck, so there a step is taken only where it keeps the result
both ways (`revCheck`, `exactCheck`).

The kinds of the parameters say what [`Steps/Exact.lean`](../Inox/Steps/Exact.lean)
needs for that. A field of a value of a datatype has a value where the testers
around the selection, or the constructors of the datatype, leave one
constructor (`kindOf`), so that a let of the selection is its body with the
selection for the variable (`letInline`), and a tester that they decide is
their answer (`tester`). The connectives also have the same results over calls
of functions whose bodies only give Booleans (`boolFns`, `boolEquiv`), and
nested assumptions are one of the conjunction (`assumeAnd`). The facts around
a let that don't mention its variable hold in its body (`letFacts`).

A definition that checks a refinement of its result is simplified without the
check: the steps are those of the value that it binds (`findSteps`). The steps
of a definition with a type parameter are read with it as the type of the
elements, as the definition is (`funCtx`).

The steps are those that keep the values: the rules of `Simplified.lean` and
those of the first table of `Steps/Table.lean`, whose lemmas hold for any truth
of the quantifiers that reads only the variables that they capture. The steps
are taken in order, and these are left out:

- a step in the body of a quantifier or of a lambda, whose value is the term
  itself, which the step changes;
- a call that is unfolded, or evaluated up to closures;
- a step that relies on the refinement of a parameter: a call in the semantics
  doesn't check its arguments.

Replacing the bodies in the program itself would not do in general: whether a
value is of a refinement type is what the quantifiers of its predicate say, and
a step in the body of one may change whether they are decided.

### Lets whose values may fail or not terminate

The query has the values of the lets of a definition in place, or leaves them
out where nothing reads them. In a program of partial functions, such a value may
get stuck or not terminate, as that of a call does, and the definition then does
too. Three rules keep the results:

- a let whose value always has a result (`TotalK`) is put in place or left out;
- a let whose value the body evaluates before anything else that may get stuck or
  not terminate is put in place (`flatLets` in
  [`Joined/FlatLets.lean`](../Inox/Joined/FlatLets.lean)): the results are the
  same with the same fuel (`flatLets_eval`), also next to quotients, and also where
  the let is under an assumption or in an argument of a construction (`flatArgs`). A let that the
  body doesn't read is left out where what the body evaluates before anything else has a value
  only where that of the let has one (`failsAlike`). The function
  that reads the multiplicities of an encoded bag has such lets;
- otherwise the link is one with `Link.looseLets`, tried where the others don't
  link: any let is put in place or left out, and so are the arguments of the calls
  that the query has the bodies of. The query then may have a value where the input
  has none, which keeps the solutions of the input. It lowers no quantifier, as a
  quantifier skips the instances that get stuck: the instance of the query could
  be false where that of the input is skipped.

## Function values

In the bridge a function value is an integer, its code. This section says
which codings the proofs allow, what the typing of a program asks of the
functions of the script that are about function values (dispatchers, failures,
orders), and which clauses about lambdas the check takes.

### Equivalent values and their classes ([`Equivalent.lean`](../Inox/Equivalent.lean), [`Classes.lean`](../Inox/Classes.lean))

`Equivalent.lean` is about the equivalence of values of the semantics
(`equiv_value`), where two closures are equivalent when their lambdas are the
same up to the names they bind and their environments give equivalent values to
the variables that this pairs. Where the oracle answers alike on equivalent
values (`Oracle.Respects`):

- two expressions that match have equivalent results in environments that give
  equivalent values to the variables paired (`eval_respects`), for every fuel
  and every expression of the semantics;
- so do two equivalent closures on equivalent arguments (`apply_respects`).

`Classes.lean` gathers the values into classes, by the least equivalence
relation that holds of equivalent values (`Same`), and gives each class an
integer (`classCode`). Applying values of one class to arguments of one class
gives results of one class (`apply_same`).

The integers of the function values are a parameter of the bridge (`FunCodes`):
any coding that gives the equivalent values one integer. By default the code of
a function value (`funCode`) is the integer of its class.

### Classes by results ([`Joined/PerClass.lean`](../Inox/Joined/PerClass.lean))

An input with total functions (`--assume-checked`) that compares functions that take functions needs
coarser classes: `certifyTotal` puts function values that have related results at related arguments in one
class (`PerT`). At the types without refinements that the relation speaks of, the function values of the
semantics are those related to themselves (`ResTold`).

A function value of a type with refined parameters needn't terminate outside of the refinements, and its code
is at the type without them. So whether functions are total is said for each type (`FnSpec.tot`):

- `ByResults.looses` lists the types without refinements of the function values that needn't terminate, which
  are those of the input (`InputRead.loosePats`). Two such values are the same where neither has a result, or
  both have related ones.
- A type of functions that is made of one of these is one too (`looseUp`): a function value that terminates at
  the total functions of a type needn't at the others.
- The semantics tells the values of the types that are made of none of these (`tightTy`, `perS_tight`).
- At the types of `selfResTy`, every function value of these, and every value that holds some, is related to itself (`perS_self`): evaluation
  takes function values with the same results to such values (`sameResLeaf_ok`), and there these are the
  related ones (`perS_sameRes`). Parameters and results may be functions, tuples of these, and datatypes
  with such fields, as lists of functions; what a parameter
  takes in its turn must be first-order, or a function that needn't terminate. A datatype may come back to itself
  through the result of a function, as a stream or a free monad does: the types are of a set that is closed under
  their parts (`selfClosed`), and the values are related by the greatest relation that a step keeps
  (`perS_parts`). The semantics doesn't tell the values of such a type of functions (`toldTy`), so the
  checker takes it as one of function values that needn't terminate, in a second pass (`failTys`).

Where functions are partial, no function value need terminate. The checker goes by results there too, where the
classes by the function values themselves don't show the input unsatisfiable (`partialWhy`): `ByResults.looses` is then a type
parameter, which stands for every type of functions (`anyLooseIn`). The types that the semantics tells the values of are the
first-order ones (`toldTy_anyLoose`), so no question about the types of closures need be determined, and
`certify_sound` holds of any oracle that admits every closure. The types of function values are those of `selfResTy`. The check refuses inputs where a typing symbol guards the results of an
uninterpreted function (`Link.uguardOf`), as the typings of its arguments aren't told by their classes.

A lambda of the input has related results in related environments by levels on the functions that its body calls
(`sameB`). A function that calls itself in a lambda of its body, as `col(t) = z => col(left(t))(z) + ...`, is of no
level. For these, [`Joined/PerRec.lean`](../Inox/Joined/PerRec.lean) relates the function values that are related
already and the closures of one lambda in related environments, and shows by coinduction that all are related
(`per_rec`). The check (`recB`) asks that

- the types of the lambdas are among `ByResults.looses`, as their function values needn't terminate where the function
  isn't called. The checker adds these types in a second pass (`selfLams`);
- the function values that other expressions give, as the fields and the variables, take first-order arguments.

### The oracle of the semantics ([`Intended.lean`](../Inox/Intended.lean))

The theorems hold of any oracle with `Oracle.Sound`, `Oracle.Respects` and
`Oracle.TypingWF`. `Intended.lean` builds the one that the semantics means,
`Oracle.intended`, and proves the three:

- its equality of values, and the lookups in sets, bags and maps that it makes,
  are defined by recursion on the values, with the custom equalities of sorts
  called through oracles of smaller fuels; evaluation at a fuel reads the
  oracle only up to that fuel (`eval_agree`), which makes these the functions
  that the semantics defines (`Oracle.base_soundRest`);
- its answers to the questions are those that their definitions determine, so
  it is sound and answers `true` only to well-founded questions
  (`Oracle.intended_sound`, `Oracle.intended_typingWF`);
- it answers alike on equivalent values, by induction on the fuel with
  `call_respects` (`Oracle.intended_respects`).

It is the only one: an oracle sound on the functions that aren't questions is
`Oracle.base` with some answers (`Oracle.SoundRest.eq_base`), and a sound oracle
gives each well-founded question the answer of `Oracle.intended`
(`Oracle.Sound.answer_intended`).

### Dispatchers and equality ([`Applied.lean`](../Inox/Applied.lean))

**Applications.** In the bridge, an application of a function value is a call
of a dispatcher, a function of the signatures whose first parameter is the
function value (`Sig.app`, `HasTy.app`). The typing of the program asks
(`AppSig`) that the results of the applications have its type and are the same
value of Logos for functions and arguments that are the same values of Logos,
which have a result wherever the others do, with some fuel. The signatures read
from a certificate have the dispatchers that its hints name (see
`Inox/Source.lean` in [The theorems of the bridge](bridge-proved.md)).

**Equalities of function values.** An equality of two expressions of a function
type that has a dispatcher is an expression of the fragment (`FunEq`,
`HasTy.equals`, `fnEqB` in the source check). The typing of the program asks
that the program's equality of two function values of that type says whether
they are the same value of Logos, where it has an answer (the last condition of
`AppSig`). A program that doesn't compare functions has none, and for the
others it is a condition on the integers of the function values.

**Equalities of sets of function values** are of the fragment too (`setFnEqB`):
the semantics compares two sets by whether each element of one is in the other,
which says whether they are the same set of Logos where the comparisons of
their elements have answers (`subset_cmp`). A variable whose type is a set of
function values is read with that type from the hints (`FnTy.set`), as the
variables of function values are.

**What `Applied.lean` proves.** It proves these for the applications of the
semantics, where the oracle types the function values (`apply_has_type`,
`apply_same`), so that a dispatcher of function values whose arguments and
results are integers, Booleans, bit-vectors or function values is one of the
typing of the programs without a graph that don't compare functions
(`appSig_noGraph`).

### Functions compared by their values ([`Extensional.lean`](../Inox/Extensional.lean))

For the programs that compare functions by their values, `Extensional.lean`
takes the classes of the closures with the same values (`extCodes`) and proves
the conditions of a dispatcher of functions from integers, Booleans and
bit-vectors to one of these (`appSig_ext`): function values with the same
integer have the same values, with some fuel, and the semantics compares two of
them equal exactly when they have the same integer.

Where the certificate compares functions (its `function-equality` isn't
`none`), the reader reads an equality of values of a type that contains
functions (of function values, or of tuples, datatypes, sets, bags or maps
with components, fields or elements that do) as the extensional equality of
the semantics, the proposition `ExtEquals`, and the connectives, conditionals
and assumptions over such a proposition as propositional ones, as it does
those over quantifiers ([`PropRead.lean`](../Inox/PropRead.lean)). A variable
that a `let` binds to a proposition is one too in the body of the `let`, as in the
embedding of Inox in the semantics. A constraint then holds where its truth (`ftruth`) is true, as any other. The
steps of its simplification are read the same way, the variables that their
quantifiers and lambdas bind of the types of their parameters, so that they
rewrite the constraint as it is read. A step inside an operand of an extensional
equality, membership or inclusion, as from `p = v(1 + 1)` to `p = v(2)`, keeps the
value of the operand (`stepOperand`, `stepOperand_refines`,
[`StepCtx.lean`](../Inox/Joined/StepCtx.lean)). So
does one from an operand of an extensional equality to a lambda that it compares alike
(`operandLam`, [`OperandLam.lean`](../Inox/Joined/OperandLam.lean)): the evaluation of a
call with literal arguments whose function returns a lambda, as from `p = k(1)` to
`p = (y => y + 1)`, and the renaming of the parameters of a lambda. The two closures have the
same results at the same arguments whatever the oracle answers, so their extensional
equalities are determined alike (`ext_equal_same`). Such steps deeper inside an operand, as
in the argument of a call, are those of `extStep` above.

The normal form that the solver takes of nested quantifiers names all of their variables anew, also those that lambdas in
the body capture. The step is checked with the names that it gives them (`renQuants`, `stepNames`,
[`OwnNames.lean`](../Inox/Joined/OwnNames.lean)), and renaming the variables back to the stated ones is a step of its own.

The simplifier puts the value of a let into the lambdas of its body in one step, from
`let m = n * n in k(x => x + m)` to `k(x => x + n * n)`. The closures of the two lambdas capture different
values, so `letStep` ([`LetSteps.lean`](../Inox/Joined/LetSteps.lean)) takes the step as several ones that
are each checked at its position: they expand the variable where the results have its value, drop the let, and
rewrite the operands that still differ. A step that puts the values of several nested lets in place, as after a function of
several parameters is applied, drops all of these first (`dropLets`).

The theorems of the check are of the program of the certificate with either
equality of functions (`programWithR … fe`). The program that doesn't compare
functions gets stuck on an equality or a membership of function values, so that
a query that evaluates one has no solution there whatever its certificate, and
the theorems say something of such a query for the program that compares them
by their values.

### Where applications fail

The script also has, for a type of function values, a function that says where
their applications fail. It is a function of the signatures (`Sig.fail`, read
from the hints like the dispatchers).

- The model interprets it by whether the application of the function value to
  the arguments has no value, whatever the fuel (`Fails`, the last part of
  `CallsOk`, `failInterp`). So does the reading of the query by the structure
  of its propositions, where they don't evaluate (`QH.fails`, `QF.called`,
  [`Bridge/Props.lean`](../Inox/Bridge/Props.lean)).
- The typing of the program asks that the graph doesn't answer its calls and
  that it is no function of the program (`FailSig`). Evaluation never calls it,
  and no graph could answer its calls so, as a closure may call it on itself
  and have a value exactly where the graph says that it has none
  (`no_failure_graph`).
- `FailSig` also asks of the coding of function values that two function values
  and arguments that are the same values of Logos have a value at once, so that
  the model is well defined.

The check then takes the facts that say that an application doesn't fail where
evaluation goes through it (`Paths.unreach`, `unreach_sound`): the application
has a value there.

### Failure terms ([`FailTerm.lean`](../Inox/FailTerm.lean))

`FailTerm.lean` gives an expression its failure term (`failT`), a Boolean term
that is true exactly where the expression has no value, whatever the fuel
(`failT_spec`):

- a false assumption or a division by zero fails, and so does an expression one
  of whose evaluated parts does;
- an equality or an operation on sets has a term at the types whose values the
  semantics compares (`EqTy`), where it always has a value on values of the type
  ([`Total.lean`](../Inox/Bridge/Total.lean)); the selection of a field fails
  where the value isn't of the constructor of the field;
- a local value fails where its value does, or its body at that value;
- an application of a function value fails where the function of failures of
  its type says so;
- a call of a function with a body fails where its body does at the arguments
  (`failK`, to a depth), which `CallSpec` asks of what gives the terms of the
  calls.

### Witnesses of function values that differ

The clauses that the rules give to the facts about lambdas are those of
[rules.md](rules.md#the-rules-about-lambdas-inoxruleslamrulelean-inoxcertifylambdaslean). A fact
that two function values differ has, besides, variables of the query for the arguments where they
do, and a constant that a step defines as whether their values there differ. It says that where the
two differ, their applications at these arguments fail differently, or neither fails and the values
differ.

- It holds where the values of these variables are such a witness (`WitVF`): one
  function value has a value at the arguments and the other has none, or both
  have values that differ. Where functions are total, only the latter is a
  witness (`WitVT`). The check takes the clause of the fact
  (`witClausesW`, `witClausesW_sound`, `witTClauses`).
- The input is extended by such arguments, which are variables of its own
  (`addVarsL` of [`DiffInput.lean`](../Inox/Joined/DiffInput.lean)): they exist
  where the two differ, and are any values of their types elsewhere. So the
  input doesn't have to say that the two differ: it may say so in a disjunction
  or under an assumption.
- Where the program doesn't compare functions, two function values that differ
  nowhere may still have two codes. Then the check asks that both have a value at
  every argument (`diffHasCheck`), as the lambdas `x => x + m` and `x => m + x` do:
  either their results are of one class at every argument, and so are the two, or
  the results differ at some arguments (`differ_args_has` of
  [`DifferAt.lean`](../Inox/Joined/DifferAt.lean)). The fact is then `WitVT`
  under partial functions too. The body of such a lambda has a value also where it only fails if a call
  does that a constraint has evaluated, as `x => x + f(n)` where another constraint mentions `f(n)`. The body may
  also be a lambda, or an expression of functions with the same property (`hasIn`,
  [`ValuedFns.lean`](../Inox/Joined/ValuedFns.lean)).
- Function values that may fail differ at an argument too, where the classes of function values go by results
  (`ByResults`): two of different classes have an argument where one alone has a value, or where both have
  values that differ (`differ_args_results` of [`DifferAt.lean`](../Inox/Joined/DifferAt.lean)). The solver takes the
  latter, so the check asks that each has a value wherever the other has one (`diffLikeCheck`), as
  `x => h(x) + x` and `x => x + h(x)` do: the expressions that the body of the one evaluates have values, and with
  these the body of the other has one, in each branch of the conditionals at the top of either (`alikeIn` of
  [`Alike.lean`](../Inox/Joined/Alike.lean)). Both have values at the witness then, so the bodies of the two lambdas
  may be unfolded there (`witCalls`, [`Certify/Rules.lean`](../Inox/Certify/Rules.lean)). The classes go by
  results in the theorem for total functions only.
- The lambdas may capture the variable of a let, as in `let m = n * n in k(x => x + m)`. The query then
  captures a constant, which only a step of the certificate defines. The input gets the variable `m` as one of
  its own, with the constraint `m = n * n`, and the query the definition of the constant (`letsWhy`,
  [`LetVars.lean`](../Inox/Certify/LetVars.lean)): the extended input has a solution where the first one does
  (`inputSolution_nameLet` of [`NamedLets.lean`](../Inox/Joined/NamedLets.lean)). The let may also be around a
  quantifier or in its body, if its value mentions none of the variables of the quantifier (`Naming.lets` of
  [`NameLets.lean`](../Inox/NameLets.lean)). The solver's steps rewrite such a constraint without its let, so the
  constraint is also read with the value in the place of the variable (`letReadings`,
  [`OpReadings.lean`](../Inox/Certify/OpReadings.lean)).
  The type of a let whose value is a conditional or a call with functions as results is that of the bodies of the calls,
  over variables for the values of their arguments (`letTyped` of [`NamedLets.lean`](../Inox/Joined/NamedLets.lean)).
- The lambdas may capture the variable of an existential quantifier, as `n` in `∃ n. k(x => x + n) != k(x => n + x)`.
  The query has a constant for it, so the input gets `n` as one of its variables, and what the quantifier says of it
  as the constraint (`InputRead.opened` of [`NamedExists.lean`](../Inox/Joined/NamedExists.lean), `existsWhy` of
  [`Check.lean`](../Inox/Certify/Check.lean)). Where the quantifier is in a disjunction or an
  implication, the variable has any value where the quantifier doesn't hold, so its type must have one. The quantifier may be anywhere
  under the connectives and in the branches of conditionals (`negQs`), as in `(c > 1 ∧ ∃ n. …) ∨ c < 0`,
  `(∀ n. …) → c < 1` or `if c < 0 then true else ∃ n. …`. Where functions are total, or the body holds or fails whatever
  the variables are (`bodyOk`), the body has at that value the truth of the quantifier, and takes its place. Under `PartialFunctions`
  the body may get stuck at the value where the quantifier holds. It then takes the place of the quantifier where nothing else is
  evaluated after it, and elsewhere as the quantifier over no variables, `∀. φ`, which holds where `φ` gets stuck as well (`openQs`,
  `forall_nil`). The query of a quantifier whose body applies a function variable of the input has no term for where that application
  fails: the link doesn't accept such a quantifier before another operand, as in `(c > 1 ∧ ¬∀ n. k(x => x + n) = k(x => n + x)) ∨ c < 0`,
  and can't, as `∀ n. k(x => x + n) != k(x => n + x)` has a solution where `k` always fails, but the solver finds none. The lets of the
  body get variables as well, as above.
- The query has a variable for the truth of a quantifier that is part of a disjunction, an equality, or the condition of a
  conditional, as of `∀ n. k(x => x + n) = k(x => n + x)` in `(∀ n. …) ∨ c < 0` (`Link.truth`). The lambdas of its instances
  capture the constants that the solver takes them at, which the query may not mention otherwise: the link names these
  as well (`capturedOut` of [`Check.lean`](../Inox/Certify/Check.lean)), and the instances are taken at what the lambdas of the
  query capture (`TagEnv.caps` of [`Rules.lean`](../Inox/Certify/Rules.lean)). Facts that the steps state with these variables,
  or under premises that the assumptions of the query give, are also tried with the variables that hold and the premises
  that are met left out (`trueDefs`, `premFacts`). The constraints must determine whether the quantifier holds
  (`InputRead.dets`), or the query must only say what follows from it in one direction (`truthPos`), or the quantifier must hold
  or fail whatever the constraints evaluate, as where it is behind another conjunct inside of a disjunction
  (`InputRead.decided` of [`Decided.lean`](../Inox/Joined/Decided.lean)). The body may apply defined functions to lambdas: a
  function whose parameters aren't functions, or are functions that have values at all arguments, has one where its body does
  (`defdE_sound` of [`DefinedFns.lean`](../Inox/Joined/DefinedFns.lean)).
- The steps may compare the lambdas of the instance of such a quantifier at its counterexample, the constant at which its body
  fails if it does. The input is then read with the counterexample as a variable, and with a constraint more: the
  quantifier holds, or its body fails at the variable (`InputRead.failed` of
  [`NamedFails.lean`](../Inox/Joined/NamedFails.lean)). The variable has any value where the quantifier holds, so its type must have
  one. The link takes what the query says of the failure of the quantifier from this constraint (`InputRead.failsOf`).
  Below a quantifier that the constraints negate, as in `∃ n. ∀ m. φ`, the query has the instance at the counterexample in the
  place of the quantifier itself. The two have the same truth, so the input is also read with the instance in the other
  constraints (`atFail`), under `∀.` where functions are partial. The query names the quantifier itself by a variable which no
  constraint has, so the link looks for it below the quantifiers that fail (`belowTruths` of
  [`Names.lean`](../Inox/Joined/Names.lean)). Where the body has lambdas, the steps also state that the literal of the
  inner quantifier is its truth (`belowStatements` of [`Checker.lean`](../Inox/Checker.lean)).
  The instance may have quantifiers itself, as in `∃ n. ∀ m. ∃ p. φ`, which get counterexamples in turn
  (`InputRead.failedAll`): one variable for each quantifier, as the query has one constant. Where functions are partial, the
  instance is under `∀.`, which holds only where the instance does, as a proposition never gets stuck (`heldProps`).
  Where a body has several quantifiers, as in `∃ n. ∀ m. (∃ p. φ) ∧ (∃ q. ψ)`, their counterexamples tell which variable of the
  query is for which: the lambdas there are those of the one (`sameLams`).
  Each variable is named as the constant that the query has in its place. Where only lambdas capture the variable, this is
  what a lambda of the query with the same body captures there (`capturedNames` and `witnessNames` of
  [`Check.lean`](../Inox/Certify/Check.lean)). If the query doesn't mention the constant at all, as in `∀ m. ∃ p. f(λ) ≠ f(λ')` with
  lambdas that capture `m` and `p`, no step says that it is the counterexample. So the input is read with its quantifiers and with
  their instances next to each other (`InputRead.failedToo`), and the instances are added to the query, without quantifiers
  (`withInsts`). The query may have them as the input is checked to give them, as everything else that the query says.
  Four quantifiers deep, as in `∃ n. ∀ m. ∃ p. ∀ q. φ`, the query states the truth of the quantifier over `q` at more than one
  instance of those around it. Where it has more literals of quantifiers than the input has counterexamples, the input is also
  read with a second instance of each of its quantifiers (`InputRead.failedTwice`): variables of any values for its parameters,
  which add no constraint, and the counterexamples of the quantifiers in its body there.
  Where functions are total, the solver splits a quantifier over a conjunction into the quantifiers over its conjuncts, each with a
  counterexample of its own. The input is then read with these in its place, which have the same truth (`parts_truth` of
  [`SplitForalls.lean`](../Inox/Joined/SplitForalls.lean)).
- A lambda that creates another one under a condition, as `x => if d then g else (y => y + c)` does, captures the
  conditional, for which the query has a constant. So the constraint is also read with a let for the
  conditional: where the steps can tell that it has a value, they introduce the let (`queryHoists` of
  [`OpReadings.lean`](../Inox/Certify/OpReadings.lean)); where only the types of the variables of the input say so, as for
  `if q(x => x + c) = 0 then g else h` for a variable `q`, the let is added to the constraint, whose solutions stay the
  same (`termLets_solution` of [`TermLets.lean`](../Inox/Certify/TermLets.lean)).
  The value may be an application of a function to lambdas: its arguments are then named by lets too (`lamArgLets`), and
  the condition of the conditional has to have a value and a type (`valuedAt`,
  [`NamedLets.lean`](../Inox/Joined/NamedLets.lean)).
- Lambdas that only differ by the names of their parameters are one lambda for the solver. The constraint is also read with
  the parameters named by how deep they are (`queryNames`), so that such lambdas have one name in the link as well.
  A lambda in the body of another that the query names, which the reader makes with parameters of its own, has the name of
  the one that it is equal to in this way (`Link.lr`).
- The solver may have no reason to unfold a function that the lambdas that it compares call, or to apply a lambda that it
  makes of an operation, as `v => h(v, c)` in `x => h(x(c), c) + 1`. The certificate has no template for these, so the checker
  first reads the certificate with templates for them, from the definitions of the sources and from the lambdas
  of the input (`withDefs` of [`MissingDefs.lean`](../Inox/Certify/MissingDefs.lean)). The input is the same (`readInput_withDefs`),
  and `certifyTotal_sound` speaks of each certificate that is read (`certificatesOf`). Functions with type parameters get
  one for each instance that is called (`SourceDef.at`), and a type whose function values only the templates apply gets a
  function that applies them (`Lowering.applyName`), with its row in the table of the symbols of the solver. The lambdas of a body are symbols of
  the template with their definitions, as in the templates of the certificate; functions whose bodies have quantifiers get no
  template. Sets, maps and strings are written in these templates as `Lowering.Tables.lower` writes those of the certificate.
  The script gets the declarations of the functions, and of the variables of the input, that only its templates have
  (`withVarDecls`), and those of the datatypes that only such functions mention, with the rows of their constructors and fields
  in the table of the symbols of the solver (`withSorts`).
- The solver states facts that its proof needn't use, such as what it finds of two function values that it compares, of which one
  has no value at some arguments. A certificate is also read without the assumptions that no step of its proof mentions
  (`withUsed` of [`MissingDefs.lean`](../Inox/Certify/MissingDefs.lean)): Logos checks this proof, and only the facts among its
  assumptions have to hold (`usedSteps` of [`Terms.lean`](../Inox/Terms.lean)). It is read so first, and then
  with all of them too, as one fact can follow from another.
  Next to quotients the equations of the functions that no fact unfolds are left out as well where they mention functions that nothing
  else does (`quotSteps` of [`Used.lean`](../Inox/Certify/Used.lean)), such as one that reads a representation, which the solver answers
  for a value that is built with the representation that it is built from.
- A lambda may be the only place of the constraint that mentions a datatype, as `z => g(z) + value(node(nil, c, g))`. Where the certificate
  compares lambdas, the datatypes that it declares are all read (`needsSorts` of [`Terms.lean`](../Inox/Terms.lean)), and matched with
  those of the input by their constructors and fields (`dataGuesses` of [`Names.lean`](../Inox/Joined/Names.lean)).
- A lambda may read a field that only some constructors of a datatype have, as `z => k + head(l)` does, whose name in the link reads the
  field at the same place. The name has the value of the expression where the constraint has the test `is-Cons(l)` (`fieldTm` of
  [`FieldTerms.lean`](../Inox/Certify/FieldTerms.lean), `isTest` of [`CapCalls.lean`](../Inox/Certify/CapCalls.lean)), as names that apply
  functions ask for the call.
- The body of a function may create a lambda that captures an argument of it, as `h => (x => h(x) + c)` does, and the certificate has
  the expression of the argument for what it captures: `head(l)`, or a call, which may have no value. The value of the lambda is then
  that of the lambda of the input where it captures the value of the expression (`callName` of
  [`LamPairs.lean`](../Inox/Certify/LamPairs.lean)): where the tests hold of the constructors that have the fields, and where
  evaluation goes through the call and the call of the input has a value where that of the query has (`callParts` of
  [`Lambdas.lean`](../Inox/Certify/Lambdas.lean)). For another call, as one of a recursive function with total functions, the clauses that
  compare the lambda with one that captures the value of another term say so where the call is equal to this term (`equalNames`).
  With total functions, a call has a value by the contract of its function, unless it takes functions (`callContract` of
  [`CapCalls.lean`](../Inox/Certify/CapCalls.lean)), and a function that recurses on parts of a datatype value,
  or on a smaller integer where its parameter is positive, has one everywhere, where the value may be taken to be of one of its
  constructors or on either side of the numerals that the body compares it with (`structAt` of
  [`Structural.lean`](../Inox/Joined/Structural.lean), [`Bounds.lean`](../Inox/Joined/Bounds.lean)). So has one that gives a
  function, as `map(f)` whose result a lambda captures, whose body fails nowhere given that (`recTotals` of
  [`CodeFails.lean`](../Inox/Certify/CodeFails.lean)).
- Where functions are partial, a lambda may call a function that calls itself, as `x => f(x)`, whose calls needn't have a value. The
  check then has a function of Booleans of its own that says where these calls have none (`noValHints` of
  [`Check.lean`](../Inox/Certify/Check.lean), `CallFails` of [`Translation.lean`](../Inox/Bridge/Translation.lean)): the
  application of the lambda fails where it holds, it holds of a call exactly where the body of the call has no value, and the
  call is equal to its body where it doesn't (`callFailClauses` of [`CodeFails.lean`](../Inox/Certify/CodeFails.lean)). The
  solver has a constant without a definition for the failure of each call that it didn't unfold, which the check defines
  as the function says of that call (`noValDefs`).
- With total functions, function values are taken to always give a result, but a lambda that reads such a field, or divides, needn't.
  Where the first tries don't show that there is no solution, the checker tries again with the function values of the types of
  such lambdas not assumed to give results, at the instances of the functions that take them too, and
  then also those of the lambdas around these (`failTysOf`, `solutionWhyWith` of [`Check.lean`](../Inox/Certify/Check.lean)).
- A call of a function with type parameters is followed at its type arguments where the checker tells that its body
  always has a value (`totS`), which types its results have (`hasIn`, [`ValuedFns.lean`](../Inox/Joined/ValuedFns.lean)), and
  which value a let names (`bodyInst`, [`NamedLets.lean`](../Inox/Joined/NamedLets.lean)).
- A function may return lambdas that ignore an argument, as `x => y => f(y)` does. Where the query applies one, the result is a
  lambda too, and the checker takes it as one of the lambdas that the query names (`ranBodies` of
  [`Rules.lean`](../Inox/Certify/Rules.lean)).
- The same lambda may be in two branches of a conditional, where the solver has one name for both and states it under the
  condition of each. The name is then defined whatever the conditions are (`sharedReps` of [`Terms.lean`](../Inox/Terms.lean)).
- A program that doesn't compare functions has no constraint `h = g(1)` for the variable of
  `let h = g(1) in k(x => h(x) + 1)`. The link carries the let instead (`Link.lets`): the solutions that the theorems speak of
  give the variable the value of the expression (`LetAt`), so the two have one code, which is what the
  definition of the constant says (`letDefOk`, `letDefOk_sound`). A let may also be of a tuple or a datatype
  that holds functions, as `let h = g(1) in k(x => h.f(x) + 1)`: values of these types that are of one
  class have one code (`detK`, [`DetKinds.lean`](../Inox/Joined/DetKinds.lean)). Where the types of the variables say
  that the value of a type with functions is one of the semantics, as those of applications, fields, entries of maps and components
  of tuples do, the let is linked (`builtTy` of [`NamedLets.lean`](../Inox/Joined/NamedLets.lean)).
- A value that the solver only names, which the query says nothing of but its
  type, is such a variable of the input too (`freeArgs`): the argument where a
  constant function and itself differ if they do, so any value of the type.
- The solver may tell two functions that take functions apart by a lambda of its
  own. The query names it in a clause `true ∨ l = l` (`madeClauses`), and the
  input gets a constraint with the lambda, `true ∨ λ = λ`, that every solution
  satisfies (`inputSolution_addMade` of
  [`MadeLams.lean`](../Inox/Joined/MadeLams.lean)). It names the datatypes of the lambda as the input does, where the
  certificate renames them (`sourceNames`). The certificate has the
  lambda in the template of its body (`templateLams`), and the link reads its
  name from the two clauses. The body of a lambda can't compare functions, but
  the solver's may, `λx. ite (x = f) …`, where `f` is a lambda or any other
  function value: the lambda of the constraint compares the applications of `x`
  and of `f` instead, at points at which the certificate compares `f` with the
  other function values of the lambda (`comparePoints`). These are the points
  without variables, which the solver takes from a model where two of them
  differ, or else those of variables that the script declares before the lambda,
  such as the argument where the two differ if they do (`pointsBefore` of
  [`Terms.lean`](../Inox/Terms.lean)). They differ there, which is what the facts
  about the solver's lambda need.
- Inox makes a part of the body of a lambda a lambda of its own, such as `h => h(x)` in
  `x => k(h => h(x) + c)`. The script has it at the arguments where the outer lambdas are compared, as a call of
  the function that lifts it. The query names it in a clause `true ∨ l = l` for this call (`madeClauses`), and the
  input gets its constraint after the variables of the solver that it captures (`splitMade`). The function stands for one
  lambda, that of the body of the outer one, so the constraint has this lambda in lets that give what it captures the
  values at the call: `let x = w in h => h(x)` (`atCaptures`). Where the solver names a lambda of the input that captures only
  variables of the input, the constraint has the lambda as the input does.
- A lambda of the solver that mentions such arguments extends the input after
  them, and may itself be one of the function values that later arguments are
  about: `linkedWhy` adds the lambdas without variables of the solver, then the
  arguments, and then the other lambdas (`solverVars`). The constraint holds in
  every environment, so nothing is required of the lambda.
- A lambda that another passes on, such as `λx. x` in `λg. g(λx. x)`, and that
  nothing applies has no body in the certificate, but the body of the other
  mentions its name. The query names it in such a clause too, and the
  constraint has the lambda that the body of the input has in its place
  (`innerTemplateLams`).
- Inox also makes an operation of the body of a lambda on operands that mention its parameters a lambda of its
  own: `Node(0, b.tree, c.tree)` in `b => P(3, Bag(Node(0, b.tree, c.tree)))` is `t => Node(0, t, c.tree)` at
  `b.tree`. Where nothing unfolds this lambda, the certificate has no body of it either. The query names it too
  (`unstatedCodes`), and the link takes the lambda that the operation of the input gives, at as many operands as the
  solver applies it to (`opLambda`, `unstatedOps` in [`LiftLams.lean`](../Inox/Joined/LiftLams.lean)).
- The body of a lambda may mention a constant that the certificate defines outside of it, such as the constant for an
  empty bag. Where the definition is data, its value stands in the body (`withConstDefs`).
- A variable of the input, or an uninterpreted function without parameters, that only
  lambdas mention is in no clause of the query. Where the link needs it, the query gets the
  clause `c = c`, where `c` is the constant that the certificate names for it, which the
  facts about the bodies of the lambdas mention, or else a new one (`ownConsts` of
  [`OwnVars.lean`](../Inox/Certify/OwnVars.lean)). The variable may be of any type, and the
  clause holds in every model. The lambdas of the sources may be inside other lambdas or in the
  bodies of functions: the solver has the constant in the place of the uninterpreted function
  there too (`Lowering.interpretedConsts`).
- Where functions are partial, the interpretation of an uninterpreted function `c` without parameters may get stuck
  or diverge. The constraints are then read with `(assume (not c$fails) c)` for its calls, of a Boolean variable
  `c$fails` that says that `c` has no value (`guardConstants` of [`Read.lean`](../Inox/Joined/Read.lean)), as the solver
  has a literal that says so. Where a definition calls `c` too, its calls there are those of the interpretation, and
  `c$fails` is false in the solutions that the interpretation gives.
- The two function values are those of any two expressions of the input of one
  type of function values: variables, lambdas, applications, fields and calls,
  also at the arguments of earlier witnesses (`sideFrom` of
  [`DiffCheck.lean`](../Inox/Joined/DiffCheck.lean), `side_value` of
  [`SideTyping.lean`](../Inox/Joined/SideTyping.lean)). The link lowers them to
  the terms that the fact compares (`sideLowE`).
- One of them may also be a lambda in the body of another lambda, which the solver compares where it applies the
  outer one, as `y => x + y` in `x => k(y => x + y)` at the argument `w`. The expression of the input is then the
  application of a lambda of the outer parameters to the arguments of witnesses, `(x => (y => x + y))(w)`, and the lets
  around the inner lambda stay (`innerLams` of [`LetVars.lean`](../Inox/Certify/LetVars.lean)), so the inner lambda
  keeps the form that the link has a code for. This is done for lambdas up to three deep in others.
  Where the outer lambda takes a function, the solver may also apply it to an inner lambda, and compare what that gives:
  `y => 1 + h(y)` where `h` is `y => 1 + w(y)`. The expression of the input is then a let of the parameter, `h`, whose
  value is that of the inner lambda at the witness (`innerLamsIn`), and the captures of the query say what it is
  lowered to (`letArg` of [`Relation.lean`](../Inox/Lowered/Relation.lean)).
  Where the body of an applied lambda calls a function that returns a lambda, as `wrap(y => x, h(x))` does in the branch of
  a conditional, the expression is the lambda in the body of the function, under lets that give the parameters of the
  function their values (`createdIn` of [`DiffCheck.lean`](../Inox/Joined/DiffCheck.lean)). An expression that applies
  functions to datatypes or tuples of functions has a value too, as the semantics types these (`hasTyE` of
  [`AlwaysValued.lean`](../Inox/Joined/AlwaysValued.lean)). So does one that applies a variable to a lambda, which has
  the type that its body is given (`lamSem` of [`SideTyping.lean`](../Inox/Joined/SideTyping.lean)).
  Where the query lifts the inner lambda of `h => x => h(x) + c` and the witness compares it at a function value that a field
  of the input holds, the expression is the lambda under a let of `h` (`Link.sideE`).
- Where functions are partial, the query may call a function, as `twice(h, x)`, in the body of a lambda at the arguments of a witness, where
  nothing in the input says that the call has a value. It has one where the body of the function doesn't fail at the arguments, so that its
  equation holds there (`bodyValues` of [`AppValues.lean`](../Inox/Rules/AppValues.lean)).
- The arguments of a witness may be functions themselves, also where functions are partial: Inox gives the parameters values of the types of
  `selfResTy`, which are related to themselves (`looseTold` of [`ExtIn.lean`](../Inox/Joined/ExtIn.lean)).
- The lambdas of the constraints are read both as the input has them and as Inox simplifies them
  (`Checked.queryLambdas`, `Checked.steppedLambdas`): the solver's lambdas may have either form.
- An expression has a value where evaluation can't fail, or where a constraint
  that holds has evaluated it (`settled` of
  [`QueryKnown.lean`](../Inox/Joined/QueryKnown.lean)). A field that not every
  constructor has exists only where its value is of the constructor
  (`sideGuard` of [`SelGuards.lean`](../Inox/SelGuards.lean)): the clause of
  the fact is then under this test, on both sides of the link.
- Where functions are total, a function value has a value at every argument
  where its expression is of a type of functions for the semantics, or is a
  lambda whose body always has one (`totS` of
  [`TotalFun.lean`](../Inox/Joined/TotalFun.lean), `valuedS` of
  [`AlwaysValued.lean`](../Inox/Joined/AlwaysValued.lean)), or is made of the variables of the input, whose
  function values, in fields too, do: one that assumes
  nothing, divides only by numerals other than zero or by what the tests and constraints show isn't zero (`nzK`): by a comparison with
  zero, by the bounds that the inequalities give for sums, products and quotients, by the factors of a product, or in each case
  of a disjunction (`Known.nzNum` of [`NonZero.lean`](../Inox/Joined/NonZero.lean)), selects only fields that exist on
  the path that it is on, and calls only functions that have a value at the arguments: whose bodies do so
  where the semantics types the parameters as the arguments, or recursive ones that have a value at all arguments of
  their types for the semantics (`semCallees` of [`SemRec.lean`](../Inox/Joined/SemRec.lean)), as one that applies
  the functions of a list in turn, whose recursive calls are at smaller arguments (below). The
  semantics types the results of these calls too, such as a list of functions that a function
  drops from or appends to, and those of the uninterpreted functions (`unintSems`), and lambdas that such a call takes,
  or gives, whose bodies have values of the type of their results at all arguments of their types (`lamTyped` of
  [`LamSem.lean`](../Inox/Joined/LamSem.lean)). Lambdas and functions are found in turn (`semKnown`), as each can need the other.
- Where functions are partial and the program doesn't compare them, the two
  function values need a value at every argument, or the classes go by results
  (`partialWhy`, [Classes by results](#classes-by-results-joinedperclasslean)): two functions that have
  a value at the same arguments, and the same ones there, as `f` and `x => f(x)` for a
  partial `f`, have one code then. The witness isn't accepted where one of them may have a value at an argument where
  the other has none, as a partial `f` and `x => x + 1`: their codes may differ where all the values that both have are the same. A function that calls itself
  has a value at every argument where its recursive calls decrease a lexicographic list of measures of the
  arguments (`recCallees` of [`RecValued.lean`](../Inox/Joined/RecValued.lean)): at each call, the measures before the
  one that decreases don't increase (`lexOk`), which a well-founded order turns into an induction (`lexR_acc`). A
  measure is the size of a parameter, which a part of the datatype value or tuple that it holds, at any depth, has
  below it, or an integer linear in the integer parameters and their absolute values, with a constant that makes it
  positive where it decreases (`Meas`), as `a`, `n - i`, `n + 1` where `n >= 0` holds, or `|b|`. The order is found
  as in the search of size-change termination (`lexSearch`): a measure that doesn't increase at any call and
  decreases at some, then the same for the other calls. An integer measure decreases by linear arithmetic over what
  is known at the call ([`LinBound.lean`](../Inox/Joined/LinBound.lean), `nonneg`): the comparisons of the conditions
  and the bindings of integer variables (`letK`), and the facts of remainders (`0 <= a % b < |b|`, so that Euclid's
  `gcd(b, a % b)` decreases `|b|`), of quotients by numerals (`a / 2` is within one of half of `a`), and of absolute
  values, which are at least one where `b != 0` is known. An integer that isn't another one is at least one away
  from it on the side that the other facts give, so that `if (n == 0) 0 else if (n > 0) f(n - 1) else f(n + 1)`
  decreases `|n|`. Terms of the same atom cancel, so that `dv(a - b, b)` where
  `b > 0` decreases `a`.
- Function values of different integers have such arguments where the integers
  are those of the closures with the same values (`witness_differ` of
  [`Extensional.lean`](../Inox/Extensional.lean)).

The script also orders the function values that a lambda captures before the lambda, under
intensional equality, by functions of the signatures (`Sig.ord`). The typing of the program asks
that the graph answers them by a rank of the codes (`OrdOk`, `CapRanked`), which the coding by
classes satisfies ([`CapRank.lean`](../Inox/CapRank.lean), `capRanked_classes`).

### What the entailment is given besides

- **Reduced arguments.** The reduction of the entailment reduces the arguments
  of applications (`red`, `eval_red`), so that a call at a conditional argument
  is the call at the branch that the known literals choose.
- **Local symbols that name values.** A clause of a step may define a Boolean
  from a local symbol that names a value, such as whether the argument of a
  call is zero: the check also takes the clauses of the steps with the
  definitions of these symbols in place (`valueClauses`), which the reduction
  then decides.
- **Symbols without a definition.** A fact may state that a symbol is false,
  under a guard or not, where the certificate has no definition of the symbol:
  the failure of a call that the solver never reached. Such a symbol is defined
  as false where it is fresh (`unreachedDefs`), which the fact then follows
  from.
- **Symbols defined under a guard.** Where the certificate defines such a
  symbol under a guard, `(=> g (= c rhs))`, as the failure of a call that the
  solver unfolded, the symbol is defined as `(and g rhs)`, false where the
  guard is, and the guarded definition is then a fact that follows
  (`strictDefs`); so are the symbols that `rhs` is defined from, the failures
  of the calls of the body, and those that a rule `DispatchFailure` says are the same as one of
  these, the failures of the bodies that an application runs (`unreachedSyms`). A symbol among them
  that nothing defines, as the failure of a call that the solver never unfolds, is false (`unreachedDefs`). This is only of the symbols of
  the rules of kind `Unreachable`: the model makes the other Boolean symbols of
  guarded definitions true where their guards are false (`Step.Only`).

### Sets of function values ([`Data.lean`](../Inox/Data.lean))

A set may hold function values (`SetEl`). The semantics compares them where it
inserts one or looks one up, and such a comparison may have no result. Where it
has one, the result is whether the two are the same integer, by what the
dispatcher of their type says (`CmpV`, `cmpV_of`), so the operations of the
sets that have values have those of their terms (`set_contains_ok`,
`subset_ok`, `set_insert_hasV`, `set_filter_hasV`).

The typing asks for a dispatcher of the type where an operation compares
elements (`HasTy.setAdd`, `HasTy.elementOf`). The term of an empty set of
function values has the sort of the sets of integers, and is read with the type
of the function value that is added to the set or looked up in it, which the
certificate names (`BackHints`, `reBase`).

## The lowering of the input to the query

[`Lowered.lean`](../Inox/Lowered.lean) relates an expression of the input to
what Logos reads of its lowering (`Lowers`), and
[`Joined.lean`](../Inox/Joined.lean) joins the theorem on the query to the
input.

### The relation and the theorem

What an expression is lowered to, the relation `Lowers` and its theorems are described in
[lowering.md](lowering.md). `no_input_solution_rules` says that where the check of the query
(`rulesCheck`) holds and the constraints after their steps and the functions of the input are
lowered to the query and the program that Logos reads (`linkCheck`), no values of the variables of
the input, of their types, make all its constraints evaluate to `true` in its program.

**In the semantics.** A constraint holds in a solution as the evaluator of the
proofs reads it (`ftruth`). Where `ftruth` decides an expression, with some
fuel, the definitions of the semantics determine the same answer
([`Truth.lean`](../Inox/Truth.lean), `ftruth_det`): the questions whether it
holds and whether it fails are well-founded, and a sound oracle answers them as
`ftruth` does (`ftruth_holds`, `ftruth_fails`, and `ftruth_prop` for the
oracle's `prop-holds` and `prop-fails` of a proposition). A quantifier
holds where its instances at the values of the types of its parameters do,
which at a lower depth are determined to. So the solutions of the input are
the solutions of the semantics whose constraints `ftruth` decides
(`inputSolution_iff`, [`Joined/Semantic.lean`](../Inox/Joined/Semantic.lean)),
and `no_decided_solution` reads that the input has no solution in the semantics: of
values of their types whose constraints `ftruth` decides, one constraint
doesn't hold. `ftruth` decides a constraint where its evaluation goes only
through assumptions of propositions that hold, and decides an equality of
functions (`ExtEquals`) where the oracle's answer to `ext_equal` of the values
of its operands is determined; a proposition value
whose term isn't a proposition, which the type of propositions admits, neither
holds nor fails, in `ftruth` as in the semantics.

**The values it is about.** A value is of its type when Inox gives it that type
(`has_type`) in the environment of the values of the solution, which the
refinements of the types may mention.

- The types of the values other than function values mention no variable
  (`funTysOk`), so that those values are of them in any environment
  (`has_type_closed`, `closed_vars`).
- The values of datatypes then satisfy their invariants.
- The applications of a function value to arguments of the types of its
  parameters, where they have values, have values of the type of its result,
  refinements included, with the parameters of a dependent type bound to the
  arguments.
- The types of the variables of function values are those of parameters that
  are integers, Booleans, type parameters, datatypes without type parameters
  nor invariants, or datatypes without invariants of type arguments without
  type parameters, such as `List[Int]`, whose fields are of these types or of
  their type parameters (`argTyOk`, `groundOk`, `ctorsPlainG`; Inox types their
  fields where their type parameters are bound to the type arguments,
  `has_type_gr_all`), and of integer, Boolean, type parameter or function
  results (`fnTyOk`, which `funTysOk` checks). Of these the typing of Inox gives
  the one that the proof uses (`FunTyped`, `funTyped_of_has_type`).
- What the theorem assumes of the interpretations of the uninterpreted functions, of the function
  values of the solution under `--assume-checked` and of the contracts of the functions of the
  input is listed in [not-proved.md](not-proved.md#what-the-theorems-assume).
- The semantics admits the closures of the lambdas of a program with the types
  that these have where the bodies of functions are typed with their type
  parameters for themselves. `genericB` checks that the bodies with lambdas are
  typed so, with the declared types of the functions that they call: a generic
  body may call an uninterpreted function at type arguments that no
  interpretation is at, or a function at ever larger ones.

**The fuel.** The fuel that what an expression is lowered to needs is bounded
per expression, uniformly in the values where no refinement is assumed, which
the lowering of universal quantifiers needs. So these are lowered only where
none is, and the input is first checked without assuming any (`linkCheck`).

### Constraints, functions and what the query may assume

- A constraint that the query assumes is lowered to the assumption of what it
  is lowered to (`holdsCheck`).
- The query may assume boolean variables of its own (`litOk`).
- The functions that the query calls and that no equation defines have the
  bodies that those of the input are lowered to (`freeBodies`), which the
  theorem on the query allows.
- The query may assume the invariant of a variable of a datatype without type
  parameters, and that of a field of a variable of a datatype with one
  constructor, as Inox assumes them of the values of the datatypes where it
  reads their fields (`typings`). They hold of the values that Inox gives their
  types (`var_typing_holds`, `typing_holds`), with enough fuel. The parameter of
  an invariant is of the kind of the values of its datatype, so that its body
  reads their fields.
- An invariant that is a proposition, such as one with a quantifier, may have no
  equation in the query. Its free predicate is then read as the typing of its
  datatype (`Link.tys`), which is true of the values of the datatype. Only the
  invariants with Boolean results are evaluated (`boolSorts`).
- The query may assume what a constraint of the input, after its steps, is
  lowered to, as that holds where the constraints do.

### The rewrites that the relation allows

- **Inlined calls.** A call of a function of the input may be lowered to its
  body, where its parameters are its arguments, variables or integers
  (`Lowers.inline`).
- **Applications of lambdas.** The application of a lambda, or of a call of a
  function without parameters whose body is a lambda, is lowered to the body
  of the lambda, where its parameters are the arguments and the variables that
  it captures are what they are lowered to (`Lowers.beta`, `Lowers.betaInl`).
- **Bound variables.** The bound variable of a quantifier may be renamed.
- **Conditionals.** A constraint that holds through a conditional is lowered to
  the conditional of what its branches are lowered to. A conditional whose else
  branch is `true` and whose then branch is a conjunction, a disjunction, a
  negation or a literal is lowered to the disjunction of the negation of its
  condition and of its then branch (`Lowers.iteOr`), as Inox lowers the
  invariants of recursive datatypes.
- **Conjunctions.** A conjunction is lowered to one whose conjuncts are those
  that it holds through (`conjs`, `alignBy`).
- **Lets.** A let whose variable its body doesn't mention is lowered to the
  conjunction of the equality of what its value is lowered to with itself,
  which holds where the value is an integer or a primitive value, and of what
  its body is lowered to.
- **Negations.** Negations of comparisons and conjunctions are lowered to the
  opposite comparisons and to disjunctions, and implications to disjunctions.

### Datatypes

- **Constructions under invariants.** A construction of a sort with an
  invariant is lowered to the assumption of the invariant of its arguments
  (`instInv`), where the body of the invariant doesn't depend on the fuel or
  the types.
- **Variables.** A variable of a sort whose constructors are all lowered, and
  whose fields are integers and values of such sorts, is of the kind of the
  values of the sort (`Link.dataSorts`, `has_data_of_ofTy`), so that its
  selections are lowered.
- **Equality.** The equality of two values is lowered to the equality of what
  they are lowered to where their kind keeps equality (`Lowers.eqKept`,
  `eqLK`): primitive values, function values, the values of the datatypes of
  `Link.eqList`, whose fields are integers, booleans, other primitive values or
  values of these datatypes and whose sorts have no equality of their own, and
  sets, maps and tuples of such kinds.
- **Parameters of quantifiers.** A parameter of a datatype of the input is the
  value that the value of the query is lowered from (`upV`), which Inox gives
  the type of the parameter where Logos gives the value its type, as the fields
  of the datatype of Logos are of the types of those of the input, refinements
  included (`up_typed`). Where no variable or construction of the input gives
  an instance of the parameter's sort, such as `List[{y > 0}]`, its datatype
  is matched with that of the parameter of the same name of the quantifier of
  the query (`qSortPair`), even where constructions of the constraints give an
  instance of integers too, as `g(Cons(2, Nil()))` beside a quantifier over
  `List[{x: {y: Int | y != 0} | x != 0}]`: the constructions don't depend on
  the refinements of the type arguments.
- **Type parameters.** The datatype of the input may have type parameters, of
  type arguments of integers, Booleans, their refinements and such datatypes
  (`askedTys`): the fields are then checked in an environment of the type
  arguments, in which they resolve to the fields where the type parameters are
  the type arguments (`resolve_inst`).
- **Refined fields.** The program that the input is lowered to refines the
  fields of Logos as the input refines the fields that they are lowered from
  (`Link.refinements`, `linkProgram`), and compares functions as the input does
  (`InputRead.funEq`). So the theorem on the terms that it takes is
  that for values of the variables of the query of their
  types in that program, which the values that the input's are lowered to are
  (`lower_typed`, where a refinement of a field may come from the type
  arguments, `refPos`, `typedCheck`). A refinement of a field is one of
  any type, or of a refinement of one, such as `{x: {y: Int | y != 0} | p(x)}`,
  by a predicate on the value alone (`PureExpr`): arithmetic, comparisons,
  negations, implications, assumptions, and equalities of which a side
  evaluates to no structured value (`scalarOut`), so that every program
  compares them alike (`value_eq_scalar`). Such a predicate has the same value
  at a value of the input and at what it is lowered to, whatever the type: they
  are the same primitive value, or it can use neither (`Alike`,
  `eval_pure_alike`).
  The field of Logos is refined by the conjunction of the predicates of the
  chain, renamed to the outer variable (`chainPred`, `chainPure`), with the
  assumptions of the predicate as conjunctions (`normTop`, as an assumption
  holds where both its condition and its body do): a value of the chain
  satisfies it (`has_type_chain`, `refPos`), and a value of Logos that
  satisfies it is of the chain (`up_field`, `fieldPair`), so the values of
  Logos stand for those of the input in both ways.
  A predicate of the chain may also be the call of a function of the input of
  one parameter at the value, such as `{x: Int | pre(x)}`: its body is inlined
  at the value, calls of such functions in it in turn, a few deep (`inlCall`,
  `inlPred`), down to a predicate on the value alone. A call evaluates to what
  the inlined body does, in the program of the input's functions, at one more
  unit of fuel (`eval_of_inlCall`), and the inlined body evaluates alike in any
  program (`eval_inlCall_of`), so the checks take the inlined predicates.
  The clauses of the reached facts that refined integer fields give
  (`fieldRefClause`) take their predicates of comparisons, negations, sums,
  differences, products, equalities and implications (`pIntKind`, `trP`).
- **Invariants of fields.** A field of a sort without type parameters whose
  invariant is lowered to a function of Logos that is total in the equations
  of the certificate (`totalFns`), of a parameter of a kind that the values of
  the sort are of (`invKind`: that of the sort's datatype, or any kind) and a
  result of a primitive kind, is refined by the call of that function (`invLowFn`,
  `Link.iv`, `Link.refinements`). The lowering of a value of the input is of
  that refinement (`lower_fields`, `InvLow`): the invariant holds of the field
  in the semantics, the call of the function it is lowered to gives the same
  Boolean in the evaluator of the proofs (`lowers_eval0`), and the call of a
  total function gives the same value with or without the functions of the
  graph (`total_call`), so the semantics gives it too (`invLow_sound`).
- **Type arguments of values.** A value of such a datatype holds its type
  arguments without their refinements, as Inox's evaluator builds it, so the
  values of `List[{y > 0}]` and of `List[Int]` are of the same type arguments
  (`OfTy.adt`). The kinds of the constructors are those of their fields at the
  type arguments of the instance that is matched (`Link.instTargs`,
  `Link.instFields`), so that the parameters of function values may be of such
  instances (`plainSort`, `plainField`), and a variable of a refined instance
  is of the kind of the values of its sort (`PlainFieldE`, `erase_erase`).
- **Several instances of a datatype.** A query has one datatype for each
  instance of a sort of the input, such as `List[Int]` and `List[Boolean]`. The
  link names these instances by the type arguments without their refinements
  (`Link.insts`, `Link.nm`), and matches each constructor at each instance with
  a constructor of Logos (`Link.κ`). The lowering of a constructor and the
  kinds of its fields are those at the type arguments that the value holds
  (`CMap`, `LSig.ctors`, `LSig.kinds`), so that a value determines its instance
  (`LSig.dtargs`). A constructor of Logos is that of one constructor of the
  input, so testers and equalities of the lowered values are those of the
  values (`Ctors.ctorInj`).

### Bit-vectors

A variable of a signed bit-vector is lowered to the signed view of the unsigned
variable of Logos, and one of an unsigned bit-vector to the variable of Logos.

- **Operations that don't depend on the signedness** (`BvBin`, `BvUn`: the
  bitwise ones, the shifts, the sums, the differences, the products and the
  negations) are lowered as themselves on unsigned operands (`Lowers.bin`,
  `Lowers.un`, which also cover the casts), and on signed ones to the signed
  view of the operation on their unsigned views (`Lowers.binSigned`,
  `Lowers.unSigned`).
- **Conditionals** of signed bit-vectors are lowered to the signed view of the
  conditional of their unsigned views (`Lowers.pullIte`).
- **Operations that depend on it.** The division, the remainder and the modulo
  of signed bit-vectors and the extension of a signed one, which Logos reads as
  the operation on signed views turned unsigned, are lowered to the signed view
  of that (`Lowers.resign`, `signedOut`).
- **Narrowing.** The narrowing of a signed bit-vector whose width the form of
  what it is lowered to shows (`widthE`) is lowered to the signed view of the
  narrowing of the unsigned one (`Lowers.narrowSigned`, `twos_low`).
- **Widths.** A variable of a bit-vector has the kind of its signedness and its
  width (`LK.bv`, `varKindOfTy`), whose values are bit-vectors of the width
  whose bits are below `2 ^ w`, as Inox types them. Literals of these bits, and
  the operations of `BvBin` and `BvUn` on operands of a width, keep it
  (`Lowers.bvLitW`, `Lowers.binW`, `Lowers.binSignedW`, `Lowers.unW`,
  `Lowers.unSignedW`, `bin_bits`, `un_bits`). `bvKindOf` gives the check the
  widths of operands.
- **Neutral elements.** Logos reads `bvadd`, `bvmul`, `bvand`, `bvor` and
  `bvxor` with a trailing neutral element of the width of their operands, as it
  reads `+` with a trailing `0`: a bit-vector of a width is the operation on it
  and the neutral element (`Lowers.neutral`, `Lowers.neutralSigned`,
  `BvBin.unit`, `unit_bits`), which holds because its bits are below `2 ^ w`.
- **At a known width.** The narrowing of a signed bit-vector of a known width
  is lowered to the signed view of the narrowing of the unsigned one
  (`Lowers.narrowSignedW`), and a conditional of signed bit-vectors of a width
  to the signed view of the conditional of their unsigned views at that kind.
- **Conversions with integers.** `BVToInt` is lowered to the `BVToInt` of what
  its operand is lowered to, the same bit-vector (`Lowers.bv2int`), and
  `IntToBV` to the `IntToBV` of what its integer is lowered to, or for a signed
  one to the signed view of the unsigned one, which has the same bits
  (`Lowers.int2bv`, `Lowers.int2bvSigned`).

A parameter or a result of a function that is a signed bit-vector has the kind
of its unsigned bits (`LK.sbv`), which Logos has: in the body the parameter is
the signed view of its unsigned bits (`paramEntry`), an argument and the body
are lowered to the unsigned bits of the signed view of what they are lowered to
(`Lowers.sbvOf`, `funBodyCheck`), and a call to the signed view of the call
(`Lowers.ofSbv`).

### Characters and the unit type

A variable of characters is lowered to a variable of bit-vectors of 16 bits,
and one of the unit type to a variable of the empty tuple (`LK.char`,
`LK.unit`, `convEq`, `lowerV`). A literal of a character is lowered to the
literal of its code (`Lowers.charLit`), and an equality of characters or of
values of the unit type to the equality of what they are lowered to
(`Lowers.eqKept`), which holds as the lowering of these values is
injective. Their values are those that Inox types (`OfTy.char`, `OfTy.unit`).
The functions of characters and of the unit type have parameters and results
of these kinds, and the uninterpreted ones stay out of reach.

### Floating-point numbers and rounding modes

A variable of a floating-point type `FPType e s` is lowered to a variable of the
unsigned bit-vectors of its `e + s` bits, and one of rounding modes to a
variable of bit-vectors of 3 bits, the code of its mode (`LK.fp`, `LK.rm`,
`rmCode`, `convEq`, `lowerV`), as the abstraction of what Logos doesn't read
makes their sorts (`Inox/Opaque.lean`). Their values are those that Inox types
(`OfTy.fp`, `OfTy.rm`). The literals and operations on them are lowered to
calls of free functions of the query that stand for the operations of
SMT-LIB (`Lowers.fpLit`, `Lowers.fpBin`, `Lowers.fpCast` and the like, see
[coverage.md](coverage.md)).

### Strings

A variable of strings is a primitive variable, of the strings that Inox types
(`OfTy.str`), and the literals of strings, `StringConcat`, `StringLength` and
`SubString` are lowered to themselves over what their operands are lowered to
(`Lowers.strLit`, `Lowers.strConcat`, `Lowers.strLen`, `Lowers.substr`), a
concatenation also to that of its first operand with the list of its second
and the empty string, as Logos reads `str.++` (`Lowers.concatNil`); the
encoders leave them as they are (`Encodes.strLit` and the like).

### Tuples

- **Values.** A value of a type of tuples is a tuple of values of the types of
  its components (`OfTy.tuple`), of any kind (`kindOfTy`).
- **Variables.** A variable of a type of tuples is lowered to a variable of the
  query of the type of tuples of what its components are lowered to: types that
  `fieldTyOk` lowers, or tuples of these (`tupTyOk`), where the query has a
  datatype for these tuples. Its value is the tuple of the values of its
  components (`lowerV`, `lower_tup`, `lower_tup_typed`).
- **Kinds.** Where its components are integers, Booleans, reals, values of the
  sorts of `dataKind` or tuples of these (`compKind`), it is of the kind of the
  tuple of their kinds (`Link.ctxD`, `comp_has_vk`); its other types of tuples
  are of any kind. The parameters and the results of the functions of the input
  of such types of tuples have these kinds too (`tupSortKinds`).
- **Selections of constructed tuples.** The selection of a component of a tuple
  that is constructed is lowered to the component (`Lowers.tupleSel`).
- **Tuples of any values.** A tuple of components of kinds that relate them as
  any values is lowered to the tuple of what they are lowered to, as any value,
  and the selection of a component of such a tuple to the selection of the
  component (`Lowers.tupAny`, `Lowers.tupSel`): these are the tuples
  of the reading of the script with tuples.
- **Tuples of kinds.** A tuple is lowered to a tuple of the kinds of its
  components where what its components are lowered to are of these kinds
  (`Lowers.tupleCons`), a tuple of kinds that relate their values as any values
  is of any value (`Sub`), and the selection of a component of a tuple of the
  kinds `ks` is the selection of that component of what the tuple is lowered
  to, of the kind of the component (`Lowers.tupSelK`, `nth_vks`).

### Collections and datatypes that hold function values

- **Kinds along the type.** A variable of a type of sets, maps, tuples or
  datatypes with function values inside, at any depth, is lowered along its type
  (`lowA`), with the code of each function value at the dispatcher of its type
  (`Link.fk`, `Link.fnK`). The datatypes are those whose fields have such kinds
  (`Link.kf`, `Link.kfOkAt`): their values are of the kinds (`kA_hasH`), related
  to what they are lowered to (`fnK_vk`), and typed by the program of Logos,
  invariants included (`lowA_typed`).
- **Function values that the query never applies.** A type of function values that
  occurs only inside sets, maps, tuples or datatypes has no dispatcher in the query.
  The link gives such a type a name of its own (`heldCodeGraphs`), at which its
  values have codes like those of the others.
- **One code.** Each function value has one code at a dispatcher where the query
  quantifies over no function values of its type (`oneCode_link`, `Link.oneK`). A value of these kinds is
  then lowered to values of one normal form (`vk_canon`), so an equality of the
  query with the empty set or map says that the value of the input is empty. The
  values of the variables of the input are lowered to the codes of the function
  values themselves, of which each has one whatever the query quantifies over
  (`ownCT`, `oneCode_own`), so the set or the map of a variable may be unfolded
  there too (`ctxLow`, `OwnEnv`).
- **Elements and entries.** The query names an element, or an entry, of an
  unfolded set or map, and the rest. The input gets variables for these
  (`InputRead.addParts`), of elements of any type, function values included. The
  equations of the query that define them are checked by lowering those of the
  input (`partEqs`, `partLow`) and hold by `set_parts_query` and
  `map_parts_query`. Where only the facts split a set, and the witness that two
  functions differ is about an element that they take out, the query assumes the
  split of `true` (`assumeSplit`), so that it names the element and the rest.
- **Tuples named by a datatype.** Logos reads a tuple as the construction of a
  datatype, whose constructor `Link.td` gives. The components of a tuple with
  function values are lowered along their types there too (`Link.ctxF`,
  `Link.tdFnOk`).
- **Arguments.** The datatypes of `Link.kf` are arguments of function values, at
  the kind of their type (`Link.argN`). Those of `Link.classOk` have values of one
  class where they are lowered to one value. The datatype of the encoder for bags
  has an equality of its own, so its values, and those of the datatypes with such
  fields, aren't of `classOk`: `Link.classOkT` takes them where equal lowerings mean
  equal values (`toldB`), next to fields that hold functions
  ([`ClassTold.lean`](../Inox/Joined/ClassTold.lean),
  [`ToldClasses.lean`](../Inox/Joined/ToldClasses.lean)).
- **Typing symbols.** A typing symbol of such a type is read with the kind of the
  type, where the sort that its values are lowered to has no refined fields
  (`plainSym`).

### Variables of function values

- **Codes and applications.** A variable of function values of integers and
  values of datatypes to integers or booleans is lowered to an integer, its
  code, and its applications to calls of the function of Logos of its type with
  the code and the arguments (`Lowers.app`), which no equation defines. The
  theorem on the query is that of the graph whose function of
  the code of a variable is the application of its value to the values of the
  input that are lowered to the arguments (`appGraph`), which are unique where
  distinct constructors are lowered to distinct ones, as values
  of the datatypes of Logos that are the same SMT values are
  (`trV_inj_plain`).
- **The codes are those of classes.** The code of a function value at a type is
  that of its class there (`chainCodeT`): the function values that a chain of
  steps joins, where each step relates two values both ways by the relation of
  the values at the type (`TR`, `CSame`), of any type. Function values of one
  class have results of one class at arguments of one class (`csame_apply`),
  so that a code determines the results of the applications
  ([`ChainCodes.lean`](../Inox/Joined/ChainCodes.lean)).
- **Extensional equalities.** Where the program compares functions by their
  values, two function values are extensionally equal exactly when they have the
  same code (`ext_iff_csame`, [`ExtTy.lean`](../Inox/Joined/ExtTy.lean)), so an
  extensional equality is lowered to the equality of the codes. The type is one
  of functions, curried ones included, whose parameters are of types that Inox
  types by the shapes of the values (`toldTy`,
  [`ExtTypes.lean`](../Inox/Joined/ExtTypes.lean),
  [`ExtFo.lean`](../Inox/Joined/ExtFo.lean)): the primitive types, type
  parameters, tuples, sets, maps, and datatypes without invariants, equalities
  of their own or refined fields, and, where functions are partial, functions
  between such types. The results are of first-order types, or tuples and
  datatypes without equalities of their own that hold functions (`extTo`). A
  datatype may hold itself, and come back to itself through the result of
  a function, as a stream `Stream(head: Int, tail: Unit => Stream)` does. Equal
  values of such a type have the same results however far they are
  unrolled (`SameRes`, the greatest relation that a step keeps), so that their
  codes are equal (`csame_of_ext`). The definition of `ext-equal` alone doesn't
  determine whether two such values without an end that nothing tells apart are equal. The proofs take
  an oracle whose answers to extensional equalities are the greatest ones that
  the definition gives (`Oracle.ExtCoherent`,
  [`ExtCoherent.lean`](../Inox/ExtCoherent.lean)), which every sound oracle has a
  variant of, with the same determined answers. There, values of one code are equal
  (`ext_of_csame`, by `ext_coind`), so a solution whose constraints hold can use differences of
  such values too. The link checks the direction that it needs of each equality, at
  functions (`extDir`) and at the tuples, sets and datatypes that hold them
  (`xk_low`): an equality that doesn't hold needs only parameters of types whose
  values, as Inox types them, the classes speak of (`extIn`).
- **Fields of function values.** A field of function values of a datatype is
  lowered to a field of integers, the codes of its values (`lowerV`,
  `fieldsMatch`), and the applications of its selections to calls of the
  function of Logos of its type (`Link.fieldKind`). A variable of such a
  datatype is one whose function values in fields are of the types of their
  fields (`FieldFns`, `Link.fnSort`), which the typing of the input gives
  (`fieldFns_vars`) where the types are of `fnFieldOk`. A field of a dependent
  type of function values is lowered alike (`isArrow`), its values being of
  the type without its refinements and dependency (`fnFieldTy`, `plainTy`),
  as the variables of such types are.
- **Where applications have no value.** The function of Logos of the
  applications of function values has no value where the application has none
  (`appFun`), as a function value is typed only where it has a value, so that
  where its calls have values, they are applications of the function value.
- **Refined results.** The results of function values may be refined, by their
  parameters where those are named, as Inox's dependent types of function
  values do: the solutions are of these types (`funTys`), which are lowered
  without their refinements, nor those of their parameters where their results
  aren't function values (`plainTy`).

**Curried variables.** A curried variable of function values of integers and
booleans to function values of integers and booleans to integers or booleans
(`isCurried`) is lowered as the others are, where the results of its
applications are the codes of the function values that they are
(`Link.resCode`), whose applications call the function of Logos that `ψr`
matches with the variable (`rappCheck`). Where the calls of the function of
Logos of the applications of the variable have values, they are applications of
the variable, whose results are function values whose applications, where they
have values, have values of the type of their results, as Inox
types them. Where the function of Logos of the applications of the results is also
that of a variable, as for `p = v(2)`, it is matched with the variable, and the
results of `v` are codes that it applies (`Link.wr`, `resCodes`).

In the reading with the hints for function values, a typed function variable is
lowered to the closure that applies its code through the graph of its type
(`Link.fnT`), and so are the results of its applications that are function
values, and the results of those, to any depth: the graph of a type answers
with the closures that apply the codes of the results through the graph of the
type of the results (`fnRes`, `wrapF`). The dispatchers of the query then apply
the results as they apply any function value, where the types of the query are
those of the graphs down the chain of results (`Link.resFits`). The parameters
of these types may be function values too, of types whose own parameters are,
to any depth (`fnParts1`, `gtCheck`).

**Arguments of the same SMT value.** Two values of Inox may be one SMT value, such as sets that list
their elements in different orders. The call of a function at one of them has a value where the call at
the other does, if the graph answers the function at every value, or if its body only uses operations and
calls of such functions (`respFns_ok`, [`Joined/SameCalls.lean`](../Inox/Joined/SameCalls.lean)). The
functions that apply function values are among them: the graph of the link has a value at some arguments
where it has one at arguments of the same normal forms (`appGraph_same`,
[`Joined/Applications/SameResults.lean`](../Inox/Joined/Applications/SameResults.lean)).

**Quantifiers over datatypes that hold function values or floating-point numbers.** A quantifier may
range over boxes and maps of function values, floating-point numbers and rounding modes. The query guards
its body with the typing symbols of the parameters
([`Joined/ForallTyped.lean`](../Inox/Joined/ForallTyped.lean)), which hold of the codes and bits that a
value of the input is lowered to only. A counterexample of such a quantifier has these typings and is
the lowering of a value of the input, whose fields of function values apply their codes through the graph
of their type. Where the field is of a type parameter that the quantifier takes at a type of functions,
the graph is that of this type.

**Types that mention variables of the input.** The refinements of a type may mention variables, as in
`(! Int :var r :restrict (> r x))` for a variable `x`. The typing symbol of such a type means the type at
the values that the solution gives these variables (`DepGraph`,
[`Joined/Applications/TypingSymbols.lean`](../Inox/Joined/Applications/TypingSymbols.lean)). A term whose
type mentions variables that have no term in the query is known to be of the type without its
refinements (`openRefs_hold`, `bareRefs_hold`). The applications of a function value of a dependent type
are known to be of the typing symbol of its result (`varCalls_ok`,
[`Joined/UnintPred.lean`](../Inox/Joined/UnintPred.lean)).

**Typings that the query may assume of applications.** Where the value of a term of function values
is of its type, the value of each of its applications to arguments of the types of its parameters is
of the type of its results, at any depth and for parameters and results of every type
([`Inox/Joined/AppResults.lean`](../Inox/Joined/AppResults.lean)). `typedAll` follows these
applications, among the calls of the query that have values, from the terms whose types are known: the
variables of the query, the constants that name lambdas (`lamRefs`), the fields of values, the calls
of typing symbols and those of uninterpreted functions. Each term comes with the conditions under
which it has its type: the refinements of the arguments and the equality of the function value with
the one that the query applies. The clauses are the typing symbols, the refinements and the
invariants of these terms (`typedAppsX`, `typedAppsX_hold`).

- A sort whose refinements mention the variable of a parameter is a dependent type (`readPiSort`),
  whose results are of their type at the arguments.
- The predicates of a type may also mention variables of the input: a function value is then of its
  type in the environment of the values of the variables of the input (`tyEnv`, `FunTypedE`).

### Uninterpreted functions

- **Read as variables.** An uninterpreted function of the input without type
  parameters that no definition calls is read as a variable of function values,
  whose calls are its applications (`unintApps`), so that the solutions are of
  all its function values, its interpretations among them. The others are
  called in the program, of any interpretations, one per type instance. So is a
  generic one that the input declares at a second instance, under another name, that
  a definition calls (`calledInst`).
- **Over the sorts of the input.** Inox declares an uninterpreted function
  that mentions an uninterpreted sort with that sort as a type parameter,
  `(declare-fun (par (U!2) (p!1 (U!2) Bool)))`, and calls it as
  `((as p!1 (U!2)) w!0)`. Where the input only mentions it at these type
  parameters themselves (`parUsesOk`), it is read as the uninterpreted function
  of these sorts, without type parameters, of any parameters or none
  (`varUnints`). The sorts of these functions may be sorts that no definition
  declares, read as type parameters (`undeclaredSorts`, `uninterpTy`), the unit
  type, and types that the link doesn't relate to the query, such as bags, sets
  and maps. Bags are related by the encoded input, whose functions take the
  datatype of the encoder. The link doesn't relate the functions of the other
  types to the query, and the certificate check doesn't accept their lowering.
- **Calls without type parameters.** A call of one without type parameters is
  lowered to the application of the code of its interpretation, which a
  function of Logos of no parameters gives (`Lowers.unint`, `unintsCheck`), so
  that its interpretation is a function value of its type without refinements
  (`InputRead.fvTy`).
- **Calls with type arguments.** A function of the input with type parameters
  whose calls have several type arguments is lowered once for each instance
  that the query has a function of Logos for (`Link.fi`, `Link.fkey`). A call
  is lowered to the function of the instance of its type arguments
  (`LSig.funs`, `Link.nameAt`), and the body of each instance is lowered where
  the type parameters have the types of the instance (`Link.θs`,
  `LSig.scope`, `TyOk`), its calls at type arguments of those types (`TysAt`).
  A call of an uninterpreted function with type arguments is lowered to the
  application of the code of its interpretation at the instance of its type
  arguments (`Lowers.unintT`, `LSig.unintsT`), whose interpretations are of
  their types at their type arguments (`tyAt`). Boolean arguments of these
  applications are of the kind of the Booleans (`LK.bool`).
- **Without parameters.** A constant that only definitions call, of any type and at any type arguments,
  is lowered to a function of the query without parameters (`Lowers.uconst`, `Link.uk`, `ukCheck`). The
  graph of the link answers it with the value of the interpretation (`ukGraph`, `uconstsOk_link` in
  [`UnintConstants.lean`](../Inox/Joined/Applications/UnintConstants.lean)). Under partial functions an
  interpretation may have no value, and then the query's constant has none either: no theorem asks that it
  has one, as the certificate check only takes a term to have a value where it shows it.
  A constant of a refined type may also be lowered under the assumption of its refinement at the constant
  (`Lowers.uconstRef`, `uconstRefProp`), which holds as the interpretation is of that type (`ref_held`).
  Under partial functions the refinement has to be a Boolean expression that always evaluates the constant
  (`strictB`), as it needn't end where the constant gets stuck.
- **Calls in lambdas.** The type check of the body of a lambda gives a call of an uninterpreted
  function without type parameters the type that the input declares (`lamGtU`). In a model whose
  interpretations are of the types of their functions, the bodies of the interpretations type check
  too, with instances of the functions that they call, so the closure of the lambda is one of the
  function values that the quantifiers of the semantics range over
  ([`UnintInstances.lean`](../Inox/Joined/UnintInstances.lean), `instsOf_ok`). Lambdas that call
  uninterpreted functions with type arguments are left out, as a model needn't have an
  interpretation at each type argument. Where the classes of function values go by results
  (`ByResults`), the interpretation of an uninterpreted function is itself a function value of its type,
  which is the same as itself as a function (`keptFns_ok`), so its calls keep the classes and have values.
  The same holds of the predicates in the contracts of function types (`tyGtU`,
  [`ContractMono.lean`](../Inox/Joined/ContractMono.lean)).
- **Calls in lambdas under total functions.** Inox types a closure where its applications have values and
  come to no `PropAssume`. The interpretations are of the types of their functions, so their applications
  have values at arguments of the types of the parameters (`sideUnints`, `unintVals`), and come to no
  `PropAssume` either (`unint_safe`, [`SafeUnints.lean`](../Inox/Joined/SafeUnints.lean)). A lambda that
  calls them is then typed as one that calls functions of the input is.
  Where the classes go by results, a function of the input, recursive or not, has a value by its contract at
  arguments that are the same as themselves as functions, function values included, where its parameters are of
  types that the semantics gives exactly to such values (`keepsCalls_ok`,
  [`KeptCalls.lean`](../Inox/Joined/KeptCalls.lean)). Functions with refined parameters aren't covered so:
  their contracts say nothing of the arguments outside of the refinements.
- **Lambdas that apply their parameters, under total functions.** A function that a lambda takes has a value
  at arguments of the types of its parameters, where these hold no functions, as the typings of the closures
  that the oracle admits are determined (`parTF_ok`,
  [`ContractVals.lean`](../Inox/Joined/ContractVals.lean)). So the applications of a lambda that applies
  such parameters have values, also in the lambdas of its body (`typedAs`, `lamRuns`,
  [`LamTyped.lean`](../Inox/Joined/LamTyped.lean)).
- **Data with invariants, under total functions.** A closure is of its type where its results are, and a result of a
  sort with an invariant is so only where the invariant holds of it. Evaluation checks an invariant where it builds the
  data, so the data that it gives satisfies its invariants at any depth (`Ask.checked`,
  [`CheckedInv.lean`](../Inox/Joined/CheckedInv.lean)), and so does what is read from it (`evalData_typed`,
  [`TypedEvalData.lean`](../Inox/Joined/TypedEvalData.lean)). What remains is that the construction has a value, which
  is that the invariant holds of its arguments: `ctorLinB` ([`CtorLin.lean`](../Inox/Joined/CtorLin.lean)) reads the
  comparisons of the invariant as linear forms over the arguments and decides them by what is known there: the tests on
  the path, that multiplicities aren't negative, and the invariants of the values whose fields the arguments read
  (`invTrues`, [`InvFacts.lean`](../Inox/Joined/InvFacts.lean)), so that `P(1 + n(b))` satisfies `0 <= n` where `b` does.
  A function of the input has a value by its contract at arguments that satisfy their invariants (`inputSems`,
  [`ContractSems.lean`](../Inox/Joined/ContractSems.lean)). Invariants that call functions aren't decided so.
- **Calls in refinements of sets and maps.** The predicate of a refinement of a type of sets or
  maps is type checked with the same instances (`collTy`, `InputRead.stepGt`), so that the typing
  symbol of the type decides it at the lowerings where the predicate calls uninterpreted functions
  without type parameters.
- **Calls lowered under their refinement.** A call of an uninterpreted function
  without type parameters whose result is refined, of a dependent type whose
  parameters are of primitive types (`basicTy`), may also be lowered under the
  assumption of the refinement, where its parameters are the lowered arguments and its result is
  the lowered call (`Lowers.unintRef`, `Link.refsOf`), which holds since the
  interpretation is of that type (`ref_holds`). The refinement is lowered with
  the functions whose bodies assume none (`LSig.base`, `Link.rfreeOf`,
  `base_sound`).

### Sets and maps

A set of the input is related to a set of Logos member by member (the kind
`LK.mset`, `Pm`): each of its elements is lowered to one of those of the set of
Logos, and each of these is what one of its elements is lowered to. A map is
related by its lookups (`LK.mmap`). Neither depends on the order of the
entries, so Inox may write the elements of a set in another order than the
input does, and once where the input repeats them. An operation on sets or
maps is then lowered to the same operation on what its operands are lowered to.

- A set that is built of elements, a finite set with more elements added
  (`flat`), is lowered to a set that is built of what each of them is lowered
  to (`Lowers.foldSet`, `flat_eval`, `flat_low`). The semantics builds a set of
  values keeping one of those that it finds equal, which may differ in their
  type arguments (`SetOf`, `insert_all_setOf`, `insert_all_ok`), and such a
  value is lowered to what a value that it is equal to is lowered to
  (`vh_close`), so that the sets are related member by member (`pm_setOf`).
  The check picks, for each element, the first that it is lowered to
  (`foldArm`, `foldOk`, `foldOk_spec`).
- The addition of an element, the union, the intersection, the difference, the
  membership and the inclusion are lowered to the same operations
  (`Lowers.setAdd`, `Lowers.setUnion`, `Lowers.setInter`, `Lowers.setDiff`,
  `Lowers.member`, `Lowers.subset`, `set_insert_pm`, `set_insert_all_pm`,
  `set_filter_pm`, `set_contains_pm`, `subset_pm`).
- The value of a key in a map and the map with the value of a key updated are
  lowered alike (`Lowers.mapApply`, `Lowers.mapUpdated`, `map_get_m`), where the
  lowering keeps the comparison of the keys (`elK`). The merges of maps
  (`Lowers.mapMerge`) are lowered to a function that evaluates to the merge
  (`MergeOk`).
- The kinds of the elements are those whose comparison the lowering keeps
  (`elK`, `clK`): see [lowering.md](lowering.md#kinds-and-values).

**Sets and maps of values of datatypes.**

- A variable of the input of a set or a map of values of a datatype without
  type parameters, of the sort of a variable of the query (`Link.elemData`), is
  of the kind of such sets or maps (`smKind`). Its value of the query is the set
  or the map of what its elements are lowered to (`lowerQ`), whose type is that
  of the datatype of Logos that the link matches with the datatype (`lowTy`,
  `lowData`).
- The values of a datatype at type arguments in such a set or map, such as those
  of a set of `Option[Int]`, are lowered along the types of their fields
  (`richTy`, `Link.kd`), also where the type arguments are refined.

**The readings of parameters and results.** The parameters and the results of
the functions of the input of sets and maps of integers, booleans and values of
datatypes may have the kinds of sets and maps, in place of the kind of any
value, so that the bodies read their members. `readInput` takes whether they
do (`setKinds`, `genData`). The theorems are stated for all the readings, and `certify` tries them all
(`inputReadings`).

A parameter or a result of a function of the input of a refinement has the
kind of its base sort (`peelRefs` in `readInput`), as a parameter or a result
of a type alias of it does: the functions of the program of the semantics have
no types. The body of a function checks the refinements of its result
(`postBody`), but not those of the parts of the result, such as the elements of
a set. That a result is of its type, with these, is what the contract of the
function says (`ContractsHold`), which the theorem assumes. Under
`--assume-checked`, a call of the query of a function of the input at arguments
of the types of the parameters so holds a value of the type of the result
(`contractResults`, [`Joined/AppResults.lean`](../Inox/Joined/AppResults.lean)).
Without it, a call of the query may have a value where that of the input has none.
The converse of the lowering decides this: where the lowering of an expression
has a value, the expression has one, and the first is a lowering of it
(`lowers_back`, [`Lowered/LowersBack.lean`](../Inox/Lowered/LowersBack.lean)). So the
calls of the query that have values are those of calls of the input that have some, whose
results the contracts type (`contractRuns`,
[`Joined/ContractRuns.lean`](../Inox/Joined/ContractRuns.lean)). This holds in inputs that
assume no proposition, as an assumed quantifier may be true where Inox determines no value of it,
and of the functions whose parameters reach neither maps nor function values: the values of Logos are
their normal forms, which drop the entries of maps that no lookup needs.

The width of a bit-vector that a parameter of a function is comes from the
sort of the parameter (`widthOf` reads the sorts of the parameters, with
those of the variables of the input), so that the body of a function reads
the extensions of its parameters.

### Refined variables

A variable of a refinement of an integer, a Boolean, a real or a bit-vector
whose predicate mentions its own variable only is read as a variable of the
base sort, with its refinement as one more constraint of the input,
`(let y x p)` (`refinedVars` in `readInput`). Its values of the refined sort
are those of the base sort where the constraint holds, and the query, which
assumes the refinement of the variable, may assume it as what that constraint
is lowered to.

A variable of a set or a map of refined elements is of its type as it is declared: the
query has the typing of the variable, as a call of the typing symbol of the type or
unfolded at the parts of the value.

A variable of a refinement of a refinement, of a refinement of a datatype
without type arguments, or of a refinement whose predicate has equalities,
connectives, assumptions, conditionals or calls of functions of the input, and
mentions its own variable only (`ownOnly`), is read the same way, with the
conjunction of the constraints of its refinements, innermost first
(`peelRefs`): a value is of the sort where each predicate evaluates to `true`,
which is where the conjunction does. The predicates may also mention the other
variables that the input declares, such as `(! Rat :var r :restrict (not (= r x)))`
for a variable `x`: the constraint reads them as the other constraints do, as
variables of the input, whose values are those of the same solution. The refinement of a parameter of a
quantifier, of a lambda or of a function is read with equalities, connectives,
assumptions, calls, applications and selections too (`Input.readPure`).

A variable of a dependent function sort that `readPiSort` doesn't read, such as
one that takes functions, is read as a variable of the function values of the
base types, as one of a function sort with such refinements is, and a variable
of a dependent tuple as one of the tuples of the base types of its components:
the input is then one of more values, of which a theorem that it has no
solution is the stronger one, and the links don't relate their refinements to
the query.

**The typings of the terms of the query** ([`TypedTerms`](../Inox/TypedTerms)).
A variable of the query that a variable of the input is lowered to holds, in a
solution of the input, the lowering of a value of the type of that variable
(`lower_typed`), so the facts that follow from what this typing says hold.
One generator, `typingClauses`, gives the clauses of any list
of such typed terms (`TRef`), by recursion on their types:

- **The parts of a value** (`partSteps`). The members of a set are of its element
  type, under the membership, or where the set is not empty for the element that
  Logos chooses of it, and a subset of a typed set is typed: a difference, an
  intersection, or the first set of an inclusion that holds (`subsOf`); the values of a map at the keys that the script selects;
  the components of a tuple; those of a dependent tuple with the ones before them
  bound; and the fields of a datatype, under the tester of its constructor. Each
  part comes with the conditions under which it may not be one, so types nest at
  any depth.
- **The type of each part** (`predLeaf`, `invLeaf`, `typingLeaf`). The predicate
  of a refinement holds of it, the invariant of a datatype does, which is a
  predicate too (`holds_call_of_invariant`), and the call of the typing symbol of
  the type is `true`, functions included.
- **The predicates** (`predTr`). Each conjunct is lowered as the constraints of
  the input are, with its quantifiers, its lambdas and its calls of the functions
  of the input, and translated, with the terms in place of its variables
  (`predTr_eval`). A quantifier is kept where the query ranges over the values that
  the input does: its parameters are of types that reach no refined field
  (`plainNames`). A predicate that holds has to evaluate to true in the evaluator
  of the proofs, which it does (`holdsEval_program`), under total and under partial functions.

A constraint of the input may refine a type as well: where the input has
`(forall ((y Int)) (=> (member y x) p))`, the variable `x` is of a set of integers
of `p`, at any depth of sets and for any type of members whose equality is that
of values (`refOf`, `refOf_sound`). Where the functions are partial, the quantifier
says nothing of the instances that get stuck, so `p` has to have a value whatever the
values of its variables (`elemTotal`, by `TotalK`). `typingClauses_sound` is the one theorem: every
clause holds in each model of the definitions of the script where the terms hold
values of their types.

The typings go through the applications of function values too (`appStep`,
[`Joined/AppResults.lean`](../Inox/Joined/AppResults.lean)): where a typed term holds a function
value, and a call of the query that gives a value applies it to terms that hold values of the types
of its parameters, the call holds a value of the type of the result. This is so for the function
values of any type of parameters and results of the link, dependent on the arguments or not, in the
two readings of the query: where it applies their codes, and where a dispatcher applies them. The
checker uses the clauses with these typings (`typedAppsX`), as the calls that give values are known
in the intended models of its steps.

Where a function value isn't of a type, Inox names the arguments at which the type fails, with a
constant that says that it fails (`ArgWit`, [`TypedTerms/Witness.lean`](../Inox/TypedTerms/Witness.lean)).
Nothing else of the query mentions these constants, so its model can take them: a function value of
the erasure of a type that Inox determines isn't of the type has arguments of the types of the
parameters at which the application has no value of the type of the result (`type_witness`), for a
type of any parameters and result, dependent or not (`choose_witnesses`). In this model,

- a function value is of the type, or the constant says that it isn't (`witTyping_hold`);
- the arguments hold values of the types of the parameters where it isn't (`witRefs_hold`);
- an application of the function value to the arguments then has no value of the type of the result:
  one of the conditions of a value of the type is false of it (`appFails_hold`).

`witsOf` ([`Certify/Witnesses.lean`](../Inox/Certify/Witnesses.lean)) finds the arguments that the
steps of a certificate name, of the function values of the variables of the input and of its lambdas
(`lamRefs`).

Sets and maps have such witnesses too (`CollWit`,
[`TypedTerms/CollWitness.lean`](../Inox/TypedTerms/CollWitness.lean)). Where a set isn't of a type of
sets, one of its elements isn't of the type of the elements (`ElemWit`, `choose_elems`), and where a map
isn't of a type of maps, its value at some key isn't of the type of the values (`KeyWit`,
`choose_keys`). The model takes such an element or key for the constant of the query, which nothing
else of the query mentions (`collApart`), and then the set or the map is of the
type, or the element or the value isn't (`collRefs_hold`). `collsOf`
([`Certify/CollWits.lean`](../Inox/Certify/CollWits.lean)) finds them.

A predicate that holds has been evaluated, so the calls that its evaluation goes through have values
(`predCalls_eval`, [`TypedTerms/PredCalls.lean`](../Inox/TypedTerms/PredCalls.lean)), each where the
branch that it is in is taken. Where the result of an uninterpreted function is of the type
`{r > h(x)}`, the function value `h` has a value at `x`. `typedCalls` adds these calls to those that the
intended models know the values of (`valuesOf`).

Where the query applies codes, Inox says with a Boolean function `f` where the applications by a
function `h` fail (`fails!1 g x` for `dynLambda!1 g x`). The link reads `f` as a function whose value the
graph gives: it is false exactly where the graph gives a value for `h` (`Link.nf`, `NoAnswer`), for
any parameters and result. So the intended models know what `f` is of the applications
([`Certify/CodeFails.lean`](../Inox/Certify/CodeFails.lean)):

- a call of `h` that has a value where a condition holds doesn't fail there (`failPair_called`), and an
  application that doesn't fail has a value, of the type of the result (`called_of_failPair`);
- an application of the code of a lambda has the value of the body where it doesn't fail, and fails
  exactly where the body of the lambda does (`lamClauses_ok`), on the condition of `reflB`
  ([rules](rules.md#the-rules-about-lambdas-inoxruleslamrulelean-inoxcertifylambdaslean)).

An application of the code of a lambda has a value where the body does, whether the lambda is one of the
input or a function creates it and returns it. The checker finds the applications of these that have
values (`lamValues`, [`Rules/LamValues.lean`](../Inox/Rules/LamValues.lean)). For the function `h` that
applies codes, it needs only that direction (`LamCode.ValuesOn`), which holds of the lambdas in the
bodies of functions too (`valuesOn_of_failsIn`,
[`Certify/CodeFails.lean`](../Inox/Certify/CodeFails.lean)).

The certificate may say nothing of the failures at an argument that the model chooses, such as one at which two functions
differ. The clauses then speak of the applications to it that the certificate has (`choiceFails`).

Where Inox compares two functions that differ, it also asks whether they agree at the witness, with a
Boolean constant that no other clause mentions: `d` in `d = (h x w = h y w)`. The reader makes it a
definition of `d` (`probeConst`, [`Terms.lean`](../Inox/Terms.lean)), as `d` can have any value.

Where the functions are partial, a quantifier skips the instances that get stuck. So an instance of
a quantifier of the query, at any terms that hold values of the types of its variables, holds or its
body fails there (`eval_allsInst_or_fails`,
[`Reached/CondAlls.lean`](../Inox/Reached/CondAlls.lean)). The term of the failure of the body
(`failT`) has the functions above for the applications of codes, the failures of the bodies of the
functions that the body calls, and none for the functions that have a value everywhere (`totalFns`),
such as the typings that guard a bounded quantifier (`codeFailTab`). The instances may apply function values that the
query itself doesn't (`codeHeads`).

Under `--assume-checked` (`R.total`), a function value has a result at any arguments of the types
of its parameters, and an uninterpreted function is one that applies a function value. So a call
of the query that applies a typed function value to typed arguments gives a value, though no step
of the certificate says so (`totalApps`, `inv_totalApps`,
[`Joined/TotalCalls.lean`](../Inox/Joined/TotalCalls.lean)).

With or without `--assume-checked`, the checker doesn't need a step for
a call of a definition either: it gives a value where the applications and calls of its body do, where the
assumptions of the body hold, and where the refinement of its result does (`defConds`,
[`Joined/BodyVal.lean`](../Inox/Joined/BodyVal.lean)). The conditions follow the paths of the body,
so that a branch only counts where it is taken. A predicate `assume(a != 0); true` so has its value
at each `a` other than 0, whether a step reaches the call or not. Both are repeated, as the arguments of a call may be
typed by the result of another, and the checker takes the equations of the definitions at the calls
found as clauses (`totalK`, `defClauses`,
[`Joined/TotalRules.lean`](../Inox/Joined/TotalRules.lean)), also for the names that the steps give to
these bodies (`viaClauses`). It starts from the calls that the intended model answers at any
arguments: those of the typing symbols, and the codes of the uninterpreted functions (`modelCalls`).
A body with an expression that `valC`
has no case for, such as a division or a selection of a field, gets no such calls.

A function value that equals another one has its results in the types of that one too: where the
query says that `x` equals the first component of a tuple, `x` has the contract of the type of this
component (`sameFns`, `sameFns_hold`, [`Certify/Rules.lean`](../Inox/Certify/Rules.lean)).

Whether an argument meets a contract is often a matter of arithmetic that no step of the certificate
does, such as that `y + 1 > 0` where `y > 0`. The checker takes clauses that say which comparisons
of the certificate can't hold together (`linearClauses`, `linearClauses_hold`,
[`Certify/Comparisons.lean`](../Inox/Certify/Comparisons.lean)). They are of up to two comparisons of
integers or bit-vectors, or three where there are few comparisons, whose sum is false.

Inox makes an operation in the body of a quantifier the application of a lambda of its own. This
operation may be an argument of another application, as `(g 1)` is in `(f (g 1))` (`opInArgs`,
[`Steps/OpLams.lean`](../Inox/Steps/OpLams.lean)).

Predicates of strings, bit-vectors, reals and rounding modes, and those that call uninterpreted
functions, themselves or through definitions, have a Boolean value where their expressions have values of
their types (`boolT`, `boolT_ok`, [`Joined/TotalPred.lean`](../Inox/Joined/TotalPred.lean)). A
predicate may also apply the function values of the variables, and those that calls and applications
return, as in `f(x)(y)`, since Inox types them (`typeH`), and pass them and lambdas to functions. Their
arguments may also be closed expressions of literals, tuples and constructors, at types with refinements and
of sorts with invariants, as the empty bag is: the predicates of these have a Boolean value (`boolRec`), and
evaluate to true (`closedOf`, `closedOf_ok`). A term is then of a refinement by such a predicate unless the negation of the predicate is true of the term
(`boolNeg`, [`TypedTerms/Build.lean`](../Inox/TypedTerms/Build.lean)). The checker takes the clauses
that say so (`typsX`, `typsX_hold`,
[`Joined/UnintPred.lean`](../Inox/Joined/UnintPred.lean)), where the predicates of the components of tuples
may also have the values that the applications of the query give (`typAlts`): with them it knows the terms that are in the
domain of a quantifier over such a refinement, and has the instances at them. The same conditions
type the arguments of uninterpreted functions and of function values (`appBuild`,
[`Joined/AppResults.lean`](../Inox/Joined/AppResults.lean)), along with the typings that the
typing symbols of the query give (`knownRefs`): of the terms of the types without functions (`symRefs`),
and of the tuples, sets and maps that hold function values, where the term is known to hold a value of
the type without refinements (`deepRefs`,
[`Joined/DeepRefs.lean`](../Inox/Joined/DeepRefs.lean)).

The constant maps of the query are calls of a function that the checker declares, as Logos doesn't
read them, and the steps of a proof that select from one are steps that it trusts. The equations of
these selections with the values of the maps hold where the graph answers the calls with the constant
maps, and the checker takes them as clauses (`constSelects`,
[`Joined/ConstSelect.lean`](../Inox/Joined/ConstSelect.lean)). Where the value of the map may not be one of
Inox, as for some maps of reals and of function values, the clause has the condition of `valT_ok`.

The values that `admissible` admits at a type are exactly the values of type-checked closures at
the type without refinements (`admissible_iff_tcv`,
[`Joined/AdmissibleIff.lean`](../Inox/Joined/AdmissibleIff.lean)), at every type and whatever the
closures capture. The values of an unbound type parameter carry the parameter (`GenericV`), so a
closure may capture them, as `(y: T) => x == y` does.

A typing of a function value at its type without refinements holds of the closures of the lambdas of
the query too (`Link.clTyped`). Where functions are partial, Inox gives every value of type-checked
closures its type without refinements (`typed_of_tcv`,
[`Joined/LamHasType.lean`](../Inox/Joined/LamHasType.lean)), if the type is of `typedTy`: function
values may take function values at any depth, and return function values, and tuples and maps of
them. Their parameters and results may also be datatypes without functions, at type parameters of the
input too, sets of values that equality compares as values (`keyTy`, those of type parameters among
them), and maps with such keys. Datatypes and maps that hold function values are left out inside
function types, and so are bags. Where functions are total, a closure has a type only if its applications
terminate. Those of a lambda of integers and Booleans do where the checker finds a value for its body at
any arguments (`typed_lam`, [`Joined/LamTyped.lean`](../Inox/Joined/LamTyped.lean)), so the variables
of the query that name such lambdas have their types too (`valLamRefs`,
[`Certify/LamRefs.lean`](../Inox/Certify/LamRefs.lean)). What the constraints say can be why a body
always has a value, as that of `y => 1 + y / c` does where `c > 0`: the semantics types the value of such a
lambda in each solution of the constraints, and the variable of the query that names it is the code of
this value (`inLamTy` of [`Joined/InputLams.lean`](../Inox/Joined/InputLams.lean), `inLamRefs` of
[`Certify/Witnesses.lean`](../Inox/Certify/Witnesses.lean)). The bodies of lambdas may return the function
values of calls and of captured function values, apply them, and pass them and lambdas to functions
(`typedHead`, `lamHead`,
[`Joined/TypedHeads.lean`](../Inox/Joined/TypedHeads.lean)). Where the classes go by results, the function
values of the query are of these classes, so those of a type that the semantics gives exactly to such
values (`ResTold`) have it whatever the bodies of the lambdas are, and so do the function values that
lambdas capture (`codeTyped_ok`). The function values that other function values return have their type there where the ones
that return them do, applied to arguments of their parameters' types (`apply_has_type_tw`): the
graphs whose function values are typed are the largest set of graphs that this holds of
(`Link.typedGs`), so that function values may return and take each other's.

A function value whose applications have values is of a type whose typings are all determined, unless
some arguments show that it isn't (`has_type_of_open_fn`,
[`Joined/DecidedTypes.lean`](../Inox/Joined/DecidedTypes.lean)). So the constant that a certificate
introduces to say that a lambda fails its type also types the lambda where it is false (`fnRefs`),
and the typing symbol of a type of function values gives the typing of the codes that it holds of where it
holds of no others (`BuildSig.fnSym`).

The converse, that a term is of a type, comes from the same types
(`altsClauses`, [`TypedTerms/Build.lean`](../Inox/TypedTerms/Build.lean)): the
call of a typing symbol at a term holds where the predicates of the type hold of
its parts (`altsClauses_sound`), in programs of partial functions too, as the
predicates are among those that evaluate to a Boolean (`negs`). The conditions on literals are evaluated
(`groundVal`, [`TypedTerms/Literals.lean`](../Inox/TypedTerms/Literals.lean)), as
no assumption of the certificate says that `(> 1 0)`: the clause for `1` at the
positive integers is `(typing.T 1)`. A value without parts is of its type where it is of the range of
the type (`leafAlts_ok`, [`TypedTerms/Leaves.lean`](../Inox/TypedTerms/Leaves.lean)): the bits of a
floating-point number are not those of a NaN other than that of the semantics, and those of a rounding
mode are at most `4`.
A typing symbol gives the typing of its term at the kind of the lowerings that the query reads there
(`symKind`, [`TypedTerms/Symbols.lean`](../Inox/TypedTerms/Symbols.lean)): that of any value where the
SMT values tell the lowerings apart, and else the kind of the symbol. This one it gives for the scalars that
the query reads as their codes or their bits (`codeTy`), for sets and maps of scalars, and for tuples
and dependent pairs of these, component by component (`collTy`, `collPs`).
A set of elements of any type is of a type of sets
where it is empty, or where the element that Logos chooses of it
is of the type of the elements and the others are a typed set, and a set of one element and a union
are where their parts are (`setAlts`, `setElems_typed`,
[`TypedTerms/SetParts.lean`](../Inox/TypedTerms/SetParts.lean)). The semantics asks that the
elements without functions are distinct, which it finds by their normal forms (`eqC2_typed`,
[`TypedTerms/Compared.lean`](../Inox/TypedTerms/Compared.lean)): elements whose type reaches a bag,
or a datatype with an equality of its own, have no such clauses, and bags and function values
are elements only where typing symbols hold of them.
A map is of a type of maps where its parts are (`mapAlts`, `mapIs_typed`,
[`TypedTerms/MapParts.lean`](../Inox/TypedTerms/MapParts.lean)): a constant map where its value is,
and an updated map where the key, the value and the map are, this one by its own parts or by a typing
symbol. The keys of an updated map are of types that reach no function (`foV_typed`), and of kinds whose
equality the lowering keeps (`KeyOk`), as an update takes the place of the entry of an equal key; those of
a constant map are of any type (`constMap_typed`), as it has none. A map that is neither constant nor
updated is typed only by a typing symbol.
The typing reads the value of the term, which has to be one of Inox: a real of a model needs not be a
fraction, nor an integer the code of a function value. Every value of a sort that reaches no real nor
function is one (`atTy_of_invTy`, [`TypedTerms/Values.lean`](../Inox/TypedTerms/Values.lean)). The others are
known of the variables of the query, of its calls where they have values (`valuesOf`), and of the terms made
of such terms by the operations that take values of Inox to values of Inox (`valT_ok`): the arithmetic of
reals, but for a division by zero, the constructors and the selectors, but for those of another constructor,
the operations of sets and maps, and conditionals. Where this depends on a condition, the clause has it.
The predicate of a refinement and the types that depend on a value read the value of the term, which has
to be that of a lowering of the type of the term in the query. A typing symbol says that there is one
(`symTy_ok`, [`TypedTerms/SymTypes.lean`](../Inox/TypedTerms/SymTypes.lean)) at the primitive types, at
the types that are lowered to datatypes of the query (`Link.upTy`), and at refinements, tuples and sets of
such types. It doesn't at the types of maps, nor at refinements of sets, whose values may have
elements that no value of the query has.

Where `valT_ok` says nothing of a term, a clause for it needs one of the typings that the checker knows
already, as those of the results of calls (`knownAlts`, `atAlts`).

A type of function values over integers and Booleans may refine its parameters and its result, as
`(x: {x | x > 0}) => {r | r > x}` does. A function value of the type without refinements is of it unless,
for one of the refinements of the result, the refinement is false at some arguments of which those of
the parameters hold (`refinedNegs_ok`,
[`TypedTerms/FnForalls.lean`](../Inox/TypedTerms/FnForalls.lean)).

### Quantifiers over propositions

The body of a quantifier may be a proposition: the membership of a function value in a set, an equality
of sets of function values, or another quantifier. The query has such a quantifier as an assumption
under the guards of its parameters, and its body is lowered as the propositions outside of quantifiers
are (`plowIn`), in the context of the parameters, within 5 quantifiers of each other (`quantProp`,
`lowerForallP_sound`, [`Joined/ForallProps.lean`](../Inox/Joined/ForallProps.lean)). A proposition never
gets stuck, so the quantifier skips none of its instances.

Where the query states the body as a proposition too (`plowQIn`), its quantifiers are lowered at either truth: one whose body
is an expression or a proposition that lowers as it is written (`lowersCheck`) has the same truth in the query (`lowers_truth`),
at any depth and whether or not functions are total, and the others are lowered where they hold as above, and where they fail
by `lowerForallN`.

### Quantifiers that are false

A constraint that is the negation of a quantifier over integers and booleans is
lowered to the negation of what its body is lowered to, where variables of the
query witness its parameters (`falseCheck`), whose values are values of the
parameters that make its body false (`witness`, `false_sound`). An implication
from `true`, as Inox lowers the body at the skolems, is false where its
conclusion is.

- **Negated calls.** The negation of a call of a function without type
  arguments is lowered as the negation of its body is, where its parameters are
  its arguments, and the variables of the query witness the parameters of the
  quantifiers of the body at the values of the arguments (`witsC`, `argVals`,
  `witKeysC`).
- **Refined parameters.** A parameter of a refinement of these types is
  witnessed the same way, and where it is the only parameter, the quantifier
  may be lowered to `(=> τ b)`, as Inox lowers it to its instance at a skolem,
  where `τ` is what the refinement is lowered to at the witness, which holds
  since the witness is of the parameter's type, and `b` what its body is
  lowered to, which is false.
- **Tuples and dependent pairs.** A parameter of a tuple of integers and
  booleans, or of a dependent pair of these, is witnessed by a variable of the
  query of the tuple (`witKindT`, `witTupOk`). A quantifier over a dependent
  pair may be lowered to `(=> τ b)` too, where `τ` is what the refinement of
  its first component, or that of its second one where the first is its first
  selection, or the conjunction of both, is lowered to (`sigGuardOk`,
  `sigGuard_sound`).
- **Bodies that are conjunctions.** Where the body of such a quantifier is a
  conjunction, Inox makes a quantifier of each conjunct, whose counterexample
  has a skolem of its own. The quantifier is lowered to the conjunction of what
  its conjuncts are lowered to, each at the variable of the query that
  witnesses the parameter there (`splitCheck`, `split_sound`). All these
  variables are of the value of the one witness of the quantifier (`more`), at
  which each conjunct has the value of what it is lowered to, so that the
  conjunction is false as the body is.
- **Failures.** In programs of partial functions, Inox lowers the instance of
  the body to a disjunction of what the body is lowered to and of where it
  fails: where its assumptions don't hold, or where an application of a function
  value has no value, under the conditions of its path. The body has a value at
  the witness, so its assumptions hold there (`heldAssumes`), and what it is
  lowered to has a value, and so has every application that this evaluates
  (`evaluates_ok`,
  [`Lowered/Evaluated.lean`](../Inox/Lowered/Evaluated.lean)). The other
  disjuncts are then false (`noFail`, `noFail_false`). Where the query reads
  function values as such, the functions that say where applications fail
  aren't evaluated, and the disjuncts that call them don't hold in the reading
  of the query that answers these calls by `Fails` (`QF.called`): the check
  takes them there (`noFailQ`, `noFailQ_false`,
  [`FailQ.lean`](../Inox/Joined/FailQ.lean)).
- **Nested refinements.** The typing of a witness of nested refinements is
  lowered to the conjunction of what their predicates are lowered to, the
  innermost first (`typCheck`).
- **Parameters of sorts.** A parameter of a sort, whose type arguments are
  closed (such as a list of positive integers), is witnessed the same way, by a
  variable of the query of the datatype of Logos that the sort at these
  arguments is matched with. The quantifier may be lowered to `(=> τ b)`, where
  `τ` is what Inox's unrolling of the typing of the witness is lowered to,
  which `typIn` rebuilds from the constructors of the sort and the refinements
  of their fields (`typIn_true`, true of any value of the sort). The value of
  the witness is related to its lowering through its typing (`lower_vh`),
  without a sort of the input being lowered to one datatype only (`awit_vh`).
  Such a witness is that of a negated quantifier that is a constraint of the
  input (`adtWitOk`), so that it has a value in a solution of the input.
  The typing of a witness of a sort without type parameters may start with the
  invariant of the sort, and apply the invariants of its fields of such sorts
  (`fieldInv`), which hold with enough fuel (`inv_true`). It is lowered where
  the variable of the query is of the kind of the datatype of the sort
  (`dataCtx`, `envOk_dctx`), for the sorts of `LSig.dsorts`, whose values are
  of that kind from their typing (`has_data_of_has_type`, `dsorts_has`).

### Quantifiers that hold

- **Several parameters.** A constraint that is a quantifier, or a call of a
  function whose body is one, is lowered, where it holds, to a quantifier over
  several parameters, whose values are those of the quantifiers of the
  constraint and of its conclusions (`trueCheck`, `true_sound`).
- **Bodies with extensional equalities.** The body of such a quantifier may be a
  proposition with equalities of function values. It is lowered as the propositions
  of the constraints are, by the integers of the sides of its equalities, where the
  parameters of the quantifier of the query are none of its variables
  (`quantBody`, `quantP`). The parameters may also be function values that every
  integer stands for, or be guarded by the typing symbols of their types, as where
  functions are total (`guardedParams`, `guardProp_sound`). Evaluation doesn't get stuck
  on a proposition, so no instance is skipped where functions are partial.
- **Disjunctions.** A disjunction that holds is lowered to a disjunction where
  its disjuncts before the last are lowered to those at their positions, and
  the last, which holds where they are false, as constraints that hold are
  (`or_cons_true`), so that a quantifier may be its last disjunct. An equality of
  function values may be one of those before the last where both of its sides are codes
  in the query, so that it is true there exactly where it is true in the input (`eqReads`),
  and so may one of the conjuncts of a conjunction that doesn't hold.
- **Nested disjunctions and conjunctions.** The query may nest the operands of a disjunction or of a
  conjunction another way than the input does, such as `(a or b) or c` for `not (a and b and c)`:
  the operands are compared in their order, whatever their nesting, and those of the input under a
  negation or in an implication are negated as these say (`propParts`, `queryParts`).
- **Equalities of a parameter that is a function.** A quantifier over function values whose body may
  hold by such an equality, as that of `p = h or q = h or u h = 0`, is guarded by the typing symbol
  of the type (`Lowering.Tables.typingGuard`, `holdsByEq`). Without the guard it also speaks of the
  integers that stand for no function value, which `p` and `q` differ from, so it can be false where
  the one of the input is true. The other quantifiers over function values have no guard where
  functions are partial: these integers are read as a default function value there, and an instance
  doesn't need a proof that its term stands for one. The types of their parameters are those of
  `openTys`.
- **Types of arguments.** Where the application of a function value has a value, its arguments that
  are function values are of the types of the parameters (`ArgsTruth`), so that their typing symbols
  hold unless the application fails (`argRefs`). The check of instances reads these
  (`symTypings`), for the guards of the quantifiers above at the arguments of the query.
- **Witnesses that nothing applies.** A variable of the query that witnesses a parameter
  of function values is the code of its witness, or of the default function value of the
  type where the quantifier has no counterexample (`dfltCode`), so that its equalities
  are read as those of the other codes (`witCodeOk`). The query needn't apply it, where
  it applies other function values of its type (`Link.wg`).
- **Conjunctions.** A quantifier of a conjunction that holds is lowered to quantifiers of its conjuncts.
  Where functions are partial, an instance where a conjunct gets stuck is skipped, so each conjunct
  holds only where those before it do: `forall x. p && q` gives `forall x. p` and `forall x. p ==> q`
  (`andSplits`, `andSplits_holds`).
- **Instances at skolems.** Where it holds, a quantifier of one parameter may
  also be lowered to `(=> true b)`, where `b` is its body at an integer
  variable of the query that no variable of the input is matched with, as Inox
  lowers a quantifier to its instance at a skolem; a call of a function without
  type arguments is lowered as its body is.
- **Lets of propositions.** The value of a variable that a `let` binds to a
  proposition is the proposition itself, whose truth the connectives of the body
  ask for. The link takes a constraint with the proposition in the place of the
  variable where the variable only stands for operands of connectives, which keeps
  whether the constraint holds or fails (`InputRead.inlineLets`,
  `inlineProps_sound`, [`PropLets.lean`](../Inox/PropLets.lean)). So does a lambda that a
  `let` names where the name is only an operand of extensional equalities,
  memberships and inclusions, as in `let q = (y => y + 1) in p = q`. The other `let`s
  are lowered where they hold, as conjuncts, or as equal to a conjunct
  (`letsCheck`, `lets_sound`).
- **Skolems.** The instance at such a skolem holds only if its quantifier does, where the query
  assumes the quantifier or the base clauses refute the instance (`cxQueryB`), at a variable of any
  type, and so do the facts that follow where it does (`cxCoversI`).

### Quantifiers whose truth isn't known

A constraint such as `(∀ x. p(x)) ⇔ b` relates the truth of a quantifier to other
propositions, but doesn't say whether it holds. The query then has a Boolean variable
`y` for this truth, as the certificate has the literal of the quantifier: with
`(=> y (assume (∀ x. p(x)) true))`, from which the instances follow where `y` is
true, and with `(=> (not y) (not p(c)))` for the counterexample `c` that the
certificate gives (`Checked.truths`, `statements`,
[`Terms.lean`](../Inox/Terms.lean)).

- **The variable.** The link matches `y` with a quantifier `e` of the
  constraints, or a call of a function whose body is one (`Link.tv`,
  `Link.truth`), such that all that the query says of `y` follows from the truth
  of `e` (`truthDef`), as constraints that hold are lowered, or as propositions are
  (`plowTo`), where the counterexample is about function values.
- **Its value.** A quantifier may neither hold nor fail, where one of its
  instances has no value. Where the query says what follows from `y`, its value is
  whether `e` holds, and otherwise whether `e` doesn't fail (`truthVal`,
  `truthPos`), so that nothing follows from `y` where `e` is undetermined. This is
  the case of the second operand of a disjunction whose first one holds, which the
  semantics doesn't evaluate.
- **What determines it.** Where the query says what follows both from `y` and
  from its negation, the constraints must determine `e`. The semantics gives a
  constraint that holds a truth only where it does its operands that it
  evaluates: both sides of an equivalence, all operands of a conjunction, the
  first of a disjunction (`dets`, `dets_spec`,
  [`TruthVars.lean`](../Inox/Joined/TruthVars.lean)). The check takes the
  quantifiers of these (`truthDefOk`).
- **Quantifiers that hold or fail anyway.** The check also takes a quantifier that
  isn't evaluated where the constraints hold, if it holds or fails for any values of
  its variables (`InputRead.decided`, `decided_ok`,
  [`Decided.lean`](../Inox/Joined/Decided.lean)). Its body must have a value for all
  values of the parameters, as the operands of a constraint have (`valuedIn`), and
  the typing of these values must be well-founded, so that the semantics tells
  which values the quantifier ranges over. It is for primitive types, type
  parameters, tuples, sets, bags, maps, and datatypes without invariants, recursive
  ones too, whose fields are of such types (`wfTyB`, `wf_params_wfTy`,
  [`WfTypes.lean`](../Inox/Joined/WfTypes.lean)). Parameters that are functions, or
  whose values have some, and datatypes with invariants aren't covered yet.
- **Its occurrences.** The lowering of a constraint has `y` in the place of `e`,
  which is true where `e` holds and false where it fails (`truthVarOf`), also as
  a side of an equality.

### Inputs with no solution without the certificate

`no_input_solution_of_false` says that the input has no solution, without the
certificate, where a constraint is, after the steps of its simplification that
hold, one that never evaluates to `true` (`never`):

- the negation of a disjunction of `true`;
- a universal quantifier, over types that have values (`inhabited`), of such a
  body. Every type of function values has one, that of a lambda whose body is a
  literal of the integers, the Booleans or a type parameter, or an error for
  another result type, as a function value is typed only where it has a value,
  and so has a tuple of such types;
- that a variable of a set of a refinement whose predicate is `false` isn't the
  empty set (`neEmpty`): such a set is empty, as Inox types it.

## The typing symbols

The checker reads each typing of a value, `((as typing!k T) mode x)`, as the
call of its typing symbol at `x` (`typingSymbol`): a function of the query to
the Booleans, `typing.` followed by the hexadecimal digits of `T`, and
`typing.c` for the typings of contracts, which leave out the invariants of the
datatypes. The query declares it and gives it no definition: the intended model
interprets it as the typing of the input (`Inox.Lowered.typingG`), for every
type.

The typing of a function value may have no answer: the semantics determines it from the values of the
applications, which may ask for the same typing. The typing symbol of a type of function values
holds of these function values too, as long as they are of the erasure of the type
(`Inox.Joined.OpenAt`): Inox assumes that a function value is of the type unless it finds arguments
where the type fails, and it finds none where the semantics doesn't determine that the type fails.
What a typing symbol gives of a value is used only where the typing is determined.

A typing of an element of a domain under a binder, such as the guard
`((as typing!k T) "contract-domain" w)` of a quantifier, is part of the
formula: it is the call of its typing symbol too, for every `T`. The lowering
guards the body of a quantifier whose variables have refined sorts by the calls
of their typing symbols (`typingGuard`), but not those that such a typing
already guards (`guardedVars`). Where functions are total, it guards the
variables of function types too, as a code may be one of a function without a
value at some arguments, which isn't of the type. The typings of the captures of lambdas and the
inhabitedness of types are still `true`.

The query also assumes each of its variables of its type, `(assume (typing.T x) q)`.
The link accepts such assumptions around what it accepts of the query,
propositions included (`typedAsmsOk`), as the symbol of `T` holds of the lowering
of a variable of type `T`. A variable of function values is its code in the plain
reading and a closure in the reading with the hints for function values. A kind
of closures names the graph that applies them, which the link picks for each
variable, while `T` has one typing symbol: the symbol holds of the closures of
any graph (`LK.like`, `TypingAt` in
[`Lowered/KindLike.lean`](../Inox/Lowered/KindLike.lean)), for every type of
functions. The symbols of closures are no guards of the quantifiers of the
query (`Link.guardSyms`), which would need its program to type the closures. Nor
are those whose sort doesn't lower their type as the program of the query types
it (`symSortOk`), such as the symbol of the sets of a refined datatype, which the
link still accepts at the variables of the query.

The query names the function values that it never applies by integers too. The link
gives those of one type one dispatcher, which no function of the query is
(`Link.ψ`), so that the parameters and the elements of this type take the codes of
each of them.

## Inputs with bags ([`BagInput/`](../Inox/BagInput/Sound.lean))

The link doesn't relate the bags of the input to the encoder's bags in the
query. Instead, `encodedInput` reads the input as the encoder makes it: the
definitions of the encoder, which the certificate names in its `encoders`
witness, and the encoded terms of the constraints, which the link lowers to the
query as it does other datatypes. The script leaves out the definitions that it
doesn't use, such as the datatype of the bags where the input has no variables
of bags, and `encodedInput` adds these (`missingBagDefinitions`). The input with bags has no solution where the encoded
input has none: where `check` holds (in
`Check.lean`), a solution of the input with bags gives one of the encoded input
(`solution_encoded`), through `covers_encoded` with the names that
`bagsCheck` checks, so that nothing of the encoder is trusted. The check takes
inputs of variables of the integers, the Booleans and the bags of integers,
next to the functions and datatypes that both inputs define (`programsCheck`). The link doesn't relate the
members that the solver chooses of the classes of a quotient sort yet (the
`abs` of its variables), so inputs with variables of bags are not linked.

A bag literal of one element with a positive multiplicity, `(bag.singleton e
n)`, is encoded as the bag of the `Node` of a `Leaf` and of the `Elem` of `e` and
`n`, under an `ite` whose condition is `false` (the encoder's test for the
elements before it, of which there are none): `Encodes.single`, which
`encodesCheck` checks. The operand of an operation is the tree of a bag: the
tree that a bag is built of, or the field `tree` of another bag (`IsOperand`).
A multiplicity, `(bag.multiplicity e b)`, is encoded as the call `(get e' (tree b'))`, whose first
argument is the element, so that the encoding evaluates the element before the bag, as the input
does: an element that fails makes the multiplicity fail even where the bag doesn't end.

The constraints of `expressions/bags` with one bag operation, and those with
bag literals of one element, have no solution so.
