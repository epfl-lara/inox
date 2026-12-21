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
  `no_solution_of_reached` says that the input has no solution
  ([Lowering](#the-lowering-of-the-input-to-the-query)).
- Where a check doesn't apply, variants of the theorem trust the facts or the
  lowering that it doesn't cover, and say how many
  ([Trusted variants](#the-variants-that-trust-something)).

**The encoders in the final theorem.** A certificate comes from cvc5, whose
encoders are `propositions`, `bags` and `map-merge` (the others are Princess's),
and the final theorem trusts none of them:

- `propositions` changes no term, only the types of propositions, which become
  Booleans. The lowering reads the constraints of the input as they are, with
  their propositions ([Props.lean](../Inox/Props.lean)).
- `map-merge` makes a merge of maps the call of the encoder's function. The
  lowering relates the merge of the input to that call, which evaluates to the
  merge (`MergeFn.merge_ok`), so the theorem is about the input with its merges.
- `bags` is the one whose encoding the theorem goes through: where the input
  has bags of integers and no functions or datatypes of its own, a solution of
  the input gives one of the encoded input (`BagInput.solution_encoded`), so
  that `no_input_solution_bags` says that the input has no solution. Other
  inputs with bags are not lowered (the bag operations are `none` in the
  [coverage](coverage.md)) and get no theorem without trusting their lowering.

What is left of the encoders is that fragment of bags. The sources of the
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
gives for the encoder of bags) rather than from the names Inox gives them, and `BagValues.lean`
gives the encoding of the bags of a solution (`encodeEntries`): a bag of its
type is canonical (`canon_of_typed`), and its encoding is of the encoder's
datatype (`has_type_entries`, `ofTy_entries`) and relates to it
(`rel_entries`).

### Encoded programs ([`Encoded.lean`](../Inox/Encoded.lean))

`Encoded.lean` puts these together for programs.

**The relation.** The values of the input relate to those of the encoded
program by their kinds (`Rel`):

- elements, integers, booleans, sets and the other primitive values are the
  same;
- a bag relates to its encoding;
- values of the sorts of the program and tuples relate field by field;
- two functions relate when the body of one is what the encoder makes of the
  body of the other and the variables that they keep have values that relate.

**The theorem.** `encodes_eval` proves, by induction on the fuel, that when an
expression evaluates to a value in the program of the input, what the encoder
makes of it evaluates, with enough fuel, to a value that relates to it in the
encoded program.

**What it covers.**

- Variables, literals, the arithmetic of integers (sums, differences,
  products, quotients, remainders, moduli and negations), comparisons,
  equalities, connectives, conditionals, lets, assumptions and errors.
- The bag operations above and multiplicities, where integers may be the
  elements of bags when the elements are integers. A bag of one element has
  any multiplicity: a positive literal, a literal that isn't positive (the
  empty bag), or an expression that the encoder tests. A bag of several
  elements is printed as the unions of the bags of its elements that no later
  element overrides (`bagUnions`), and the encoder encodes it as that print,
  so that the operations above cover it.
- Bags of the values of a sort of the program, whose fields are integers,
  booleans, primitive values, tuples or values of such sorts (`FlatKind`): the
  elements are then the values of that sort (`elemKind` is `.adt s`), and a
  value of the sort is an element of a bag as integers are where the elements
  are integers (`BagKind`). Values of such kinds relate only to themselves
  (`rel_flat`), since constructions keep their type arguments, which are those
  of the elements (`Encodes.adt`). The reader tries the sorts of the elements
  of the bags of the variables as the elements (`covers`, `bestAt`).
- The operations of sets of elements, integers, booleans, other primitive
  values or sets of these, nested to any depth, the inclusion of such sets in
  others, and the operations of maps from these to these, which the encoders
  keep. Sets of sets are equal alike in both programs, as their elements are
  (`elem_value_eq`).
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
  have the kinds of these.
- Calls of the functions of the program, whose bodies in the encoded program
  are what the encoder makes of their bodies in the input (`Funs`), and of its
  functions with a type parameter at other types than the elements, where the
  body is checked at the kinds of these.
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
  operands are propositions or Boolean expressions that are encoded so.
- Calls of uninterpreted functions without type arguments or at the elements,
  whose interpretations in the encoded program are what the encoder makes of
  their interpretations in the input.

**Equalities.** An equality is covered whatever the kind of its operands when
the certificate says that the solver compares no functions (`function-equality`
is `none`): the input then has no equality on functions, so an equality that
evaluates there compares none. Otherwise, as when functions are compared
extensionally, an equality is covered when its operands are of a kind without
functions, which those of sorts with type parameters are not taken to be.

**Fuel.** A quantifier holds when all of its instances hold with the same fuel,
so the theorem also bounds the fuel of an encoding that has no operations of
bags by the fuel of its expression, and covers quantifiers, lambdas and
functions whose bodies are of these.

**What it assumes.**

- The invariant of the datatype as the encoder defines it.
- Sorts of the program without equalities, and without invariants other than
  those the certificate gives.
- An input without equality on functions when the certificate says so.
- Values of other type parameters than that of the elements on which both
  programs have the same equality.
- The function of the encoder of merges of maps in the encoded program, whose
  body calls an uninterpreted function that the program interprets as the
  merge.
- One type of elements, which the type parameters of functions and of sorts
  with one type parameter are instantiated with, and that is of integers,
  booleans or a type parameter (integers where the input has no type
  parameter), in the input as in the encoded program.

**What it doesn't cover yet.** Bags of bags, bags of tuples or of values of
sorts with other fields, several types of elements in one input,
quantifiers over other values, and the other theories.

### Reading a certificate's input ([`Input.lean`](../Inox/Input.lean))

`Input.lean` reads the definitions and the constraints of a certificate's input
and what the encoders make of them as expressions of the semantics, and decides
whether each encoded expression is what the encoder makes of its expression
(`encodesCheck`, proven sound).

`covers_encoded` states the theorem for a certificate: where the constraints
that are covered all evaluate to `true` in a program that has the functions of
the input, so do their encoded terms in a program that has their bodies after
the encoders and defines the encoder's datatype as the encoder does, on values
of the free variables that relate. `inox-solution --input` says how many
constraints of each certificate that covers, and what the first of the others
has that isn't read.

How the input is read:

- **Sorts of parameters.** The sort of a parameter of a quantifier or of a
  lambda is read with its refinements. A tuple or a function sort with a named
  component is the dependent type that Inox reads it as (`SigmaType`,
  `PiType`). A predicate may have comparisons, arithmetic, equalities,
  connectives, assumptions, calls, applications and selections of components
  of tuples (`readPure`). A parameter whose sort has a refinement that isn't
  read is refused, where reading the sort without it would state the theorem of another
  input.
- **Uninterpreted sorts.** The sorts that no definition declares are read as
  type parameters, whose values are the integers.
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
  operations around it give (`widthOf`), and the extension. `bv2nat` is a
  `BVToInt`, and `(_ int2bv w)` a signed `IntToBV`, which Inox marks
  `:unsigned` where it isn't.
- **Bags.** A variable of a bag is read at its sort (`Bag A`), and
  `(bag.singleton e n)` is the bag literal of the one element `e` with the
  multiplicity `n`, of the elements of the input: the links don't relate bags
  to the encoder's trees in the query yet, so that the lowering of a constraint
  with bags is trusted.

On the corpus it covers 48 of the 72 constraints, among which that of
`bags/split-preserves-content`, with its two recursive functions, and those
with quantifiers, uninterpreted functions, errors, sets, maps, merges of maps,
reals or bitvectors. The others are those of the `simplifications` scripts,
which have operations that the reader doesn't read yet, such as `exists` or
`str.++`, or compare functions extensionally.

## The steps of the simplification

### Steps that keep the values ([`Simplified.lean`](../Inox/Simplified.lean))

`Simplified.lean` checks the steps that the certificate records of the
simplification of each constraint, also in the bodies of quantifiers, for these
rules:

| Rule | What a step may do |
| --- | --- |
| `logic` | Three-valued propositional reasoning over the atoms of the subterm that the step rewrites, under the facts of the path to it, once the variables of its lets are their values, and where a quantifier of a double negation is one of what it negates. |
| `select` | The selection of a field of a construction is the argument of the field, and that of a component of a tuple that is constructed is the component. |
| `bind` | A let of a subterm that the term always evaluates, to a variable that it doesn't mention. |
| `expand` | A variable is the value of its let. |
| `arith` | A product with a factor `0` is `0`, a sum with an operand `0` is the other, and an equality with itself is `true`, of an expression of a primitive type, or of a variable of a datatype or of a type of tuples whose fields or components have no function values (`noFnTy`). |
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
fields of constructions of sorts without invariants. Where functions aren't
compared, they are also taken in the values of lets and the bodies of lambdas,
where a variable bound to a lambda of a ground body is that lambda.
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
`Inox/Source.lean` in [What is proved of it so far](bridge-proved.md)).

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
those over quantifiers ([`PropRead.lean`](../Inox/PropRead.lean)). A
constraint then holds where its truth (`ftruth`) is true, as any other. The
steps of its simplification are read the same way, the variables that their
quantifiers and lambdas bind of the types of their parameters, so that they
rewrite the constraint as it is read.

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
  `CallsOk`, `failInterp`).
- The typing of the program asks that the graph doesn't answer its calls and
  that it is no function of the program (`FailSig`). Evaluation never calls it,
  and no graph could answer its calls so, as a closure may call it on itself
  and have a value exactly where the graph says that it has none
  (`no_failure_graph`).
- `FailSig` also asks of the coding of function values that two function values
  and arguments that are the same values of Logos have a value at once, so that
  the model is well defined. It follows from `AppSig` for the dispatcher of the
  same parameters (`failSig_of_appSig`).

### Certificates whose conditions are discharged ([`Coded.lean`](../Inox/Coded.lean))

`Coded.lean` discharges these conditions for the certificates whose functions
that no equation defines are only dispatchers of function values from integers,
Booleans and bit-vectors to one of these and the functions of the failures of
their applications (`codedSig`). With the typing of the oracle and no graph,
the query of an accepted certificate whose facts are all covered has no
solution

- in the program that doesn't compare functions, with the coding by classes
  (`no_solution_of_reached_classes`), and
- in the program that compares them by their values, with the coding by the
  closures with the same values (`no_solution_of_reached_ext`).

Their only hypotheses on function values are that the oracle is sound and
answers alike on equivalent values (`Oracle.Respects`).

What is left:

- The functions of other types (functions as arguments or results, data), which
  `appSig_ext` doesn't cover and `codedSig` doesn't accept.
- A certificate whose other uninterpreted functions need a graph, whose answers
  the closures of a solution may call, so that the typing of the oracle, which
  evaluates without a graph, is not that of the applications.
- The functions that order function values (`Sig.ord`), which `codedSig`
  doesn't accept. The coding by classes has a rank for them
  (`capRanked_classes`), but `OrdOk` asks that a graph answers them, and the
  dispatchers are only proven to be those of the typing of the programs without
  a graph (`appSig_noGraph`), as the closures that the dispatchers apply may
  call these functions. It would need the equivalence of evaluation
  (`eval_respects`) for a graph that answers alike on values of one class.
- The hypotheses of the variants that cover lambda bodies (`LamBody`, `FailOk`,
  `WitOk`, `WitsV`), which are about the values of the solution.

The check then takes the facts that say that an application doesn't fail where
evaluation goes through it (`Paths.unreach`, `unreach_sound`): the application
has a value there.

### Failure terms ([`FailTerm.lean`](../Inox/FailTerm.lean))

`FailTerm.lean` gives an expression its failure term (`failT`), a Boolean term
that is true exactly where the expression has no value, whatever the fuel
(`failT_spec`):

- a false assumption or a division by zero fails, and so does an expression one
  of whose evaluated parts does;
- an application of a function value fails where the function of failures of
  its type says so;
- a call of a function with a body fails where its body does at the arguments
  (`failK`, to a depth), which `CallSpec` asks of what gives the terms of the
  calls.

### The clauses about lambdas that the check takes

Each of these is a clause that the check gives to what it decides by
entailment, with the lemma that says it holds.

**The failures of a lambda.** Where a lambda of the query is the closure of its
body, the function of failures at the lambda and arguments is the failure term
of the body at the arguments (`closFailClause`, `closFailClause_sound`). This
is how the facts that say that an application fails where the body of its
lambda does follow. Where the application is of another function value, the
equation is given under the condition that this value is the lambda
(`guardedAt`).

**Two function values that differ.** A fact that two function values differ has
variables of the query for the arguments where they do, and for whether their
values there differ. It says that where the two differ, their applications at
these arguments fail differently, or neither fails and the values differ.

- It holds where the values of these variables are such a witness (`WitV`): one
  function value has a value at the arguments and the other has none, or both
  have one and the variable of whether they differ is true. The theorem asks
  this of the solution (`no_solution_of_reachedL`), and the check then takes
  the clause of the fact (`witClausesV`, `witClausesV_sound`).
- Function values of different integers have such arguments where the integers
  are those of the closures with the same values (`witness_differ` of
  [`Extensional.lean`](../Inox/Extensional.lean)).
- Where no application fails, the fact is only that the variable of whether the
  values differ is true where the two function values differ, and its clause
  holds where that is so of the values (`wit0Of`, `WitV0`).

**The values of a lambda.** The application of the dispatcher to a lambda that
is the closure of its body is the body at the arguments, or the body fails
there, at any arguments and not only at those where evaluation applies the
closure (`closValClauses`, `closValClause_sound`): the facts that compare two
function values state the bodies at the variables of a witness.

- They state them of fresh copies of the lambdas, which the certificate
  declares without a definition. A copy is defined as the lambda of the query
  of the same equation where it is fresh (`lambdaCopies` of
  [`Terms.lean`](../Inox/Terms.lean)).
- Where the body may fail, the clause of a copy holds unless the body fails at
  the arguments, as that of the lambda does (`guardedAt`).
- The arguments are terms of integers or Booleans, or the constants of
  variables of the query, which may be function values (`argOkV`,
  `args_valsV`): another term of the sort of a function value may be the code
  of none.

**Applications that evaluation goes through.** Where evaluation goes through an
application of the dispatcher under the guard of a fact, and the literals that
the guard makes known make the function value the lambda, the body of the
lambda has a value at the arguments, so its failure term is false there
(`closHoldClauses`, `closHoldClause_sound`): the application has a value, and
so has that of the closure, which is the same value of Logos (`AppSig`). The
facts that a divisor of the body is not zero, or that an assumption of the body
holds, at an application of the query follow from this clause. The clause has
the failure term reduced, so that it makes the literals of the term known, and
it is stated without a guard where evaluation goes through the application
whatever the guard.

**The order of captures.** Under intensional equality, Inox orders each
function value that a lambda captures before the lambda, so that a lambda is
not equal to a function it captures: `(=> g (< (o y) (o' l)))`, where `o` and
`o'` are the orders of the function values of the types of `y` and of the
lambda `l`, functions of the script from codes to integers that no value of the
program is.

- They are functions of the signatures (`Sig.ord`, read from the hints: those
  that the meanings of the capture markers compare).
- The typing of the program asks that the graph answers them by a rank of the
  codes that decreases from a closure to the function values held by the values
  it captures (`OrdOk`, `CapRanked`, `Captures`, `Within`): a condition on the
  coding of function values.
- The coding by classes satisfies it, which Inox relies on:
  [`CapRank.lean`](../Inox/CapRank.lean) ranks a class by the least size of its
  values (`classRank`, `capRanked_classes`). Two equivalent closures capture
  equivalent values, as the match of their lambdas pairs a variable that occurs
  free in one body and is none of its parameters with one that occurs free in
  the other and is none of its parameters (`reach_fwd_all`, `reach_bwd_all`,
  `captures_fwd`, `captures_bwd`), and equivalent values hold equivalent values
  (`within_fwd`, `within_bwd`). So a closure of the least size in the class of
  a closure `c` holds, in what it captures, a value of the class of each
  function value held by what `c` captures, and that value is smaller.
- The extensional coding doesn't satisfy it, as `() => f()` and `f` have the
  same code there, and Inox only orders captures under intensional equality.
- Where `l` is the closure of its body and `y` is a variable of the query that
  occurs free in the body (`occursFree`) and is none of its parameters, the
  check takes the clause `(< (o y) (o' l))` (`ordClauses`, `ordClause_sound`).
- The captures that are fields of a datatype or elements of a list,
  `(o (fn (head l)))`, are not taken: the certificates with function values in
  datatypes are outside the fragment where the hints read them as function
  values.

**Calls in the body of a lambda.**

- The body of such a lambda may call a function whose body is an assumption of
  a pure body: the check takes the clause of each such call in the facts, that
  the call is the body where the assumption holds (`closCallClauses`, as
  `callClauses` where the lambdas are those of `LamBody`).
- The body may also call a function of the program at an application that
  evaluation goes through. An activation literal then guards the call where
  under each of its blockers the body of the lambda, with the arguments of the
  application for its parameters, reaches the call (`reachesLam`,
  `Paths.guardsL`). `guardedCallsL` adds these pairs to those of
  `guardedCalls`, and the instances of the defining equations, the assumptions
  and the refinements of these calls are covered as those of the other guarded
  calls are. The application gives a value, the function value is the closure,
  so its body has a value (`AppSig`) and so have the calls that it reaches
  (`called_of_reachesLam`).

**Two lambdas with the same structure.** Two such lambdas of one dispatcher
whose bodies are the same up to the names of their parameters, at the same
positions, and to atoms where they part, literals of the integers or the
Booleans or variables of the query of these types (`pairsE` of
[`SameUpTo.lean`](../Inox/SameUpTo.lean), `lamPair`), have the same results at
every argument and every fuel where the atoms at which they part have the same
values (`pairsE_feval`): no step of evaluation tells them apart, whether it
terminates or not.

- Where the coding gives one integer to the closures of a dispatcher's type
  that have the same results (`AppExt`), the two lambdas are then equal where
  these atoms are, which is the clause that the check takes (`lamEqClause`,
  `lamEqClause_sound`). The facts `LambdaEquality`, which Inox states of two
  lambdas that it takes to the same normal structure, under the equalities of
  the subterms that this takes out, follow from it.
- The coding by the closures with the same values gives them one integer
  (`trV_eq_of_fapply_eq` of [`Extensional.lean`](../Inox/Extensional.lean)),
  and the coding by the classes of equivalent closures doesn't. So
  `no_solution_of_reachedL` asks for `AppExts` only where the check takes such
  a clause, which it does for the lambdas that a fact concludes equal
  (`lamEqClauses`).
- A `LambdaEquality` whose subterms are function values,
  `(= lambda!2 lambda!0)`, or calls, `(= (_2!0 lt!7) l!0)`, is not covered.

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
  of the calls of the body (`unreachedSyms`). This is only of the symbols of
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
[`Joined.lean`](../Inox/Joined.lean) joins `no_solution_of_reached` to the
input.

### The relation and the theorem

**The relation.** What Logos reads of the lowering of an expression differs
from the expression: its symbols have other names, its errors are assumptions
that fail, and its sums and products of two integers end in `+ 0` and `* 1`.
`lowers_eval` proves that where the expression evaluates to a value, so does
what it is lowered to, with as much fuel or more.

**The theorem.** `no_input_solution` says that where `no_solution_of_reached`
holds and the constraints after their steps and the functions of the input are
lowered to the query and the program that Logos reads (`linkCheck`), no values
of the variables of the input, of their types, make all its constraints
evaluate to `true` in its program.

**In the semantics.** A constraint holds in a solution as the evaluator of the
proofs reads it (`ftruth`). Where `ftruth` decides an expression, with some
fuel, the definitions of the semantics determine the same answer
([`Truth.lean`](../Inox/Truth.lean), `ftruth_det`): the questions whether it
holds and whether it fails are well-founded, and a sound oracle answers them as
`ftruth` does (`ftruth_holds`, `ftruth_fails`, and `ftruth_prop` for the
oracle's `prop-holds` and `prop-fails` of a proposition). The proof is by
induction on the depth of the truth of quantifiers (`asmD_pd`): a quantifier
holds where its instances at the values of the types of its parameters do,
which at a lower depth are determined to. So the solutions of the input are
the solutions of the semantics whose constraints `ftruth` decides
(`inputSolution_iff`, [`Joined/Semantic.lean`](../Inox/Joined/Semantic.lean)),
and `no_input_solution_sem` reads `no_input_solution` in the semantics: of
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
  (`closed_indep`, `closed_vars`).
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
- The theorem holds whatever the interpretations of the uninterpreted functions
  in the program, which the proof doesn't depend on (`no_input_solution_at`),
  where the interpretations are function values of the types of the functions,
  at their type arguments, as the variables of function values are
  (`InterpsTyped`).

**What it covers, in short.** Inputs, with type parameters, over integers,
booleans, reals and datatypes, whose constructors, testers and selectors have
other names in the reading of Logos, and whose fields of integers are known to
be integers; lets, which the lowering inlines or drops; universal quantifiers
over integers, booleans and datatypes, and the connectives, conditionals and
equalities of propositions, where each step of a constraint is of the rules
above; and variables of datatypes, which the steps remove or which
are of datatypes of Logos. The sections below give the rest by construct.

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
  theorem of `no_solution_of_reached` allows.
- The query may assume the invariant of a variable of a datatype without type
  parameters, and that of a field of a variable of a datatype with one
  constructor, as Inox assumes them of the values of the datatypes where it
  reads their fields (`typings`). They hold of the values that Inox gives their
  types (`var_typing_holds`, `typing_holds`), with enough fuel. The parameter of
  an invariant is of the kind of the values of its datatype, so that its body
  reads their fields.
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
- **Equality.** The equality of two values of a datatype is lowered to the
  equality of what they are lowered to (`Lowers.eqData`), for the datatypes of
  `Link.eqList`: those whose fields are integers, booleans, other primitive
  values or values of these datatypes, where no sort has an equality of its
  own. The semantics compares such values constructor by constructor and field
  by field, as it compares what they are lowered to, whose constructors are
  theirs up to an injective renaming (`vr_eq`).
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
  (`argTys`): the fields are then checked in an environment of the type
  arguments, in which they resolve to the fields where the type parameters are
  the type arguments (`resolve_inst`).
- **Refined fields.** The program that the input is lowered to refines the
  fields of Logos as the input refines the fields that they are lowered from
  (`Link.refinements`, `linkProgram`), and compares functions as the input does
  (`InputRead.funEq`). So the theorem on the terms that it takes is
  `no_solution_of_reachedT`, for values of the variables of the query of their
  types in that program, which the values that the input's are lowered to are
  (`lower_typed`, where a refinement of a field may come from the type
  arguments, `refPos`, `typedCheck`). A refinement of a field is one of the
  integers or the Booleans, or of a refinement of them, such as
  `{x: {y: Int | y != 0} | p(x)}` (`refBase`), by a predicate on the value
  alone (`PureExpr`): arithmetic, comparisons, negations, implications,
  assumptions, and equalities of which a side evaluates to no structured value
  (`scalarOut`), so that every program compares them alike (`value_eq_scalar`).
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
(`Lowers.eqConv`, `convKindOf`), which holds as the lowering of these values is
injective. Their values are those that Inox types (`OfTy.char`, `OfTy.unit`).
The functions of characters and of the unit type have parameters and results
of these kinds, and the uninterpreted ones stay out of reach.

### Floating-point numbers and rounding modes

A variable of a floating-point type `FPType e s` is lowered to a variable of the
unsigned bit-vectors of its `e + s` bits, and one of rounding modes to a
variable of bit-vectors of 3 bits, the code of its mode (`LK.fp`, `LK.rm`,
`rmCode`, `convEq`, `lowerV`), as the abstraction of what Logos doesn't read
makes their sorts (`Inox/Opaque.lean`). Their values are those that Inox types
(`OfTy.fp`, `OfTy.rm`). The operations on them are not lowered yet: a
constraint with one is linked with its lowering trusted.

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
  component (`Lowers.tupAny`, `Lowers.tupSel`, `nth_vrs`): these are the tuples
  of the reading of the script with tuples.
- **Tuples of kinds.** A tuple is lowered to a tuple of the kinds of its
  components where what its components are lowered to are of these kinds
  (`Lowers.tupleCons`), a tuple of kinds that relate their values as any values
  is of any value (`Sub`), and the selection of a component of a tuple of the
  kinds `ks` is the selection of that component of what the tuple is lowered
  to, of the kind of the component (`Lowers.tupSelK`, `nth_vks`), whose kinds
  `tupKindOf` gives the check.

### Variables of function values

- **Codes and applications.** A variable of function values of integers and
  values of datatypes to integers or booleans is lowered to an integer, its
  code, and its applications to calls of the function of Logos of its type with
  the code and the arguments (`Lowers.app`), which no equation defines. The
  theorem of `no_solution_of_reached` is that of the graph whose function of
  the code of a variable is the application of its value to the values of the
  input that are lowered to the arguments (`appGraph`), which are unique where
  distinct constructors are lowered to distinct ones (`vr_unique`), as values
  of the datatypes of Logos that are the same SMT values are
  (`trV_inj_plain`).
- **Fields of function values.** A field of function values of a datatype is
  lowered to a field of integers, the codes of its values (`lowerV`,
  `fieldsMatch`), and the applications of its selections to calls of the
  function of Logos of its type (`Link.fieldKind`). A variable of such a
  datatype is one whose function values in fields are of the types of their
  fields (`InputSolution`, `FieldFns`, `Link.fnSort`). A field of a dependent
  type of function values is lowered alike (`isArrow`), its values being of
  the type without its refinements and dependency (`fnFieldTy`, `plainTy`),
  as the variables of such types are.
- **Where applications have no value.** The function of Logos of the
  applications of function values has no value where the application has none
  (`appFun`), as a function value is typed only where it has a value, so that
  where its calls have values, they are applications of the function value
  (`appFun_ok`).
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
have values, have values of the type of their results (`FunInner`), as Inox
types them.

**Refinements that the query may assume of applications.**

- Where the results of a variable of function values of integers are refined
  integers, the query may assume the refinement of the results of the calls of
  the function of the variable at the variable of the query (`Link.appRefs1`).
- Where its results of results are, it may assume that of the results of the
  calls of the function of `ψr` at the codes of the results of the calls of the
  function of the variable (`Link.appRefs2`), down a chain of applications
  (`ChainV`).
- Both hold where the value of the variable is of its type (`raOk_link`), as a
  call that has a value is an application that has one, of the type of its
  result.
- One of the parameters of the variable may be a refined integer, whose
  predicate compares it with literals (`refNames`, `pBoolOf`): the refinement
  of the results is then that of the applications to arguments of which the
  predicate holds, as Inox types the results of the others without their
  refinements only.
- A variable is only read at such a type where each refinement mentions its own
  variable only (`closedRefs`). A sort whose refinements mention the variable
  of a parameter is a dependent type: the variable is then read at the
  dependent type of function values of its parameters, the refined one named by
  its variable (`readPiSort`), whose refinement of the results may mention the
  parameters (`Link.appRefsPi`, `piNames`, `raOk_linkPi`). A parameter may
  also be only named, an integer that the refinement of the results mentions,
  and the refinement of a parameter may mention the parameters before it, as
  Inox reads the sort where a parameter is only named (`PiType`).
- The predicates of such a type may also mention integer variables of the
  input: a function value is then of its type in the environment of the values
  of the variables of the input (`tyEnv`, `FunTypedE`), and the refinements
  that the query may assume are of the variables of the query that the link
  gives those variables (`Link.outerInts`, `AppRef.os`, `OuterV`), which have
  their values (`outerInts_spec`).

### Uninterpreted functions

- **Read as variables.** An uninterpreted function of the input without type
  parameters that no definition calls is read as a variable of function values,
  whose calls are its applications (`unintApps`), so that the solutions are of
  all its function values, its interpretations among them. The others are
  called in the program, of any interpretations, one per type instance.
- **Over the sorts of the input.** Inox declares an uninterpreted function
  that mentions an uninterpreted sort with that sort as a type parameter,
  `(declare-fun (par (U!2) (p!1 (U!2) Bool)))`, and calls it as
  `((as p!1 Bool) w!0)`. Where its type parameters are sorts of the variables
  of the input and every call applies it to variables of its parameter sorts
  (`parCallsOk`), its type parameters are these sorts at every call, and it is
  read as the uninterpreted function of these sorts, without type parameters.
  The sorts of these functions may be sorts that no definition declares, read
  as type parameters (`uninterpTy`), and the unit type: the link doesn't
  relate a function of `Unit` to the query, whose lowering is then trusted.
- **Calls without type parameters.** A call of one without type parameters is
  lowered to the application of the code of its interpretation, which a
  function of Logos of no parameters gives (`Lowers.unint`, `unintsCheck`), so
  that its interpretation is a function value of its type without refinements
  (`InputRead.fvTy`).
- **Calls with type arguments.** A function of the input with type parameters
  whose body calls such a function with type arguments is lowered at the one
  instance of the function of Logos that it is matched with (`Link.θs`,
  `LSig.finst`), where its type parameters have the types of the instance
  (`LSig.scope`, `TyOk`), its calls with type arguments of those types
  (`TysAt`). A call of an uninterpreted function with type arguments of the
  types of its one instance is lowered to the application of the code of its
  interpretation at that instance (`Lowers.unintT`), whose interpretations are
  of their types at their type arguments (`tyAt`). Boolean arguments of these
  applications are of the kind of the Booleans (`LK.bool`).
- **Refined results that the query assumes.** Where that type is a dependent
  type of integers to integers whose result is refined by comparisons, the
  refinement of the results of the calls of the function of Logos of its
  applications, with its code, is assumed (`Link.resultRefs`), which holds
  since the interpretation is of that type (`rrOk_link`).
- **Calls lowered under their refinement.** A call of an uninterpreted function
  without type parameters whose result is refined, of a dependent type of
  integers and Booleans, may also be lowered under the assumption of the
  refinement, where its parameters are the lowered arguments and its result is
  the lowered call (`Lowers.unintRef`, `Link.refsOf`), which holds since the
  interpretation is of that type (`ref_holds`). The refinement is lowered with
  the functions whose bodies assume none (`LSig.base`, `Link.rfreeOf`,
  `base_sound`).

### Sets and maps

**Position by position.** The operations that build a set of elements of a kind
of `EK` (integers, booleans and other primitive values, the wrapped values of
an uninterpreted sort, or the values of a datatype of `Link.eqList`) are
lowered to the same operations on what their operands are lowered to: the
finite set, the addition of an element, the union, the intersection and the
difference (`Lowers.finiteSet`, `Lowers.setAdd`, `Lowers.setUnion`,
`Lowers.setInter`, `Lowers.setDiff`), as the elements of the results are
lowered position by position (`set_insert_pw`, `set_insert_all_pw`,
`set_filter_pw`). The semantics compares the elements of a kind as it compares
what they are lowered to (`vh_eq`), which is what these operations need of the
relation between them (`EqOn`).

- The value of a key in a map, and the map with the value of a key updated, of
  keys and values of kinds of `EK`, are lowered to the same operations on what
  their operands are lowered to (`Lowers.mapApply`, `Lowers.mapUpdated`,
  `map_get_pw`, `map_put_pw`), as the entries of the maps are lowered position
  by position.
- The empty set with one more element is lowered to the set of that element
  (`Lowers.addEmpty`), which is how the script writes it.

**Member by member.** Inox may also write the elements of a set in another
order than the input does, and once where the input repeats them, which the
positions do not follow. A set is then related to a set of Logos member by
member (the kind `LK.mset`, `MS`, `Pm`): each of its elements is lowered to one
of those of the set of Logos, and each of these is what one of its elements is
lowered to.

- A set that is built of elements, a finite set with more elements added
  (`flat`), is lowered at that kind to a set that is built of what each of them
  is lowered to, each of which is what one of them is lowered to
  (`Lowers.foldSet`, `flat_eval`, `flat_low`), and the membership in a set of
  that kind is lowered to the membership (`Lowers.memberM`, `set_contains_pm`).
- This holds for the elements of each kind of `EK` whose equality is kept: the
  semantics builds a set of values keeping one of those that it finds equal,
  which may differ in their type arguments (`SetOf`, `insert_all_setOf`,
  `insert_all_ok`), and a value of such a kind is lowered to what a value that
  it is equal to is lowered to (`vh_close`, `vr_close`), so that the sets are
  related member by member (`pm_setOf`).
- The check picks, for each element, the first that it is lowered to
  (`foldArm`, `foldOk`, `foldOk_spec`), and finds the kind of the elements of a
  set from the type of its elements or from an element of a datatype whose
  equality is kept, since the input names the type of the empty set of values
  of a datatype by its sort (`elemKindOf`, `dataElemOf`).
- The operations on sets keep that relation: the addition of an element, the
  union, the intersection and the difference of sets related member by member
  are lowered at that kind to the same operations on what their operands are
  lowered to (`Lowers.setAddM`, `Lowers.setUnionM`, `Lowers.setInterM`,
  `Lowers.setDiffM`, `set_insert_pm`, `set_insert_all_pm`, `set_filter_pm`), so
  that a set of elements in another order may be an operand of them, and a set
  of the input, whose elements are related position by position, may be one
  too.
- The inclusion of a set in another and the equality of sets are lowered at
  that kind to the inclusion and the equality of what they are lowered to
  (`Lowers.subsetM`, `Lowers.eqSetM`, `subset_pm`, `seteq_pm`): the semantics
  compares sets by their members.

**Sets and maps of values of datatypes.** The values of a datatype of
`Link.eqList` are elements of sets, and keys and values of maps that are read,
as the primitive values are (`EK.data`, `EK.ok`). The merges of maps keep to
keys and values that are primitive or wrapped (`EK.key`), which the function
that they are lowered to compares.

- A variable of the input of a set or a map of values of such a datatype
  without type parameters, of the sort of a variable of the query
  (`Link.elemData`), is of the kind of such sets or maps (`smKind`, `ekOf`).
  Its value of the query is the set or the map of what its elements are lowered
  to (`lowerQ`, `lowE`), whose type is that of the datatype of Logos that the
  link matches with the datatype (`lowTy`, `lowData`, `sm_hasV`), and whose
  elements are distinct, as those of the input are, since the semantics
  compares them as it compares what they are lowered to (`distinct_pw`,
  `sm_has_type`).
- The functions of the input whose parameters or results are such sets or maps
  are read (`elemKind`), and the empty set and the constant map of the input
  are of the type of the sort that they are written with (`tyOf`), so that an
  empty set of values of a datatype is of the kind of its elements
  (`elemKindOf`).
- The value of a key of a map of values of a datatype is of that datatype
  (`dataKindOf`), so that its equality is lowered.

**The readings of parameters and results.** The parameters and the results of
the functions of the input of sets and maps of integers, booleans and values of
datatypes may have the kinds of sets and maps, in place of the kind of any
value, so that the bodies read their members. `readInput` takes whether they
do, and whether their sets are related member by member (`LK.mset`), which a
set that is an argument needs where the script writes its elements in another
order. The theorems are stated for all the readings, and `inox-solution`
reports the reading with these kinds where the other trusts something and this
one trusts less, and the reading by members where that still trusts something
and this one trusts less (`joined`).

A parameter or a result of a function of the input of a refinement has the
kind of its base sort (`peelRefs` in `readInput`), as a parameter or a result
of a type alias of it does: the functions of the program of the semantics have
no types, so that the refinement of a result is not part of the function that
is read, only a fact about its calls, which the encoders state as the typing
of a call and the link doesn't derive. A certificate that rests on it then
trusts that fact, or its lowering.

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

A variable of a set of such refined elements is read the same way, as a
variable of a set of the base sort with the constraint
`(forall ((y B)) (=> (member y x) p))` on its members, except where the
predicate is `false`, as the set is then empty and its sort is read as such.

A variable of a refinement of a refinement, of a refinement of a datatype
without type arguments, or of a refinement whose predicate has equalities,
connectives, assumptions, conditionals or calls of functions of the input, and
mentions its own variable only (`ownOnly`), is read the same way, with the
conjunction of the constraints of its refinements, innermost first
(`peelRefs`): a value is of the sort where each predicate evaluates to `true`,
which is where the conjunction does. The refinement of a parameter of a
quantifier, of a lambda or of a function is read with equalities, connectives,
assumptions, calls, applications and selections too (`Input.readPure`).

A variable of a dependent function sort that `readPiSort` doesn't read, such as
one that takes functions, is read as a variable of the function values of the
base types, as one of a function sort with such refinements is, and a variable
of a dependent tuple as one of the tuples of the base types of its components:
the input is then one of more values, of which a theorem that it has no
solution is the stronger one, and the links don't relate their refinements to
the query, whose lowering is then trusted.

**Sets whose members a constraint refines** ([`SetRefs.lean`](../Inox/SetRefs.lean)).
A set of integers of the input whose members a constraint refines,
`(forall ((y Int)) (=> (member y x) e))`, holds the members of the set that the
variable of the query is matched with, in a solution of the input
(`setPredsOf`, `setQs`, `SetBsOk`, `setForall_members`). So the facts that
follow from clauses of the members of that set are not trusted either: that the
set is empty or `e` holds of its `set.choose`, and of a member that it is read
at, along the chain of the sets that remove their `set.choose` (`setClauses`,
`setClauses_sound`), and that removing it changes a set that is not empty. With
the typing of a set of refined integers that the checker reads as `true` at its
rest, those are the facts of the typing of such a set (`setJustCovered`,
`no_input_solution_sets`, `inputTrusted_of_setsCx`).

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
- **Disjunctions.** A disjunction that holds is lowered to a disjunction where
  its disjuncts before the last are lowered to those at their positions, and
  the last, which holds where they are false, as constraints that hold are
  (`or_cons_true`), so that a quantifier may be its last disjunct.
- **Instances at skolems.** Where it holds, a quantifier of one parameter may
  also be lowered to `(=> true b)`, where `b` is its body at an integer
  variable of the query that no variable of the input is matched with, as Inox
  lowers a quantifier to its instance at a skolem; a call of a function without
  type arguments is lowered as its body is.
- **Lets of propositions.** The `let`s of propositions of a constraint are
  lowered this way where they hold, as conjuncts, or as equal to a conjunct
  (`letsCheck`, `lets_sound`).
- **Free skolems.** The link holds whatever integers it gives such skolems, so
  that the base clauses hold at any value of one of them (`SkolemsFree`). The
  instance at a skolem that follows from the base clauses then holds only if
  its quantifier does (`cxCheck`, `cxOk_of_free`), and so do the facts that
  follow where it does (`justCovered`, `no_input_solution_cx`).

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

## Solutions of the types of the input ([`TypedSolutions/`](../Inox/TypedSolutions/Sound.lean))

The checker reads each typing of a value, `((as typing!k T) mode x)`, as the
call of its typing symbol at `x` (`typingSymbol`): a function of the query to
the Booleans, `typing.` followed by the hexadecimal digits of `T`, and
`typing.c` for the typings of contracts, which leave out the invariants of the
datatypes. The query declares it and gives it no definition: the intended model
interprets it as the typing of the input (`Inox.Lowered.typingG`), for every
type. The theorems on the terms then don't cover the facts that state these
typings (`Typed`, the clauses tagged `typing holds`) nor those that unfold them
(`typing`, the unrollings of the types that these reach): they remain, as facts
that hold where the typing symbols are the typings of the input.
`no_typed_solution_tr` is about the solutions whose values have the types of
the certificate's input (`Typed`), through the link of the input with the
query: their types in the program with the refinements of the fields of the
input, the refined results of the applications of the variables of function
values, and members of the sets of refined integers that satisfy their
predicates. The check covers these facts with the recognizers of the theorem on
the input (`typedCovered`, in `Check.lean`), without the check that the input is
lowered to the query; the link only selects the refinements.

A typing of an element of a domain under a binder, such as the guard
`((as typing!k T) "contract-domain" w)` of a quantifier, is part of the
formula: it is the call of its typing symbol too, for every `T`. The lowering
guards the body of a quantifier whose variables have refined sorts by the calls
of their typing symbols (`typingGuard`), but not those that such a typing
already guards (`guardedVars`). The typings of the captures of lambdas and the
inhabitedness of types are still `true`.

## Inputs with bags ([`BagInput/`](../Inox/BagInput/Sound.lean))

The link doesn't relate the bags of the input to the encoder's datatype in the
query. Instead, `encodedInput` reads the input as the encoder makes it: the
definitions of the encoder, which the certificate names in its `encoders`
witness, and the encoded terms of the constraints, which the link lowers to the
query as it does other datatypes. `no_input_solution_bags` gives the input with
bags no solution from the encoded input's: where `check` holds (in
`Check.lean`), a solution of the input with bags gives one of the encoded input
(`solution_encoded`), through `covers_encoded` with the names that
`bagsCheck` checks, so that nothing of the encoder is trusted. The check takes
inputs of variables of the integers, the Booleans and the bags of integers,
with no functions or datatypes of their own. `no_input_solution_bagsTr` is the
variant that trusts the facts that the check on the terms doesn't cover.

A bag literal of one element with a positive multiplicity, `(bag.singleton e
n)`, is encoded as the `Node` of a `Leaf` and of the `Elem` of `e` and `n`, under
an `ite` whose condition is `false` (the encoder's test for the elements before
it, of which there are none): `Encodes.single`, which `encodesCheck` checks.

The constraints of `expressions/bags` with one bag operation, and those with
bag literals of one element, have no solution so.

## The variants that trust something

- `no_input_solution_tr` is `no_input_solution` where the facts that the check
  doesn't cover are trusted, in the graph of the function values of the input
  (`InputTrusted`). `inox-solution --input` says how many facts it trusts, by
  the kinds of their rules.
- `no_input_solution_lowered` ([`Trusted.lean`](../Inox/Trusted.lean)) also
  trusts the lowering, where the input is read and the certificate is in the
  fragment but the check doesn't match them (`LowerTrusted`): a solution of the
  input gives one of the query, in a graph of the functions that no equation
  defines, in which the facts that the check doesn't cover hold.

On the corpus these two cover 3 more certificates, 68 of 72 in all. Of the
others, 2 have functions of `Unit`, which are outside the fragment, and the 2
of `domain-map-with-refined-values`, whose constant arrays Logos reads as
declared symbols, are outside the fragment, as their base clauses are not the
translations of the input.

## Inputs that compare or apply lambdas ([`LamInput.lean`](../Inox/LamInput.lean))

- `no_input_solution_lamNe` says that an input whose only constraint is that
  two lambdas of an integer differ has no solution where their bodies have
  outcomes (`outOf`): a comparison of linear functions of the parameter where
  the body has a value, and a piecewise linear function that is that value,
  through `let`s, conditionals and calls of functions whose bodies are
  assumptions. Its query is lowered to the inequality of integer constants of
  the lambdas and to whether the applications of their dispatch function differ
  at a point, and the equations of the dispatch function have the same outcomes
  (`lamNeCheck`). A solution of the input gives a point where one lambda has a
  value and the other doesn't, or both have different ones, so a solution of
  the query in the graph that answers the dispatch function with the values of
  the bodies, and the functions of failures with whether they fail, which
  `no_solution_of_reachedA` excludes.
- `no_input_solution_lamApp` says that an input whose only constraint is that
  its variable is a lambda whose application to an integer has a value has no
  solution where the outcome of the body at that integer is a failure or
  another value (`lamAppCheck`): the variable equals the lambda on the
  integers, as its parameters are integers.
  Where functions are compared by their values, the constraint is read as
  the proposition that the variable is extensionally the lambda, and
  `no_input_solution_lamAppX` says the same (`lamAppXCheck`): the variable
  has the value at the integer, so the oracle's extensional equality, which
  holds, gives the lambda an equal value there
  ([`LamExt.lean`](../Inox/LamExt.lean)).

## Where these theorems hold on the corpus

As `inox-solution --input` says, these theorems hold of 65 certificates:

- the 3 of `error-is-infeasible`;
- the 5 of `lets-and-assumptions-around-partial-terms`;
- the 5 of `ground-terms-that-evaluate`;
- the 4 of `arithmetic-over-partial-operands`;
- the 4 of `selections-of-constructions-with-partial-fields`;
- the first of `real-division-by-zero-is-infeasible`;
- the 3 of `constructions-under-invariants`;
- that of `bitvector-division-by-zero-is-total`;
- the 7 of `empty-function-codomains`;
- that of `empty-type-parameter`;
- that of `unification`;
- the 5 of `quantifiers-in-connectives-over-partial-bodies`;
- that of `size-negative`;
- the first of `none-comparisons-with-constructors-without-functions`;
- the 6 of `lambdas-with-partial-bodies-extensional`;
- the 4 of `functions-in-sets-and-fields-extensional`;
- that of `dependent-not-lucky`;
- that of `refined-result-of-a-curried-function`;
- the regression certificates of `LambdaPointers-Issue115`, `FunctionMatchers`,
  `SchedulerMulti`, the second of `Lambdas3` and the third of `STLCTerms`;
- the 3 of `propositional-bound-quantifier`;
- that of `in-recursive-function-3`;
- that of `element-in-mask`;
- that of `sets-with-empty-base-type-are-empty`.

The 5 of `cache-tree-inside-and-outside-of-a-quantifier-domain` and
`cache-inductive-adt-inside-and-outside-of-a-quantifier-domain` trust their
lowering: their variable of function values takes a datatype with a refined
field, of which `OfTy` types more values than Inox does, so that the type that
Inox gives the variable says nothing of its applications to them.
