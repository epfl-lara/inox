# The lowering of the input to the query

The end-to-end theorem composes two halves. The script half says that the query that cvc5 refuted
has no solution. The input half, which this note is about, says that every solution of the input,
after its encoders and its recorded steps, gives a model of the query (`LinkModelBase` in
[`Applications.lean`](../Inox/Joined/Applications.lean)): a graph and values that make the query
true, with what the script half asks of them. `no_input_solution_rules` composes the two.

The input half is proved in two layers:

- [`Lowered/`](../Inox/Lowered) says what expressions, types and values are lowered to, and that the
  evaluation follows, for any signature that satisfies its hypotheses. It knows nothing of
  certificates.
- [`Joined/`](../Inox/Joined) reads the certificate, finds the signature that relates its input to
  its query (`Link`), checks it (`linkCheck`), and proves the hypotheses of the first layer.

An input that the check doesn't relate to its query gets no theorem
([not-proved.md](not-proved.md)), so nothing here adds trust.

## The relation

`Lowers S Γ e e' k` ([`Relation.lean`](../Inox/Lowered/Relation.lean)) says that the expression `e` of
the input is lowered to `e'` in the query, with values of the kind `k`. `S : LSig` is the signature: what
the functions, constructors, fields, dispatchers and lambdas of the input are lowered to. `Γ` gives the
lowering and the kind of each variable. Each construct of the language has a rule, and so has each
encoding (bit-vectors for signed ones and for characters, codes for function values, constructions for
tuples). A few rules are rewrites of the simplifier, or of the way in which Logos reads terms.

There are two ways to establish the relation, and both are sound:

- `lowersCheck` decides it of two given expressions
  ([`Check.lean`](../Inox/Lowered/Check.lean), [`CheckSound.lean`](../Inox/Lowered/CheckSound.lean)).
- `lower` computes what an expression is lowered to
  ([`Lower.lean`](../Inox/Lowered/Lower.lean)), and `lower_lowers` says that it is in the relation
  ([`LowerSound.lean`](../Inox/Lowered/LowerSound.lean)).

## Kinds and values

The kind of an expression (`LK`, in [`Kinds.lean`](../Inox/Lowered/Kinds.lean)) says how its values
are encoded. Three relations are about values, by induction on kinds:

- `Has T Cd k v`: `v` is a value of the kind `k`. `T` gives the kinds of the fields of constructors, and
  `Cd : Vals` says which function values each dispatcher applies, and which constructions the input
  makes.
- `VK K C k v v'`: `v` is lowered to `v'`. `K` gives the constructors, and `C : Codes` which function
  values an integer is the code of, and the representative of a construction of a quotient.
- `Sub k k'`: values of the kind `k` are lowered at `k'` as they are at `k`.

Function values are lowered to integers, their codes. One integer is the code of every function value of
a class, so the lowering doesn't depend on which member of the class the input has.

Sets and maps are related up to the order of their entries, so an operation on them is lowered to
the same operation. What this needs is that the lowering keeps the comparison of the elements or keys:
`eqLK`, `clK` and `elK` say of which kinds it does, and `KeepsEq`
([`KeepsEq.lean`](../Inox/Lowered/KeepsEq.lean)) what follows for the operations.

Under partial functions the semantics gets stuck where it compares values with function values inside, and
the query doesn't, as it compares their codes. So a membership, an inclusion, an intersection or a
difference is only of sets whose elements have none (`LSig.clOk`). A union, an insertion or a literal is of
sets of elements of any kind of `clK` (`LSig.insOk`): `set_insert` compares the elements without function
values inside only, which gives an answer (`KeepsEq.nsFree`, `EqHalts.free`), and adds the others.

## The theorems

- `lowers_eval` ([`LowersEval.lean`](../Inox/Lowered/LowersEval.lean)): where `e` has a value, `e'` has
  a value that it is lowered to, with enough fuel. `lowers_truth` and `inline_truth` say the same of the
  truth of propositions.
- `lowers_stuck` ([`LowersStuck.lean`](../Inox/Lowered/LowersStuck.lean)): under partial functions, where
  `e` gets stuck, so does `e'`. A quantifier skips the instances that get stuck, so the quantifiers
  need it.
- `lowers_back` ([`LowersBack.lean`](../Inox/Lowered/LowersBack.lean)): the converse under partial
  functions, where `e'` has a value, `e` has one, which it is lowered to. It needs that the graph of the query
  answers applications only where the input halts, and that the quantifiers that are assumed have a truth
  (`BackHyps`).

The input is evaluated on a graph `Gs`, which answers some of its functions, and the query on a
graph `G`. `Gs` is empty (`noGraph`), except where quotients are lowered. What the lowering asks of the two is
`Source`, and what it asks of the functions and the datatypes of the signature is `Funs` and `Ctors`. The graph of the
query, `appGraph`, answers its free functions: the dispatchers, by the applications of the input, the codes
of lambdas and of interpretations, the typing symbols, the constant maps and the operations on
floating-point numbers.

## The link

`Link` ([`Names.lean`](../Inox/Joined/Names.lean)) names the variables, functions, constructors, dispatchers
and lambdas of the input in the query. `Link.choose` reads it off the certificate, and `Link.sig` is the
signature that it stands for. Nothing is assumed of the choice: `linkCheck` checks the functions, the
datatypes and the typing symbols that it names, and that every conjunct of the query comes from the input in one of
the ways of `qArms`:

- it is what the constraints are lowered to (`lowerOk`), as described [below](#conjuncts);
- it follows from one constraint, by going through the conjunctions, disjunctions, conditionals,
  assumptions and quantifiers of the two together (`holdsCheck`, `letsCheck`);
- it is what a proposition is lowered to (`plowOk`), or follows from the truth of a quantifier
  (`truthDefOk`);
- it is a literal of the solver, whose meaning the certificate gives (`litOk`);
- it is one of these under assumptions of typings (`typedAsmsOk`, `strippedOk`, `droppedOk`).

`lowerCheck` is the check with the first way only. The bodies of functions are checked by the relation:
each equation of the query is the lowering of the function that it names, at an instance.

## Typings

A type is lowered without its refinements, and what they say enters the query as typings: calls of a
typing symbol at a value of the lowered sort. The graph answers the symbol of a type `T` at `w` by whether `w`
stands for a value that Inox types at `T` (`typingGB`, in
[`TypingGraphTy.lean`](../Inox/Joined/TypingGraphTy.lean)). So the typings that the query states of the variables, of the fields and of
the results of functions hold where the input is typed, at every type: refined types, datatypes with
invariants, types of functions with contracts, and types that are made of these.

## The guards of quantifiers

The sort of a parameter of a quantifier has more values than the type of the parameter where the
type is refined, or is a datatype with an invariant or with fields of such types. The query then
guards the body by the typings of the parameters, and what a guard has to give depends on the
side the quantifier is on.

- **A quantifier that holds** has every instance at values of the types of its parameters. The
  query's instance is at a value `w` of the sort, so the guard has to give a value of the type
  whose lowering is `w` (`GuardUp`). `lowerForallG` lowers a quantifier over any number of
  parameters, each guarded by the typing symbol of its type (`guardedParam`) or by nothing
  (`underGuards`). The query may state the body under assumptions of typings that the lowering
  of the body alone doesn't give, so the rule takes the bodies of the query's own quantifiers
  (`queryBodies`) and accepts one that the body is lowered to with these assumptions (`lowerBody`).
  `guardUp_link` proves `GuardUp` for all of them at once: the symbol holds of `w` where `w` has
  the SMT value of a lowering of a value of the type (`typingGS`), and a value of a plain sort
  (`plainQField`) is given by its SMT value (`trV_inj_plain`), so `w` is that lowering.
  One rule covers every type of elements (`Link.guardElem`, `guardUp_ek`): refinements, datatypes
  at type arguments, type parameters, and tuples, sets and maps of these, at any depth. The typing
  symbol holds of a value `v` whose lowering has the normal form of `w` (`typingGB_typed`,
  `Link.symTy`). As `w` is of the type of the query, it is also what some value `x` is lowered to
  (`kA_onto`). Values lowered to values of one normal form have one normal form themselves
  (`vk_keepsD`), so `v` has that of `x`, and is lowered to `w` too (`vk_leftD`). The rule doesn't
  look into the values, so it asks nothing of the elements of sets or of the keys of maps.
  Of the types, it asks only that every value of the type of the query is what a value of the type is
  lowered to (`ontoTy`). For the datatypes that are lowered along the types of their fields
  (`Link.kd`), that follows from the types of the fields, by induction on the size of the value
  (`kind_onto`, `Link.ontoKd`).
- **Types with function values inside** follow the same rule (`Link.gk`, `guardUp_fn`), at the kind
  along the type (`kA`), where functions may be of dependent types too. A dependent tuple, at any
  place of the type, has the kind of the tuple of its components (`kA_sigma`, `lowA_sigma`). An
  integer that is no code is of no kind, so here the type of the query has more values than the type
  has lowerings. The typing symbol settles it: it reads the codes that it finds at the types of their
  dispatchers (`Mng.ct`). It leaves out parts of the values of maps and datatypes, such
  as the default of a map, so of the types of functions inside of these, and only of these, every integer
  has to stand for a function value (`rightTy`, `kA_right`, `Link.ontoFn`, `Link.ontoKf`).
- **Without a guard** the quantifier of the query is over every value of the sort. Inox states one so where
  the type has no refinements, such as a tuple or a datatype with function values inside. The rule
  (`Link.freeElem`, `guardUp_free`) asks that every value of the sort is what a value of the type is
  lowered to (`ontoTy`, now of the whole type), one of the kind of the type (`kA_onto`). Such a value is
  one of type-checked closures (`kA_tcv`), and Inox types it (`Link.typesTcv`): where functions are
  partial, or the type has no function values. Datatypes with function values in their fields, also
  recursive ones, are of these types where their fields are, at the type arguments (`typedDt`,
  `typed_of_tcvIn`).
- **A quantifier that fails** has a witness, a value of the types of its parameters, so the guard
  only has to hold of a value of the type. `typedGuardsOk` takes any conjunction of assumptions
  that `unfTypingOk` accepts of one of the parameters, for quantifiers of Boolean bodies
  (`falseCheck`) and over propositions (`falseQ`): the typing symbol of the type, or the typing
  unfolded to any depth. It is the check of the assumptions that the query makes of the
  variables of the input, in the context of the witnesses. A witness is related to what it is lowered to
  at the kind of its type: through its elements (`ekOf`), or along the type where it has function values
  inside (`Link.gk`), in `Link.wits`. One of a datatype is of the kind of the instance of its sort
  (`Wits.dk`, `Link.witDK`), also with function values in its fields, except where the quantifier is the
  body of a call with type arguments (`exDK`).
- **The typing of a counterexample** may stay a local symbol of the certificate, which unrolls the typing of
  a function value inside. The source expression is then read with the instance as the certificate means it,
  with the call of the typing symbol for this guard (`termStepsOfW`).

## Function values

The query reads function values in one of two ways: as codes that dispatchers apply (kind
`.code g`), or, with hints, as function values of Logos (kind `.fn h n`), closures that apply their
code through the graph `h` of their type (`mkClo`). Both cover every type of function values:

- **Graphs.** The types of the function values that the link names each have a graph: those of the
  variables of the input, of the lambdas, of the parameters of functions and of function values,
  and of the fields of datatypes. `fnTyGraph` finds the graph of a type, without its refinements.
- **Lambdas.** `LSig.lams` gives the lambda that a name of the query stands for, with its kind, and
  `lamArgs` the variables that it captures, of any types. There is one rule (`Lowers.lam`) and one
  condition on the graph of the query (`LamOk`), for closed and capturing lambdas and for both kinds.
  A name of the query may stand for several lambdas of the input that are the same up to the names
  of the variables that they bind (`LSig.lamRens`, `Link.lr`): `Inox.Alpha.lamAlpha` compares them
  as the semantics does, so that their closures over the same values are of one class.
- **Captured values.** The call that stands for a lambda takes each captured value at the kind of the
  type of its variable (`argK`, `LSig.lamKind`, `capAt`). This kind gives the typing of its values
  and their classes, so that the values that the code of the closure stands for are of the classes
  of those that the lambda captures (`lamArgs_dec` in
  [`Applications.lean`](../Inox/Joined/Applications.lean)). It isn't asked that the lowering keeps
  their equality: captured values may be sets, maps, tuples and values of datatypes with function
  values in them. The parameters of functions that lambdas capture have these kinds, too, so the
  arguments of the calls are of them. For the results of operations, `shapeK`
  ([`Shape.lean`](../Inox/Lowered/Shape.lean)) gives the kind of Booleans, of literal strings and of
  unsigned bit-vectors.
- **Results.** A result of an application may be a set, a map, a tuple or a value of a datatype with
  function values in it, at any depth. It has the kind of its type (`Link.lowK`) and is lowered along
  the type (`lowA`). Values of one class, such as two sets with the same functions in different
  orders, have lowerings of one normal form (`fnK_csame` in
  [`FnResults.lean`](../Inox/Joined/FnResults.lean)), and the graph of the query takes one value for
  all of them (`lowRep`).
- **Quantifiers over function values.** A quantifier of the input over the function values of a type
  is one over the integers in the query (`dataParam`, `LSig.qfn`). It is lowered because every
  integer stands for a function value of the type: the one it is the code of, or else a default one
  (`CodeOf`, `codeOf_total`), so whatever the solver finds for an integer is so for a function value.
  `Link.qf` lists these types: functions without refinements, of a result that has a value (`dfltV`),
  where the functions of the input are partial. The body of the default function value is a literal of
  the type (`dfltE`): one of a constructor whose fields have values for a datatype without an invariant,
  and a captured variable for a type parameter. Values of these types can't be compared
  extensionally by their codes, as two integers may stand for the default one.
- **Quantifiers guarded by the typing of a function value.** Over a dependent or refined type of
  functions, the query guards the quantifier by the typing symbol of the type, which says what the
  integer stands for, so nothing is asked of the other integers (`guardedFn`, `guardUp_link`). The
  symbol has to read codes at its type: a function value with no value at any argument is of several
  types of functions, with a code for each, and the dispatcher of one type doesn't apply its codes
  at the others. So the typing symbol of a type of functions with a dispatcher holds of the codes
  that stand for a function value of the type at that type (`Link.fnCodes`), and the query may assume
  it of a term whose dispatcher applies function values of the same erasure (`Link.fnKindOk`).
- **Types that the query leaves out.** `Link.na` lists the graphs whose applications the link
  doesn't lower, as their arguments or results are of types without a sort in the query. The function
  values of these types are still related, and can be captured, compared and passed on.
  `Link.fitsAt` is why their typings hold: no dispatcher of the query returns their results.
- **Variables that the query leaves out.** The query may simplify away every clause on a variable
  that a lambda captures. `FnHints.named` are the symbols of the variables of the input, and
  `namedVars` gives the query `k = k` for each that no clause mentions, so that it has a value.
- **Datatypes with fields of function values.** `Link.cloSort` accepts the sorts whose fields are
  plain or function values with a graph, recursive sorts included. Values of these sorts are
  arguments of function values like any other: fields with equal codes are of one class, so
  constructions of them are too.

## Typings that the query assumes of values

Inox asserts the typings of the function values that an expression applies, and of what the
applications give, where the expression does: `(forall ((z Int)) (> (g z) (g x)))` of `g` in
`Int => Pos` is `(assume (typing g) (assume (typing (g z)) …))` in the query. An expression
is lowered to such an assumption where the typing holds of a value that the expression evaluates,
as an assumption that fails would have no value:

- `S.valKinds t` are the kinds of which the typing symbol `t` holds of every value
  (`ValTypOk`). `Link.valKindsOf` gives them from the type of the symbol: the kind of a parameter
  of the type, and the kinds of the codes of each dispatcher whose type is that one without
  refinements. `valKinds_graph` proves them of the graph of the query.
- `Lowers.valTyp` is the typing of the value of the expression itself, and `Lowers.appTyp` the
  typing of the function value that an application applies. Both have a value only where the
  expression does, so an expression that fails or doesn't terminate is still lowered to one that
  may.

## What the query is, read from the certificates

What the simplifier, the printer and Logos's reader make of the constraints, beyond the names:

- **Sums and products**, as Logos reads them back: `a + b` is `a + (b + 0)`, except that Inox
  prints a sum whose second operand is a sum as one sum, so `a + (b + c)` is `a + (b + (c + 0))`.
  Products end in `* 1` the same way. Bit-vector operations end in their neutral element, and
  string concatenations in the empty string.
- **The integer of a signed bit-vector** is printed with SMT-LIB's `bv2nat`, which is the
  integer of the unsigned bits, as `(ite (bvslt x #b0…0) (- (bv2nat x) 2^w) (bv2nat x))`
  (`signedInt`, `Lowers.bv2intSigned`).
- **Negations** of comparisons, conjunctions and implications are pushed in: `¬(a > b)` is
  `a ≤ b`, `¬(a ∧ b)` is `¬a ∨ ¬b`, `¬(a ⇒ b)` is `a ∧ ¬b`.
- **Lets** are inlined. A Boolean let whose variable is unused is kept as the self-equality of
  its value, `(v = v) ∧ b`; one in an arithmetic position is dropped.
- **Typing guards.** A constraint over a variable whose type has an invariant, or holds fields
  that have one, is the assumption of their typing: `assume (inv x) q'` for a sort with an
  invariant, and `assume (if (is x C) (inv x.f) true) q'` for an `Option[Pos]`, with `true` as
  the test of a sort of one constructor. These are the typings of the free variables,
  one level unfolded.
- **Several constraints** become one conjunct: the first, under the assumption of the others,
  `assume (and c2 ... cn) c1`.
- **Extra Boolean conjuncts** (`@u.4`, `(not @u.9)`) are blockers and quantifier literals of
  the templates, whose meanings the certificate gives.
- **Function equality** under extensional equality becomes code equalities plus the
  definitions of witnesses of disequality, `w = ¬(app f x = app g x)`.

## Conjuncts

The certificates show one conjunct for the constraints of an input: the first constraint, under
the assumption of the typings of the variables and of the other constraints, `assume g1 (… (assume
cn c1'))`, where an assumption `And [a]` is printed `a` and `true` is left out. `lowerC` gives that
conjunct, and `lowerC_true` says that it holds, with enough fuel, where the typings and the
constraints are Booleans that are true; what it takes of the lowering is `LowSound`, that an
expression lowered at the kind `any` evaluates to the Boolean of the input, which `lowers_eval`
gives (`lowSound_of_eval`). Constraints whose value is a proposition (quantified ones) are the
quantifier stage. The other constraints that aren't Booleans are left out (`lowerInputs`): a
conjunct with fewer assumptions still holds.

Quantifiers, as the certificates show them: a call of a function whose body is a quantifier,
which holds, is lowered to `(passume (forall ps' b') true)`, whose value is `true` where the
quantifier holds; a quantifier that fails is lowered to its body at skolems. `lowerProp` does the
first, for the operands of the constraint (`lowerHolds`): a quantifier, or a call of a function
whose body is one, inlined at its arguments and at the instance of its type arguments (`inlT`).
What it takes of the lowering is `TruthSound`: `lowers_truth` for the quantifier, and
`inline_truth` for the call, whose value is its body as a proposition, which holds as the body
does in the environment of the arguments. The names of the
bound variables of the query are fresh for each copy of the body (`x!6` for `x!9` of the
function), and the certificate gives them in its `names` records, so `lower` takes them as data
from the certificate, as it takes the codes of lambdas (`lc`): any choice is sound, since
`Lowers` relates a binder to any name (`forallCtx`). Only the direction that a solution needs is
proved: the quantifier of the query holds where the one of the input does.

Inox splits a quantifier that holds, `∀ ps. c1 ∧ … ∧ cn`, at the conjuncts of its body (the
`Forall` case of `TemplateGenerator`): the query has `(and (passume (forall ps' g1') true) …)`,
where `gi` is the conjunct `ci` guarded by the conjuncts before it that may fail,
`(=> (and cj …) ci)`, since `ci` is only evaluated where they hold. Which conjuncts may fail is the
simplifier's decision, so `splitRf` (`Lowered/Split`) reads the guards off the query: the
operand of the query at the quantifier is a conjunction (`Link.operand`), and for each conjunct it
tries whether the one before it guards those after it, keeping the guards whose lowering is the
query's. Each guarded conjunct is lowered as a quantifier like any other (`lowerQuant`), and
`assumeQ` leaves the conjunction of their assumptions as it is. Any guards are sound: where the
quantifier holds, each conjunct is `true` at each instance, and so is each guarded conjunct
(`forall_guarded_true`, `splitRf_sound` in `Lowered/SplitSound`).

Inox keeps, in the quantifier of a conjunct, only the parameters that the guarded conjunct reads
and those whose types may be empty. Where the query's quantifier has fewer parameters than the
input's, `lowerConj` leaves out those that the conjunct doesn't read and whose types have values
(`unread`), as the simplifier's step `drop-variables` does (`DropPart.dropNames`, whose
`dropNames_sound` gives the quantifier without them where the one with them holds). Where it keeps
none, Inox states the guarded conjunct without a quantifier, and the query has its lowering as a
Boolean: `lowerConj` lowers a conjunct of Boolean shape (`Simplified.boolShaped`), or one that the
link's `bl` accepts as a call of a Boolean function, with `lower`, and `LowSound` gives its value, `true`, from the instance of the quantifier without parameters
(`forall_nil_true`).

A call of a function whose body is such a quantifier is lowered as the quantifier is (`callRc`,
which the link gives the lowering as `rc`), at the instance of its type arguments and in the
inline context `inlineCtx Γ ps es`: over datatypes (`lowerForallD`), or with `splitRf`, so over
refinements, split at its conjuncts, parameterless conjuncts included. `inline_env` gives, where
the call holds, the environment of the call, where its body holds, whose lowering context is
`EnvOk`, and whose types are those of the instance (`TyOk`). The link derives there the soundness
that these lowerings take (`callRc_sound`'s `hIn`): `TruthSound` at the instance
(`truthSound_at`), `LowSound` from `lowers_eval` at the instance, and, where the function has no
type parameters, `DataTruthSound` and the soundness of the refinements, whose lowerings apply only
there (`lowerForallD` and `lowerForallR` check that no type parameter is in scope).

A quantifier that fails, `PropNot (Forall qs b)` or `PropNot` of a call of a function whose body
is one, is lowered to `(not (=> true b'))` with `b'` the body lowered at the witnesses of its
parameters (`lowerFails`, with `wctx` naming the query's variables). What it takes is
`FalseSound`: where the quantifier fails, `b'` evaluates to `false`, which `witness_spec` gives
at the certificate's counterexample (`fails_lowered`, `fails_call_lowered` in Joined/Fails). The
parameters of a generic function's body are instantiated first (`instParams`, `instQ`), and
those whose names the certificate doesn't give are matched to its skolems by base name, in
order (`negWits`), since the simplifier renames them (`x!11` of the function for `x!8`).

The reader makes a call of a function whose body is a quantifier a proposition wherever it
occurs (`propify` for every input, with `isProp` knowing the functions that are propositions), so
`(and (isCommutative f) …)` is a `PropAnd` and the input's quantified constraints have a truth.

## Quotients

A sort with an equality of its own is a quotient, whose values the solvers compare with their own
equality. The lowering relates a value of a quotient to the lowering of a representative of its
class, the least member (`Lowered/QuotientReps.lean`):

- A construction is lowered to a call of the class function of the sort (`Lowers.quot`), and a call
  of a function that reads the representation to a selection of the field (`Lowers.read`).
- The input is evaluated with a graph that answers these functions with the chosen members, which is
  the evaluation that the solver's assumption of quotients is about (`QuotientAssumption`).
- Comparisons are kept (`KeepsEq`, `Lowered/KeepsEq.lean`), also those of the elements of sets and
  of the keys of maps, and of datatypes that hold values of quotients.
- `source_of_typed` (`Lowered/QuotientTypes.lean`) proves all that the lowering needs of this
  reading (`Source`) from the assumption, where what the input constructs is typed.
- `quotKindsB` (`Lowered/QuotientCheck.lean`) checks what the lowering needs of the kinds of the
  fields of quotients, and `withQuots` and `quotGraph` (`Lowered/QuotientSig.lean`) add the class
  functions and the reads of the query to the signature and the graph of a link.
- Lemmas of the link are about any graph of the input. What they need of refinements, invariants
  and truths (`RefsOn`, `InvsOn`, `TruthOn`) is proved for the graph that answers nothing, and
  `Joined/HeldGraph.lean` proves it of the expressions that hold for any other.

The representations are of primitive values and of datatypes of these. Those with function values,
sets, maps or tuples inside aren't lowered yet, as the equality of datatypes with such fields isn't
kept (`eqKind`). The link (`Joined/`) doesn't use these signatures and graphs yet, so it still
rejects programs with quotients.

## What is not lowered

- Bags and the extensional forms (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`): the encoders replace
  them before the lowering ([input.md](input.md)).
- Quotients of function values, sets, maps and tuples, and quotients in the link (see
  [above](#quotients)).
- The equality of closures. The semantics gets stuck on it, so there is nothing to relate. The equality of function
  values is what the extensional forms express.
- Expressions that are not well typed, such as an `Equals` of operands of different kinds. They don't
  evaluate, or only where the lowering doesn't need to relate them.
