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
- it is one of these under assumptions of typings (`typedAsmsOk`, `strippedOk`, `droppedOk`);
- it holds whatever the values of the variables of the query are (`tautOk` of
  [`Tautologies.lean`](../Inox/Bridge/Tautologies.lean)), as what is left of the definition of a value that a
  lambda captures, `if (l is cons) l.hd == l.hd else true`: it has a value wherever its variables have values of
  their types, and its conclusions are `true` or compare an expression with itself.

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
  values in them. A captured tuple that the query passes as a value of the datatype of the tuples
  is of the kind of this datatype (`Link.capOk`). The parameters of functions that lambdas capture have these kinds, too, so the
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
  extensionally by their codes, as two integers may stand for the default one, so a quantifier whose
  body may hold by an equality of the parameter (`holdsByEq`) is guarded instead (`openTys`).
- **Quantifiers guarded by the typing of a function value.** Over a dependent or refined type of
  functions, or where the body compares the parameter, the query guards the quantifier by the typing symbol of the type, which says what the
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

- The result of an uninterpreted function whose result type is a refinement is lowered to the call
  under the assumption of the refinement at it. Where the refinement mentions a parameter, Inox binds
  the arguments and the result first: `(let ((a e)) (let ((r (u a))) (assume (and (typing r) p) r)))`
  (`Lowers.unintRefLet`, and `Lowers.unintRefGuardLet` where the interpretation of the function
  guards the refinement by the typings of its arguments). The assumption may have the typing of the
  result by the symbol of the result type as its first conjunct (`TypedRef`).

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

Where functions may fail, `b'` is `(or b'' f)`, with `f` where the body fails. The body has a value,
false, so that the assumptions that it evaluates hold, and so does what its parts say
(`falseFacts`): `f` is false (`noFail`), and `b''` is what the body without its assumptions is lowered
to (`plainForms`). The encoder names an assumption of an expression of the parameters by a lambda,
`(λx. assume p x)(e)` for `assume p e`, and `nameAssumes` does so too. The query may also leave out
disjuncts of the body (`partsB`).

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

The representations are of primitive values, and of datatypes, tuples and sets of these (`repKind`,
`Lowered/QuotientReps.lean`), which may hold values of other quotients. The lowering of a set is unique only
up to the order of its elements, so the class functions choose a lowering, and agree on values that are the
same SMT value (`graphTy_abs`, `Joined/QuotFacts.lean`). The sets are of integers, Booleans, strings and
unsigned bit-vectors where the input constructs them (`flatTyB`, `Joined/QuotTypes.lean`), and the results of
the dispatchers hold none (`plainTyB`). Representations with function values or maps inside aren't lowered yet.
Sets and maps of values of quotients are lowered with the representatives of their
elements, keys and values (`Joined/ElemRep.lean`), which keeps their comparisons and their types.

The link of an input with quotients is one whose only function values are those of the variables of the
input (`Joined/QuotLink.lean`, `Joined/QuotModel.lean`), and whose functions of the query `Link.withQuots` finds
(`Joined/QuotChoose.lean`) and whose checks are computed (`quotLinkCheck`, `quotTypesCheck`). A solution
of the input then gives one of the query (`quot_model_checked`), and the class functions of the query
give the values of a quotient as the solver's clauses say (`quotClasses_ok`,
`Joined/QuotClasses.lean`). `quotientWhy` (`Certify/Check.lean`) is the arm of the verdict for these inputs
(`no_input_solution_quotients`, `Certify/QuotCheck.lean`), and `certify_sound` assumes what the solver does
of the quotients (`InputRead.QuotientsAssumed`) only of inputs that have some.

A variable of a function type is applied by its dispatcher, whose graph gives the results of the function
value in the input (`appsBy`, `Lowered/QuotientApps.lean`). The solver's dispatchers give equal results at
equal codes, so a certificate says something only of the function values that are congruent: those that
give results of one class at arguments of one class (`InputRead.Congruent`). Arguments that hold function values
are related field by field, where the function values that they hold are equal and congruent (`CongruentArgsAt`,
`Quotient/CongruentArgs.lean`). Where no variable holds a function of such arguments (`InputRead.cmpVars`), the
function values take and return compared values only (`CongruentAt`). `certify_sound` concludes that
an input has no solution with such function values (`InputRead.CongruentValues`), which are all of them for an
input without quotients or without variables of functions. The arguments and results of the dispatchers are
scalars, of the datatypes whose equality is kept, or sets and maps of scalars (`dispatchTys`,
`Joined/QuotTypes.lean`). The arguments and results may also be of datatypes and tuples that hold function
values and values of quotients, at any nesting (`Link.holdSorts`, `holdKB`, `Joined/HoldArgs.lean`). A
dispatcher of scalars and of function values may give function values, also of functions that take values of
quotients (`resCodeOk`).

A variable of a datatype with fields of function types may have values that hold function values
(`InputRead.holdsFns`, `Link.heldVar`), and so may one of a type of tuples with such datatypes as components, at any
nesting (`HeldAt`, `Joined/HeldAt.lean`). Each function value in such a value is congruent and has a code at each
dispatcher of its type. Where the datatypes of these variables hold integers, Booleans, function values
of first-order types and other such datatypes, a value of them represents itself (`repV_cls`, `Joined/HeldFns.lean`).
They may also hold other scalars, sets and maps of scalars, tuples and values of quotients (`Link.heldMix`). The
representatives of their values then have the same types (`typed_repV`, `Joined/HeldRep.lean`), and hold the same
function values. Sets and maps of values of quotients represent values of these types too, since a value equals its
representative, so that distinct elements have distinct representatives (`heldElsB`, `Lowered/RepEqual.lean`). The link lowers such a datatype along the types of its fields where these are tuples, or datatypes that
hold some (`richVarTy`, `Link.heldComp`).

A function of the input that reads the representations of its arguments may be unfolded by the solver at a
value of a quotient that the input constructs, with the representation that it constructs it from. The graph
of the query answers the calls of such a function by their results in the input (`Quots.ans`,
`Lowered/Answered.lean`), and `builtX` (`Certify/BuiltClauses.lean`) gives the equations of these calls, which
hold where the solver assumes that the function gives one result on the members of a class
(`InputRead.QuotientsOk.builts`). The function may read the representation of a parameter, of a field of one at
any depth, or of another expression that its body evaluates wherever it is evaluated (`strictAt`), such as the
result of a function parameter. The classes that such an equation gives as a result are arguments of further
calls, whose equations `builtX` gives too, with the constants that the steps define for these classes in
their place (`defUnits`, `Certify/DefClauses.lean`). The calls that evaluation goes through in the body of such a
function have values (`inv_builtVals`, `Certify/BuiltCalls.lean`). Where the query defines such a function by an equation, the equation is
marked `answered`: it holds from a call that has a value to the body, which has the same value
(`QuotBase.answerOk`, `Joined/BuiltFacts.lean`), and the rules use it in no other way
(`no_solutionQ_rules`). The assumption of the solver is false of a function that returns a representation, and a certificate
that needs this assumption of one says nothing of the input.

The result of a call of a function is read as the representation that the call builds, which the solver names
by a function of its own. `quotientRead` (`QuotientRead.lean`) defines that function by the body of the
function, with the representations that it builds in the place of their classes, and with the representations
of the results of the calls in it, where it reads these, so that its clauses are
those of any other function. Where a call of the input's function has a value, that of the other one builds
a representation of the class of this value (`repFns_ok`, `Certify/RepFns.lean`): by induction on the
evaluation, the representations of the inner results are of their classes, and a body has equal results with
any of these. The function may build its result from the results of calls in some of its branches only, so
that each branch needs equal conditions and results on its own (`branches`, `Joined/Pieces.lean`). The checker
proves this of the quotients that it encodes bags by (`builts_of_encB`, `Certify/EncodedQuots.lean`). Of the
quotients of an input, whose reads are only assumed to give equal results in the whole body of a function,
it takes the body as one piece. What the clauses say of two classes then holds of two calls that give them
(`eqClauses`, `Certify/DefClauses.lean`), and where the bodies of these have branches, in each of them
(`caseClauses`, `Certify/CaseClauses.lean`).

The result of a call of a function of the query is its own class where the function builds quotients only by
their class functions (`call_own`, `Certify/OwnResults.lean`), so that the clauses of the quotient hold of
the call where it has a value, with the selection of its field as its representation (`callX`,
`Certify/CallClauses.lean`). The graph of the link gives such values where it answers only the class
functions and functions whose results hold no quotient (`graphOwn_link`, `Certify/CallLink.lean`).

The solver checks the body of a function without an equation against the refined type of its result, where
the check may assume that the call has the value that it is of (`freeChecks`, `Certify/Rules.lean`). These
checks are read next to quotients too, for the functions that neither the link nor the clauses of the
quotients give an answer (`Link.quotAnswers`, `queryTe`, `Certify/QuotientRules.lean`).

The clauses that the solver states of the classes of the terms of a query hold in its intended models
(`quotX_holds`, `Certify/QuotientClauses.lean`), and the calls of the class functions and of the
equivalences have values in them (`inv_quotCalls`), so that the unfoldings of these calls hold. A
selection of the field of a value of a quotient is lowered as a call of a function that does only that
(`Lowers.selRead`), as the graph of the input answers it with the field of the chosen representative
(`Graph.sel`).

The solver assumes the typing of the variables of the input. That of a set names an element of the set and
the set of the others, by variables that the input doesn't have, and that of other types is a call of a
function that nothing defines. The link leaves these out of the constraint (`dropTypings`,
`Joined/SetUnfold.lean`): the element and the rest have the values that they have in what the set of the
input is lowered to, and these functions hold of every value. It also assumes the typings of the applications
of functions without a definition, in the middle of a constraint, and the link leaves these out too, as the
constraint evaluates the applications (`dropCalls`, `Joined/TypedCalls.lean`). The set may be a field of a variable, or a
component of a tuple in one (`partV_spec`), under constructors that are the only ones of their datatypes. An
element of a type of a quotient is then its own class (`ownClass_part`, `Joined/QuotClasses.lean`).
The solver also assumes typings of the results of uninterpreted functions, in the middle of an expression,
that a variable of a quotient is its own class, and that a type parameter has a value. `dropCalls`
(`Joined/TypedCalls.lean`) leaves these out too. The solver unfolds the typings of variables further, and `setX` (`Certify/SetClauses.lean`) gives the clauses that
these steps follow from. The quotients inside of the fields of a variable, at any depth, are their own
classes too (`quotClasses_parts`, `Certify/PartLink.lean`), and `partX` (`Certify/PartClauses.lean`) gives the
clauses of the terms that select them, under the tests of the constructors that they are fields of.

Where functions may have no value, the query has functions that say where the applications of a dispatcher
fail. The graph of a link with quotients answers such a function by whether the dispatcher has no answer
(`failsBy`, `Joined/QuotFails.lean`), where the types of its parameters hold no maps (`failsCheck`). The
solver's clauses follow from two facts: an application that has a value doesn't fail (`failX`), and one
that doesn't fail has a value, where its arguments have values (`failV`, `Certify/QuotFails.lean`).

The representation of a quotient may hold values of other quotients. Not every construction of such a
quotient has a class then, but those of representations whose quotient parts are their own classes do
(`nestClasses_ok`, `Certify/NestLink.lean`): such a value is what one of the input is lowered to (`up_own`,
`Joined/NestFacts.lean`). `ownTm` finds the terms with such values, and `nestX`
(`Certify/NestClauses.lean`) gives the clauses of the classes of constructions of them, and those of the
fields of these classes, which are their own classes too (`nestClasses_parts`). A kind of maps of quotients in
a representation is left out (`nestKind`).

The sort of a quotient or of a representation may have an invariant with Boolean results that assumes nothing (`invsFlat`,
`Joined/InvFlat.lean`), which may call functions on the quotients in a value (`InvsRead`, `Joined/InvsRead.lean`), as the values of the input then have their types whatever the solver assumes. The query
states it of the parts of its variables, and it holds of these as they are what values of the input are lowered
to (`invsHold_of_check`, `Joined/QuotInvs.lean`). Not every value of the datatype of such a representation is
one that a value of the input is lowered to, so that the clauses of the quotient are of its variables only
(`ClassSig.full`), and of the constructions whose representation is known to satisfy it: those of a
constructor whose values all do, whatever their fields are (`headInvB`, `Joined/HeadInv.lean`;
`Certify/Fine.lean`), and those that a call of the class function gives a value (`calledItems`,
`Certify/BuiltNest.lean`). A refinement of the fields of the query may follow from the invariant of a sort whose values
hold no quotient, as such values are their own representatives (`ownSort`, `Joined/OwnSorts.lean`).

A function that builds a value of a quotient with an invariant is lowered to the call of the class function under an
assumption of the invariant of its value (`LowersAt.quotInv`). `letAssumes` (`Certify/LetAssumes.lean`) reads such
bodies, under `let`s and the conditions of branches, so that the clauses of a call may state the value of the
function without the assumption where the call has one, and `calledX` (`Certify/CalledClasses.lean`) gives the clauses
of the classes of these calls, and the invariants of their values. These clauses compare two classes by the equivalence
of their representations, which the certificate need not call: `calledV` adds these calls (`calledEqvs`), for an
equivalence that isn't a proposition, so that its body is read at them.

Under partial functions, an instance of a quantifier that gets stuck counts neither for nor against it, so that the
lowered call has to get stuck where the invariant fails, rather than have no answer. The class functions of the
constructors of `Quots.part` do so: each representation in the input has a lowering that no other one has
(`part_inj`), and the input constructs the values with a class (`partOk_typed`, `Joined/QuotPart.lean`). `stuckPartCheck`
accepts constructors with representations of scalars, tuples and datatypes without quotients, sets and maps. The
query can't read the class functions of these as total (`Link.neverStuck`, `markSafe`), and the bare call of one lowers a
construction (rule `quot`), as both get stuck where the invariant fails. The premises of an instance are split at the
equality of the value with its class and at the conditions of its invariant (`splitPrems`), so that each can follow on its own.

A refinement of the type of a variable of the input is a constraint of the input. The query only states it as a typing of the
variable, and the typing symbols hold of every value next to quotients, so that the steps use what the constraints
and their conjuncts are lowered to as clauses (`atomX_hold`, `Certify/VarClauses.lean`): these hold in the model as the
constraints do in the solution of the input (`QuotCtx.atoms`).

The typing of a variable of a datatype whose fields are refined states the refinement of a field at its selection, under
the guards of the constructors selected. Next to quotients, the query may assume such an atom where the refinement at the part of
the variable of the input, under the same guards of the constructors of the input (`inPartOf`, `guardIn`), is lowered to the
atom under the guards of the query (`guardQ`, `refHold` in `Joined/QuotLink.lean`), and the query knows these constructors. The
value of the variable is of its type, so the predicate of the refinement holds of the part where the guards do, on the graph
that the input is read with for a predicate that reads no representation (`guardIn_holds`, `Joined/RefHolds.lean`).

The typing of a set of refined elements unfolds the set to its first element and the rest, and states the refinement of
the element. The typings of the query know the unfoldings of sets that they are within (`isTyping` passes them to the
atoms, `Joined/SetUnfold.lean`): there the set has a first element, the value of the variable of the element, and the
rest is the set of the others (`Heads`), so an element of an unfolding of a rest is one of the set that the unfoldings
start from (`heads_elem`). Next to quotients, the query may assume the refinement of the elements of a set variable of
the input at an element of such an unfolding where the predicate of the refinement is lowered to the atom, with its
variable lowered to the element (`refSetHold`). The element of the query is the lowering of one of the set of the input,
which is of the refinement, so the predicate holds of it (`refine_feval`), and the lowering holds in the query for any
environments whose values relate (`hHoldG`).

A quantifier over sets or tuples that hold values of quotients is guarded by the typing symbol of their type. `symLows`
(`Certify/SymClauses.lean`) gives the terms of the steps of which the symbol holds: the variables of the input, and the
sets, tuples and datatypes (`ctorLows`) that the steps build from these and from calls of class functions (`classCalls`),
which are what constructions of quotients are lowered to (`nest_up`). The elements of such a set are their own classes.

The result of an uninterpreted function may be refined next to quotients, in a query without typing symbols. Its interpretation is of its type, so
that the predicate holds of the result of each call in the semantics (`uref_holds`, `Joined/QuotUrefs.lean`). A predicate that reads no
representation then holds of what the call is lowered to as well (`refHolds_graph`), and one that does is assumed not to tell the members
of a class apart, as the invariants are (`RefsRead`, `InputRead.QuotientsOk.refs`). `Link.quotRefs` (`Joined/QuotChoose.lean`)
tries the reading of the refinements with these checks.

The certificate may leave out functions of the input that the constraints call, and the equivalence of a quotient
that only the facts of the steps call: the link adds them to the query without a definition (`Link.withCalls` and
`withFactEqvs`, `Joined/ExtraCalls.lean`). It also leaves out the dispatcher of the function values that only such
functions apply: the link with quotients reads their bodies, and `Link.withDispatchers` (`Joined/Dispatchers.lean`) adds
it to the query. Two constraints that construct the same value of a quotient share the symbol of its class, and each
defines it under its own guard: `sharedDefs` (`Certify/Check.lean`) makes one definition without a guard of these, and
the guarded ones are facts.

A quantifier over a sort without quotients in its values is lowered to one over its datatype, as each
value of that datatype is one that a value of the sort is lowered to (`quotPairs_up`,
`Joined/QuotClasses.lean`). This fails for a quotient: its datatype also has constructions of its class
that are no value of the class function, and the query's quantifier says something of these too. A parameter
of the type of a type parameter of the input ranges over the datatype that the query has for it.

The query's quantifier says nothing of a value at which its body gets stuck, so the calls in the body have to
be known not to. Those of the functions of the query that are marked for it (`Equation.safe`) never do: the
class functions, the functions whose bodies only call such functions (`safeFree`), and, where the functions of
the input are total, the dispatchers of function values (`Link.neverStuck`), as the applications of
these have results. The calls in the instances of a quantifier have values then (`inv_allVals`,
`Certify/AllCalls.lean`), and give the equations that the solver unfolds at them.
Where a quantifier of any number of parameters is asserted under conditions, an instance gives its calls values in
the branches where the conditions hold (`condVals`, `Certify/QuotientRules.lean`, from `condAlls`). A condition
may be a guard that several enabling blockers imply.

The query assumes, in the body of a quantifier as elsewhere, the typing symbols of the calls of uninterpreted functions
and of the function values that it applies. These symbols hold of every value, so the link reads the body without them
(`dropLead`, `Joined/QuantTypings.lean`), which gets stuck, and diverges, exactly where the body with them does
(`dropLead_eval`): a quantifier that holds says nothing of the instances that get stuck. The instances of the solver are
read without them too (`CondAll.dropSyms`, `Joined/InstTypings.lean`, `queryAlls`, `Certify/Rules.lean`).

A quantifier that the input asserts over the values of a quotient, or of a datatype or tuples that hold some, ranges over
the representatives of the classes alone, while the datatype of the query has other constructions too. Inox guards its
instances with `(= x (abs x))` for each quotient in the parameter, and the reader of the certificates writes the guard in the
quantifier, as a call of a function for the datatype of the parameter: that function says that a quotient is its own class,
and of another datatype that its fields are (`ownBody`, `Certify/OwnFns.lean`). The calls of these functions have values at every
value of the datatype (`ownCall_ok`), and where they are true, the value is one that values of the input are lowered to
(`ownFn_ok`), so that the instance holds in the input. The solver's instances have the bodies of these functions in place of the
calls, whose equations the check adds (`unnamedCalls`, `Certify/QuotientRules.lean`). A quantifier over sets, bags or maps
that hold values of quotients is still refused, as is one over a quotient whose representations hold values of
quotients: the guard of a collection would quantify over its elements.

The equivalence of a quotient may be a proposition, with quantifiers over calls of functions. Where the input
has it as a predicate (`InputRead.props`), the assumption is that the semantics decides it on the
representations (`InputRead.QuotientsOk.decided`).

A constraint that negates a quantifier says that its body fails for some values. The input that has these
values among its variables (`InputRead.negated`, `Joined/NegInput.lean`) has a solution if the input has one
(`inputSolution_negated`), so that its variables may be quotients, and the certificate is checked for it. The
types of the variables hold no functions (`fnFreeB`).

The checks take quotients with type parameters, quotients inside datatypes and representations,
representations that are tuples or sets, sorts that aren't quotients and have fields of function types, function
variables, and variables of sets, maps and tuples of
quotients, and of datatypes with such fields: the constructions of these have no types to check
(`typedInsts`, `Joined/QuotInsts.lean`), as the typing of a set asks for elements that the program finds
different. They take the lambdas that the query names by codes, by constants or by functions of the variables that
they capture, where these are integers, Booleans, reals, strings, unsigned bit-vectors, tuples of these or function values
(`lamsClosed`, `Joined/QuotLink.lean`), those lifted to functions also with lets around them that compute
scalars from the scalars that they capture (`letsPk`), which have the code of the function value of the lambda
with the lets around it (`letsFn`, `lamAt_code`), and whose bodies the query states with the lets moved in
(`quotLiftOk`, `bodyReads_lets`), also where Inox doesn't give their closures the type of the lambda since it
can't tell that they are congruent (`Link.lcTyped`), whose applications the solver assumes to be congruent
(`InputRead.QuotientsOk.lams`, which `lams_of_checked` derives from the laws of the quotients in
`Joined/QuotLamsOk.lean`), and reject other lambdas next to quotients. The lambdas of the query also capture tuples of these, and sets
and maps of integers, Booleans, reals, strings and unsigned bit-vectors, the maps with keys of a type without a count
(`capSetMap`, `Link.capsPlain`), and
any variable of the link at the kind at which the lambda captures it, such as one of a datatype, whose value
the link relates to that of the query (`EnvOk`); their bodies read signed bit-vectors through the signed view
of the variable of the query (`quotCapCtx`). Those
lifted to functions capture any variable of the query, and any term of a type that reaches no real nor
function (`capValB`, `Certify/Lambdas.lean`): a scalar, set, map, tuple or datatype, also with quotients inside.
The query's value of such a term need not be what a value of the input is lowered to, as with a tree that
isn't the representative of its class, or a value of a datatype whose invariant doesn't hold. The function that
the lambda is lifted to then answers `-1`, the code of no function value (`deadFill`,
`Lowered/QuotientLams.lean`). The graph never answers the applications of that code, so the clauses that
state their results hold. Terms with reals inside are captured where they are made of variables of the input
(`quotCapB`, `Certify/QuotLams.lean`). Such a lambda may give a function value,
or take and give values of datatypes with fields of function types that the program doesn't compare
(`Link.clsSortL`, `Joined/QuotModel.lean`). They take the comparison of function
values by the extensional equality at the types that the query compares by their results (`fnXq`,
`Joined/QuotFnExt.lean`), where the function values that have the same results are one code. The applications of a lambda run its body in the query
where the equation of the certificate has the lowering of the body (`quotBodyOk`, `Certify/QuotLams.lean`), also
with the lambdas that the encoder makes of its divisions (`Joined/DivApps.lean`). Where a body reads its parameters of quotients
with functions of quotients, it has the same value with any members of the classes of the arguments, as the function
values are congruent. The clause of the application is then with the members that the certificate has
(`lamReadsX`, `Certify/LamReads.lean`, `quotLamReads_runs`, `Certify/LamReadsLink.lean`), so that a construction in
the body is one of these. The same holds of the reads of captured values of quotients: the closure of other values that
the query passes the same values for has the same code (`Recap`). Such a body may also apply
the function values that the lambda captures to what it reads (`heldA_graph`, `Joined/HeldApps.lean`), and the calls in
what the clauses say that an application gives are calls of the query where the application has a value (`lamCands`,
`Rules/LamReach.lean`), so a lambda may be applied to its own result. The link has no dispatchers of types that
no function value of the input has (`Link.withoutRanks`), which the solver applies for its ranks of recursive functions. A body that builds values of quotients, for which the
query has variables, has a clause with these constructions. Two lambdas that are the same up to the names of their
variables are equal where the values that they capture are equal (`quotLamEqX`, `Certify/QuotLamPairs.lean`); equal
values of a quotient can have different representations, and the function values agree with both. The simplified body of a
function stands for its body where the steps only rearrange it (`SameBody.sameBody`), as other steps may select
from a construction of a quotient. The certificates of these are refused too:

- those with lets around a lambda that the query lifts to a function,
- those that need two lambdas to be equal since the values of quotients that their bodies build are,
- those with a lambda whose body divides by zero where the constraints ask what a failing application gives,
- those that unfold a function whose results are function values of a type that the query quantifies over, and that the
  query defines by an equation, at a value of a quotient that the input constructs (`ansEqOk`, `oneVal`),
- those with variables of datatypes that hold function values next to bags, or whose
  sorts have an invariant (`heldTyOk`),
- those that have sets of values of a quotient whose sort or whose representations have an invariant,
- those that need the class of a construction whose representation has an invariant, where neither the
  constructors of the representation nor a call with a value of the class function show that it holds,
- those that apply function values under partial functions in the bodies of quantifiers that they assume, where
  the clauses of an instance don't give these applications values,
- those that apply function values to datatypes that hold values of a type parameter of the input,
- those with quotients in sets, maps or bags that a representation holds of datatypes with them, or of
  maps of them,
- those that assume a quantifier over sets, bags or maps that hold values of quotients, or over a quotient whose
  representations hold some,
- those with functions without a definition that the bodies of other functions call, as the solver would have
  to assume that these give results of one class at arguments of one class,
- those with functions without a definition whose results are of a refined type,
- those with operations on floating-point numbers,
- those that apply function values to values of a quotient whose equivalence is a quantified proposition, or to
  datatypes that hold some, or that state the type of such a value by its kind: the typing of its values needs
  that the equivalence has the types of the fields (`EqCov`, `Joined/EqCov.lean`), which
  `Insts.eqTyped` tells of each instance. Variables and results of these quotients need no such typing and are
  lowered as those of other sorts (`plainSort`, `Joined/Read.lean`),
- those that compare function values by the extensional equality at other types,
- those with bags of quotients that the encoding of bags doesn't cover ([input.md](input.md), **Limits**): the others
  are checked through the encoded input, as quotients (`encodedQuotWhy`, `encodedBagsWhy`, `Certify/Check.lean`),
- those that simplify the comparison of a value of a quotient with itself, which is true by the assumption
  of the solver and not by the semantics (`reflCheck`),
- those whose constraints tell the members of a class apart, as in `(= (rep (upair p)) p)`: the assumption
  of the solver is false of these.

Inox gives no certificates for variables that are maps of quotients, whose typing it can't state to cvc5, nor
for merges of maps with quotients as keys.

## What is not lowered

- Bags and the extensional forms (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`): the encoders replace
  them before the lowering ([input.md](input.md)).
- Quotients of function values and of maps, and the other cases of quotients that the link refuses (see
  [above](#quotients)).
- The equality of closures. The semantics gets stuck on it, so there is nothing to relate. The equality of function
  values is what the extensional forms express.
- Expressions that are not well typed, such as an `Equals` of operands of different kinds. They don't
  evaluate, or only where the lowering doesn't need to relate them.
