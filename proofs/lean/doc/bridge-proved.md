# The theorems of the bridge

The bridge relates the script of a certificate to the semantics of the input, so that a refutation
of the script shows that the input has no solution. This page starts with the verdict on a
certificate and then describes the modules that it rests on. [rules.md](rules.md) describes how the
facts of the script are checked, [input.md](input.md) the link with the input, and
[not-proved.md](not-proved.md) what the theorems assume.

## The verdict on a certificate

`Inox.Certify.certify`
([`Inox/Certify/Check.lean`](../Inox/Certify/Check.lean)) makes every choice of the readings of the
script and of the input and of the link, and `Inox.Certify.certify_sound`
([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean)) says that where it holds, the input that
`readInput` reads has no solution, under the hypotheses of [not-proved.md](not-proved.md).
`certify_sound_intended` says it for the oracle of the semantics that admits the closures of the lambdas that a
program comes to, `Oracle.listing`, and
`certify_sound_closed` ([`Inox/Closed.lean`](../Inox/Closed.lean)) without the hypotheses on Logos.
`certify_sound_sem`, `certify_sound_intended_sem` and `certify_sound_closed_sem` conclude about
`DecidedSolution`. Inputs that assume a proposition (`PropAssume`) are covered like the others, as
the truth of the proofs guards `PropAssume` as the semantics does.

`certifyTotal` is the verdict with the classes of function values that go by their results, which
functions that take functions ask for where they are total (`certifyTotal_sound`).

`certify` tries these arms, and accepts where one applies:

- the input has no solution by itself, without the proof: one of its constraints simplifies to
  false, or the values of its functions decide one against it (`inputWhy`);
- the query of the certificate is linked with the input and the rules hold (`linkedWhy`), also with
  variables that name the lambdas of the constraints (`namedWhy`);
- an input with bags is encoded without them, and the encoding takes the arm above (`bagsWhy`);
- an input with quotients (sorts with an equality of their own) takes the arm below (`quotientWhy`).

`linkedWhy` computes the link (`Link.choose`), checks it, and checks the rules (`rulesCheck`,
[rules.md](rules.md)). The steps of the certificate are hints: `choicesOf` gives the readings that
the rules try.

The arm of inputs with quotients is `quotientWhy` (`no_input_solution_quotients`, in
[`Inox/Certify/QuotCheck.lean`](../Inox/Certify/QuotCheck.lean)). The solver gives each value of a
quotient a representation, so the query has a function that gives the class of one, and the link
relates the constructions of the input to its calls ([Quotients](lowering.md#quotients)). Its
hypothesis, `QuotientAssumption` ([`Inox/Quotient/Contract.lean`](../Inox/Quotient/Contract.lean)),
says that the equivalences are equivalences and that the functions and the constraints can't tell
the members of a class apart. It is about the input with the reads of representations by functions that
do only that (`InputRead.readForm`). Inputs without quotients satisfy `QuotientsAssumed` as it is
(`quotientsAssumed_of_none`).

## Running it

`inox-solution`, an executable of the verification package
([`SolutionMain.lean`](../SolutionMain.lean)), prints `no solution` for each certificate of its files
that `certify` holds of, and exits with 1 unless it holds of all. For another it prints what fails,
of the choice of the readings that goes the furthest: the part of `sourceCheck` that puts it outside
the fragment, what is not read of the input, the part of the link, or how many facts nothing covers,
by the kinds of their rules and the tags of their clauses. `--remaining` prints the clauses of these
facts, and `--links` where the lowering of the input to the query stops. Nothing relies on this
report, and no answer of `inox-solution` trusts a fact.

```sh
cd proofs/lean/verification && lake build inox-solution
.lake/build/bin/inox-solution answers.txt
```

[`answers.sh`](../answers.sh)` OUT [JOBS]`
writes what Inox prints for each `smtlib3` and `tip` regression file, with a
`get-proof` after each `check-sat`, to `OUT`, with the `inox` script that
`sbt script` makes. [`measure.sh`](../measure.sh)` ANSWERS` then runs
`inox-solution` on them, a few files at a time, and counts the certificates of
each suite: those whose input has no solution, from the certificate, by a
constraint that simplifies to false or by a theorem on lambdas, and the others
by the check that fails. `-B` lists the verdicts that
differ from an earlier run, and the other options restrict or time the run
(`measure.sh` without arguments lists them). The workflow `lean-suite.yml` does
this every night and reports the counts in its summary, without failing on
them.

## The link with the input

The link of the input with the query (`Link`) is that of the certificate's lowering witness where it has one
(`Link.choose`, `readLowering`): the symbols of the script that the symbols of
the input stand for, as Inox names them, resolved to the names that Logos gives
them, including those of the definitions of the encoders, which an `encoders`
block of the witness also lists by encoder (the checker reads the names of the
encoder of bags from the definition of its `get` among those that this block
gives for it, `encoderSymbols` and `namesOfGet`). The witnesses of the parameters of the quantifiers of the input are
read from the certificate too (`readWitnesses`): the source of a template gives
the quantifier that the literal of its instances means, and the `Instance` rule
of a counterexample binds the parameters of the instance's template to the
variables of the query, so that the parameters of the quantifier are matched
with them in order. The quantifier of the body of the equality function of a
sort, which the generator encodes in place of an equality, is not one of the
input: the source gives the application of the equality symbol the meaning of
the call of the function, which `Lowering.Tables.lowerSource` lowers to its
body, as the Scala checker does, and which nothing reads yet. Only the fields of function values of types with type
parameters, and the parameters of the quantifiers of a certificate whose sources
don't give them, are still found
by matching terms (`Link.found`), where a call of a function of the input is
matched as its body when the query has its body in its place (`pairsI`), and the link is checked whatever it is
(`linkCheck`), so that a wrong witness makes the theorem not apply rather than
apply wrongly. `--compare` says where the link that matching alone finds
(`Link.of`) gives another answer, and `--links` prints both. For a
certificate that the theorem doesn't apply to, `--links` prints the parts of
`linkCheck` that fail, and the first constraint whose lowering is refused, by
the shapes of the two terms.

The first build compiles the modules that the executable imports, those of Mathlib too, which takes
a quarter of an hour.

## The intended model

The intended model is built over [`Inox/Model.lean`](../Inox/Model.lean). A program is a
signature: each `Def` has the constant it defines (`name`, `ty`), its `params`
and its `ret` sort. Over `interp : Def → List SmtValue → SmtValue`, a model
`M0` for the sorts and the other function values, a model `N` for the free
variables, and `cd : Codes`, `star P interp M0 cd N` interprets:

- a constant that `d` defines by `interp d []` if `d` has no parameters, and
  otherwise by the function value `funVal cd d []`, of sort
  `arrow d.params d.ret`, whose code is `cd.code d.name d.ty []`;
- the function value that codes `d` applied to `vs`, applied to `i`, by
  `funVal cd d (vs ++ [i])` while parameters remain, and by
  `interp d (vs ++ [i])` once none do (`applied`);
- everything else as `N` (the values of constants) and `M0` (function values,
  sorts) do.

Where `interp` doesn't give a canonical value of the expected sort (the
evaluation is stuck, out of fuel, or ill-typed), the model falls back to `N` or
`M0` (`typedOr`). So it is a model for any `interp`:

```lean
theorem wf_star (hwf : model_wf M0) {N : SmtModel} (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : model_wf (star P interp M0 cd N)
```

and `star_def`, `fns_code` and `star_undef` state that it interprets the
constants and the partial applications as above, where `interp` gives a
canonical value of the expected sort.

## Unfoldings on the calls that have values

[`Inox/Relative.lean`](../Inox/Relative.lean) asks the equations of the functions to hold only where
a predicate `ok` on equations and argument values selects them: for the bridge, the calls that are
`Ok`. `GoodOn ok eqs M` asks that each equation evaluate to a Boolean for all arguments of its
parameter types, and to `true` for those that `ok` selects. An unfolding `(=> g s)` of an equation
holds in these models when its guard only selects calls that `ok` selects (`GuardOk`,
`no_good_model_of_unfold_on`). A guard that is true in the intended model selects a call that
evaluation reaches, and so one that is `Ok` ([Where `Stuck` and `OutOfFuel` show
up](bridge.md#where-stuck-and-outoffuel-show-up)).

## Fuel monotonicity

[`Inox/MonoAll.lean`](../Inox/MonoAll.lean) proves, of every expression in every program and where
the oracle is sound, that more fuel doesn't change a result other than `OutOfFuel` (`eval_mono_all`,
`call_mono_all`, `apply_mono_all`). So a closure applied to values has at most one result, whatever
the fuel (`apply_ok_unique`).

## The agreement theorem

[`Inox/Bridge.lean`](../Inox/Bridge.lean) translates expressions to terms of Logos and proves that
the two agree. The translation is for integers, Booleans, reals, bit-vectors, strings, datatypes
without type parameters, tuples, sets and maps ([`Inox/Data.lean`](../Inox/Data.lean)). `D : List Data`
gives each datatype its name, its declaration in Logos and its constructors
with their fields. `trT D` sends `IntegerType`, `BooleanType` and `RealType` to
`Int`, `Bool` and `Real`, `BVType s w` to `BitVec w`, whatever the sign `s`,
and `ADTType d []` to the datatype of `d`, `trV D` sends `IntV i` and `BoolV b`
to `Numeral i` and `Boolean b`, `RealV n d` to the real number of the fraction
`n / d`, `BVV s w x` to `Binary w x` and `ADTV c vs` to the constructor of `c`
applied to the translations of `vs`, and `tr D S Γ e` sends an expression to a
Logos term: a variable `x` of type `T` in `Γ` to `UConst (nm x) (trT D T)`, an
invocation of `f` to the application spine of `f`'s constant, `ADT`,
`IsConstructor` and `ADTSelector` to the constructor, the tester and the
selector of Logos, which are indices into the declaration, a `FractionLiteral`
to the division of its integers, as Inox prints it (`(/ (- 1) 2)`), except one
of a negative denominator, which Inox doesn't write, to the rational literal of
Logos of the same value: Logos ends its sums and products of reals with one,
`1/1` for a product (`(* x (/ 1 2))` is `(* x (* (/ 1 2) 1/1))`), which `back`
reads as the fraction of its negated numerator and denominator, so that `tr`
gives it back, and the
operators to their SMT-LIB counterparts. Those of the integers are also those
of the reals, except `/` for `Division`, and the bit-vectors have others
(`bvadd` for `Plus`, `bvudiv` or `bvsdiv` for `Division`, `bvult` or `bvslt`
for `LessThan`): `isBv`, `isSigned` and `isReal` say which an expression is of,
from its variables, its literals and the signatures. `S : List Sig` gives each
function its parameters and return type, which the semantics' `FunDef` doesn't
carry. `HasTy D S Γ e T` is the typing of the fragment: variables, the integer
and Boolean literals, `IfExpr`, `And`, `Or`, `Not`, `Implies`, `Equals`,
`Plus`, `Minus`, `Times`, `Division`, `Remainder`, `Modulo`, `UMinus`,
`LessThan`, `GreaterThan`, `LessEquals`, `GreaterEquals`, `Assume`,
`FunctionInvocation` without type arguments of a function of `S`, the literals
of the reals, with a denominator that is not zero, with `Plus`, `Minus`,
`Times`, `Division`, `UMinus` and the four comparisons on them, the literals of
the bit-vectors with `Plus`, `Minus`, `Times`, `Division`, `Remainder`,
`Modulo`, `UMinus`, `BVNot`, `BVAnd`, `BVOr`, `BVXor`, the three shifts and the
four comparisons on them, signed or not, `BVUnsignedToSigned` and
`BVSignedToUnsigned`, which translate to their operand, `BVNarrowingCast` to a
smaller width and `BVWideningCast` to a larger one, `BVToInt` of a bit-vector,
to `ubv_to_int` or `sbv_to_int` by its sign, and `IntToBV` of an integer to a
positive width, to `int_to_bv`, the literals of strings, of characters below
`196608` as Inox and Logos have them, with `StringConcat`, `StringLength` and
`SubString`, to `str.++`, `str.len` and `str.substr` of the start and the
difference of the end and the start, and `ADT`, `IsConstructor`
and `ADTSelector` of a constructor or a field of `D`. `StringType` is sent to
`Seq Char` and `StringV cs` to the sequence of the characters of `cs`; the
substring of the semantics, empty from a negative start or to an end before
the start, is the extraction of Logos (`str_extract_eq`), and a canonical
string of Logos is that of characters of the semantics (`str_inv`), so that
quantifiers range over strings too. A bit-vector of the
semantics is its unsigned integer with a sign, which says how the division, the
remainder, the modulo and the comparisons read it, and Logos defines the signed
operators of SMT-LIB from the unsigned ones by the cases of the top bits:
[`Inox/Signed.lean`](../Inox/Signed.lean) proves that they agree (`bvsdiv_eq`,
`bvsrem_eq`, `bvsmod_eq`, `bvsgt_eq`, `bvsge_eq`). The two signs have one sort.
[`Inox/Bits.lean`](../Inox/Bits.lean) proves the agreement of the bitwise
operators, which the semantics defines by recursion on the bits and Logos by
those of `BitVec` (`bvand_eq`, `bvor_eq`, `bvxor_eq`), of the shifts, where the
semantics cuts the amount at the width and the arithmetic one of Logos is by
the cases of the top bit (`bvshl_eq`, `bvlshr_eq`, `bvashr_eq`), and of the
casts, which Inox prints as `extract`, `sign_extend` and `zero_extend`
(`extract_eq`, `sign_extend_eq`, `zero_extend_eq`). The integer of a signed
bit-vector is its two's complement, as `sbv_to_int` has it (`uts_eq`), and the
bit-vector of an integer is the integer modulo `2 ^ w`, as `int_to_bv` has it.
`back` reads `ubv_to_int`, `sbv_to_int` and `int_to_bv` back as `BVToInt`, the
`BVToInt` of the signed view, and the unsigned `IntToBV`, and the string
operations back as theirs, `str.substr` where its length is the difference of
an end and its start. The reals of the semantics are the fractions in lowest terms, and
those of Logos the real numbers: the operators agree on the fractions
(`real_eq`, `ratOf_add` and the like), and a real number that is not a fraction
is the translation of no value. `DataOk D` asks that the names of the
datatypes, of the constructors and of the fields be distinct, that the fields
have types of the fragment, and that each declaration be well-formed and the
one that Logos types its datatype with. Under it a value translates to a value
of Logos of its type (`typed_trV`), each canonical value of Logos of a type
without reals (`NoReal`), in datatypes without real fields (`RealFree D`), is
the translation of one (`typed_inv1`), and `value-eq` on two values of a type
says whether they are the same value of Logos (`value_eq_hasV`). `ProgData D P`
says that the program has the constructors and the sorts of `D`, without
invariants. `CallsOk` says that the function constants of a model agree with the calls at fuel
`n`, and `VarsOk` that its variable constants agree with the environment.

The sets are those of a type of the fragment: `trT D` sends `SetType A` to
`Set` of the sort of `A`, and `HasTy` has `FiniteSet` of no element or of one,
`SetAdd`, `ElementOfSet`, `SubsetOf`, `SetUnion`, `SetIntersection` and
`SetDifference`, which `tr` sends to `set.empty`, `set.singleton`, the union
with a singleton, `set.member`, `set.subset`, `set.union`, `set.inter` and
`set.minus`. Inox prints a set of several elements as insertions into a set of
one or of none, which is how the certificate is read: as `SetAdd`s. A set of
the semantics is the list of its elements in the order of their insertion, with
the type of its elements, and a set of Logos is a map to the Booleans whose
entries are sorted and none of which is the default, so that two sets with the
same elements are the same value. [`Inox/Sets.lean`](../Inox/Sets.lean) builds the
set of Logos of a list by inserting its elements (`setOf`) and proves that it
is canonical, that its members are those of the list and that it depends on
them only (`setOf_lookup`, `setOf_ext`), that the operators of Logos on such
sets are those of the lists (`union_eq`, `inter_eq`, `minus_eq`, `member_eq`,
`subset_eq`), and that every canonical set of Logos is the set of the list of
its keys (`set_inv`). `trV D` sends `SetV A xs` to the set of the translations
of `xs`. Two lists with the same elements in another order are two values of
the semantics with one translation, so the translation is no longer injective:
`value-eq` on them is true, the agreement theorem is up to it, and the function
of the intended model is well defined because the calls to values with the same
translations give values with the same translation (`call_congr`: the value of
a call is that of the term of its body in a model that depends on the
translations of the arguments only, by the agreement theorem and induction on
the fuel).

The tuples are those of types of the fragment. SMT-LIB has no tuples, and Inox
declares a datatype of one constructor for each type of tuples that a query
has. A datatype of `D` is marked when it is one of these (`Data.tuple`), and
`trT D` sends `TupleType Ts` to the first marked datatype of `D` whose
constructor has fields of the sorts of `Ts` (`findTuple`, on the sorts as the
declaration has them, `tupSorts`). `trV D` sends `TupleV vs` to the constructor
of the datatype of the sorts of the translations of `vs`, applied to them: a
value doesn't carry its type, and the sorts of its components are all that the
datatype depends on. `HasTy` has `Tuple`, of a type of tuples that has a
datatype, and `TupleSelect` of an index from one, which `tr` sends to the
constructor applied to the terms of the components and to the selector of the
field of the index. Their datatype is that of the type of the expression, which
`tyE` computes from the variables, the literals and the signatures, as `isBv`
does for the operators. `DataOk D` asks that a marked datatype have one
constructor, so that each canonical value of its sort is the translation of a
tuple (`typed_inv1`), and `value-eq` on two tuples of a type compares their
components, as the equality of Logos does (`trV_tuple_eq`). The reading of the script marks the datatypes that `r.tuples` names (see
`Inox/Source.lean` below).

The agreement theorem, `ev`, says that where an expression of a type `T` of the fragment
evaluates to `v`, the value `v` has the type `T` and the translation of the expression evaluates to
`trV D v` in every model whose constants for the functions agree with their calls (`CallsOk`) and
whose constants for the variables agree with the environment (`VarsOk`).

The intended model is `Model.star (defs D S) (interpOf G O P D S) M0 cd N`,
with `interpOf` giving the function of `s` on `vs.map (trV D)` the value of
`fcall G O P n s.name [] [] vs` for some fuel `n` where it is `Ok` (unique by
fuel monotonicity, and the same for the values with these translations, by
`call_congr`). `callsOk_star` shows that it satisfies `CallsOk` at every fuel.
`goodOn_star` then shows that it satisfies the defining equations (the equation
of `s` relates the spine of its constant to `tr D S s.params body`, `EqFor`) on
the arguments where the calls give values (`okCall`), and so no such model satisfies the base
clauses of an accepted certificate (`no_star_model`).

`GuardOk (okCall G O P D S)` is discharged for programs whose functions all
terminate on values of their parameter types (`guardOk_total`). For others it
stays a hypothesis, inside `hfacts`.

## The calls that evaluation goes through

A solution doesn't need every call to give a value, only those that its evaluation goes through,
and they do: a call that is stuck or out of fuel makes the expression around it so
([`Inox/Reach.lean`](../Inox/Reach.lean)). `reaches K c t`
decides on terms that evaluating the expression of `t` goes through the call
`c` in the models where the literals `K` have their values: `c` is `t`, or it
is reached in an operand that is evaluated. The operands of `ite`, `and`, `or`
and `=>` after the first are evaluated only when the first has the value that
selects them, which `red K` has to give. Every other operator evaluates each of
its operands (`argsOf`, none for a binder), so `reachesW` enters them all by one
rule, and a new operator needs no case of its own.

`called_of_reaches` concludes that such a call is `Called`: a function of `S` applied to terms
whose values are those of values of its parameters' types, on which the call is `Ok` at some fuel.
`called_of_call` is the same of the body of a function
whose call is `Ok`, with the arguments of the call for its parameters.
`reaches` is `reachesW` with the terms as they are, and `reachesW` sees them
through a substitution, so that the body is compared with the terms of the
certificate without counting the calls of the arguments.

## The query of a certificate

[`Inox/NoSolution.lean`](../Inox/NoSolution.lean) is about a program and a query. For a program whose calls all give values (`Total O P D S`: each function of
`S`, on values of the types of its parameters, is `Ok` at some fuel, and no
real is among the parameters and the fields of the datatypes, `Discrete D S`,
so that the arguments of a model are all values of the semantics), the intended
model satisfies the defining equations for all arguments
(`good_star`), so `no_good_model_of_instances` applies to it with all that it
covers, not only the unfoldings. A solution of the query gives the model `N`:
`varsModel D M0 Γ vs` sets the constants of the free variables `Γ` to their
values `vs`, and the intended model over it satisfies each base clause that is
the translation of an expression of the query that the solution makes true
(`satisfies_star`, by `ev` and `varsOk_star`).

A `Solution` of the query gives values of their types to its free variables, such that each
expression of the query evaluates to true at some fuel. `no_solution` concludes that there is
none.

`BaseFor D S Γ qs base` says that each base clause is `tr D S Γ q` for a
Boolean expression `q` of the query, and `VarsFresh` that the free variables
have types of the fragment and are named after no function. A solution gives the free
variables values of the semantics, so a real variable a fraction: the theorem
says that the query has no rational solution, where the certificate shows that
it has no real one.

[`Inox/Source.lean`](../Inox/Source.lean) reads the program and the query from the certificate.
`no_solution` asks that the equations and the base clauses of the certificate
are their translations. `no_solution_of_check` takes them from the certificate:
`back` reads a term of Logos as an expression, `dataOf r` is the datatypes that
its terms and their sorts mention, `programOf (dataOf r) r.equations` is the
program of their constructors and of the functions that the defining equations
read as, with the signatures `sigsOf r.equations`, and `queryOf r.tuples
r.query` the expressions that the base clauses read as, over the free variables `varsOf`,
where `r.query` is the base with the assumptions that are inside the source
expressions marked, as for the bodies (see below). Logos names a constructor by
its datatype and its index, so the program has the constructors and their
fields under names made from these (`ctorName`, `fieldName`), not under those
of the script, and a sort `BitVec w` is read as the unsigned type, since
SMT-LIB has one sort for the two: a signed operator is read as the operator of
Inox on its operands turned signed (`BVUnsignedToSigned`), and `bvsdiv`,
`bvsrem` and `bvsmod` with their result turned unsigned. The datatypes that
`r.tuples` names are read as the tuples of the bridge: `dataOfDecl` marks
them, their sort is read as the type of the tuples of its fields (`tyOf`), an
application of their constructor as a `Tuple` and an application of a selector
as a `TupleSelect` (`backG`), and `infer` types the two. The names are a hint
that nothing relies on, since the reading is translated and compared: they are
the argument `tups` of `termSteps`, and `inox-solution` gives it the sorts
that the certificate's table of the solver's symbols has for types of tuples.
The function values are read from hints of the same standing (`FnHints`, the
argument `fns` of `termSteps`, whose types `fnTy` reads): `fns.apps` names the uninterpreted functions
that are dispatchers with the type of the functions that each applies, and
`fns.vars` the free variables that are function values with their types. A
call of a dispatcher is read as the `Application` of its first argument to
the others (`backG`), its signature has that argument at the type of the
functions and is marked (`freeSigH`), a variable of `fns.vars` has its type
in place of the one of its sort (`varsOf`), and `infer` types an application
by the dispatcher of the signatures for the types of its callee (`findApp`).
The equations have the hints too: a parameter that they name has its type
(`sigOf`), and a body reads the calls of the dispatchers as applications
(`bodyOf`).
The types of the fields of the datatypes, of the elements of sets and of the
keys and values of maps stay first-order (`K.isFo`), and so do the two sides
of an equality. The theorems ask of a dispatcher what the typing of the
program asks (`FreeOk`, with `AppSig`).
Nothing is proved of `back`. Instead `sourceCheck r` translates what it gives and compares the
result with the terms, types the bodies and the query (`infer`, with
`infer_sound`), and checks the names, the types and the datatypes
(`dataCheck`), which gives `DataOk`, `ProgData`, `EqFor`, `BaseFor`, `SigOk`,
`ProgTy` and `VarsFresh`.

`no_solution_of_check` has `sourceCheck r` and `plainCheck r` in the place of these hypotheses, and
`no_solution_of_covered` has no hypothesis on the facts where the check covers every one. Both ask
that every call of the program gives a value (`Total`). `certify` doesn't use these two theorems:
it checks `sourceCheck` and then the rules, which don't ask for `Total`.

The program read is the one that the certificate states, as Logos reads it: its
names are those that Logos gives the constants, an n-ary operation is nested
with its unit (`(+ a b)` reads as `a + (b + 0)`), and a body is the one that
Inox unfolds, after its simplifications. That it is the program that Inox
answered about is what the certificate's sources state, and is not proved. A
call of a function without parameters is read as a variable, so the check
refuses a certificate that has one.

## Paths and entailment

The rules ([rules.md](rules.md)) show that a fact holds by where evaluation goes and by what
follows from other clauses ([`Inox/Reached.lean`](../Inox/Reached.lean),
[`Inox/Entailed.lean`](../Inox/Entailed.lean)). An instance of a defining equation is guarded by the
activation literal of its call, which holds only if one of its blockers does. Under each blocker,
with what its definitions make known, evaluation goes through the call (`Paths.guards`): a base
clause reaches it, or the body of a call that is already guarded reaches it (`reachedBy`). So a
guard that holds implies that its call gives a value (`inv_calls`), and the assumptions that the
call goes through hold.

Some facts are instances of a universal quantifier that the query assumes (`Paths.instQuery`,
by the theorem of Logos on its rule `instantiate`,
[`Inox/Instantiate.lean`](../Inox/Instantiate.lean)). Others follow from the clauses of the steps and
of the facts before them (`entailedBy` of [`Inox/Entailed.lean`](../Inox/Entailed.lean)): no model
of the clauses makes the fact false. The subterms of the clauses are numbered once, each with its
connective and the numbers of its operands
([`Inox/Refute.lean`](../Inox/Refute.lean)), and the values that the
clauses give are propagated over the numbers, each node read by the rule of
its connective when it or an operand gets a value (`propagate`). A fact is
given the value `false`, and it follows if a node then gets both values,
maybe under each value of some atoms (`STree`, `closes`), or if the values
make it true by the check of the facts that need no clause (`verifyD`). An
atom is any other Boolean term: one that is decided on its own has its
value (`decided`), such as a comparison of two terms whose parts cancel out, `x + 1 <= x`
(`cmpL` of [`Inox/LinArith.lean`](../Inox/LinArith.lean)), the testers of two constructors of a term are not both
true and a comparison has the other value than its negation (`linkVal`),
and an atom with an `ite` is the atom of the branch that the condition
selects (`NKind.case`). The table and the splits are computed by functions
that nothing is proved about: the table is checked (`nodeOk`) and the
splits are replayed. What the entailment computes from the clauses alone
is computed once for the facts of a certificate (`EntailCache`,
`entailCache_entailedBy`). A guarded definition of a
Boolean is true where its guard is false (`Step.Only`), which the facts may
use too (`guardedTrue`), which is the constant itself where its value is
`true`, and so is the target of an `Enables` rule false where its blockers
are, `(=> c (or b ...))`. The rules of a function that calls itself through
a quantifier or a matcher can make a target enable one of its own blockers:
`(=> bs m)` where `bs` is defined from a literal that `m` enables. No order
of the steps then has each blocker before its target, so the target is
introduced with its other blockers and the clause of that blocker is a
fact (`ruleSteps`), which follows from the clauses above where each target
on the way back holds only if one of its blockers does. And so may the
disjunction of the testers of the
constructors of a term of a datatype that a tester is applied to
(`exhaustClauses`), and so may the clauses of the instances that are
clauses of the steps or facts accepted otherwise, with the definitions of
their local symbols in place (`substClauses`).
The typing of a variable of function values `(=> start tp)` is checked as
Inox defines it, without entailment (`typedFn`): a step defines `tp` under
`start`, as a conjunction along the definitions of its constants
(`typedChain`) of the typings of the results of the applications, each
under the literal of its application. The typing of a result is a constant
that a step defines under the blocker `tb` of the application
(`typedApp`): it is true where `tb` is false (`Step.Only`), and where `tb`
is true it is, with the definitions that `tb` guards and those without a
guard in place, syntactically the refinement of that application
under `tb`.
An implication `(=> g φ)` also follows where `(=> g φ')` does, `φ'` being
`φ` with the definitions of the guarded steps that `g` guards in place
(`guardedSubst`). A fact also follows where it does with the definitions
without a guard of the symbols that are not Booleans in place
(`plainSubst`, `plainSubst_sound`): a fact states the value of the
application of a lambda as the local symbol of its body, where the clause
of the closure states it as the body. In both, the fields are also put in place of
their selections from the constructions that the definitions put under them (`selAll`,
`Inox/SelFold.lean`).
The counterexample `(=> g (= c u))` of a quantifier
that the query negates defines its symbol `c`, a fresh-symbol step, and the
source expressions have `u` in its place (`cxDefs`), so that the constants of
its variables are variables of the query. The certificate states the counterexample
of each such instance (`(counterexample k …)`): the constant of a quantifier
of one variable is that `k`, and the instance is at no constant for a
quantifier of several (`statedCounterexample`). A clause of a counterexample
instance is such a step only where it defines a constant that no rule and
no earlier clause of the instance defines: the equation of a path that is
stated with its literal on the right, `(= (and b c) p)`, or of a path that
is its blocker, `(= start b)`, and the second case of a definition by
cases, are facts, as they are in the other instances (`ruleSteps`). `u` has the definitions of the
other local symbols of the counterexamples under the same guard in place
(`closeAll`), such as that of the variable of the refinement of a parameter,
in `(=> (> lt 0) (> x 0))` where `lt` is `x`, so that the root of the query,
`(=> start (not c))`, follows from its source expression by `guardedSubst`.
A source expression that this leaves with a local symbol of another guard,
such as the typing of a counterexample of a sort, has the definitions of the
symbols that name values in place too (`closeDefs`);
the instance `(=> g u)` that it
states of a quantifier that the query assumes may be used too (`cxInst`)

## Quantifiers

The query may assume universal quantifiers of one
parameter or more, of distinct names, over integers, Booleans, bit vectors,
strings, reals, datatypes and tuples, and sets and maps of these, nested
(`QBindTy`): the fields of the datatypes that a parameter reaches and the
components of its tuples may be of all these types (`fieldTyN`, `qTopN`), but
not functions. A quantifier that must hold at every value of Logos has no reals
in its sorts (`smtNoReal`), as a real of Logos needn't be a fraction
([`Inox/Quant.lean`](../Inox/Quant.lean)). The query's translation leaves these
quantifiers out: each value of Logos of such a datatype is that of a
value of Inox (`value_of_sort_k`), so the quantifier of Logos is true where
that of Inox is (`ev_forall`, and `ev_foralls` for several parameters, whose
values are pushed in turn).

The program of a certificate may also refine the fields of its constructors,
as the input's do (`programWithR`, with a refinement `(c, f, y, p)` for the
field `f` of `c`, of type `{y | p}` of the field's type): its constructions are
those of `programWith`, which `programWithR` is without refinements
(`programWithR_nil`), and its quantifiers range over the values whose fields
satisfy their refinements. `ProgData` allows such fields, and the agreement of
a quantifier over a datatype asks for the program without them (`ProgPlain`),
in which every value of Logos of the sort is that of a value of the type.
The check of the instances of quantifiers (`allInstCheck` in
[`Inox/Certify/Rules.lean`](../Inox/Certify/Rules.lean)) takes the universal
quantifiers that the evaluation of an expression of the query assumes, of any
number of parameters, wherever they are in it: `condAlls`
([`Inox/Reached/CondAlls.lean`](../Inox/Reached/CondAlls.lean)) collects those
of its assumptions, and those of the operands of connectives and conditionals
with the conditions that evaluation reaches them under. Each holds or one of
its conditions does (`condAlls_sound`, `CondAll.Ok.guards`), so the clause of
an instance has these conditions as literals. An instance is at terms of the
sorts of the parameters, whose values the program gives the types of the
parameters (`eval_allsInst`): every value of the sort where the type reaches no
refined field (`typed_dataFree`, `typed_plainOn`), and otherwise the values that
the typings of the query show to be the lowerings of values of a type of the
input lowered to that type, where the clause has the conditions that they may
not be as literals (`linkAlts`, `linkAlts_hold`): the fields of a datatype of
Logos are refined as those of the input are (`linkTyped_link`).
The reals of Inox are the rational numbers, so a quantifier over them has instances only at terms with
rational values: `ratB`
([`Inox/Rules/RatTerms.lean`](../Inox/Rules/RatTerms.lean)) accepts those of arithmetic over
literals, the variables of the query, the elements of the `Outside` steps, whose values the model
of the steps takes from `outsideValue` (`Step.Only`), and the constants defined as such terms.
A quantifier skips the instances whose evaluation gets stuck, which that of a
body without calls never does (`safeB`). For the others, the clause has the
conditions under which the body may have no value (`valC`), given the calls that
have some (`instC`, `eval_allsInstC` in
[`Inox/Joined/InstVal.lean`](../Inox/Joined/InstVal.lean)). The check also takes
the equations that the steps give of the terms of the fact, for the applications
in these clauses (`congClauses`), so that an instance at a name of a term is also
one at the term.
The refinements of the terms of the query, of the results of its calls and of the fields of its
values come from the typings of its terms (`typedAppsX` in
[`Inox/Joined/AppResults.lean`](../Inox/Joined/AppResults.lean)): from the types of the variables,
the lambdas and the calls of typing symbols of the query, through the fields of values and the
applications of function values, for every type.

## Assumptions, divisions and errors

A body with assumptions is read with them: Logos doesn't read
`(assume c b)` in a term, so the equation that the clauses instantiate is
without them (`dropAssumes`), and `equations` also reads each source with every
`(assume c b)` marked as `(ite (xor c false) b b)`, which has the value of `b`
and which no expression of the fragment translates to (`markAssumes`,
`Equation.source`). `back` reads the mark as `Assume`, so the program of the
certificate has the assumptions, and the translation of its bodies, which
leaves them out, is still the equation. A call whose
assumption fails is stuck, so where a call gives a value the assumptions that
its evaluation goes through hold (`assumesW`, `holds_of_assumesW`,
`assumed_of_call` in [`Inox/Reach.lean`](../Inox/Reach.lean)). The rules
then accept a clause `(=> g ψ)` where `ψ` is, with the arguments of the call
for the parameters, the term of an assumption that the body of a guarded call
goes through, under the literals that `g` makes known, which make the guard of
the call true (`Paths.assumed`): the precondition of a call is one. A division
by zero is stuck in the same way, and SMT-LIB leaves its value open, so Inox
states that a divisor that is not a literal is not zero, in a clause
`(=> g (not (= d 0)))` under the blocker of the branch of the division
(`(not (= d (/ 0 1)))` on the reals).
`Division` is translated to `div`, and `Remainder` and `Modulo`, which are the
same on integers, to `mod`, which `back` reads as `Modulo`. Where the divisor
is not zero the terms have the values of the expressions (`ev`), `assumesW`
also finds `(not (= d 0))` for a divisor `d` that evaluation goes through, and
the rules accept the clause as they do that of an assumption.
An `Error` of a source
is read as the assumption that it is lowered to, `(assume false v)`, which is
stuck as it is: the program of the certificate has an `Assume` in its place,
and the clause `(=> g false)` of its branch is that of this assumption. The query is
read in the same way: its source expressions are read once without the
assumptions inside them, for the base clauses, and once with them marked, for
`r.query`, which `sourceCheck` checks the base clauses to be the translations
of. The rules accept the clause of an assumption, of a divisor or of an
error that the evaluation of an expression of the query goes through
(`Paths.assumedQuery`), since a solution gives the query a value. The
conditions of the assumptions around an expression of the query and its
conjuncts hold where it is true (`condsE`, `cond_eval`), so those without
assumptions or binders that mention no fresh symbol are base clauses too
(`condTerms`, `BaseFor`), and the calls in them are reached. An assumption whose condition still has a
marker, such as the typing of a free variable of a type that is not a sort of
the session, is left out of the query. A mark doubles the body after it, so a
body with many nested assumptions is read slowly.

## Type parameters and `let`

A certificate whose program has type parameters or `let`s is covered because the program that the theorem is about is the one read
from the terms of the certificate, where neither is left. Inox's session is
monomorphic: each instance of a sort or of a function at given type arguments
has a symbol of its own, `size!0` for `size` of lists of Booleans and `size!1`
for that of lists of integers, and the lowering of a template's source
(`Inox/Lowering.lean`) instantiates the definition at the type arguments of its
call. So the program of the theorem has one datatype for each instance of a
sort and one function for each instance of a function, none of them with type
parameters. A `let` of a source is a `let` of SMT-LIB, which Logos reads as its
body with the bound term in place of the variable, and that is the expression
that `back` reads.

## Predicates

A function whose body reads as a proposition (a quantifier, a connective of propositions, or an
assumption around one, `BackHints.propE`) is a predicate (`Sig.prop`), and `peqCheck` checks its equation: its body is a
proposition of the fragment that calls no predicate (`pinfer`). The query may call predicates: its
expressions are of `QTy` or propositions of the fragment. The intended model interprets a predicate as
true on the arguments where its call holds (`interpP`, `Inox/Props.lean`), and its calls agree with it
(`pcallsOk_star`).

The theorems of the input ([`Inox/Joined`](../Inox/Joined), [`Inox/Certify`](../Inox/Certify)) take a
certificate whose equations may define predicates and whose query calls none (`predsCheck`). The
quantifiers of the bodies of the predicates range over the values of the models only where their
parameters are of types that reach no refined field (`linkQuants`, `bindsPlain`), or where the input has
no refinements; the calls of the predicates then agree with the intended model (`pcallsOk_star_of`).
The reader gives a predicate of the input the kind of any value (`.any`), at which propositions are
lowered.
