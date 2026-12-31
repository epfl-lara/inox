# What is not proved

The theorem of an UNSAT answer in [`semantics.md`](../../semantics.md) is
`certify_sound` ([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean),
[The verdict on a certificate](bridge-proved.md#the-verdict-on-a-certificate)): where `certify`
holds of a certificate and `readInput` reads its input as `R`, then, for all interpretations `is` of
the uninterpreted functions and all values `vs` of the variables, `vs` is not a solution of `R`
with these interpretations (`InputSolution`). `certify` is computed. This page lists what the
theorem assumes, and then why `certify` may not hold.

## What the theorems assume

On Logos:

- `LogosSound`: a proof that Logos finds `correct` shows that its assumptions have no model.
- `LogosTyping`: the evaluation of Logos preserves types and gives canonical values, and the values
  of Booleans are Booleans.

On the oracle, which answers for the quantifiers over values, for typing and for the equality of
function values:

- `O.Sound`: it answers as the semantics defines.
- `O.ExtCoherent`: its answers on extensional equalities are those of their definitions.
- `O.Respects`: it answers alike on equivalent function values.
- `O.TypingWF`, for every program: it answers `true` only to well-founded questions of typing.
- `LamsListed`, for every program: the closures that it admits in a program include those of the
  lambdas of the bodies of its functions, with the types that these have where the bodies are typed
  with their type parameters for themselves.

On the interpretations and the values:

- `InputRead.InterpsOfTypes`. The contracts of the functions of the input hold
  (`InputRead.ContractsHold`): the body of a function, at arguments of the types of its parameters,
  has values of the type of its result, which the front-end checks for each function. Each
  uninterpreted function without type parameters has an interpretation, and every interpretation
  is a function value of its type.
- `InterpsFit`. Every uninterpreted function has one declaration, that of the input where it is read,
  whose types its interpretations have at their type arguments (`SigsFit`), and these are the types
  that the input declares (`InterpsDeclared`). Their bodies are pure, without quantifiers
  (`InterpsPure`): the closures that these bodies make are admitted as closures of pure lambdas
  (`interp_lamsOk_pure`), and `Oracle.listing` doesn't list the lambdas of the interpretations. A
  solution whose interpretations have quantifiers is not covered yet. The plan is to read a call of an
  uninterpreted function by the typing of its interpretation (`InputRead.InterpsTyped`) instead of
  evaluating its body, so that the rule can go.
- `InputRead.CallsChecked`. It asks something only of an input with total functions
  (`--assume-checked`): that function values give results of their result types, also outside the
  domains of their contracts (`ResultsTyped`).
- `InputRead.QuotientsAssumed` and `InputRead.CongruentValues`
  ([`ReadForm.lean`](../Inox/Certify/ReadForm.lean)). They ask something only of an input with
  quotients, sorts whose values are compared by an equivalence that the program gives. The first is
  what the solver assumes of these: that the equivalences are ones on the representations of the
  quotients' values, and that no function or constraint tells the members of a class apart, nor the
  body of a quantifier that a constraint negates (`InputRead.negated`). Stainless
  proves it of its quotient classes with their laws. The second says that the function values among
  `vs` don't tell them apart either, so the theorem concludes only about such function values.

The checker checks none of these.

Next to quotients, the lambdas that the query names by codes may take and give values of datatypes
whose constructors have fields of function types, where the program doesn't compare these datatypes and
their sorts have no equality of their own (`Link.clsSortL`,
[`QuotModel.lean`](../Inox/Joined/QuotModel.lean)). What `QuotientsAssumed` asks of such a lambda is
the congruence that it asks of function values, field by field
([`CongruentArgs.lean`](../Inox/Quotient/CongruentArgs.lean)): two such arguments are related
(`ArgRel`, `FieldRel` with `ArgFn`) where they are built by the same constructor, their fields of
function types hold the same congruent function value, of a first-order type, and their other fields
are related as arguments of their types; two such results are related (`ResRel`, `FieldRel` with
`ResFn`) where they are built by the same constructor, their fields of function types hold congruent
function values, and their other fields are related as results of their types. Its `lamReads` asks
that the body of such a lambda gives the same value as its closure where the result holds such a
datatype (`resFnFree`), as it already did where the result is a function value. Where the types at
which a function value is admitted have no such datatypes, `congruentArgsAt_iff_cmp`
([`CongruentCmp.lean`](../Inox/Quotient/CongruentCmp.lean)) proves that `CongruentArgsAt` is what was
asked before; where no constructor has fields of function types, `resFnFree` is `fnFreeT`. Every input
with quotients that the checker accepted before is such an input, so for these the hypotheses mean what
they meant.

The class dispatchers whose results hold function values (`resCodeOk`) need the results of the
applications of the function values whose applications the solver answers to hold closures of lambdas
that the query may name by codes only. `InputRead.Answers` asks of these function values that the
closures they hold at any depth are coded (`DeepBy`), and `deepBy_apply`
([`CodedClosed.lean`](../Inox/Joined/CodedClosed.lean)) proves the rest from evaluation's invariant
([`LamsBy.lean`](../Inox/Joined/LamsBy.lean)). For this, unless the input has variables of functions,
the checker refuses such an input where a lambda is not one that the query may name by a code
(`InputRead.codedClosedB`), in the body of a function of the input (reached or not), of a coded lambda,
or of a divisor of one (`InputRead.codedDivs`). That includes a lambda that is applied where it is
written, and one more than 1000 deep. It also refuses such an input with uninterpreted functions, whose
interpretations may make closures of any lambda; `InputRead.unintsFoB` and `interp_deepBy` are there to
allow those whose results are of first-order types, once evaluation's invariant takes the types of
interpretations into account.

The other forms of the theorem differ in these hypotheses:

| Theorem | Hypotheses on Logos and the oracle | What differs |
|---|---|---|
| `certify_sound` | all the above | |
| `certify_sound_intended` | `LogosSound`, `LogosTyping` | the oracle is `Oracle.listing`, which answers as the semantics means and has the five properties |
| `certify_sound_closed` ([`Inox/Closed.lean`](../Inox/Closed.lean)) | none | that oracle, with the proofs of Logos (the `InoxClosed` target) |
| `certifyTotal_sound` | all the above, and `TypesDetR` of the programs of the input whose functions are total | about `certifyTotal` |

`certify_sound_sem`, `certify_sound_intended_sem` and `certify_sound_closed_sem` conclude that there
is no `DecidedSolution`, and `certify_sound_semantic_all` that there is no `SemanticSolution`.

The input is the input section of the certificate as `readInput` reads it. That it is what Inox was
asked is not proved.

## Why `certify` may not hold

`inox-solution` says of each certificate whether `certify` holds, and otherwise which check fails.
[`measure.sh`](../measure.sh) counts the reasons over the answers of the test suite, as the
`Lean checker on the regression suite` workflow does.

- **Trusted steps.** A proof with a trusted step is refused unless what the step trusts, that its
  premises imply its conclusion, holds in every model by the entailment that the rules use and the
  laws of the sets that it mentions, of elements of any sort (`trustOk` of
  [`Trust.lean`](../Inox/Certify/Trust.lean), `setLaws` of
  [`SetLaws.lean`](../Inox/Certify/SetLaws.lean)). This refuses the proofs about
  floating-point numbers that cvc5 doesn't check ([README](../README.md)).
- **Lambdas that assume propositions about function values.** `type-of` of
  [`semantics.md`](../../semantics.md) gives a type to a lambda that assumes a proposition, or that
  calls a function whose body does, only where the variables that the proposition reads are of types
  whose related values are the same (`eq-type`), which types with functions are not. So a lambda whose
  body calls a function that assumes `forall x. pre(f)(x)` of its parameter `f`, as Stainless writes
  the contracts of functions that take functions, has no type, and an input that needs one is refused.
- **The facts that no rule covers.** Each clause of the certificate that is neither a defining
  equation, a base clause nor the clause of a step that introduces a fresh symbol is a fact, which
  has to hold in the intended models. Every fact has to be covered by a rule or follow from those
  before it ([rules.md](rules.md)). `inox-solution` counts the others by the kinds of their rules
  and the tags of their clauses.
- **Lambdas that the solver makes up, at functions that fail.** The solver may compare two lambdas at a
  lambda of its own that compares its argument with function values. The input has the same lambda, which
  compares applications of the two instead, at the point where they differ
  ([input.md](input.md)). Where only one of the two has a value there, no lambda of Inox gives other results
  for them: it fails where the application does. The facts about what the solver's lambda returns at such an
  argument aren't covered. No rule can cover them, as the solver answers UNSAT for inputs that have a
  solution here: `h ≠ k ∧ (λg. g h = 1 ∧ g k = 2) = (λg. g h = 1 ∧ g k = 3)` holds for an `h` that fails at
  an argument at which `k` has a value and that is `k` elsewhere. Evaluation doesn't compare functions, so a
  `g` with a value at `h` has the same one at `k`; the `g` of the solver is `λf. if (f = h) 1 else 2`. This is a
  difference between the two semantics: with `function-equality` set to `extensional`, Inox takes such a `g`
  as a function, and here the evaluation of a conditional on an extensional equality is stuck. Where
  functions are total, one of the two applications can't fail alone. Where the certificate doesn't have the
  body of the solver's lambda, the link gives the variable of such an argument any value of its type
  (`codeArgWits`), and the facts about what it returns aren't covered either.
- **Functions that fail at different arguments, where the program doesn't compare functions.** Without function
  equality, the solver assumes of two function values that aren't of one code that they differ at an argument where
  neither fails. Under partial functions this doesn't hold in the semantics of `x => x` and
  `x => assume(x > 0); x`, which only differ where the second fails. The fact is covered where the two functions have one
  code: where they are the same once simplified, or one only applies the other ([rules.md](rules.md)).
- **Lambdas inside of lambdas, at uninterpreted sorts.** Where the body of a lambda of the program has lambdas
  of its own, it may not call a function, apply an uninterpreted function or select a field whose type mentions
  an uninterpreted sort (`InputRead.opsClosed`). The proof types such a body again under the type bindings
  of its closure ([`TcESubst.lean`](../Inox/Joined/TcESubst.lean)), and the semantics doesn't say that these
  leave the sort alone, which is a type parameter that nothing binds. Bodies without lambdas may do all of this.
- **The inputs that the lowering doesn't relate to the query.** The input
  is read and the certificate is in the fragment, but `linkCheck` doesn't
  relate the input after its simplification to the query that Logos reads. The
  expressions that the lowering has no case for, and the steps of the
  simplification that no theorem covers, are the `none` of the
  [coverage](coverage.md); a certificate may also fail the link though each of
  its expressions has a case, where the query is not what its constraints are
  lowered to, or the typing of a variable or the dispatcher of a function
  variable is not the one that the link expects, and `inox-solution` says which.
- **Witnesses of quantifiers that the input doesn't state at its top.** `Link.exs`
  (`Link.exsOf`, [`Inox/Joined/Names.lean`](../Inox/Joined/Names.lean)) now includes both the
  quantifiers of the constraints of the input and the existentials in the bodies of predicates
  that a constraint calls, instantiated at their call arguments (`callExs`, `addCallQuants`,
  `substExE`). The axiom of a witness function, `forall p. (exists t. p(t)) ==>
  p(witness(p))`, which the query assumes as a proposition whose body is a disjunction with a
  quantifier, isn't lowered yet: the quantifiers of the link lower bodies that are Booleans, or
  propositions that `plowIn` lowers, which has no case for an implication lowered to a disjunction
  of propositions. Instantiation-0 needs it, and the witnesses of called-predicate existentials
  still need the corresponding model coverage where `callExs` hits its depth or capture-avoidance
  bounds.
- **The inputs that are not read.** A certificate whose input has a sort, a
  parameter or an expression that [`Input.lean`](../Inox/Input.lean) doesn't
  read gets no theorem; `inox-solution` says what is not read. So does a certificate outside the fragment of `sourceCheck`
  (functions of `Unit`, the constant arrays that Logos reads as declared
  symbols).
- **Bags under total functions, where results hold functions.** Under total functions
  (`--assume-checked`), the checker takes the encoding of the bags of an input whose uninterpreted
  functions, those of the merges of maps included, have results of first-order types
  (`foResultsCheck`): `InputRead.CallsChecked` then asks only of the interpretations themselves that
  they have results of their types at all arguments (`callsTyped_of_foResults`,
  `MergeTyped.callsTyped_merges`). Where a result may hold a function, as a merge of maps of
  functions does with the keys of its arguments, nothing tells that this function has results of its
  types at all arguments.
- **Calls of generic functions at refined types of elements, where bodies use closures.** The encoding
  of bags may read a call of a function with type parameters at the erasures of its type arguments
  (`Sig.erased`, the second case of `Encodes.callPoly`), where these erasures are types of elements and
  the arguments themselves are not. This holds where the calls give equivalent values at both
  (`Base.erasedFns`, `ErasedFn`), and their results relate alike at kinds without functions (`NoFn`,
  `rel_ev`). The proof of the first (`erasedOf_calls`, [`ErasedEval.lean`](../Inox/ErasedEval.lean))
  covers only bodies, and the bodies of what they call, that neither apply nor build closures and that
  call uninterpreted functions only without arguments (`erFree false`). Other bodies need a finer
  relation of values, which also relates closures over equivalent captured values.
- **Function values that needn't terminate next to ones that must.** Where functions are total and the classes go
  by results (`certifyTotal`), the link takes the types made of functions with refined parameters where evaluation
  alone tells their classes (`selfFn`). It refuses the others: those with a parameter that takes functions which
  must terminate, such as the type of the functions of a `(-> (! Int :var m :restrict (> m 0)) Int)` and a
  `(-> (-> Int Bool) Int)`, and an input that has both `(-> (-> Int Int) Int)` and
  `(-> (! Int :var m :restrict (> m 0)) Int)` where it needs that function values of the first terminate, as to
  compare them.
- **Reads in functions on quotients built in place.** The solver unfolds a call on a value of a quotient
  that is built from a representation with this representation for the reads of the value
  (`InputRead.QuotientsOk.builts`). The checker takes such a function where each read is of a
  parameter or of a field of one, anywhere in its body, or of another expression without reads, such
  as the result of a function parameter, that the body evaluates wherever it is evaluated
  (`strictAt`): in an argument of a call, of a construction or of an application, or in a binding.
  The read of such an expression under a branch, a function value or a quantifier, of an expression
  that reads a representation itself, or of one that the link doesn't lower to a value of a datatype
  of the query, is refused (`builtReads`), and the function then gets no equations. `built_of_check`
  ([`Inox/Quotient/Built.lean`](../Inox/Quotient/Built.lean)) now checks reads of arbitrary typed
  expressions over the parameters via `readType`, `readTypes`, and `readTs_ok`.
- **Comparisons of functions under intensional equality.** The semantics
  compares functions extensionally, or not at all. An input that compares values
  with functions where `function-equality` is `intensional`, that compares
  elements or keys with functions in bags, maps, intersections or differences,
  that compares values of quotients whose equivalences are propositions in
  operations on sets, or that compares values whose types the reader can't infer,
  is refused (`Inox.PropRead.gaps`).
- **Differences of values without an end.** A datatype may come back to itself through the result of a function
  that it holds, as `Stream(head: Int, tail: Unit => Stream)`. `O.ExtCoherent` says when two streams are equal from
  whether the results of their tails are, which doesn't determine it where both go on without an end: an oracle may
  take two streams with the same heads all along as different. The solver gives these one code. So the link lowers
  an extensional equality that holds at such a type (`extTo`), and refuses one that doesn't hold, even where it
  follows from an equality that the input assumes, as `cons(1, f) != cons(1, g)` where `f == g`
  (`extensional-total-functions-in-a-stream.smt3`).
- **Cycles of `Enables` rules through a value.** Steps that depend on each other are
  introduced together, as the least model of their definitions
  ([`Inox/Rules/Blocks.lean`](../Inox/Rules/Blocks.lean)), where each of them defines a Boolean
  and is monotone in the others. A cycle through a target that starts no call and the definition
  of a value of another sort, or through a negation, isn't covered.
- **The sources of the templates.** The checker lowers the source of every
  template to the syntax of the session, as the Scala checker does
  ([`Lowering.lean`](../Inox/Lowering.lean), a port of
  [`Lowering.scala`](../../src/main/scala/inox/certificates/Lowering.scala)), and
  refuses a certificate with a source that doesn't lower. An error of a source,
  `(error S "message")`, of any sort `S`, is lowered to an assumption that never holds,
  `(assume false <errorName S>)` (with `errorName S := "inox.error." ++ hexOf (text S)` a constant
  of sort `S` declared by the checker), since Logos reads the terms of a source. Only
  the Scala checker checks that every clause of a template is one of its
  source
  ([`Sources.scala`](../../src/main/scala/inox/certificates/Sources.scala)), and
  the theorems don't need it: the sources give the equations, which the link
  relates to the functions of the input (`funCheck`), and each clause of a
  template is a fact, which the check covers by these equations and the
  meanings of the template's symbols. A clause that is not one of its source is then
  not covered, so that `certify` doesn't hold: it is never relied on
  unchecked.
- **The input and the encoders.** The checker checks that each encoded
  constraint of the certificate's input is what the encoders that the
  certificate names make of its constraint, and relates the input after its
  simplification to the query that Logos reads, so that
  `certify_sound` says that the input has no solution where its checks
  hold. [The input and the encoders](input.md) says what is checked and
  proved of each part. The theorem trusts none of the encoders: it is about
  the input as it is, with its propositions and merges of maps, and about the
  encoded input only for bags, where a solution of the input gives one of it
  (`BagInput.solution_encoded`). What is left: bags in inputs with functions or
  datatypes of their own; nothing relates
  the encoded constraints to the sources of the templates; and the constructs
  that the lowering doesn't relate.
- **The link between the proof and the script.** Nothing is left to prove
  here, but the text of the script is not what the theorems are about. The
  checker checks that each assumption of the proof is the text of an assert of
  the script, up to how cvc5 prints testers (`(is C e)` for `((_ is C) e)`)
  and the insertion of several elements into a set, once the terms that the
  proof defines are in place; that check only refuses a certificate early.
  What the theorems rely on is `TermSteps.check`
  ([`Inox/Terms.lean`](../Inox/Terms.lean)): every assumption of the proof, as
  Logos reads it, is a clause as Logos reads it, or what a trusted step
  concludes ([What is proved](proved.md)). The clauses are related to the
  input by `linkCheck` and `sourceCheck`, so each theorem that concludes that
  the input has no solution has these
  checks as hypotheses, and none mentions the script's own text.

As for Logos itself: its parser is not verified, it doesn't read the constant
arrays of Inox's maps and bags, which are in cvc5's expert signature (the
checker then checks the rules, and Ethos the proof), and it reports a proof
outside of what its theorem covers as `incomplete`, which `inox-check` refuses.

- **Uninterpreted functions with type parameters, at instances past the coverage.** `GenPastEnc`
  is proved only for the input without such functions (`not_pastInst`), so these stay refused. Its
  case at a declared type of functions without refinements is `covPair_arrowInst`
  (`Inox/BagInput/PastEnc.lean`), where the encoder has no exact types of functions
  (`exactFns C = []`) and the bodies assume no propositions or the functions are total: it takes
  `EncAlike` and `SameTy` at the parameters and the result of the instance. The elements past
  `top C` that `polyUnint` gives entries at are every type without bags (`elemsAt`, `elemCode`),
  so no check of the declaration bounds these parts: the lemma on first-order values
  (`Inox/BagInput/PastValues.lean`) gives them at first-order types only, and instances at
  elements that are functions, or of refined or higher-order declared types, need `polyUnint`
  restricted to instances that a check covers. `genPastEnc_fo` proves `GenPastEnc` from the checks
  `pastArrowCheck (foEncIn C Re)` and `quantPaired`, with the named hypothesis `GenPastFo` that the
  elements of each instance past `top C` are first order (`foEncIn C Re []`), which is the
  restriction of `polyUnint` still to make. The full proof of `GenPastEnc` would carry the
  derivation of `refTyCheck` at the declaration to each instance:
  `RefTy.subst` and `refTy_pair_inst` (`Inox/RefPair.lean`) do this for the shape of the type, and
  what remains are its parts at the elements past `top C`: the predicates of refinements
  (`Encodes.subst` and the truth of predicates at the bindings of the type parameters), the
  positive types, the arguments (`ArgTy`, `ParamKind` and the elements that quantifiers range
  over, which `quantOf` gives only below `top C`), the bags of refined elements and the sorts at
  type arguments (`refInsts`, whose tables are below `top C`). Only the pair half of the encoding
  can hold there (`CovPair`): that values of the instance have encodings (`FnsForward`) comes from
  the tables of types of functions of the coverage. Even the pair half fails where `exactFns C` isn't
  empty: `varOracle` then admits no closure at an instance whose results hold one of the types of
  functions of `C.fnKinds` without the instance being one of them (`ExactAt`,
  `varOracle_admits_out`), so a check has to keep such instances out.

## Maps with finite key sorts

Two maps whose key type is finite are equal when they agree at every key, whatever their
defaults: `value_eq` asks `keys_cover` (`proofs/semantics.md`) whether the distinct keys of the two
maps are all the values of the key type, counted exactly by `bounded_count` (Booleans, the unit
type, characters, rounding modes, bit-vectors of every width, floating-point numbers with one NaN,
and tuples, sets, maps and datatypes of these whose sorts don't reach themselves through the types
of their fields), and then compares the entries only. `bounded_count` counts with `count_upto` at a
depth computed from the sorts and the type, which is always deep enough (`bounded_count_eq` and
`boundedCount_eq`, `Inox/CountBridge.lean` and `Inox/CountBound.lean`), so that the encoder of bags
keeps the counts (`countsCheck_count`, `Inox/CountsEncBound.lean`). A sort that reaches itself
through the types of its fields counts as infinite, as Inox's `keyCount` counts it, even where such
a type argument isn't used and the type has finitely many values.
Where the key type is infinite (`keysInf`, `Inox/KeysInf.lean`), maps compare as before.

A certificate over a map whose keys are Booleans, bit-vectors or the unit type is refused by the
SMT bridge: `Source.kind` (`Inox/Source.lean`) gives a map a kind only where `infSort` holds of the
sort of its keys. The map of Logos of such a map is the default of the sort of the values with an
entry for every other key, which the bridge does not build yet.

The normal forms of first-order values (`canonD`, `Inox/NormalEq.lean`, `Inox/Joined/FoEq.lean`,
and the Lowered layer through `Inox/Lowered/CanonK.lean`) still compare maps by their defaults and
entries, and refuse every map whose key type is finite (`keysInf` false), by a check of their input,
not by an assumption.

The encoding of bags compares maps over finite keys as the semantics does: maps whose keys and values relate compare alike in the input and in the encoded program
where both count the type of their keys alike (`sameCount`, `Inox/MapKeys.lean`; `map_eq_count`,
`Inox/MapKeysEq.lean`, and `map_eq_st`, `Inox/SetStuck.lean`), and the encoder keeps the count of
every type (`CountsKept`, a field of `BaseCore` and `EqBase`): bags and the encoder's datatype of
bags both count as infinite. The check of the programs (`programsCheck`) asks it of the sorts and
constructors of the input and the encoded program (`countsCheckP`, `Inox/CountsEnc.lean`), which
gives `CountsKept` (`countsCheck_keys`).

The maps of a kind of the encoding compare with an equivalence (`rel_keyEq`, `Inox/ValueEq.lean`)
where all the types of their keys at the kind count alike, and either count as infinite or have no more
values, pairwise unequal, of the kind than the count (`KeyMaps`, `Inox/Encoded.lean`). The types of keys
that a signature accepts at each kind (`Sig.keyTy`) are a premise of the map cases of the encodings, and
the encoding of bags proves them for its signatures (`keysK_sigOf`, `KeysK`, `Inox/KeyKinds.lean`): the
keys of a kind have the types that the kind describes (`KTy`): integers, Booleans and primitive types at
their kinds, tuples, sets, maps and datatypes of the types of their kinds, bags at the kinds of bags, and
at the kind of an element the types of the element. Datatypes, enumerations and lists alike, are thus
accepted as keys, and their maps compare by the count that the program gives the type of their keys.
The checks give this, by checks and not assumptions, for the types where keys are written: the types
of declared values, of polymorphic instances, of lambda parameters and of merged maps (`keyOkC`,
`Inox/BagInput/Fit.lean`), the map types of refined arguments and positions (`keyTyB` in `refArgCheck`,
`posTyCheck` and `keyC`), and the kinds of the coverage (`keysCovCheck`, `Inox/KeysCov.lean`). The
encoding of bags thus refuses:

- maps whose keys are floating-point numbers, also in the types without bags (`PureTy.map` asks
  `flatKey` of the key type, `Inox/Typing.lean`), as their equality is not that of their values (NaN);
- maps whose keys are of a type parameter that isn't the type of a first-order element of the coverage
  (`tpOk`), as nothing tells how many values such a parameter has;
- maps whose keys are of a datatype with type arguments whose sort the encoding doesn't make generic,
  unless these arguments are closed, first-order and of the kind of the type parameters of sorts
  (`keyArgsK`, `pkOkOf`), and sorts with such type arguments whose fields put them in keys (`kpOf`).

No certificate of the test suites has such keys (their maps have integer keys).

The quotients compare maps as the semantics does, but only over some finite key types, see below.

Bit-vector keys of 32 and 64 bits are finite, so Stainless's `Int`- and `Long`-keyed maps are
refused in normal forms and next to quotients until these layers compare maps over these keys key by
key; next to bags they are accepted. Their maps over integer, real, string and type-parameter keys
are not affected, but next to quotients.

Next to quotients the check doesn't consult the program. A map is accepted only where its key type
erases to the integers, the reals or the strings (`infKey`, `Inox/KeysInf.lean`), which every
program counts as infinite (`keysInf_of_infKey`), or to the Booleans, the unit type, the rounding
modes, the characters, the bit-vectors of a width or the tuples of these, dependent pairs
included, which every program counts exactly (`count_upto_finKey`, `Inox/KeyCount.lean`; a
tuple counts the product of its components): `keyOkS` and `keyT` (`Inox/Quotient/ValueEq.lean`) ask it of the key type and of the shape of the keys. The
comparison of such maps is `mapEqC` (`Inox/Quotient/MapCount.lean`): the defaults are compared
unless the classes of the keys of both maps, counted by `countB`, reach the number of keys of the
type, and the entries are compared at every key. It is an equivalence on maps of keys and values
of shapes whose comparison is one (`mapEqC_refl`, `mapEqC_symm`, `mapEqC_eucl`), because no two
values of a finite key shape are in the same class and a class has at most as many members as the
type has values (`length_le_keyCard`). Where the keys cover the type, the defaults of maps that
the quotient check relates (`R.map`, `MapR`, `Inox/Quotient/Judge.lean`, `Inox/Quotient/Equal.lean`)
need not be related, and those of maps that programs can't tell apart (`SameV.lookups`,
`Inox/Quotient/Laws.lean`) need not be the same.

The check asks the key condition of the key types of the comparable types (`cmpT`,
`Inox/Quotient/Typed.lean`) and of the accepted ones (`okT`, `Inox/Quotient/Reflexive.lean`; `okB`,
`Inox/Quotient/Bound.lean`), of the resolved key types of map literals (`J.mapLit`,
`Inox/Quotient/Check.lean`), and of the kinds of the keys of lowered maps (`repKind`, `keyKindInf`,
`Inox/Lowered/QuotientReps.lean`), where only integer, real and string keys are accepted. The values
of a map shape (`HasS`, `Inox/Quotient/ValueEq.lean`) carry less than it: that the key type has no
sorts and that the program counts it as the shape of the keys says (`KeyCnt`, of `CountIs`), which
`keysOk` gives (`keyCnt_of_keysOk`). A type without sorts is counted alike by every program
(`countIs_free`, from `CountsSame.keysInf_same` and `bounded_count_same`), so the lowering keeps the
comparison of maps (`lows_veq`, `Inox/Quotient/Lowering.lean`) with the key type kept up to its
erasure (`Lows.map`).

For types with sorts (including renamed, monomorphized, and recursive datatypes, finite or
infinite), [`CountsSame.lean`](../Inox/CountsSame.lean) proves `CountBisim` / `countBisim_bounded`
and `SameOnBy` / `sameOnBy_countBisim`; [`Inox/Quotient/ValueEq.lean`](../Inox/Quotient/ValueEq.lean)
defines `progKeyN` with `countIs_progKeyN` and `progKeyN_of_{bisim,sameOnBy}`; and
[`Inox/Quotient/Lowering.lean`](../Inox/Quotient/Lowering.lean) proves `lows_map_agree_bisim`
(and its `SameOnBy` specialization) transferring map counts across sort renamings and bisimulations.
Keys of datatypes stay refused next to quotients until `Lows.map` itself threads that relation.

The count of characters and bit-vectors is exact only for values in range, so the values of a base
shape are in range (`inRange`, `HasS.base`), and the quotient layer shows that every value it
builds is: literals are accepted only in range (`litKind`, `Inox/Quotient/Scalar.lean`, which
refuses only literals that Inox doesn't print), and the scalar operations stay in range
(`op1_range`, `op2_range`, `op3_range`). Without it, two out-of-range keys of a 1-bit map could cover
its type while the maps differ elsewhere, and the comparison would not be transitive.

Refused next to quotients for now, by the same check:

- floating-point numbers, sets, maps and datatypes, quotients included, and tuples with one of
  these or with an infinite component: their count depends on the values of a shape that the
  quotient layer doesn't track, or on the sorts of the program, or, for tuples with an infinite
  component, would need `infKey` to cover them;
- keys of type parameters, even where their instance is infinite: proving `keysInf` of a sort needs
  the sorts of the program, at every instance of the type parameters.

In normal forms the Joined layer checks the keys by one condition, `FoKeys P T`
(`foKeys`, `Inox/Joined/KeyCheck.lean` and `Inox/Joined/FoKeys.lean`), separate from the first-order
types (`foTy`, which stays the semantics' `fo_type`): every map that the values of `T` hold, in
tuples, sets, maps and the fields of datatypes too, has a key type that is `countless`
(`Inox/Countless.lean`): integers, reals, strings, type parameters, and tuples, sets and maps with
a part of such a type, which `count_upto` doesn't count. The fields of datatypes are checked once
per sort (`keySorts`), so only the types that reach a map over a key type that isn't `countless`
are refused. A type that fails `FoKeys` is refused where its normal form would be used: in the
first-order types of the extensional equalities (`extTyOf`, `extTo`, `extIn`), at the first-order leaves
of the types that Inox gives by their parts (`knTy`, `knF`, `congTy`, `sameTy`), at the maps whose
values hold functions (`knD`, `knR`, `sameTy`), at the keys of merged maps (`mergeKeyTy`,
`mergeWide`), and at the parameters of the functions whose results may be sets of functions
(`congruent_of_tcv`), and at the first-order leaves of the types whose functions are related
by their results (`perTy`, `perTyIn`, `perG`, by `perFo`, `Inox/Joined/Per.lean`; the typed
relation splits on the same condition as `foI`, so `perFo` is only its computed form), at the
arguments of lambdas that are rich by their type (`foArg`, `Inox/Joined/AlwaysValued.lean`, in
`richArgs`, the lambdas of `LamTyped` and `LamRefs`), at the variables of the side conditions
(`sideSame`, `Inox/Joined/SideTyping.lean`), at the reflexive guards `x == x` of the queries
(`reflGuard`, `Inox/Joined/Foralls.lean`), at the leaves of the told and compared types of the
ranks (`toldOk`, `cmpOk`, `Inox/Joined/RankTy.lean`), at the keys of maps that the guards of the
quotients reach onto (`ontoTy`, `Inox/Joined/OntoTypes.lean`), and at the results of closures that
Inox compares (`resLeaf`, `resOkB`). The same check guards the first-order leaves of the kinds of
classes (`ck`, `Inox/Joined/ClassTypes.lean`), of the arguments of links (`InputRead.fo`, and
`countless` keys in `Link.argN`, `Inox/Joined/Names.lean`), of the deep types (`deepOk`), of the
loose function types (`looseFo`, `Inox/Joined/TightTy.lean`), of the types with infinitely many
classes (`infTy`, `twoTy`, `selfValN`, `Inox/Joined/InfTypes.lean`), of the told types (`toldTy`,
whose values a class by results relates with itself, `Inox/Joined/ExtTypes.lean`; the values of the
types of `shTy` still come without it, `have_types_sh`), of the guards of parameters (`Link.gk`), and
of the operands that the dispatchers compare (`opSame`, `Inox/Joined/Operands.lean`). A lambda with
an argument, or a told type, that holds a map over finite keys is no longer rich by its type, so
its certificate needs the other checks.
Where a comparison only needs to have a value, `value_eq` is total on
first-order values without the check (`value_eq_ok_fo`, `Inox/Joined/FoTotal.lean`). The first-order
kinds of the Lowered layer (`foK`, `elK`, `clK`, `eqLK`, `eqLKt`, `Inox/Lowered/Kinds.lean`) ask for
`countless` keys at every map. So these layers also refuse maps over infinite datatypes such as
lists, whose keys `keysInf` counts as infinite. Comparing the maps of finite keys key by key in
normal forms only changes the definition of `foKeys`.

In the typed relation of evaluations (`TRi`, `Inox/Joined/LamTR.lean`), maps relate by the normal
forms of their keys only where the type of their keys passes the check of the keys of maps
(`FoKeys`, `KeyTy` of `Inox/Joined/KeyTy.lean`, which looks at the fields of datatypes at each
instance and which the types that the semantics compares by normal forms, `CmpTy`, pass; the
checkers check `foKeys` of `Inox/Joined/KeyCheck.lean`, which implies it): sets and maps of first-order types
(`TRi.perm`), maps related class of keys by class (`TRi.mapS`, which also asks that the keys be
`countless` or that both maps have the same classes of keys), and the maps that the equality
compares part by part (`mcI`, `Inox/Joined/LamTROracle.lean`). Elsewhere maps relate entry by entry.

### The maps of the Lowered layer

The Lowered layer relates a map of the input to a lowered map (`VK` at `.mmap`) only where the lowered
map has the key type that the lowering gives the stored key type (`CMap.KeyTag`, `LSig.KeyTy`,
`Inox/Lowered/Kinds.lean`): where the stored type is `countless`, a type that is `countless` too with
the datatypes that wrap the integers of type parameters (`countlessW` of `LSig.wrapSort`), such as a
tuple of one. Comparisons of lowered maps then need the lowered program to count these keys as infinite (`CMap.KeysInfIn`), which `Ctors.wrapInf`
gives from a check: each datatype that wraps the integers of a type parameter has its wrapping
constructor in the lowered program (`wrapKeysCheck`, part of `wrapLinkCheck`, `Inox/Joined/Up.lean`;
`noCount_wrap`, `Inox/Countless.lean`). Refused, by checks and not assumptions:

- a constant map lowered to a call of a function whose maps have keys of a type that is neither
  `countless` nor a wrapping datatype, where the stored key type is `countless` (`LSig.constKey`,
  `LSig.keyTyB`, in `lowersCheck` and `lower` at `FiniteMap []`);
- relating maps of two kinds of different known stored key types (`relK`,
  `Inox/TypedTerms/PredKinds.lean`);
- the arguments of the lambdas of the query (`lamLowB`, `Inox/Certify/Lambdas.lean`; `keysOkBs`,
  `Inox/Joined/ArgKeys.lean`) whose type holds a map of a finite key type at a map kind of a
  `countless` stored key type, or anywhere inside a datatype, a constructor or a value of any kind,
  fields of datatypes included (`keysCT`, `keysCDatas`): the normal form of an argument (`nrm`) keeps
  no types of keys, and these kinds don't tell which they are.
- the typing symbols whose meaning reads the argument with the stored types of the type of their
  parameter (`Mng.ty`, `TyKept`, `Inox/Joined/TypingGraphTy.lean`), where that type has a map whose key
  type is not of the kind of keys of the kind of the symbol (`tagsB`, `TagsAt`,
  `Inox/Joined/Retype.lean`): a key type that is neither `countless` nor a wrapping datatype at a map
  kind of a `countless` stored key type, or a map of a finite key type anywhere inside a datatype, a
  constructor or a value of any kind of the symbol, fields of datatypes included (`keysCT`,
  `keysCDatas`). A lowered map retyped to such a key type is no longer a lowering (`vk_retype`). The
  guards of elements and of types lowered along them (`Link.guardElem`, `Inox/Joined/Foralls.lean`)
  are then not used, and the symbols of the arguments that hold function values are refused
  (`deepSortIn`, `Inox/Joined/DeepRefs.lean`; `deepParOk` with `Link.symTags`,
  `Inox/Joined/Foralls.lean`).
