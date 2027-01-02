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
  with their type parameters for themselves, and, where the body of an interpretation of an
  uninterpreted function has quantifiers, the interpretation itself and the lambdas of this body
  (`listedLams`). The closures of the lambdas of pure bodies are admitted without being listed.

On the functions of the input:

- `AssumptionsAlike` ([`Sound.lean`](../Inox/Certify/Sound.lean)). What they assume about function values holds
  alike of function values that give the same results. Inputs whose functions assume nothing about function values
  meet it (`asmsAlike_of_fixed`): `asmsFixed` decides this, and it is so of every function whose assumptions are Booleans
  or only mention values without functions. So do those of total functions where no recursion reaches an assumption
  (`asmsChecked`). With partial functions, these meet it where what the assumed quantifiers range over ends, and the others
  where the assumptions are well-founded (`assumptionsAlike_of_founded`, [`Founded.lean`](../Inox/Certify/Founded.lean)), see
  [below](#why-certify-may-not-hold). `inox-solution` names the functions of the input that it asks something of.

On the interpretations and the values:

- `InputRead.InterpsOfTypes`. The contracts of the functions of the input hold
  (`InputRead.ContractsHold`): the body of a function, at arguments of the types of its parameters,
  has values of the type of its result, which the front-end checks for each function. Each
  uninterpreted function without type parameters has an interpretation, and every interpretation
  is a function value of its type. This includes the constants that definitions call, whose
  interpretations take no arguments. A value is not asked of them: under partial functions the
  interpretation of a constant may get stuck, and the query's constant is then taken to have no value.
- `InterpsFit`. Every uninterpreted function has one declaration, that of the input where it is read,
  whose types its interpretations have at their type arguments (`SigsFit`), and these are the types
  that the input declares (`InterpsDeclared`). Their lambdas capture variables of declared types, and
  the calls and selections in them have declared types (`InterpsWf`). Their bodies may have quantifiers,
  and assume propositions, for total and for partial functions.
- `BagInterpsOk` ([`Sound.lean`](../Inox/Certify/Sound.lean)). It asks something only of an input whose bags the
  encoders made datatypes: that the bodies of the interpretations be pure, or that the interpretations be as
  `QuantInterpsOk` asks at the coverage of the certificate
  ([`QuantPremises.lean`](../Inox/BagInput/QuantPremises.lean)). Then the bodies may have quantifiers, where:
  - the bodies that aren't pure have no lambdas, the encoder of the coverage takes them where they type check
    (`InterpsQuantOk`: their quantifiers range over types that the encoder takes, the operands of their
    propositions have truths), they are quantifiers and propositions over pure leaves (`InterpsQSkel`), their
    parameters are of declared types (`InterpsClosedQ`), and they are the interpretations that the input looks up,
    without type arguments, for uninterpreted functions of the coverage (`InterpsCovered`);
  - no interpretation mentions type parameters (`InterpsNoTPs`), and the program with them has no free type
    parameters (`closedCheck`);
  - their lambdas declare their types (`InterpsWf`);
  - the interpretations of the functions whose results the guarded program guards (`guardCheck`) are pure.

  The arms for bags next to function values (`varsWhy`, `encodedQuotWhy`) take the interpretations to the encoded
  input, where an interpretation with a quantifier encodes to one whose lambda the encoded oracle lists
  (`nonPureEntries`), and guard them where they leave the types of the input. The last condition is what remains of
  the guards: the guarded program (`guardInterps`, [`GuardedProgram.lean`](../Inox/BagInput/GuardedProgram.lean))
  doesn't keep quantified interpretations of guarded functions, because it lists other lambdas, see
  [The guards of quantified interpretations](#the-guards-of-quantified-interpretations). The conditions on
  the types say that the interpretations are instances; the certificate can't check them, since it doesn't see the
  interpretations.
- For `certifyTotal`, `O.AdmitsListed` of the program of the input with the interpretations. The oracle
  `noAsmOracle` meets it where the functions, the interpretations and the listed lambdas assume nothing.
- `InputRead.CallsChecked`. It asks something only of an input with total functions
  (`--assume-checked`): that function values give results of their result types, also outside the
  domains of their contracts (`ResultsTyped`).
- `InputRead.QuotientsAssumed` and `InputRead.CongruentValues`
  ([`ReadForm.lean`](../Inox/Certify/ReadForm.lean)). They ask something only of an input with
  quotients, sorts whose values are compared by an equivalence that the program gives. The first is
  what the solver assumes of these: that the equivalences are ones on the representations of the
  quotients' values, and that no function or constraint tells the members of a class apart, nor the
  body of a quantifier that a constraint negates (`InputRead.negated`), nor the invariant of a sort that
  reads representations, by functions on the quotients that a value holds (`InvsRead`,
  [`InvsRead.lean`](../Inox/Joined/InvsRead.lean)), nor the refinement of the result of an uninterpreted
  function that does (`RefsRead`, [`QuotUrefs.lean`](../Inox/Joined/QuotUrefs.lean)). Stainless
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
function values, and their other fields are related as results of their types. `CongruentValues` asks the
same of a function value among `vs` (`linkI`): where a variable holds functions of such datatypes, or functions of
functions, the function values are congruent in this sense, and otherwise (`InputRead.cmpVars`) they take and give
compared values, as it asked of all of them before. The `lamReads` of `QuotientsAssumed` asks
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
- **Assumptions about function values that aren't well-founded.** A function may assume a proposition about
  function values, such as `forall x. pre(f)(x)` of its parameter `f`, as Stainless writes the contracts of
  functions that take functions. Where a function of the input does, the theorems take the premise that what is
  assumed holds alike of function values that give the same results (`AssumptionsAlike`). What is left of it is
  `FoundedInputs` ([`Founded.lean`](../Inox/Certify/Founded.lean)). Where no recursion reaches an assumption, which
  `asmsChecked` decides, nothing is left for total functions, and for partial ones, that what the assumed quantifiers range over
  ends ([Programs in which no recursion reaches an assumption](founded-assumptions.md)). For the others, the assumptions have to be
  well-founded: the truth of each is determined by a derivation in which no question
  depends on itself, and the evaluation of its operands ends. A function may call itself in what it assumes.
  `FoundedAsms` of [`AsmDetermined.lean`](../Inox/Joined/AsmDetermined.lean) also asks that the lambdas in the operands
  are admitted, and that only values of the types of the quantified variables aren't ruled out by their typings.
  Nothing checks these conditions, nor that bodies end: `inox-solution` names the functions that they are about.
- **Simplifications next to assumptions about function values.** The steps of Inox's simplifier are followed only in
  inputs whose functions assume nothing about function values and whose invariants give Booleans
  (`asmsInvsFixed`).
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
  `x => assume(x > 0); x`, which only differ where the second fails. The fact is covered where both functions
  have a value at every argument, as `x => x + m` and `x => m + x` do ([input.md](input.md)), where the two have
  one code, as those that are the same once simplified, or of which one only applies the other
  ([rules.md](rules.md)). For two functions that fail at the same arguments because of a variable of the input
  that may fail, as `x => h(x) + x` and `x => x + h(x)`, it isn't covered under partial functions, and can't be
  for all `h` in the theorem of `certify`: the classes of its function values compare what these return under all
  consistent answers of the oracle, so for an `h` that has a value at an argument only under other answers the two
  may differ in class and nowhere else. Where functions are total, the theorem compares the
  results under the answers at hand, and a function value may still fail outside of a refinement. The check then
  covers two such functions if they fail at the same arguments ([input.md](input.md)). It reads what the bodies
  evaluate, and the conditionals at their top. It doesn't do arithmetic on conditions, and two bodies that fail
  alike because of what the functions that they call do aren't covered.
- **Dropped lets of uninterpreted functions without parameters.** The semantics lets the interpretation of an uninterpreted
  function diverge, also without parameters, so a let of a call of one can't be dropped where the let isn't used: the
  expression with the let may have no value. A certificate where Inox drops such a let is refused.
- **Uninterpreted functions without parameters, of types without values.** Where functions are partial, the input is
  read with a variable for the value of such a function and one that says that it has none (`guardConstants`). A type that has no
  values has no value for the first, so the theorem says nothing of the interpretations of a function of such a type,
  which have none.
- **Lambdas that capture lets, where the program doesn't compare functions.** The constants that the solver has for
  such lets are linked where the let is of a type that the program compares, of a type of functions, or of a
  tuple, a map or a datatype that holds functions. (Inox refuses sets of functions there.) Where functions are total, a let of a function
  value is linked where the types of the variables say that the value is a total function, as those of the
  application of a variable do, or where it is a lambda whose body always has a value; a conditional between two
  lambdas is neither. Where functions are partial, a lambda inside of another that captures such a let isn't
  linked if the solver lifts it with the expression of the let in the place of its variable.
- **Lambdas that ask whether a function is in a set.** Where the program compares functions by their values, the
  membership of a function in a set is a proposition here (`ExtElementOfSet`), which evaluation doesn't decide, so a
  lambda whose body has a conditional on one, as `x => if (h ∈ s) x else 0`, is stuck. The solver takes it as a function,
  so an input that compares two such lambdas isn't linked.
- **Lambdas that compare datatypes holding functions.** The semantics' type check of expressions compares only values
  of types without functions, as whether two such datatypes are equal may depend on more than what their functions
  return. So `x => if (l == Nil()) x else 0` is refused where `l` is a list of functions, though this comparison
  only asks for the constructor: the same lambda with `l.isInstanceOf[Nil]` is accepted. To close this, the checker
  could show that the two lambdas are equivalent, which is what the semantics asks of the values it admits.
- **Lambdas whose values depend on a quantifier.** A lambda such as `x => if (injective(f)) c else x`, where
  `injective` is a quantified formula, has a condition that evaluation doesn't decide, so it isn't linked.
- **Datatypes that take themselves as an argument, where functions are total.** Function values of one class have the
  same results on arguments of one class, so the classes of a type of functions need those of its parameters first
  (`perRk`). A datatype such as `D = Num(Int) | Lam(D => D)` has none to start from, so its function values aren't
  linked. Stainless refuses such datatypes. Where functions are partial, the classes don't go by results, and these are
  linked.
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
  `substExE`). The witnesses of called-predicate existentials still need the corresponding model
  coverage where `callExs` hits its depth or capture-avoidance bounds, which Instantiation-0 needs.
  (The axiom of its witness function, `forall p. (exists t. p(t)) ==> p(witness(p))`, which the
  query assumes as a quantifier whose body is a disjunction of propositions, is lowered:
  `lowerForallP` lowers such bodies at their truth, `plowT`, and the quantifiers in them where
  they fail, `lowerForallN`, over the parameters whose values are all lowered to values of the
  query, `downParams`: integers, Booleans and the other kept types, and the type parameters; or,
  at parameters of plain types, with the witness of the premise in the conclusion,
  `witnessSubst`.)
- **The inputs that are not read.** A certificate whose input has a sort, a
  parameter or an expression that [`Input.lean`](../Inox/Input.lean) doesn't
  read gets no theorem; `inox-solution` says what is not read. So does a certificate outside the fragment of `sourceCheck`
  (functions of `Unit`, the constant arrays that Logos reads as declared
  symbols).
- **Bags under total functions, where results hold functions.** Under total functions
  (`--assume-checked`), the checker takes the encoding of the bags of an input whose uninterpreted
  functions, those of the merges of maps included, have results of first-order types, or of types
  whose function values have typed results (`fnResultsCheck`): the types that the results reach,
  resolved, form a finite list where each type of function values has a total result type without
  refinements, or total parameter types without refinements (`callsTyped_of_closed`). Where a result
  holds a function of another type, as a merge of maps of functions does with the keys of its
  arguments, or one whose result and parameters are both refined, nothing tells that this function
  has results of its types at all arguments.
- **Functions whose results are datatypes that hold bags of refined elements.** For example
  `V : Int => HB[{y | 0 < y}]` with `HB[T] = MkHB(hb: Bag[T], hi: Int)` (the samples
  `refined-datatypes_results_v_rhb` and `w_rhb`). The encoder's trees keep keys of multiplicity 0, so the encoding
  of such a result is of the encoded type only where its trees are tidy. The route that is being proved gives the
  encoded sort an invariant that checks the trees of its fields of bags with a function `pos`
  ([`TidyInv.lean`](../Inox/TidyInv.lean)): where it holds, of the data that evaluation gives, these fields wrap
  sums (`checked_fieldTrees`, `eval_fieldTrees`, `apply_fieldTrees`). The results of functions are tidy only at
  arguments of the encodings of their types (`TArgs`), and the data is as `Ask.checked` asks only at arguments of
  types without function values (`checked_of_typed`). Until the encoder drops the keys of multiplicity 0 where it
  builds such data, and the checker takes these invariants, such inputs are refused. `pos` checks one level of
  trees: the keys of nested bags, as in `V : Int => MkB(b: Bag[Bag[{y | 0 < y}]])`, or a bag as the type argument
  of a field of bags, as in `V : Int => HB[Bag[{y | 0 < y}]]`, aren't checked, so these inputs stay refused even
  then; a check of the keys' own trees would cover them.
- **Bags next to variables whose functions take functions of bags.** For example `f : (Bag[Int] => Int) => Int`
  (certificate q2 of the function-quantifiers samples). The arm over the bag encoding (`varsWhy`) answers
  the class function of the bags with the identity (`dfltBody`), where a fact of q2 needs the class of the
  union of a bag with the empty one to be the bag itself. The quotient arm (`encodedQuotWhy`) answers
  classes as chosen members, but it refuses the input: `congruentTyS` takes no function type whose
  parameters are functions, because `Shape` has no function shape, so `CongruentFn` and `CongruentIn`
  relate first-order arguments only, and the input's closures are congruent only at flat parameters
  (`congruentAt_of_refined`, where related arguments are equal). Accepting q2 needs the input's function
  values in `dc.fn` at `ST.fn [ST.fn [bag] int] int`: a proof that every input closure of such a type maps
  related function arguments to related results. `R` at `ST.fn` and `apply_ok` (`Quotient/Fundamental.lean`)
  already give this at every `ST`, higher-order ones included, for closures whose body has a judgment `J`;
  what is missing is that a closure of the input has one: an input expression without quotient operations
  that infers `T` in `Γ` has `J` at `T` as an `ST`, by induction on its typing, and the same of its captured
  values. The typing of admitted closures is enough to start that induction: `admitted` asks `admissible`,
  which asks `value_checks` at the function type of a closure equivalent to it (`equiv_value`, up to renaming),
  and there the body has a syntactic `type_of` at the erased result type, is `pure_expr` (no propositions,
  quantifiers or extensional operations), and the captured values are typed (`captured_typed`); `type_of`
  takes `Equals` only at `comparable_type`s. The lemma is false over the encoded program, where a typed body
  may select the tree of a bag (`b.tree is Leaf`) and tell equal bags apart, while `J` gives a selection the
  type `.rep g θ` that only functions with a law take. Over the input's own program, where bags are primitive,
  it reads: a `pure_expr` body with `type_of P gt sub Γ b = some T` has `J` at `stT E T` in `Γ` mapped by `stT`
  (`Quotient/Reflexive.lean`), with `D.Body`/`D.Law` for the functions it calls, `D.Int` for the
  uninterpreted ones and `CmpSort` for the compared sorts, and captured values are related to themselves; the aim
  is `ReadDiscipline`/`ClassDiscipline` there. What it would take, as estimates: (a) this lemma, an induction on
  `type_of` (about a hundred expression forms) against the rules of `J`, with a step along the renamings of
  `equiv_value`, one to two thousand lines; (b) carrying it to the encoded program, whose closures at the types
  of `exactFns` are encodings of the input's, through the encoding relation, at least as much; (c) the four other
  checks, each of medium size (`exactFns`/`TypingFull` gates about seven uses of `noOpaque` on `exact`). The same variable also fails four other checks of the quotient arm:
  `exactFns` is not empty, so the encoded oracle has opaque closures while the arm's theorems take
  `O.TypingFull`; `dc.check` of the encoded declarations (`encodedLawsB`); the core part of
  `firstOrderCheck` (`linkCheckOn (coreVars r)`); and `dispatchTys` of `quotTypesCheck`. With these five
  link checks skipped, the rules leave no fact of q2 uncovered: the last one needs the bags of a
  refuted extensionality to have equal classes without an equality function of the query, which
  `extX` gives (`extConcl`, `ExtOk` as an equality of classes, `bagSigs_ok` through `classOf_eqv`).
- **Bags next to uninterpreted functions whose refinement of the result applies a function parameter.** For
  example `u : (n : {z | 0 < z}) (f : Int → Int) → {y | f n < y}` (samples dep4, total, and dep5, partial). Under
  total functions, the encoded interpretations need refined results at every argument of `ArgOf`
  (`ResultsRefined`). At the types of `exactFns` that includes every admissible closure, as the encoded oracle
  admits all of them at `opaqueTy` (`CloAsk`, `tagAdmits`, `varOracle_opaque`), and most of them encode nothing.
  `resultsRefCheck` takes the results from the input, so it needs `argTyOk` parameters, and a closure that encodes
  nothing has no counterpart there. The guard (`guardCheck`) makes the encoded body check its refinement, under
  both total and partial functions, but `guardNoFn` refuses function parameters. The guard proof (`GuardHolds`,
  `interpsAgreeAt_guard`) is an induction on the fuel of a call in the program of the interpretations. A guard that
  applies `f` may call the guarded interpretation again (`h k = u(k, λj. h j)`). Its truth in that program comes
  from the typing of the interpretation, at a fuel that nothing bounds by the fuel of the call, so the induction
  doesn't reach it. Partial functions don't change this. Proving this case needs a termination argument for guards
  that apply closures, to replace that bound: a logical relation on closures, or a rank of the closures that reach a
  guarded interpretation where no defined function reaches one. It also needs closures to move between the program
  of the stand-ins and the input, in place of `noCloV` (`tcvl_guarded_admitted`, `tcvl_collsNA_move`). See
  [notes/function-parameter-guards.md](notes/function-parameter-guards.md).
- **Calls of generic functions at refined types of elements, where bodies use closures.** The encoding
  of bags may read a call of a function with type parameters at the erasures of its type arguments
  (`Sig.erased`, the second case of `Encodes.callPoly`), where these erasures are types of elements and
  the arguments themselves are not. This holds where the calls give equivalent values at both
  (`Base.erasedFns`, `ErasedFn`), and their results relate alike at kinds without functions (`NoFn`,
  `rel_ev`). The proof of the first (`erasedOfAt_calls`, [`ErasedEval.lean`](../Inox/ErasedEval.lean))
  covers bodies, and the bodies of what they call, that apply only the closures that they build themselves, at
  any depth of currying, and that call uninterpreted functions only without arguments (`erFreeAt false`). Bodies
  that apply closures they are given need a relation of the values of the truth assignment too.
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
  compares functions extensionally, or not at all: intensional equality compares normal forms of
  Inox, which the semantics deliberately doesn't depend on. An input that compares values
  with functions where `function-equality` is `intensional`, that compares
  elements or keys with functions in bags, maps, intersections or differences,
  that compares values of quotients whose equivalences are propositions in
  operations on sets, or that compares values whose types the reader can't infer,
  is refused (`Inox.PropRead.gaps`).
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
  (`BagInput.solution_encoded`). What is left: the inputs with bags whose encoding
  `BagInput.varsOf` and `BagInput.admCheck` refuse; nothing relates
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

- **Uninterpreted functions with type parameters, next to bags.** The input with such functions is still
  refused (`unintDeclCheck` in `checkVars`, and `not_pastInst` for `GenPastDecl`, `GenPastEnc` and `GenPastRes`).
  What is proved towards accepting it (`Inox/BagInput/PassedAlike.lean`, `UnintTypes.lean`, `UnintInterps.lean`):
  - At elements that bodies only pass around (`passedElem`: below `top C`, no quantifier ranges over them), such as
    the declaration at the elements of its own type parameters, the values of a type parameter have encodings both
    ways and are the same (`tparam_alike`), and so are those of first-order types where type parameters stand for
    themselves (`foTyIn_alike`, `foInstTP_of`): one theorem for any body. `genBelowCheck` takes these instances
    from the coverage alone (`passedInstAt`, `passedFoCheck`), and `genPastEnc_checked` gives `GenPastEnc` from
    `GenPastFo` at `passedFo` and `pastArrowCheck`.
  - `InstsFit` holds at every instance of the input at declared type arguments (`genSigs`, `encInterp_gen`,
    `genSigs_of_decl`); the theorems up to `CheckVars` take `UnintDeclGen` and `unintDeclCheckP`.
  What is open:
  - **Instances past `top C`.** The checks may not read the interpretations of the input (`checkVars_interps`),
    and these may call a generic uninterpreted function at any declared type (`pureEnc_of_fit`), so `polyUnint`
    can't be restricted and `GenPast*` past `top C` has to hold at every element type without the datatype of
    the encoder. A partial set of element types doesn't help: the hypothesis on the instances past `top C` can't be
    checked, so it goes away only once it holds at every type. `GenPastEnc` is `CovPair`, a transfer of typing: at
    an arrow it needs `EncAlike` at the types of the parameters, that every value of the encoded program of such a
    type has one of the input that relates to it. At an element of a type of functions (`fnElem`) these are any
    closures, and `Rel` relates a closure only to its encoding (`Rel.closure`), or at `.other ""` only generic
    values to themselves, so neither `kindOf` nor the kinds of `instSub` give one. Parametricity doesn't apply
    there: the interpretation of the input at a concrete instance, say at `Int => Int`, is a body of its own that
    may apply the closure. What would be needed is a theorem of its own, not believed false: the encoding of a body
    that is typed in the input is typed in the encoded program at every argument of the encoded types of its
    parameters, including those that encode nothing (results, termination and admissibility of closures, which
    `has_type` asks of closures). Elements with bags in them are in the same case. First-order types and type
    parameters are done; sets, maps and sorts with type arguments would follow from `argTy_alikeC`, but that alone
    doesn't remove the hypothesis. Where `exactFns C` isn't empty, `varOracle` admits no closure at an instance
    whose results hold one of the types of functions of `C.fnKinds` without the instance being one of them
    (`ExactAt`, `varOracle_admits_out`).
    The typing of such a body alone doesn't give `has_type` of its closure: termination under total functions
    holds only for bodies that a check accepts (an arbitrary typed body may not terminate or get stuck), and no
    theorem gives `congruent` for an arbitrary body where sorts have equalities. The route taken instead is the
    encoded program's oracle: `varOracle` admits, at the types of `exactSet C R0`, only the encodings of closures
    that the input admits (`EncodesFn`), so that an argument of the encoded program at such a type relates to one
    of the input, and the induction over types of functions of any order that exists for `exactFns`
    (`fnTy_back`, `fnTy_fn_back`, over `FnsTy`) types it in the input. Where the input declares uninterpreted
    functions with type parameters (`hasGenUnints`), `exactSet` holds every type of functions without refinements
    or the datatype of the encoder, at its kind `kindOf` (`pastFns`); elsewhere it is `exactFns C`, and the proofs
    that take `hasGenUnints R0 = false` are those of the inputs accepted today. What is open on this route:
    - **One kind per type of functions.** `EncodesFn` relates at the kind that `exactSet` gives the type, and the
      theorems of `encOracle` ask for one kind per type (`hG` in `FnAdmit.lean`). The coverage gives types of
      functions kinds of its own (`C.varFns`, `C.fnKinds`, the kinds of its elements), so these have to be `kindOf`
      where the input has uninterpreted functions with type parameters, and such an input is refused otherwise
      (only those inputs, which `unintDeclCheck` refuses today). The kinds of one type can't be converted into each
      other: `Rel` at `.fn ks k` holds of a closure through an `Encodes` derivation of its body at the kinds `ks`
      and `k` (`Rel.closure`), and a derivation at other kinds is another encoding of the body, at elements of
      other relations (`relAt` differs between an element and the one that `kindOf` gives the same type, as
      between `passOf` and `bagOf`), so `Rel` at one kind of a type doesn't give `Rel` at another.
    - **The proofs on `exactFns` at the past types.** `ExactLams`, `VarFns`, `QuantFns` and `ArgSorts` take the
      properties of the types of `exactFns` from `exactFnsCheck` and `argFnTyCheck`, which check the list; at the
      types of `pastFns` these have to be proved for every type, and `FnsTy` only covers types built from `ArgTy`
      types, sorts, tuples and types of functions, with first-order leaves (`argFo`): sets and maps whose elements
      hold functions, and sorts whose type arguments hold functions, stay open.
  - **Calls of lambdas at type parameters.** `relInstsOk` over `inSigs` needs the instances that the lambdas of the
    input call; a call of a generic uninterpreted function at a type parameter has no interpretation of the input
    at that instance, so `Interped` can't list it.
  - `GenPastRes` past `top C`, and the proofs that read `unintDeclCheck` after `checkVars` (`Linked`,
    `GuardedChecks`, `GuardedClasses`, `EncodedDeclared`, where `genInterps C R0 = []`).

- **Assumptions of quantified propositions in the bodies of functions.** A call of a predicate of the query is
  lowered from one of the input for its truth (`callLow`) where its values are Booleans (`boolQ`): by its head, or as
  the call of a function that an equation of the query defines, whose body gives a Boolean under its assumptions,
  lets and conditionals (`boolBody`), such as `(assume q true)`, the body that a lemma `let h = p in assume(h); h` is
  lowered to. The second is checked only for the calls of truth predicates (`boolLow`, `Link.tp`).
  The clause of an `Unfold` that says that such a body's assumption holds, `(=> d (not inst))`, where
  `inst` names the quantifier `q` of `(not (forall ...))` and is its instance `ψ` at the counterexample of a
  `Step.skolem`, follows from `(=> d (not ψ))` (`bodyCxClauses`, `Inox/Reached/BodyCx.lean`): where the evaluation
  of a call goes through the assumption of the negation of `q`, alone or in a conjunction, with another name for its
  variable (`alphaQ`), `q` fails (`bodyCxB_sound`), and so does `ψ`, by the clause `(=> ψ q)` of the step. This
  holds in programs without refinements only, as `bodyInst` does. A function whose equation in the query gives a
  quantified proposition under the assumption of a Boolean, `(assume (< x y) (not (forall ...)))`, is read as a
  predicate whose body is a `PropAssume` (`BackHints.propE` sees through assumptions, `assumeOf`), to which the link
  lowers the body of the input, an `Assume` of the Boolean around the call of a predicate (`PolLow.blow`). The clause of
  its `Unfold` that says that the Boolean it assumes holds where the call is unfolded, `(=> d (< x y))`, follows from
  the clauses of `predAsmX` (`Inox/Certify/PredX.lean`): the Booleans of the fragment that the body of a predicate
  assumes around it (`pcondsE`), at the arguments of a call of the predicate that is a conjunct (`pconjs`) of a
  proposition of the query. A solution makes such a call hold, so its body has a truth there and the Booleans hold
  (`pcall_conds`, the last part of `PredEqsOk`, `predAsmX_hold`).

## The guards of quantified interpretations

The arms for bags next to function values move a solution of the input with the interpretations `is` to one of the
input with `guardInterps C R0 Re is` (`GuardTransfer`, [`GuardedLinked.lean`](../Inox/BagInput/GuardedLinked.lean)),
with the same values of the variables. This asks the two programs to admit the same values (`InterpsHyps.admitted`),
so that the oracle lists, as a membership test, the same lambdas for both (`listedLams_interps`). Where the body of an
interpretation of a guarded function has a quantifier, it doesn't:

- The program with `is` lists the interpretation as a lambda, `([], qs, c)` (`interpLamsWith`), since `c` is not pure.
  The guarded program lists `([], qs', guardWrap qs qs' xs y y0 c g)` instead, and the lambdas of `c` in the context of
  the bindings of `guardWrap`.
- So take `f : (Int) => {r: Int | r > 0}`, guarded, interpreted by `c = let h = (x: Int) => forall (y: Int). y == x in 1`
  (the quantifier in the lambda makes the body impure), a variable `v : (Int) => Int` and the query `true`. The values
  `v = ClosureV [q: Int] c (Env [] [])` make a solution of the input with `is`: the closure is admitted as a listed
  lambda. The guarded program doesn't admit it, no closure equivalent to it by renaming checks there, and so the same
  values are no solution of the guarded input.

The premise is therefore narrowed rather than removed (`GuardedInterpsOk.guardedPure`). Removing it takes one of the
routes below. Each one ends at the same lemma, which is not proved.

**Mapping the values (`unguard`).** This route maps `v` to the closure of the guarded lambda. It fails at lambdas that
the query writes. Take a user function `g(h: (Int) => Int): Int = h(0)` and the query `g((q: Int) => c) == 1`, with `c`
as above. Evaluating the literal gives the closure of `c` in both programs, because `unguard` can't rewrite what
evaluation produces. So the values of a run in the guarded program relate to those of a run in the program with `is`
by a relation, not by a map: a closure of `c` stands either for itself or for its guarded version. The two programs
then disagree on whether the closure of `c` is admitted.

Admission is observed only where evaluation asks `has-type`. That happens in the domains of quantifiers, in the
results of function values that `has-type` checks at function types, and in invariants. A call doesn't check its
arguments. So the relation has to track which closures reach `has-type`. The evaluation agreement between the
programs (`InterpAgree`, `InterpReads`) compares equal values only, so this would be a new simulation of evaluation
across the two programs.

**Leaving such functions unguarded.** `guardCheck` is computed from the types and the coverage, not from the
interpretations. `guardInterps` could still skip the impure bodies. Then `GuardsOk` fails, and the encoded
interpretation is no longer typed: the guard is what gives it results in the refinement of the encoded result at the
arguments that break the refinements of the parameters (`ResultsRefined`, under total functions). Guarding on the
encoded side instead would change how the encoded interpretations are made (`guardedBody`, `allInterps`) and their
encodings, which the other arms rely on. So this route is not simpler.

**Listing both closures.** The oracle can't list more: `LamsListed` is an equivalence with `listedLams`, and
`listedLams` models the lambdas of the semantics. But the guarded program can be built to list the original lambda
too. Take `b = let z = (qs: erased pts) => c in c` as the body that `guardWrap` guards. `GuardShape` leaves `b` free, so
the encoded side is unchanged. The dead binding evaluates to a closure and then to `c`, so it changes no result. It
puts the entry `([], qs, c)` among the lambdas of the guarded interpretation: `lamFrees` is empty, since `c` mentions
only its parameters. The lambdas of `c` keep the same `lamFrees` too. So the guarded program admits every value that
the program with `is` admits, at the same values, and the counterexample above goes through.

One asymmetry remains. The guarded program also lists its own interpretation, `([], qs', guardWrap qs qs' xs y y0 b g)`,
which is not pure, and the program with `is` doesn't admit its closures. This matters only where the guarded program
quantifies over a type that holds such functions: its `Forall` ranges over more values. The lemma that is missing is
that, in the guarded program, the guarded closure and the closure of `c` can replace each other in any typed
evaluation:

- They have the same results at every argument of the erased types of the parameters, since the guard holds there
  (`GuardsRefined` is `ResultsRefined` at all such arguments).
- `guardNoFn` makes these parameters and results first-order, so the arguments hold no closures, and the lemma needs
  no induction through them.
- Closures are observed only by application, by `ext-equal` (which applies them at the same inputs) and by `has-type`
  (which both satisfy in the guarded program). `Equals` never compares closures.

This is a simulation inside one program for one pair of closures, but not a small one:

- The domain of a quantifier is set by the oracle's answers to `params_have_types` (`asmD`, `Inox/FEval.lean`): the
  values that aren't determined (`Oracle.WFC`) to be of other types. A sound oracle answers only the determined
  questions as the semantics says (`Oracle.SoundOn O O.WF`), and answers the others freely. So the lemma must show
  that a question about a value and the same question with the closures swapped are determined alike
  (`Oracle.Det`, a least fixpoint over `rhsWith`). That is an induction through every question whose definition
  applies a closure: `has-type` at function types, `function-has-type`, `function-terminates`, `congruent`,
  `ext-equal`, invariants.
- Stated for any two closures that agree at typed arguments, it fails: where their bodies ask questions that aren't
  determined, a sound oracle may answer the swapped questions differently. It holds for the pair at hand because
  `guardNoFn` keeps the parameters and the result first-order and the bodies come to no assumption
  (`InterpsNoAsm`). So the general statement has to carry these restrictions.
- What exists relates equal values only. Evaluation (`Joined/InterpAgree.lean`), the questions of evaluation
  (`Joined/InterpReads.lean`), truth (`Joined/InterpTruth.lean`), the domains of quantifiers
  (`Joined/ParamsAgreeOf.lean`, `ParamsAgree`) and the classes of types (`TyC`, `Joined/Class*.lean`) are all stated
  at the same values in two programs. The lemma asks for all of these up to a relation on values that swaps the two
  closures: four thousand lines for the first four alone, before the classes.

The work splits into four parts:

- (a) The relation on values that swaps the two closures, and that questions about swapped values are determined
  alike (`Oracle.Det`).
- (b) Evaluation up to the relation, generalizing `evAgree` from equal values.
- (c) Truth and the domains of quantifiers up to the relation (`asmD`, `ParamsAgree`).
- (d) The dead binding in `guardInterp`, and the plumbing through `GuardTransfer` that drops
  `GuardedInterpsOk.guardedPure`.

None of it changes the emitted encoding.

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

In the SMT bridge, a map whose keys are Booleans or bit-vectors (and so characters, rounding modes
and floating-point numbers, which reach the bridge as bit-vectors) is the table of Logos that lists
every key of its sort (`mapV`, `tableOf`, `Inox/FinMaps.lean`), with the default of the sort of its
values: Logos compares such maps by their tables, as the semantics compares them key by key
(`trV_map_eq_fin`, `keys_cover_keyFin`, `Inox/Data.lean`). `Source.kind` (`Inox/Source.lean`) gives
such a map a kind only where its values are of a sort without datatypes, functions or maps
(`simpleSort`), whose default is a canonical value. The parts of a table that the typed terms read
(`partSteps`, `Inox/TypedTerms/Steps.lean`) are its values at selects whose key is of the sort of its
keys (`keyTyped`), and its default is not read: the default of a table is that of the sort of its
values, not the default of the Inox map.

Maps whose keys are the unit type or a datatype are still refused by the bridge, until the
semantics counts the values of a datatype exactly at every depth of its sorts.

The normal forms of first-order values (`canonD`, `Inox/NormalEq.lean`, `Inox/Joined/FoEq.lean`,
and the Lowered layer through `Inox/Lowered/CanonK.lean`) still compare maps by their defaults and
entries, and refuse every map whose key type is finite (`keysInf` false), by a check of their input,
not by an assumption.

The relation of lowered values (`VK`, `Inox/Lowered/Kinds.lean`) relates a map whose stored key
type is Booleans or bit-vectors, at a kind of keys of these, as a table over all the keys of the
type (`tabAt`, `TabRel`, `MapLooks`): each key of the type finds related values, as `mgetK` looks
them up by `canonK` (`Inox/NormalFormK.lean`), and the keys of the lowered map are keys of the
table. Every other map is related by its lookups and default as before (`LookRel`). Some steps still
refuse tables by a check, which no certificate accepted before loses, since `ekOf`
(`Inox/Joined/Read.lean`) still gives map kinds only to `countless` key types:
- merges of maps (`MapMerge` in `Inox/Lowered/Lower.lean`, `lowersCheck` and the `mapMerge` rule ask
  `tabAtB` false);
- the classes of map values (`ck`, `Inox/Joined/ClassTypes.lean`, asks a `countless` stored key
  type);
- the typings of maps by symbols and witnesses of keys (`mapSymKind`, `mapAlts` and `KeyWit.ok`,
  `Inox/TypedTerms`, ask `tabAtB` false), whose `MapIs` still states lookups by `LookRel`.
The defaults of tables are related (`Rw d d'`) as long as the bridge reads the default of a map
over finite keys.

Tables are kept for the key types whose values the semantics counts exactly and that Logos reads as
bit-vectors: the Booleans, the bit-vectors, the characters (16-bit codes), the rounding modes (3-bit
codes, `rmCode`) and the floating-point numbers of a format with `1 ≤ e` and `2 ≤ s` (their `e + s`
bits, `KeyCount.fpKeys`). `finTag` and `tagKeys` (`Inox/NormalFormK.lean`) give these types and their
values, and `LK.isTab` and `LK.tabKeys` (`Inox/Lowered/Kinds.lean`) the kinds and the values their
keys are lowered to. Where the lowered sort has more values than the key type, a table is partial:
it covers the values that keys are lowered to, and the lowered map may also store the other values
of the sort (`LK.tabExtra`: the codes 5 to 7 for rounding modes, and the NaN patterns other than the
canonical one, `fpTabBits`), which no lookup of the map reads (`TabRel`, its third clause). No filler
of these values can be chosen instead, since lowered maps come from the stores and constants of the
query itself. The tables of the arguments of dispatchers are read at the lowered keys only
(`lowTagKeys`, `canonA`, `Inox/Joined/TabArgs.lean`).

Known gap: equality of maps over finite keys is not lowered. An equality of maps is lowered only
where their key type is `countless` (`EqK`, `clK`), so two maps over Booleans, bit-vectors,
characters, rounding modes or floating-point numbers can't be compared in a query. For the key
types whose lowered sort has extra values (rounding modes and floating-point numbers) this would
also be unsound as it stands: two maps equal in Inox may differ in Logos at the extra values, so
lowering it needs an equality of Logos that compares the lowered maps at the lowered keys only.

Maps over the unit type are not tables either: that needs Logos to accept the empty tuple in
signatures, a single sort for the unit (`Unit!0` and the empty tuple are both read as it today) and
keys of finite datatypes on the SMT side. None of these follows from the tables above.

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
tuple counts the product of its components). Floating-point numbers are counted too, but a value
of a floating-point shape may carry any bits (`inRange`), so their maps stay refused (`finTy` asks
`KeyCount.bitKey`): `keyOkS` and `keyT` (`Inox/Quotient/ValueEq.lean`) ask it of the key type and of the shape of the keys. The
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
of a map shape (`HasS`, `Inox/Quotient/ValueEq.lean`) carry less than it, and hold for keys of any
type: the shape carries a key type (`Shape.map kt k w`), the program counts the map's own key type
as it counts `kt` (`CountIs`), no more values of `kt` are pairwise unequal than that count
(`KeysCount`), and the keys are of `kt` where the count is finite (`KeyTyped`). The check names
`keyTy K` as the key type of the keys of shape `K` (`shapeT`, `mkMap`, `mapOf`), which `keysOk`
counts (`countIs_keyTy`). The lowering (`Lows`, `Inox/Quotient/Lowering.lean`) relates the key
types of maps by any relation `RK` that keeps their counts (`KeysKept`), so it keeps the comparison
of maps (`lows_veq`): the types without sorts kept up to their erasure (`FreeKeys`,
`keysKept_free`, from `countIs_free`), and, for types with sorts (renamed, monomorphized and
recursive datatypes, finite or infinite), those that a count bisimulation relates (`keysKept_bisim`,
from `CountBisim` and `SameOnBy` in [`CountsSame.lean`](../Inox/CountsSame.lean)). The lowering of
the checker still uses `FreeKeys` (`LowsK`, `Inox/Lowered/QuotientReps.lean`), so keys of datatypes
stay refused next to quotients. Every key type is counted as `KeysCount` asks (`keysCount_all`), so
accepting them would take three more pieces, none of them needed by a certificate so far:

- the check's map shapes carrying the real key type: `keyTy` of a datatype shape is `IntegerType`
  (its `finShape` is `none`), so a finite datatype key doesn't meet `HasS.map`; `shapeT`, `mkMap`,
  `mapOf`, `Shape.same` and `keyT` in `cmpT` would change with it;
- keys of the representations that are typed (`ValueCount.Typed`), for `RepKinds.hasS` and
  `hasS_of_has` (`Inox/Lowered/QuotientTypes.lean`), where `Has` gives only kinds;
- in the Joined lowering, keys that aren't primitive values (`dist_keys`, `Inox/Joined/StoredUp.lean`;
  `countless_kindLowTy` and `tabAt_keyKindInf`, `Inox/Joined/QuotAbs.lean`; `keysIn`,
  `Inox/Joined/StoredClasses.lean`; `finFree`, `Inox/Joined/QuotFacts.lean`), deduplicated by normal
  forms as the elements of sets are, and a `KeysKept` from the input's program to the query's, whose
  sorts are renamed and monomorphized: a count bisimulation between a sort of the input at its type
  arguments and its sort in the query.

Tables (maps with Boolean, bit-vector and character keys) next to quotients come after these.
The earlier statement of the same for keys of any type on a shape of its own (`RepKindsA`,
`Inox/Lowered/QuotientReps.lean`, and `AShape`, `Inox/Quotient/AllKeys.lean`) was used by nothing
and is deleted; git keeps it.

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
first-order types of the extensional equalities (`extTo`, `extIn`), at the first-order leaves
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
