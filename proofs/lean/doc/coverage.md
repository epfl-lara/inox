# What the checker covers of what Inox can emit

Written by [`coverage.py`](../coverage.py) from the sources and from
[`coverage.tsv`](../coverage.tsv), which CI checks against each other: an expression,
a kind of rule or a rule of a step that Inox has and that this page doesn't list
fails the build. A state says that the checker has a case for the entry, not that
every use of it is covered. The witness of an entry is a file of the
[corpus](../../certificates/corpus.txt), under `src/it/resources/regression`, one of
whose certificates has it: CI checks that it does, on the certificates that Inox
prints. The later sections (`Types of the semantics`, `Input.readPure`,
`Lower.lower`, and `certify` arms) are informational summaries computed directly
from the Lean sources.

## Expressions of the semantics

The constructors of `Expr` in `proofs/semantics/Inox/Semantics.lean`. 114 in all: 108 lowered, 6 none.

| Name | State | Witness | Note |
| --- | --- | --- | --- |
| `Assume` | lowered | `smtlib3/inductive-unrolling/size-negative.smt3` |  |
| `Variable` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `Let` | lowered | `smtlib3/expressions/lets-lambdas-and-applications.smt3` |  |
| `Application` | lowered | `smtlib3/expressions/lets-lambdas-and-applications.smt3` | Under the conditions on function values of [the input and the encoders](input.md#function-values). |
| `Lambda` | lowered | `smtlib3/expressions/lets-lambdas-and-applications.smt3` | Under the conditions on function values of [the input and the encoders](input.md#function-values). |
| `Forall` | lowered | `tip/UNSAT/FunctionMatchers.tip` | The quantifiers that are false, and those that hold where their checks pass. |
| `UninterpretedCall` | lowered | `smtlib3/expressions/chars-and-unit.smt3` |  |
| `Error` | lowered | `smtlib3/partial-operations/error-is-infeasible.smt3` | Lowered to an assumption that never holds. |
| `FunctionInvocation` | lowered | `smtlib3/expressions/lets-lambdas-and-applications.smt3` |  |
| `IfExpr` | lowered | `smtlib3/expressions/floating-point.smt3` |  |
| `CharLiteral` | lowered | `smtlib3/expressions/chars-and-unit.smt3` |  |
| `BVLiteral` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `IntegerLiteral` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `FractionLiteral` | lowered | `smtlib3/expressions/floating-point.smt3` |  |
| `FPLiteral` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its bits. |
| `BooleanLiteral` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `StringLiteral` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `UnitLiteral` | lowered | `smtlib3/expressions/unit-literal.smt3` | Through the variables of the unit type (`LK.unit`); the functions of `Unit` are outside the fragment of the bridge. Inox lowers the literal to the constructor of its datatype `Unit`, as the checkers do. |
| `RoundNearestTiesToEven` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its code. |
| `RoundNearestTiesToAway` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its code. |
| `RoundTowardPositive` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its code. |
| `RoundTowardNegative` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its code. |
| `RoundTowardZero` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to the bit-vector of its code. |
| `ADT` | lowered | `tip/UNSAT/LambdaPointers-Issue115.tip` |  |
| `IsConstructor` | lowered | `tip/UNSAT/LambdaPointers-Issue115.tip` |  |
| `ADTSelector` | lowered | `tip/UNSAT/LambdaPointers-Issue115.tip` |  |
| `Equals` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `And` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `Or` | lowered | `tip/UNSAT/Lambdas3.scala-1.tip` |  |
| `Implies` | lowered | `tip/UNSAT/FunctionMatchers.tip` |  |
| `Not` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `StringConcat` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `SubString` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `StringLength` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `Plus` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `Minus` | lowered | `smtlib3/simplifications/arithmetic-over-partial-operands.smt3` |  |
| `UMinus` | lowered | `smtlib3/simplifications/arithmetic-over-partial-operands.smt3` |  |
| `Times` | lowered | `smtlib3/expressions/lets-lambdas-and-applications.smt3` |  |
| `Division` | lowered | `smtlib3/partial-operations/bitvector-division-by-zero-is-total.smt3` |  |
| `Remainder` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `Modulo` | lowered | `smtlib3/simplifications/lets-and-assumptions-around-partial-terms.smt3` |  |
| `LessThan` | lowered | `smtlib3/expressions/strings.smt3` |  |
| `GreaterThan` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `LessEquals` | lowered | `smtlib3/simplifications/constructions-under-invariants.smt3` |  |
| `GreaterEquals` | lowered | `smtlib3/inductive-unrolling/size-negative.smt3` |  |
| `BVNot` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVAnd` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVOr` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVXor` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVShiftLeft` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVAShiftRight` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVLShiftRight` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVNarrowingCast` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVWideningCast` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVUnsignedToSigned` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVSignedToUnsigned` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `BVToInt` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `IntToBV` | lowered | `smtlib3/expressions/bitvectors.smt3` |  |
| `FPEquals` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPAdd` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPSub` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPUMinus` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPFMA` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPMul` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPDiv` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPAbs` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPMax` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPMin` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPRound` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `Sqrt` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the code of its rounding mode and the bits of its operands, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPCast` | lowered | `smtlib3/expressions/floating-point.smt3` | From floating-point numbers of another format and from bit-vectors, lowered to a call of a function of Logos that stands for it on the code of its rounding mode and its bits, for formats of at least one bit of exponent and two of significand; from real numbers, which the semantics reduces (literals, arithmetic, the real numbers of floating-point numbers, and the variables, parameters, results and fields of real type), to a call of a function that stands for it on its rounding mode and the real number. What cvc5 proves about that function stays trusted. |
| `FPFromBinary` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits, for formats of at least one bit of exponent and two of significand; what cvc5 proves about that function stays trusted. |
| `FPToBV` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered as Inox prints it, the conversion of SMT-LIB guarded by the saturation of Inox's semantics, which agrees with it for formats whose integers of as many bits as the significand are numbers of the format; the conversion of SMT-LIB is lowered to a call of a function of Logos that stands for it on the code of its rounding mode and its bits. What cvc5 proves about that function stays trusted. |
| `FPToReal` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operand; what cvc5 proves about that function stays trusted. |
| `FPLessThan` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPGreaterThan` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPLessEquals` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPGreaterEquals` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsZero` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsInfinite` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsNaN` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsNegative` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsPositive` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsNormal` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `FPIsSubnormal` | lowered | `smtlib3/expressions/floating-point.smt3` | Lowered to a call of a function of Logos that stands for it on the bits of its operands; what cvc5 proves about that function stays trusted. |
| `Tuple` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `TupleSelect` | lowered | `smtlib3/expressions/tuples.smt3` |  |
| `FiniteSet` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `SetAdd` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `ElementOfSet` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `SubsetOf` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `SetIntersection` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `SetUnion` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `SetDifference` | lowered | `smtlib3/expressions/sets.smt3` |  |
| `FiniteBag` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagAdd` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `MultiplicityInBag` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagIntersection` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagUnion` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagDifference` | none | `smtlib3/expressions/bags.smt3` | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `FiniteMap` | lowered | `smtlib3/expressions/maps.smt3` | The constant maps of primitive keys and values (`Lowers.constMap`). |
| `MapApply` | lowered | `smtlib3/expressions/maps.smt3` |  |
| `MapUpdated` | lowered | `smtlib3/expressions/maps.smt3` |  |
| `MapMerge` | lowered | `smtlib3/expressions/maps.smt3` |  |
| `PropAnd` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of a conjunction of which an operand is a proposition, which the certificate writes as that of Booleans. |
| `PropOr` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of a disjunction of which an operand is a proposition, which the certificate writes as that of Booleans. |
| `PropImplies` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of an implication of which an operand is a proposition, which the certificate writes as that of Booleans. |
| `PropNot` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of a negation of a proposition, which the certificate writes as that of a Boolean, and of an existential quantifier. |
| `PropEquals` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of an equality of which an operand is a proposition, which the certificate writes as that of Booleans. |
| `PropIf` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of a conditional on a proposition, which the certificate writes as that of a Boolean. |
| `PropAssume` | lowered | `smtlib3/expressions/propositional-connectives.smt3` | The reader of the checker makes it of an assumption of a proposition, which the certificate writes as that of a Boolean. |
| `ExtEquals` | lowered | `smtlib3/function-semantics/extensional-lambdas-in-sets.smt3` | The reader of the checker makes it of an equality of values of a type that contains functions, where the solver compares functions by their values. Lowered between variables of function values and lambdas, under the propositional connectives ([`PropLink.lean`](../Inox/Joined/PropLink.lean)) and in the bodies of negated quantifiers, at the variables of the query that witness their parameters, where the lambdas may capture them ([`FalseProps.lean`](../Inox/Joined/FalseProps.lean)); the inputs that compare two lambdas over an integer have a theorem of their own ([`LamExt.lean`](../Inox/LamExt.lean)), and so do those that compare functions that are fields of constructions that functions of the input build at integers ([`LamClo.lean`](../Inox/LamClo.lean)). |
| `ExtElementOfSet` | lowered | `smtlib3/function-semantics/extensional-lambdas-in-sets.smt3` | The reader of the checker makes it of a membership in a set of a value of a type that contains functions, where the solver compares functions by their values: it holds where the value is extensionally equal to an element (`ext_member`). Lowered to membership of integer codes in finite sets built by `FiniteSet`, `SetAdd`, and `SetUnion`, under the propositional connectives ([`PropLink.lean`](../Inox/Joined/PropLink.lean)) and in the bodies of negated quantifiers ([`FalseProps.lean`](../Inox/Joined/FalseProps.lean)); the inputs whose only constraint is that a lambda over an integer is, or isn't, a member of a set of such lambdas have a theorem of their own ([`LamSetMem.lean`](../Inox/LamSetMem.lean)), and so do those whose functions are fields of constructions that functions of the input build at integers ([`LamClo.lean`](../Inox/LamClo.lean)). |
| `ExtSubsetOf` | lowered | none | The reader of the checker makes it of an inclusion of a set of a type that contains functions in another, where the solver compares functions by their values: it holds where every element of the first is extensionally a member of the second (`ext_subset`). Lowered to inclusion of sets of integer codes built by `FiniteSet`, `SetAdd`, and `SetUnion`, under the propositional connectives ([`PropLink.lean`](../Inox/Joined/PropLink.lean)) and in the bodies of negated quantifiers ([`FalseProps.lean`](../Inox/Joined/FalseProps.lean)). No certificate of the regression suite has an inclusion of sets of functions. |

## Kinds of rules

The cases of `Rule` in `src/main/scala/inox/solvers/unrolling/RuleKernel.scala`. 20 in all: 20 checked.

| Name | State | Witness | Note |
| --- | --- | --- | --- |
| `Define` | checked | `smtlib3/function-semantics/none-comparisons-with-constructors-without-functions.smt3` | Introduces its literal (`no_good_model_of_accept`). |
| `Enables` | checked | `tip/UNSAT/FunctionMatchers.tip` | The `Enables` rules of a target together introduce it (`no_good_model_of_accept`). The clauses of a cycle through several definitions are facts that no check covers ([what is not proved](not-proved.md)). |
| `Hypothesis` | checked | `smtlib3/simplifications/lambdas-with-partial-bodies-extensional.smt3` | Introduces its literal (`no_good_model_of_accept`). |
| `Unfold` | checked | `smtlib3/type-unrolling/empty-type-parameter.smt3` | A fact: proved for the bodies of functions of the fragment (`unfoldB`); otherwise the check of each certificate covers it, or it is trusted. |
| `Instance` | checked | `smtlib3/partial-operations/bitvector-division-by-zero-is-total.smt3` | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Root` | checked | `smtlib3/partial-operations/bitvector-division-by-zero-is-total.smt3` | Introduces its literal (`no_good_model_of_accept`). |
| `Typed` | checked | `smtlib3/type-unrolling/empty-type-parameter.smt3` | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Holds` | checked | none | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. No certificate of the regression suite has a rule of this name: its clauses come among those of the instances of templates. |
| `Unreachable` | checked | `smtlib3/simplifications/lambdas-with-partial-bodies-extensional.smt3` | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Decreases` | checked | none | A fact that holds in every model once the symbols that the unrolling leaves open are fresh ([what is proved](proved.md#the-rules-that-hold-in-every-model)). No certificate of the regression suite has a rule of this name: its clauses come among those of the instances of templates. |
| `Outside` | checked | `smtlib3/quantifiers/quantified-collection-instances.smt3` | Introduces its element, an integer, real or string that none of the sets contains, as these sorts are infinite and the sets of Logos are finite (`outside_extends`, `no_good_model_of_accept`). |
| `Congruence` | checked | `tip/UNSAT/STLCTerms.scala-3.tip` | A fact that holds in every model ([what is proved](proved.md#the-rules-that-hold-in-every-model)). |
| `Witness` | checked | `smtlib3/function-semantics/none-nullary-lambda-that-calls-a-captured-function.smt3` | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `Reflexivity` | checked | `smtlib3/bags/split-preserves-content.smt3` | Covered where the closure of the equality calls a function that `reflFns` shows reflexive ([what is proved](proved.md#the-rules-that-hold-in-every-model)). |
| `Symmetry` | checked | `smtlib3/bags/split-preserves-content.smt3` | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Transitivity` | checked | `tip/UNSAT/MergeSort2.scala-0.tip` | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Dispatched` | checked | `smtlib3/quantifiers/unification.smt3` | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `DispatchFailure` | checked | `smtlib3/simplifications/lambdas-with-partial-bodies-extensional.smt3` | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `SameLambda` | checked | `smtlib3/function-semantics/none-nullary-lambda-that-calls-a-captured-function.smt3` | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `LambdaEquality` | checked | `tip/UNSAT/Lambdas3.scala-0.tip` | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |

## Rules of the steps of the simplification

The names that the simplifier records its steps under, in `src/main/scala/inox`. 19 in all: 8 values, 11 closures.

| Name | State | Witness | Note |
| --- | --- | --- | --- |
| `expand` | values | `smtlib3/simplifications/ground-terms-that-evaluate.smt3` |  |
| `beta` | closures | `smtlib3/simplifications/functions-in-sets-and-fields-extensional.smt3` |  |
| `logic` | values | `smtlib3/simplifications/functions-in-sets-and-fields-extensional.smt3` | Also in the bodies of the lambdas of extensional equalities, where the step keeps the results both ways and the bodies have no calls, applications, quantifiers or closures (`LamBodies.lean`). |
| `unused` | closures | `smtlib3/simplifications/quantifiers-in-connectives-over-partial-bodies.smt3` | As a proposition: a quantifier, universal or existential, of a ground Boolean body holds or fails as the body does, over parameters whose types have values (`unusedCheck_refinesT`), and so does a universal one of a body that reads other variables only (`Steps/Drop.lean`). A universal quantifier that drops some of its parameters, of primitive or tuple types that have values, which its body doesn't read, is the quantifier over the others, and one of `true` is `true` (`Steps/DropPart.lean`). |
| `drop-variables` | closures | `smtlib3/simplifications/lifted-assumptions-dropped-variables-and-folded-terms.smt3` | A quantifier over parameters whose types have values (also floating-point numbers), of a body that doesn't read them, is its body (`Steps/Drop.lean`): the body is of literals, arithmetic, comparisons, connectives of Booleans, operations of sets, strings, bit-vectors, tuples and constructors, lets, calls and applications over other variables. A quantifier that drops some of its parameters only, all of primitive or tuple types, is the quantifier over the others (`Steps/DropPart.lean`). A body of any other form, lambdas and propositions included, is checked where no dropped parameter is free in it, as closures and propositions keep only the bindings of their free variables (`Drop.ftruth_off`). |
| `prenex` | closures | `smtlib3/simplifications/quantifiers-in-connectives-over-partial-bodies.smt3` | Under a quantifier or from a bare propositional connective (`prenexBare`), the universal quantifier of an operand of a conjunction, over parameters that have values, of the last operand of a disjunction and of the right-hand side of an implication is lifted into it, keeping identical parameter names (`renStep`) or renamed apart; the step lifts them one after the other, and makes the connectives of propositions that remain connectives of Booleans where their operands are of Boolean shape (`Steps/Prenex.lean`, over the lemma `qext` of `Steps/Quant.lean`). The lifted parameters are of primitive or tuple types, the outer ones after the first have values, the other operands, of any form, don't read the new names, and the body of the lifted quantifier is of Boolean shape, in the fragment that renaming covers (no binders), or a proposition of connectives over such operands and extensional equalities of lambdas, which may capture the lifted parameters and whose own parameters may be renamed (`Steps/RenameLam.lean`). |
| `merge` | closures | `smtlib3/simplifications/quantifiers-in-connectives-over-partial-bodies.smt3` | A quantifier over `x` and parameters `xr` of a quantifier over `qs` is the quantifier over `x`, `xr` and `qs`, where `xr` and `qs` are of primitive or tuple types, `xr` have values, the names are apart, and the body is of any form, as truth reads only the values of free variables, whatever order the environment binds them in (`Steps/Merge.lean`, over `qext`). |
| `matchers` | closures | none | A set of elements is their insertions in order in the empty set (`Steps/Matchers.lean`). A certificate prints a set of elements as these insertions, a map of pairs as its updates of the constant map and a bag of pairs as the unions of the empty bag with their singletons where no later key is equal (`bagUnions`), as the simplifier rewrites them, so such a step reads as the term it rewrites (`matchSame`). No certificate of the regression suite has the step: the parsers make set literals insertions before the recorded simplification, and the sets that evaluation makes are not simplified again; frontends that build sets, bags and maps of elements, such as Stainless, can record it. |
| `unfold` | closures | `tip/UNSAT/LambdaPointers-Issue115.tip` |  |
| `lift-assumptions` | closures | `smtlib3/simplifications/lifted-assumptions-dropped-variables-and-folded-terms.smt3` | The assumption of `p` on a quantifier, over parameters whose types have values, of a chain of assumptions `q1`, ..., `qn` on `b` is the assumption of `p` and of `q1`, `q1 => q2`, ..., `(q1 and ... and qn-1) => qn` on the quantifier of `b`, where the `qi` are of the fragment of `drop-variables` and don't read the parameters, or are of any form in which no parameter is free (`Steps/LiftAssumptions.lean`). A step that lifts the assumptions of quantifiers without an outer assumption, or deeper in the body, is not checked. |
| `select` | values | `smtlib3/simplifications/functions-in-sets-and-fields-extensional.smt3` | Also in the bodies of the lambdas of extensional equalities, where the step keeps the results both ways and the bodies have no calls, applications, quantifiers or closures (`LamBodies.lean`). |
| `rename` | closures | `tip/UNSAT/LambdaPointers-Issue115.tip` |  |
| `evaluate` | values | `smtlib3/simplifications/functions-in-sets-and-fields-extensional.smt3` | An extensional equality of two lambdas the same up to the names of their parameters, of integers or Booleans, whose bodies have integers or Booleans as values, is `true` (`LamBodies.lean`). |
| `bind` | values | `smtlib3/simplifications/selections-of-constructions-with-partial-fields.smt3` |  |
| `eta` | values | `smtlib3/simplifications/selections-of-constructions-with-partial-fields.smt3` |  |
| `arith` | values | `smtlib3/simplifications/functions-in-sets-and-fields-extensional.smt3` |  |
| `tuple` | values | `smtlib3/expressions/tuples.smt3` |  |
| `lift` | closures | `smtlib3/simplifications/lifted-assumptions-dropped-variables-and-folded-terms.smt3` | The application of an assumption on a caller is the assumption on its application (`Steps/Lift.lean`). |
| `fold` | closures | `smtlib3/simplifications/lifted-assumptions-dropped-variables-and-folded-terms.smt3` | An equality of literals of a primitive type is its value (`Steps/Fold.lean`). The identities of the arithmetic of bit-vectors (a sum or difference with `0`, a product with `1` or `0`, the negation of `0`) and of reals (a sum with `0`) are checked where the other operand has a normalized value: a variable that the facts type, a literal in range or, for bit-vectors, arithmetic (`Steps/FoldId.lean`). |

## Types of the semantics

Informational table computed from the Lean sources (not gated by `coverage.tsv`): all constructors of `Ty` in `proofs/semantics/Inox/Semantics.lean` across `Input.readSortTy` (with `fpSortTy`), `Source.kind`, and `Lowered.LK` (21 `LK` constructors in `Inox/Lowered/Kinds.lean`). 20 in all: 19 in `Input.readSortTy`, 10 in `Source.kind`, 15 with `Lowered.LK` (1 erased, 4 none).

| Type | `Input.readSortTy` | `Source.kind` | `Lowered.LK` | Note |
| --- | --- | --- | --- | --- |
| `IntegerType` | yes | `.int` | `.int` |  |
| `BooleanType` | yes | `.bool` | `.bool`, `.prim` | Also lowered at `.prim`. |
| `UnitType` | yes | none | `.unit` | Lowered to the empty tuple `()`. |
| `CharType` | yes | none | `.char` | Lowered to unsigned 16-bit bit-vectors. |
| `RealType` | yes | `.real` | `.real` |  |
| `StringType` | yes | `.str` | `.str`, `.prim` | Also lowered at `.prim`. |
| `BVType` | yes | `.bv` | `.bv`, `.sbv` | Signed function parameters/results may use `.sbv`. |
| `FPType` | yes | none | `.fp` | Lowered to unsigned bit-vectors of `e + s` bits. |
| `RoundingModeType` | yes | none | `.rm` | Lowered to unsigned 3-bit rounding-mode codes. |
| `TypeParameter` | yes | none | `.wrap` | Uninterpreted sorts wrap integers in a datatype. |
| `TupleType` | yes | `.tuple` | `.tuple` |  |
| `SetType` | yes | `.set` | `.set`, `.mset` | `.mset` relates sets up to membership order. |
| `BagType` | yes | none | none | Covered via the datatype encoding in `BagInput/`. |
| `MapType` | yes | `.map` | `.map`, `.mmap` | `.mmap` relates maps up to entry order. |
| `FunctionType` | yes | `.fn` | `.code`, `.fn` | `.code` for integer codes, `.fn` for closures. |
| `ADTType` | yes | `.data` | `.data` |  |
| `RefinementType` | yes | none | erased | Unwrapped to its base type in `ekOfTy`/`lowSetTy`; refinements are checked separately. |
| `PropType` | no | none | none | Propositional connectives are tracked on `Expr` (`Prop*`). |
| `PiType` | yes | none | none | Dependent function types have no lowered kind. |
| `SigmaType` | yes | none | none | Dependent tuple types have no lowered kind. |

## `Input.readPure` coverage

Informational table computed from `def readPure` in `proofs/lean/Inox/Input.lean`. 24 / 114 `Expr` constructors are accepted in refinement predicates (90 not accepted).

| Name | Accepted |
| --- | --- |
| `Assume` | yes |
| `Variable` | yes |
| `Application` | yes |
| `UninterpretedCall` | yes |
| `FunctionInvocation` | yes |
| `IfExpr` | yes |
| `IntegerLiteral` | yes |
| `BooleanLiteral` | yes |
| `IsConstructor` | yes |
| `ADTSelector` | yes |
| `Equals` | yes |
| `And` | yes |
| `Or` | yes |
| `Implies` | yes |
| `Not` | yes |
| `Plus` | yes |
| `Minus` | yes |
| `UMinus` | yes |
| `Times` | yes |
| `LessThan` | yes |
| `GreaterThan` | yes |
| `LessEquals` | yes |
| `GreaterEquals` | yes |
| `TupleSelect` | yes |

## `Lower.lower` executable coverage

Informational table computed from the top-level match arms of `def lower` in `proofs/lean/Inox/Lowered/Lower.lean`. 98 / 114 `Expr` constructors have an executable lowering arm (16 omitted below, falling through to `none`).

| Omitted `Expr` | Note |
| --- | --- |
| `Error` | Lowered to an unsatisfiable `Assume` in `Lowered/Relation.lean`, not in `Lower.lower`. |
| `FiniteBag` | Handled through the datatype encoding in `BagInput/`. |
| `BagAdd` | Handled through the datatype encoding in `BagInput/`. |
| `MultiplicityInBag` | Handled through the datatype encoding in `BagInput/`. |
| `BagIntersection` | Handled through the datatype encoding in `BagInput/`. |
| `BagUnion` | Handled through the datatype encoding in `BagInput/`. |
| `BagDifference` | Handled through the datatype encoding in `BagInput/`. |
| `PropAnd` | Lowered in `Joined/PropLink.lean`. |
| `PropOr` | Lowered in `Joined/PropLink.lean`. |
| `PropImplies` | Lowered in `Joined/PropLink.lean`. |
| `PropNot` | Lowered in `Joined/PropLink.lean`. |
| `PropEquals` | Lowered in `Joined/PropLink.lean`. |
| `PropIf` | Lowered in `Joined/PropLink.lean`. |
| `ExtEquals` | Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`. |
| `ExtElementOfSet` | Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`. |
| `ExtSubsetOf` | Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`. |

## Zero-trust `certify` arm summary

Informational summary computed from `proofs/lean/Inox/Certify/Check.lean` (`certify` / `certifyWhy`) and `tagCheckList` in `proofs/lean/Inox/Certify/Rules.lean`. 18 theorem arms (9 in `linkedWhy`, 1 in `bagsWhy`, 1 in `lamNeWhy`, 2 in `cycleLinkedWhy`, 5 in `inputWhy`) and 2 tag checks.

| Function | Condition | Verdict |
| --- | --- | --- |
| `linkedWhy` | `flags.all fun p => p.2` | the input has no solution |
| `linkedWhy` | `cx && js.get.all id` | the input has no solution, where its counterexamples are ones |
| `linkedWhy` | `cx && setAllJ rg zs flags js.get` | the input has no solution, where the members of its sets satisfy their refinements |
| `linkedWhy` | `flags.all fun p => setAt rg zs p.2 p.1` | the input has no solution, where the members of its sets satisfy their refinements |
| `linkedWhy` | `cx && !nzs.isEmpty && setNAllJ rg nzs flags js.get` | the input has no solution, where the members of its nested sets satisfy their refinements |
| `linkedWhy` | `!nzs.isEmpty && flags.all fun p => setNAt rg nzs p.2 p.1` | the input has no solution, where the members of its nested sets satisfy their refinements |
| `linkedWhy` | `rulesICheck R rg L` | the input has no solution, where the rules hold in the intended model |
| `linkedWhy` | `rulesITCheck R rg L` | the input has no solution, where the typed rules hold in the intended model |
| `linkedWhy` | `rulesITSetCheck R rg L` | the input has no solution, where the typed rules hold in the intended model and the members of its sets satisfy their refinements |
| `bagsWhy` | `Inox.BagInput.check certificate R0 Re && reachedCheckU r (L.refinements Re) (resultRefsOf Re r L) L.fnT.isEmpty (appRefsOf Re r L) [] [] (witFlag Re r L) && plainCheck r && linkCheck Re r L && typedCheck Re r L && Re.funTysOk && fnTCheck Re r L` | the input has no solution, through the encoding of its bags |
| `lamNeWhy` | `r.trusted.isEmpty && r.check && sourceCheck r && Inox.LamInput.lamNeCheck R r` | the input has no solution: its two lambdas don't differ |
| `cycleLinkedWhy` | `cycleSyntaxCheck R rg L` | the input has no solution, through syntactic cycle-block certification |
| `cycleLinkedWhy` | `cycleSemCheck R rg L` | the input has no solution, through semantic cycle-block certification |
| `inputWhy` | `R.isFalse` | the input has no solution: a constraint simplifies to false |
| `inputWhy` | `Inox.LamInput.lamAppCheck R` | the input has no solution: its lambda doesn't give the value of its application |
| `inputWhy` | `Inox.LamInput.lamExtCheck R` | the input has no solution: the bodies of its lambdas decide their extensional equality against it |
| `inputWhy` | `Inox.LamInput.lamSetMemCheck R` | the input has no solution: the bodies of its lambdas decide the membership of one in a set of the others against it |
| `inputWhy` | `Inox.LamInput.lamCloCheck R` | the input has no solution: the outcomes of its functions decide their comparison against it |

### `tagCheckList`

| Tag | Check | Soundness theorem |
| --- | --- | --- |
| `some ("root", "no-failure")` | `noFailCheck` | `holds_noFailCheck` |
| `none` | `callNoFailCheck` | `holds_callNoFailCheck` |
