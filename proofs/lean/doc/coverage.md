# What the checker covers of what Inox can emit

Written by [`coverage.py`](../coverage.py) from the sources and from
[`coverage.tsv`](../coverage.tsv), which CI checks against each other: an expression,
a kind of rule or a rule of a step that Inox has and that this page doesn't list
fails the build. A state says that the checker has a case for the entry, not that
every use of it is covered.

## Expressions of the semantics

The constructors of `Expr` in `proofs/semantics/Inox/Semantics.lean`. 113 in all: 65 lowered, 48 none.

| Name | State | Note |
| --- | --- | --- |
| `Assume` | lowered |  |
| `Variable` | lowered |  |
| `Let` | lowered |  |
| `Application` | lowered | Under the conditions on function values of [the input and the encoders](input.md#function-values). |
| `Lambda` | lowered | Under the conditions on function values of [the input and the encoders](input.md#function-values). |
| `Forall` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `UninterpretedCall` | lowered |  |
| `Error` | lowered | Lowered to an assumption that never holds. |
| `FunctionInvocation` | lowered |  |
| `IfExpr` | lowered |  |
| `CharLiteral` | lowered |  |
| `BVLiteral` | lowered |  |
| `IntegerLiteral` | lowered |  |
| `FractionLiteral` | lowered |  |
| `FPLiteral` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `BooleanLiteral` | lowered |  |
| `StringLiteral` | lowered |  |
| `UnitLiteral` | lowered | Through the variables of the unit type (`LK.unit`); the functions of `Unit` are outside the fragment of the bridge. |
| `RoundNearestTiesToEven` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `RoundNearestTiesToAway` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `RoundTowardPositive` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `RoundTowardNegative` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `RoundTowardZero` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `ADT` | lowered |  |
| `IsConstructor` | lowered |  |
| `ADTSelector` | lowered |  |
| `Equals` | lowered |  |
| `And` | lowered |  |
| `Or` | lowered |  |
| `Implies` | lowered |  |
| `Not` | lowered |  |
| `StringConcat` | lowered |  |
| `SubString` | lowered |  |
| `StringLength` | lowered |  |
| `Plus` | lowered |  |
| `Minus` | lowered |  |
| `UMinus` | lowered |  |
| `Times` | lowered |  |
| `Division` | lowered |  |
| `Remainder` | lowered |  |
| `Modulo` | lowered |  |
| `LessThan` | lowered |  |
| `GreaterThan` | lowered |  |
| `LessEquals` | lowered |  |
| `GreaterEquals` | lowered |  |
| `BVNot` | lowered |  |
| `BVAnd` | lowered |  |
| `BVOr` | lowered |  |
| `BVXor` | lowered |  |
| `BVShiftLeft` | lowered |  |
| `BVAShiftRight` | lowered |  |
| `BVLShiftRight` | lowered |  |
| `BVNarrowingCast` | lowered |  |
| `BVWideningCast` | lowered |  |
| `BVUnsignedToSigned` | lowered |  |
| `BVSignedToUnsigned` | lowered |  |
| `BVToInt` | lowered |  |
| `IntToBV` | lowered |  |
| `FPEquals` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPAdd` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPSub` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPUMinus` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPFMA` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPMul` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPDiv` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPAbs` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPMax` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPMin` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPRound` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `Sqrt` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPCast` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPFromBinary` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPToBV` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPToReal` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPLessThan` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPGreaterThan` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPLessEquals` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPGreaterEquals` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsZero` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsInfinite` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsNaN` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsNegative` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsPositive` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsNormal` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `FPIsSubnormal` | none | Floating-point numbers are not lowered: Logos doesn't read them, and cvc5 gives its steps about them as trusted ones. |
| `Tuple` | lowered |  |
| `TupleSelect` | lowered |  |
| `FiniteSet` | lowered |  |
| `SetAdd` | lowered |  |
| `ElementOfSet` | lowered |  |
| `SubsetOf` | lowered |  |
| `SetIntersection` | lowered |  |
| `SetUnion` | lowered |  |
| `SetDifference` | lowered |  |
| `FiniteBag` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagAdd` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `MultiplicityInBag` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagIntersection` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagUnion` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `BagDifference` | none | Bags are not lowered as they are: the inputs with bags are covered through the datatype that their encoder makes of them ([`BagInput/`](../Inox/BagInput/Sound.lean)). |
| `FiniteMap` | lowered | The constant maps of primitive keys and values (`Lowers.constMap`). |
| `MapApply` | lowered |  |
| `MapUpdated` | lowered |  |
| `MapMerge` | lowered |  |
| `PropAnd` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropOr` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropImplies` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropNot` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropEquals` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropIf` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `PropAssume` | none | Of the propositional semantics: nothing in the checker reads it yet. |
| `BoolForall` | lowered | The quantifiers that are false, and those that hold where their checks pass. |
| `ExtEquals` | none | Of the propositional semantics: nothing in the checker reads it yet. |

## Kinds of rules

The cases of `Rule` in `src/main/scala/inox/solvers/unrolling/RuleKernel.scala`. 19 in all: 19 checked.

| Name | State | Note |
| --- | --- | --- |
| `Define` | checked | Introduces its literal (`no_good_model_of_accept`). |
| `Enables` | checked | The `Enables` rules of a target together introduce it (`no_good_model_of_accept`). A cycle through several definitions is refused. |
| `Hypothesis` | checked | Introduces its literal (`no_good_model_of_accept`). |
| `Unfold` | checked | A fact: proved for the bodies of functions of the fragment (`unfoldB`); otherwise the check of each certificate covers it, or it is trusted. |
| `Instance` | checked | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Root` | checked | Introduces its literal (`no_good_model_of_accept`). |
| `Typed` | checked | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Holds` | checked | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Unreachable` | checked | A fact: the check of each certificate covers it, or it is trusted. No theorem for the kind. |
| `Decreases` | checked | A fact that holds in every model once the symbols that the unrolling leaves open are fresh ([what is proved](proved.md#the-rules-that-hold-in-every-model)). |
| `Congruence` | checked | A fact that holds in every model ([what is proved](proved.md#the-rules-that-hold-in-every-model)). |
| `Witness` | checked | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `Reflexivity` | checked | A fact that holds in the models where the declared equalities are reflexive ([what is proved](proved.md#the-rules-that-hold-in-every-model)). |
| `Symmetry` | checked | A fact that the check of each certificate would have to cover; none occurs in the corpus. |
| `Transitivity` | checked | A fact that the check of each certificate would have to cover; none occurs in the corpus. |
| `Dispatched` | checked | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `DispatchFailure` | checked | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `SameLambda` | checked | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |
| `LambdaEquality` | checked | A fact about function values: covered under the conditions of [function values](input.md#function-values), or trusted. No theorem for the kind. |

## Rules of the steps of the simplification

The names that the simplifier records its steps under, in `src/main/scala/inox`. 19 in all: 9 values, 3 closures, 7 none.

| Name | State | Note |
| --- | --- | --- |
| `expand` | values |  |
| `beta` | closures |  |
| `logic` | values |  |
| `unused` | values |  |
| `drop-variables` | none | No check: a certificate with such a step trusts its lowering. |
| `prenex` | none | No check: a certificate with such a step trusts its lowering. |
| `merge` | none | No check: a certificate with such a step trusts its lowering. |
| `matchers` | none | No check: a certificate with such a step trusts its lowering. |
| `unfold` | closures |  |
| `lift-assumptions` | none | No check: a certificate with such a step trusts its lowering. |
| `select` | values |  |
| `rename` | closures |  |
| `evaluate` | values |  |
| `bind` | values |  |
| `eta` | values |  |
| `arith` | values |  |
| `tuple` | values |  |
| `lift` | none | No check: a certificate with such a step trusts its lowering. |
| `fold` | none | No check: a certificate with such a step trusts its lowering. |
