/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.{OrderedMap, OrderedSet}

/** Selects the cases Vik 0.1.0 can decide within the integration suite's work limits.
  * The suite keeps running these cases on its reference solver.
  */
private object VikIntegrationTests {
  private val excluded = OrderedMap(
    "BagSuite" -> OrderedSet(
      "finite-model-finding-3", // Exhausts the work budget without lucky models and is slow with them.
      "split-preserves-content",
    ),
    "FunctionSemanticsSuite" -> OrderedSet(
      "extensional-equal-closures-with-failing-operations",
      "extensional-functions-differ-where-one-fails-or-diverges",
      "extensional-functions-differ-where-only-one-fails",
      "extensional-functions-fail-where-their-calls-fail",
      "extensional-functions-into-functions-into-a-single-value",
      "extensional-lambdas-in-sets",
      "extensional-lambdas-on-functions-and-abstract-values",
      "extensional-lambdas-with-captures-in-sets",
      "extensional-many-pairwise-distinct-functions",
      "extensional-membership-in-a-set-of-functions",
      "none-functions-applied-to-functions-returning-datatypes",
    ),
    "FunctionWitnessSuite" -> OrderedSet(
      "functions applied to a function and a lambda",
      "functions applied to functions that differ where one fails",
      "functions applied to functions returning datatypes without function equality",
      "intensional counterexample over a recursive type with function fields",
      "many pairwise distinct functions",
      "sets, bags and maps with function keys are rejected without function equality",
    ),
    "InductiveUnrollingSuite" -> OrderedSet("sort-preserves-content-1", "sort-preserves-content-2"),
    "PartialOperationsSuite" -> OrderedSet(
      "division-by-zero-is-infeasible",
      "division-by-zero-under-assume-checked",
      "failing-lambdas-fail-when-applied",
      "quantifiers-with-failing-instances", // Vik returns Unknown for a satisfiable query.
      "real-division-by-zero-is-infeasible",
    ),
    "QuantifiersSuite" -> OrderedSet(
      "matchers-of-callees",
      "negated-conjunction-quantifier",
      "quantified-collection-instances",
      "quantified-set-reads",
    ),
    "SetBagMapSuite" -> OrderedSet(
      "bags-with-empty-base-type-are-empty",
      "non-empty-set",
      "non-empty-set-with-refinement",
      "sets-with-empty-base-type-are-empty",
    ),
    "SimpleUnrollingSuite" -> OrderedSet("size-negative", "simple configuration is sound with quantifiers"),
    "SimplificationScriptSuite" -> OrderedSet(
      "arithmetic-over-partial-operands",
      "lets-and-assumptions-around-partial-terms",
      "quantifiers-in-connectives-over-partial-bodies",
      "quantifiers-out-of-connectives",
      "quantifiers-over-bodies-with-lambdas", // Vik returns Unknown for an unsatisfiable query.
      "selections-of-constructions-with-partial-fields",
    ),
    "TipTestSuite" -> OrderedSet(
      "SAT - BinarySearchTreeQuant.scala-2.tip",
      "SAT - ForallAssoc.scala-0.tip",
      "SAT - Lang.scala-0.tip",
      "SAT - Sorted.scala-0.tip",
      "UNSAT - AbstractRefinementMap.scala-0.tip",
      "UNSAT - AbstractRefinementMap.scala-1.tip",
      "UNSAT - BinarySearchTreeQuant2.scala-0.tip",
      "UNSAT - BinarySearchTreeQuant2.scala-1.tip",
      "UNSAT - Instantiation.scala-0.tip",
      "UNSAT - LetsInForall.tip",
      "UNSAT - MergeSort2.scala-0.tip",
      "UNSAT - MergeSort2.scala-1.tip",
      "UNSAT - QuickSortFilter.scala-1.tip",
      "UNSAT - Weird.scala-0.tip",
    ),
    "TypeUnrollingSuite" -> OrderedSet(
      "domain-bag-with-refined-elements",
      "domain-map-with-refined-values",
      "domain-set-with-refined-elements",
      "empty-function-codomains",
      "empty-types",
      "pi-equal-to-a-lambda-outside-of-it",
      "pi-in-tuples-and-maps",
      "reads-at-the-keys-of-built-collections",
      "reads-of-collections-with-dependent-elements",
      "reads-of-contract-results",
      "reads-of-free-collections",
      "reads-of-nested-collections",
    ),
    "UnrollingSolverSuite" -> OrderedSet(
      "argument-less lambdas that fail",
      "argument-less lambdas that fail under assume-checked",
      "lucky models whose validation times out leave the counterexample to the search",
      "models of quantifiers over function calls aren't trusted",
      "models of quantifiers over lambdas aren't trusted",
      // The Vik model can fail to evaluate f(2).
      "quantifiers with matchers under conditions go through the finite range check",
      "scopes survive quantifier promotion and set declarations",
    ),
  )

  def includes(suite: String, name: String, options: Options): Boolean =
    !excluded.get(suite).exists(_(name)) && ((suite, name) match {
      case ("MapMergeSuite", _) => false
      // The finite-model-finding cases are much slower without lucky models.
      case ("BagSuite", "finite-model-finding-1" | "finite-model-finding-2" | "split2-doesnt-preserve-content") =>
        options.findOptionOrDefault(optFeelingLucky)
      case ("SetBagMapSuite", "non-empty-bag" | "non-empty-bag-with-refinement") =>
        options.findOptionOrDefault(optFeelingLucky)
      case ("TipTestSuite", "SAT - BraunTree.scala-1.tip") =>
        options.findOptionOrDefault(optAssumeChecked)
      case ("TipTestSuite", _) => name.startsWith("SAT - ") || name.startsWith("UNSAT - ")
      case ("TypeUnrollingSuite", _) => !name.startsWith("known issue: ")
      case _ => true
    })
}
