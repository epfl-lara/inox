/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import org.scalatest.funsuite.AnyFunSuite

import smtlib.{optZ3Rlimit, optCVC4Rlimit, optCVC5Rlimit}
import unrolling.{LuckyWork, optUnrollBound}

class LuckyWorkSuite extends AnyFunSuite {

  private def options(opts: OptionValue[?]*): Options = Options(opts)

  test("the solvers are resource limited when each selected solver has a limit") {
    assert(resourceLimited(options(optSelectedSolvers(Set("smt-z3")), optZ3Rlimit(10))))
    assert(resourceLimited(options(optSelectedSolvers(Set("nativez3")), optZ3Rlimit(10))))
    assert(resourceLimited(options(optSelectedSolvers(Set("smt-cvc4")), optCVC4Rlimit(1))))
    assert(resourceLimited(options(optSelectedSolvers(Set("smt-cvc5")), optCVC5Rlimit(1))))
    assert(resourceLimited(options(optSelectedSolvers(Set("smt-z3", "smt-cvc4")), optZ3Rlimit(10), optCVC4Rlimit(1))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("smt-z3")))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("smt-z3")), optZ3Rlimit(0))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("smt-cvc5")), optZ3Rlimit(10))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("smt-cvc4")), optCVC5Rlimit(1))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("smt-z3", "smt-cvc5")), optZ3Rlimit(10))))
    assert(!resourceLimited(options(optSelectedSolvers(Set("princess")), optZ3Rlimit(10), optCVC5Rlimit(1))))
  }

  test("the lucky work scales the limits of the validation, which replace those of the solvers") {
    val base = options(optZ3Rlimit(100), optCVC4Rlimit(100), optUnrollBound(50))
    val opts = base ++ LuckyWork.limits(base, 2.0)
    assert(opts.findOptionOrDefault(evaluators.optMaxCalls) == 100000)
    assert(opts.findOptionOrDefault(optZ3Rlimit) == 10)
    assert(opts.findOptionOrDefault(optCVC4Rlimit) == 2)
    assert(opts.findOptionOrDefault(optUnrollBound) == 16)
    // The solver that has no limit keeps none
    assert(opts.findOptionOrDefault(optCVC5Rlimit) == 0)
    // The smallest work still allows some
    val least = Options(LuckyWork.limits(options(optZ3Rlimit(100)), 0.0))
    assert(least.findOptionOrDefault(evaluators.optMaxCalls) == 1)
    assert(least.findOptionOrDefault(optZ3Rlimit) == 0.001)
    // Fractions of the work scale the limits without rounding
    val half = Options(LuckyWork.limits(options(optCVC4Rlimit(100)), 0.5))
    assert(half.findOptionOrDefault(optCVC4Rlimit) == 0.5)
  }
}
