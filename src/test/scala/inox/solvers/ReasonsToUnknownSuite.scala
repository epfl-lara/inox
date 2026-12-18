/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import org.scalatest.funsuite.AnyFunSuite

import scala.concurrent.duration._

/** Checks why solvers answer `Unknown`: that `resourceLimitReached` is set exactly when the
  * resource limit (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`) was exhausted, and `unrollBoundReached` exactly
  * when unrolling reached `--unroll-bound`.
  */
class ReasonsToUnknownSuite extends AnyFunSuite {
  import inox.trees.{given, _}
  import inox.trees.dsl.{given, _}
  import SolverResponses._

  // f(n) = if (n <= 0) 0 else f(n - 1)
  private val fID = FreshIdentifier("f")
  private val f = mkFunDef(fID)() { _ => (
    Seq("n" :: IntegerType()), IntegerType(), { case Seq(n) =>
      if_ (n <= E(BigInt(0))) { E(BigInt(0)) } else_ { FunctionInvocation(fID, Seq(), Seq(n - E(BigInt(1)))) }
    })
  }

  private val symbols = NoSymbols.withFunctions(Seq(f))
  private val program = InoxProgram(symbols)
  private given Symbols = symbols

  private val x = Variable.fresh("x", IntegerType())

  // Thirteen pigeons in twelve holes, each in a different hole: unsatisfiable, but the solvers only
  // find so by trying the ways to place them, so they run until they are stopped by their resource
  // limit or a timeout. (cvc4 gives up at once on nonlinear arithmetic, such as Fermat's last theorem.)
  private val hard = {
    val pigeons = (0 to 12).map(i => Variable.fresh(s"p$i", IntegerType()))
    andJoin(pigeons.map(p => E(BigInt(1)) <= p && p <= E(BigInt(12))) ++
      (for (Seq(p, q) <- pigeons.combinations(2)) yield Not(p === q)))
  }

  // Holds by induction only, so unrolling never proves it: f(x) == 0 for every x
  private val needsInduction = Not(FunctionInvocation(fID, Seq(), Seq(x)) === E(BigInt(0)))

  private case class SmtSolver(name: String, available: () => Boolean, rlimit: smtlib.RlimitOptionDef)

  /** A resource limit, in millions of units, that the hard query exhausts quickly. A tenth of a
    * million, as a million units of cvc4 or cvc5 can take over a minute on a loaded CI runner.
    */
  private val limit = 0.1

  /** Cancels the test when the solver isn't available, or fails it when the solver is required
    * (see [[SolverTestSuite.requiredSolvers]]).
    */
  private def requireSolver(name: String, available: Boolean): Unit =
    if (SolverTestSuite.requiredSolvers(name)) assert(available, s"Solver $name is required but isn't available")
    else assume(available, s"$name is not available")

  private val smtSolvers = Seq(
    SmtSolver("smt-z3", () => SolverFactory.hasZ3, smtlib.optZ3Rlimit),
    SmtSolver("nativez3", () => SolverFactory.hasNativeZ3, smtlib.optZ3Rlimit),
    SmtSolver("unrollz3", () => SolverFactory.hasNativeZ3, smtlib.optZ3Rlimit),
    SmtSolver("smt-cvc4", () => SolverFactory.hasCVC4, smtlib.optCVC4Rlimit),
    SmtSolver("smt-cvc5", () => SolverFactory.hasCVC5, smtlib.optCVC5Rlimit)
  )

  /** Checks `expr` with a fresh solver and returns the response with the solver's flags
    * (resourceLimitReached, unrollBoundReached). The timeout keeps a failing test from hanging. */
  private def check(solver: String, options: Seq[OptionValue[?]], expr: Expr, timeout: Duration = 60.seconds)
    : (SolverResponse[program.Model, Set[Expr]], Boolean, Boolean) = {
    val ctx = TestContext(Options(optSelectedSolvers(Set(solver)) +: options))
    val factory = program.getSolver(ctx).withTimeout(timeout)
    val s = factory.getNewSolver()
    try {
      s.assertCnstr(expr)
      val res = s.check(Simple)
      (res, s.resourceLimitReached, s.unrollBoundReached)
    } finally factory.reclaim(s)
  }

  for (solver <- smtSolvers) {
    test(s"${solver.name}: exhausting the resource limit is reported") {
      requireSolver(solver.name, solver.available())
      val (res, resourceOut, boundHit) = check(solver.name, Seq(solver.rlimit(limit)), hard)
      assert(res == Unknown)
      assert(resourceOut)
      assert(!boundHit)
    }

    test(s"${solver.name}: answers within the resource limit aren't resource-outs") {
      requireSolver(solver.name, solver.available())
      val (unsat, unsatOut, _) = check(solver.name, Seq(solver.rlimit(limit)), x > E(BigInt(0)) && x < E(BigInt(0)))
      assert(unsat == Unsat)
      assert(!unsatOut)

      val (sat, satOut, _) = check(solver.name, Seq(solver.rlimit(limit)), x > E(BigInt(0)))
      assert(sat == Sat)
      assert(!satOut)
    }

    test(s"${solver.name}: the reason describes the last check only") {
      requireSolver(solver.name, solver.available())
      val ctx = TestContext(Options(Seq(optSelectedSolvers(Set(solver.name)), solver.rlimit(limit))))
      val factory = program.getSolver(ctx).withTimeout(60.seconds)
      val s = factory.getNewSolver()
      try {
        s.push()
        s.assertCnstr(hard)
        assert(s.check(Simple) == Unknown)
        assert(s.resourceLimitReached)
        s.pop()

        s.assertCnstr(x > E(BigInt(0)))
        if (solver.name == "smt-cvc4") {
          // cvc4 checks nothing more once it ran out of resources, until it is reset
          assert(s.check(Simple) == Unknown)
          assert(s.resourceLimitReached)
          s.reset()
          s.assertCnstr(x > E(BigInt(0)))
        }
        assert(s.check(Simple) == Sat)
        assert(!s.resourceLimitReached)
      } finally factory.reclaim(s)
    }

    test(s"${solver.name}: a timeout isn't a resource-out, even with a resource limit") {
      requireSolver(solver.name, solver.available())
      // The limit is far beyond what the solver can spend within the timeout
      val (res, resourceOut, _) = check(solver.name, Seq(solver.rlimit(4000)), hard, timeout = 1.second)
      assert(res == Unknown)
      assert(!resourceOut)
    }

    test(s"${solver.name}: reaching the unroll bound is reported") {
      requireSolver(solver.name, solver.available())
      val (res, resourceOut, boundHit) = check(solver.name, Seq(unrolling.optUnrollBound(2)), needsInduction)
      assert(res == Unknown)
      assert(boundHit)
      assert(!resourceOut)
    }
  }

  for (name <- Seq("princess", "smt-princess", "smt-vik", "vik")) {
    test(s"$name reaches the unroll bound") {
      requireSolver(name, if (name.endsWith("vik")) NativeImageFlags.WITH_VIK else NativeImageFlags.WITH_PRINCESS)
      val (res, resourceOut, boundHit) = check(name, Seq(unrolling.optUnrollBound(2)), needsInduction)
      assert(res == Unknown)
      assert(boundHit)
      assert(!resourceOut)
    }
  }

  for (name <- Seq("smt-vik", "vik")) {
    test(s"$name: resource exhaustion is reported and a reset clears it") {
      requireSolver(name, NativeImageFlags.WITH_VIK)
      val ctx = TestContext(Options(Seq(optSelectedSolvers(Set(name)), smtlib.optVikRlimit(limit))))
      val factory = program.getSolver(ctx).withTimeout(60.seconds)
      val solver = factory.getNewSolver()
      try {
        solver.assertCnstr(hard)
        assert(solver.check(Simple) == Unknown)
        assert(solver.resourceLimitReached)
        if (name == "vik") assert(solver.resourceUsage.usage.exists(_ > (limit * 1e6).round))

        solver.reset()
        solver.assertCnstr(x > E(BigInt(0)))
        assert(solver.check(Simple) == Sat)
        assert(!solver.resourceLimitReached)

        solver.reset()
        solver.assertCnstr(hard)
        assert(solver.check(Simple) == Unknown)
        assert(solver.resourceLimitReached)
      } finally factory.reclaim(solver)
    }
  }

  test("no flag is set when the unroll bound isn't reached") {
    requireSolver("smt-z3", SolverFactory.hasZ3)
    // f(0) == 0 needs a single unfolding
    val (res, resourceOut, boundHit) =
      check("smt-z3", Seq(unrolling.optUnrollBound(2)), Not(FunctionInvocation(fID, Seq(), Seq(E(BigInt(0)))) === E(BigInt(0))))
    assert(res == Unsat)
    assert(!boundHit)
    assert(!resourceOut)
  }
}
