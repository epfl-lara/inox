/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import org.scalatest.funsuite.AnyFunSuite

import scala.concurrent.duration._

/** Checks that the solvers that have a resource limit (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`) record what
  * each of their checks spent (`resourceUsage`), in the units of that limit, and the unrollings that
  * each check needed (`--unroll-bound`).
  */
class ResourceUsageSuite extends AnyFunSuite {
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

  private val program = InoxProgram(NoSymbols.withFunctions(Seq(f)))
  private given Symbols = program.symbols

  private val x = Variable.fresh("x", IntegerType())

  // Thirteen pigeons in twelve holes, each in a different hole: unsatisfiable, but the solvers only
  // find so by trying the ways to place them, so they run until they are stopped by their resource
  // limit or a timeout. (cvc4 gives up at once on nonlinear arithmetic, such as Fermat's last theorem.)
  private val hard = {
    val pigeons = (0 to 12).map(i => Variable.fresh(s"p$i", IntegerType()))
    andJoin(pigeons.map(p => E(BigInt(1)) <= p && p <= E(BigInt(12))) ++
      (for (Seq(p, q) <- pigeons.combinations(2)) yield Not(p === q)))
  }

  private case class SmtSolver(name: String, available: () => Boolean, rlimit: smtlib.RlimitOptionDef)

  /** A resource limit, in millions of units, that the hard query exhausts quickly. A tenth of a
    * million, as a million units of cvc4 or cvc5 can take over a minute on a loaded CI runner.
    */
  private val limit = 0.1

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

  private def fOf(e: Expr): Expr = FunctionInvocation(fID, Seq(), Seq(e))

  // Holds by induction only, so unrolling never proves it: f(x) == 0 for every x
  private val needsInduction = Not(fOf(x) === E(BigInt(0)))

  /** Runs `body` on a fresh solver. The timeout keeps a failing test from hanging. */
  private def withSolver[T](solver: String, options: OptionValue[?]*)(body: Solver { val program: InoxProgram } => T): T = {
    val ctx = TestContext(Options(optSelectedSolvers(Set(solver)) +: options))
    val factory = program.getSolver(ctx).withTimeout(60.seconds)
    val s = factory.getNewSolver()
    try body(s) finally factory.reclaim(s)
  }

  for (solver <- smtSolvers) {
    test(s"${solver.name}: nothing is recorded before the first check") {
      requireSolver(solver.name, solver.available())
      withSolver(solver.name) { s =>
        s.assertCnstr(x > E(BigInt(0)))
        assert(s.resourceUsage == ResourceUsage.empty)
        assert(s.resourceUsage.usage.isEmpty)
      }
    }

    test(s"${solver.name}: each check records what it spent") {
      requireSolver(solver.name, solver.available())
      withSolver(solver.name) { s =>
        s.assertCnstr(x > E(BigInt(0)))
        assert(s.check(Simple) == Sat)
        val first = s.resourceUsage.perCheck
        assert(first.nonEmpty && first.forall(_ >= 0) && first.sum > 0)

        s.assertCnstr(x + x === E(BigInt(14)))
        assert(s.check(Simple) == Sat)
        val both = s.resourceUsage.perCheck
        assert(both.size > first.size && both.startsWith(first))
        assert(both.forall(_ >= 0) && both.drop(first.size).sum > 0)
        assert(s.resourceUsage.usage.contains(both.max))
      }
    }

    test(s"${solver.name}: each check records its unrollings") {
      requireSolver(solver.name, solver.available())
      withSolver(solver.name) { s =>
        s.assertCnstr(x > E(BigInt(0)))
        assert(s.check(Simple) == Sat)
        assert(s.resourceUsage.unrollingsPerCheck == Seq(0))

        // f(3) is only defined after a few unrollings
        s.assertCnstr(x === E(BigInt(3)) && fOf(x) === E(BigInt(0)))
        assert(s.check(Simple) == Sat)
        val Seq(none, some) = s.resourceUsage.unrollingsPerCheck: @unchecked
        assert(none == 0 && some > 0)
        assert(s.resourceUsage.unrollings.contains(some))
      }
    }

    test(s"${solver.name}: a check stopped by the unroll bound performed that many unrollings") {
      requireSolver(solver.name, solver.available())
      withSolver(solver.name, unrolling.optUnrollBound(5)) { s =>
        s.assertCnstr(needsInduction)
        assert(s.check(Simple) == Unknown)
        assert(s.unrollBoundReached)
        assert(s.resourceUsage.unrollingsPerCheck == Seq(5))
      }
    }

    test(s"${solver.name}: a check stopped by the resource limit spent that limit") {
      requireSolver(solver.name, solver.available())
      withSolver(solver.name, solver.rlimit(limit)) { s =>
        s.assertCnstr(hard)
        assert(s.check(Simple) == Unknown)
        assert(s.resourceLimitReached)
        val spent = s.resourceUsage.usage.get
        // cvc5 only notices that it is over its limit after a few more units
        val units = (limit * 1000000).toLong
        assert(spent >= units && spent <= units + units / 10)
      }
    }
  }

  test("no-inc:smt-z3: the solvers of all the checks are counted, although they were freed") {
    requireSolver("smt-z3", SolverFactory.hasZ3)
    withSolver("no-inc:smt-z3") { s =>
      s.assertCnstr(x > E(BigInt(0)))
      assert(s.check(Simple) == Sat)
      val first = s.resourceUsage.perCheck
      assert(first.nonEmpty)
      assert(s.check(Simple) == Sat)
      assert(s.resourceUsage.perCheck.size == 2 * first.size)
      assert(s.resourceUsage.unrollingsPerCheck == Seq(0, 0))
    }
  }

  test("a portfolio reports the resources of the solver that answered, if any") {
    requireSolver("smt-z3", SolverFactory.hasZ3)
    requireSolver("smt-cvc5", SolverFactory.hasCVC5)
    val solvers = optSelectedSolvers(Set("smt-z3", "smt-cvc5"))
    val factory = program.getSolver(TestContext(Options(Seq(solvers)))).withTimeout(60.seconds)
    val s = factory.getNewSolver()
    try {
      s.assertCnstr(x > E(BigInt(0)))
      assert(s.check(Simple) == Sat)
      assert(s.resourceUsage.perCheck.nonEmpty)
    } finally factory.reclaim(s)

    val limited = Options(Seq(solvers, smtlib.optZ3Rlimit(limit), smtlib.optCVC5Rlimit(limit)))
    val limitedFactory = program.getSolver(TestContext(limited)).withTimeout(60.seconds)
    val t = limitedFactory.getNewSolver()
    try {
      t.assertCnstr(hard)
      assert(t.check(Simple) == Unknown)
      assert(t.resourceUsage == ResourceUsage.empty)
    } finally limitedFactory.reclaim(t)
  }
}
