/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package smtlib

import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.Files

/** The SMT-LIB answer cache: a run that sends the queries of a previous run gets their answers
  * from the cache, and the same results. */
class SMTCacheSuite extends AnyFunSuite {
  import inox.trees._
  import inox.trees.dsl._
  import SolverResponses._

  private val x = Variable.fresh("x", IntegerType())
  private val y = Variable.fresh("y", IntegerType())

  // a recursive function, so that the solvers unroll it over several checks
  private val sumId = FreshIdentifier("sum")
  private val sum = mkFunDef(sumId)() { _ =>
    (Seq("n" :: IntegerType()), IntegerType(), { case Seq(n) =>
      if_ (n <= E(BigInt(0))) { E(BigInt(0)) } else_ { n + E(sumId)(n - E(BigInt(1))) }
    })
  }
  private val program = InoxProgram(NoSymbols.withFunctions(Seq(sum)))

  private def available(solver: String): Boolean = SMTCache.solverVersion(solver).isDefined

  private def freshDir(): java.io.File = Files.createTempDirectory("inox-smt-cache").toFile

  // what a few queries answer, with the given solver and cache directory
  private def results(solver: String, dir: java.io.File): Seq[String] = {
    val ctx = TestContext(Options(Seq(optSMTCache(dir.getPath))))
    val factory = SolverFactory(solver, program, ctx)
    def query(constraints: Expr*): String = {
      val s = factory.getNewSolver()
      try {
        constraints.foreach(s.assertCnstr)
        s.check(Model) match {
          case SatWithModel(model) => "sat " + Seq(x, y).flatMap(v => model.vars.get(v.toVal)).mkString(" ")
          case res => res.toString
        }
      } finally factory.reclaim(s)
    }
    Seq(
      query(Equals(x, IntegerLiteral(3)), Equals(y, Plus(x, IntegerLiteral(4)))),
      query(Equals(E(sumId)(x), IntegerLiteral(10))),
      query(Equals(E(sumId)(x), IntegerLiteral(11)), x <= E(BigInt(6))),
      query(GreaterThan(x, y), GreaterThan(y, x)),
    )
  }

  for (solver <- Seq("smt-z3", "smt-cvc5", "smt-cvc4", "smt-bitwuzla")) {
    val executable = solver.stripPrefix("smt-")

    test(s"A second run of the same queries with $solver gets all its answers from the cache") {
      if (!available(executable)) cancel(s"$executable isn't available")
      // bitwuzla has no integers
      if (executable == "bitwuzla") cancel("the queries use integers")
      val dir = freshDir()
      val first = results(solver, dir)
      val cache = SMTCache(dir)
      assert(cache.hits == 0 && cache.stored > 0)
      assert(first.contains("sat 3 7"))

      // the cache of another directory with the files of the first run, read from them
      val copy = freshDir()
      for (f <- dir.listFiles()) Files.copy(f.toPath, copy.toPath.resolve(f.getName))
      val second = results(solver, copy)
      val replayed = SMTCache(copy)
      assert(second == first)
      assert(replayed.misses == 0, "the queries of the second run missed the cache")
      assert(replayed.hits == cache.stored)
      // the second run wrote what it used, which is all that the first run kept
      assert(copy.listFiles().count(_.getName.endsWith(".smtcache")) == 2)
    }
  }

  test("A run whose queries differ after a hit sends the commands it held back to the solver") {
    if (!available("z3")) cancel("z3 isn't available")
    val dir = freshDir()
    val ctx = TestContext(Options(Seq(optSMTCache(dir.getPath))))
    val factory = SolverFactory("smt-z3", program, ctx)
    def run(extra: Option[Expr]): CheckResponse = {
      val s = factory.getNewSolver()
      try {
        s.assertCnstr(GreaterThan(x, IntegerLiteral(2)))
        assert(s.check(Simple) == Sat) // answered by the cache in the second run
        s.push()
        extra.foreach(s.assertCnstr)
        s.check(Model)
      } finally factory.reclaim(s)
    }
    assert(run(None).isInstanceOf[SatWithModel[?]])
    val cache = SMTCache(dir)
    val hits = cache.hits
    // the process must know the first constraint for the second check to be unsat
    assert(run(Some(LessThan(x, IntegerLiteral(1)))) == Unsat)
    assert(cache.hits > hits)
  }

  test("Commands are told apart by what the cache does with them") {
    val cache = SMTCache(freshDir())
    assert(SMTCache.kind("(check-sat)") == SMTCache.Kind.Check)
    assert(SMTCache.kind("(check-sat-assuming (a))") == SMTCache.Kind.Check)
    assert(SMTCache.kind("(get-model)") == SMTCache.Kind.Query)
    assert(SMTCache.kind("(assert (> x 2))") == SMTCache.Kind.State)
    assert(SMTCache.kind("(simplify true)") == SMTCache.Kind.Other)
    assert(cache.size == 0)
  }
}
