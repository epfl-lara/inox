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
  private def results(solver: String, dir: java.io.File): Seq[String] =
    results(solver, TestContext(Options(Seq(optSMTCache(dir.getPath)))))

  private def results(solver: String, ctx: Context): Seq[String] = {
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

  test("The hits and misses of a tracked context are counted apart from the other contexts") {
    if (!available("z3")) cancel("z3 isn't available")
    val dir = freshDir()
    def tracked(): SMTCache.Stats = {
      val ctx = TestContext(Options(Seq(optSMTCache(dir.getPath))))
      SMTCache.track(ctx)
      // the solvers of the copies of the context count in its counts
      results("smt-z3", ctx.withOpts(optSMTCache(dir.getPath)))
      // an untracked context, whose lookups count in the cache only
      results("smt-z3", dir)
      val stats = SMTCache.untrack(ctx).get
      assert(SMTCache.untrack(ctx).isEmpty)
      stats
    }
    val first = tracked()
    val cache = SMTCache(dir)
    assert(first.hits == 0 && first.misses > 0 && first.saved == 0 && first.replayed == 0)
    assert(cache.misses == first.misses && cache.hits > 0)
    val second = tracked()
    assert(second.hits == first.misses && second.misses == 0)
    // the time that the solvers took for the answers of the first run, which the second didn't solve
    assert(second.saved > 0 && second.replayed == 0)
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

  // x³ + y³ = z³ has no positive solution, which z3 can't find out within its resource limit
  private val z = Variable.fresh("z", IntegerType())
  private val fermat = And(Seq(x, y, z).map(v => GreaterThan(v, IntegerLiteral(0))) :+
    Equals(Plus(Times(x, Times(x, x)), Times(y, Times(y, y))), Times(z, Times(z, z))))

  private def unknownRun(dir: java.io.File, rlimit: Int): CheckResponse = {
    val ctx = TestContext(Options(Seq(optSMTCache(dir.getPath), optZ3Rlimit(rlimit))))
    val factory = SolverFactory("smt-z3", program, ctx)
    val s = factory.getNewSolver()
    try { s.assertCnstr(fermat); s.check(Simple) } finally factory.reclaim(s)
  }

  test("Unknown is kept under a resource limit, which is part of the key") {
    if (!available("z3")) cancel("z3 isn't available")
    val dir = freshDir()
    assert(unknownRun(dir, 1) == Unknown)
    val cache = SMTCache(dir)
    val (hits, stored) = (cache.hits, cache.stored)
    assert(stored > 0)
    assert(unknownRun(dir, 1) == Unknown)
    assert(cache.hits > hits && cache.stored == stored)
    // another limit misses the answers of the first one
    val misses = cache.misses
    unknownRun(dir, 2)
    assert(cache.misses > misses)
  }

  test("Unknown is not kept without a resource limit") {
    if (!available("z3")) cancel("z3 isn't available")
    val dir = freshDir()
    val factory = SolverFactory("smt-z3", program, TestContext(Options(Seq(optSMTCache(dir.getPath)))))
      .withTimeout(scala.concurrent.duration.Duration(200, "ms"))
    def run(): Unit = {
      val s = factory.getNewSolver()
      try { s.assertCnstr(fermat); assert(s.check(Simple) == Unknown) } finally factory.reclaim(s)
    }
    run()
    val cache = SMTCache(dir)
    val misses = cache.misses
    // the check is solved again, as its answer came from an interrupt
    run()
    assert(cache.misses > misses)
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

  test("A file with a corrupt answer keeps the answers before it") {
    val dir = freshDir()
    val out = new java.io.DataOutputStream(new java.io.FileOutputStream(new java.io.File(dir, "corrupt.smtcache")))
    try {
      out.write("INOXSMT2".getBytes("UTF-8"))
      out.write(new Array[Byte](32))
      out.writeLong(5)
      out.writeInt(3)
      out.write("sat".getBytes("UTF-8"))
      out.write(Array.fill[Byte](32)(1))
      out.writeLong(5)
      out.writeInt(-1)
    } finally out.close()
    val cache = SMTCache(dir)
    assert(cache.size == 1)
    assert(cache.lookupTimed("00" * 32) == Some(("sat", 5L)))
  }

  test("Commands hashed while printed have the keys of their text") {
    val cache = SMTCache(freshDir())
    for (text <- Seq("(assert (> x 2))", "(assert \"\u00e9\u4e2d\uD83D\uDE00\")", "(echo \"\uD800x\uDC00\")", "(echo \"\uD83D\")")) {
      val a = cache.session(Seq("id"))
      a.add(text)
      val b = cache.session(Seq("id"))
      val prefix = b.addPrinted(w => { w.write(text.take(3)); w.write(text.drop(3).toCharArray) })
      assert(a.key == b.key, text)
      assert(prefix == text.take(64))
    }
  }
}
