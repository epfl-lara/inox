/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package combinators

import org.scalatest.funsuite.AnyFunSuite

import scala.concurrent.duration._

/** Runs a portfolio of scripted solvers and the `eval` solver, so that the outcome
  * of each check is known in advance.
  */
class PortfolioSolverSuite extends AnyFunSuite {
  import inox.trees._
  import SolverResponses._

  val program = InoxProgram(NoSymbols)
  val ctx = TestContext.empty

  /** Always answers `answer`, giving the reasons `resourceOut` and `boundHit` for it, and records
    * the calls it receives. */
  class ScriptedSolver(override val program: PortfolioSolverSuite.this.program.type, override val context: Context, val name: String, answer: => SolverResponse[Nothing, Nothing],
                       resourceOut: Boolean = false, boundHit: Boolean = false)
    extends Solver {
    override def resourceLimitReached: Boolean = resourceOut
    override def unrollBoundReached: Boolean = boundHit

    val calls = scala.collection.mutable.ListBuffer.empty[String]
    @volatile var interrupted = false

    private def respond(config: Configuration): config.Response[Model, Assumptions] = synchronized {
      calls += "check"
      config.cast(answer)
    }

    def declare(vd: ValDef) = synchronized { calls += s"declare ${vd.id}" }
    def assertCnstr(e: Expr) = synchronized { calls += s"assert $e" }
    def check(config: CheckConfiguration): config.Response[Model, Assumptions] = respond(config)
    def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[Model, Assumptions] = {
      synchronized { calls += s"assume ${assumptions.mkString(",")}" }
      respond(config)
    }
    def free() = synchronized { calls += "free" }
    def reset() = synchronized { calls += "reset" }
    def push() = synchronized { calls += "push" }
    def pop() = synchronized { calls += "pop" }
    def interrupt() = { interrupted = true }
  }

  def scripted(name: String, answer: => SolverResponse[Nothing, Nothing], resourceOut: Boolean = false, boundHit: Boolean = false) = {
    val solver = new ScriptedSolver(program, ctx, name, answer, resourceOut, boundHit) with TimeoutSolver
    val factory = SolverFactory.create[ScriptedSolver & TimeoutSolver](program)(name, () => solver)
    (solver, factory)
  }

  val evalFactory = SolverFactory("eval", program, ctx, force = true)

  val x = Variable.fresh("x", BooleanType())

  test("The factory is named after its solvers") {
    val (_, a) = scripted("a", Unknown)
    val (_, b) = scripted("b", Unknown)
    assert(PortfolioSolverFactory(program)(Seq(a, b)).name == "Pfolio(a,b)")
  }

  test("The first known answer wins and names the solver that found it") {
    val (unknown, uf) = scripted("unknown", Unknown)
    val (sat, sf) = scripted("sat", Sat)
    val factory = PortfolioSolverFactory(program)(Seq(uf, sf))
    val s = factory.getNewSolver()
    assert(s.name == "Pfolio")
    assert(s.getResultSolver.isEmpty)
    s.assertCnstr(x)
    assert(s.check(Simple) == Sat)
    assert(s.getResultSolver == Some(sat))
    assert(unknown.interrupted && sat.interrupted)
  }

  test("An answer does not wait for the solvers listed before it") {
    // https://github.com/epfl-lara/stainless/issues/980: the portfolio used to look at the
    // results in the order of the solvers, so an answer waited for every solver before it.
    val released = new java.util.concurrent.CountDownLatch(1)
    val releasedByInterrupt = new java.util.concurrent.atomic.AtomicBoolean(false)
    class Blocking extends ScriptedSolver(program, ctx, "blocking", {
      releasedByInterrupt.set(released.await(10, java.util.concurrent.TimeUnit.SECONDS))
      Unknown
    }) {
      override def interrupt() = { super.interrupt(); released.countDown() }
    }
    val blocking = new Blocking with TimeoutSolver
    val (sat, sf) = scripted("sat", Sat)
    val s = PortfolioSolverFactory(program)(Seq(
      SolverFactory.create[Blocking & TimeoutSolver](program)("blocking", () => blocking), sf)).getNewSolver()
    assert(s.check(Simple) == Sat)
    assert(s.getResultSolver == Some(sat))
    assert(releasedByInterrupt.get, "The portfolio waited for the blocking solver to give up")
  }

  val proof = certificates.ScriptProof(Seq(), Seq())

  test("With proofs, an unsat answer without a proof lets the other solvers keep working") {
    val (fast, ff) = scripted("fast", Unsat)
    val (slow, sf) = scripted("slow", { Thread.sleep(200); UnsatWithProof(Right(proof)) })
    val s = PortfolioSolverFactory(program)(Seq(ff, sf)).getNewSolver()
    assert(s.check(Proof) == UnsatWithProof(Right(proof)))
    assert(s.getResultSolver == Some(slow))
  }

  test("With proofs, an unsat answer without a proof is taken when no solver proves it") {
    val (fast, ff) = scripted("fast", UnsatWithProof(Left("no proof")))
    val (_, sf) = scripted("slow", { Thread.sleep(200); Unknown })
    val s = PortfolioSolverFactory(program)(Seq(ff, sf)).getNewSolver()
    assert(s.check(ModelAndProof) == UnsatWithProof(Left("no proof")))
    assert(s.getResultSolver == Some(fast))
  }

  test("With proofs, a solver that doesn't produce them says so") {
    val (_, f) = scripted("unsat", Unsat)
    val s = PortfolioSolverFactory(program)(Seq(f)).getNewSolver()
    assert(s.check(Proof) == UnsatWithProof(Left("the solver does not produce proofs")))
  }

  test("Without proofs, a proof is left out") {
    val (_, f) = scripted("proving", UnsatWithProof(Right(proof)))
    val s = PortfolioSolverFactory(program)(Seq(f)).getNewSolver()
    assert(s.check(Model) == Unsat)
  }

  test("Without proofs, the first unsat answer wins") {
    val (fast, ff) = scripted("fast", Unsat)
    // The slow solver answers once the portfolio interrupts it, so after the fast one whenever the
    // checks start: a sleep let it answer first when the fast check started late on a busy machine.
    val released = new java.util.concurrent.CountDownLatch(1)
    class Slow extends ScriptedSolver(program, ctx, "slow", { released.await(10, java.util.concurrent.TimeUnit.SECONDS); Unsat }) {
      override def interrupt() = { super.interrupt(); released.countDown() }
    }
    val slow = new Slow with TimeoutSolver
    val sf = SolverFactory.create[Slow & TimeoutSolver](program)("slow", () => slow)
    val s = PortfolioSolverFactory(program)(Seq(ff, sf)).getNewSolver()
    assert(s.check(Simple) == Unsat)
    assert(s.getResultSolver == Some(fast))
  }

  test("Unknown when no solver knows the answer") {
    val (_, a) = scripted("a", Unknown)
    val (_, b) = scripted("b", Unknown)
    val s = PortfolioSolverFactory(program)(Seq(a, b)).getNewSolver()
    assert(s.check(Model) == Unknown)
  }

  test("An answer hides why the other solvers gave up") {
    val (_, resourceOut) = scripted("resource-out", Unknown, resourceOut = true)
    val (_, boundHit) = scripted("bound-hit", Unknown, boundHit = true)
    val (_, unsat) = scripted("unsat", Unsat)
    val s = PortfolioSolverFactory(program)(Seq(resourceOut, boundHit, unsat)).getNewSolver()
    assert(s.check(Simple) == Unsat)
    assert(!s.resourceLimitReached)
    assert(!s.unrollBoundReached)
  }

  test("Without an answer, the reasons come from the solvers that gave up") {
    val (_, plain) = scripted("plain", Unknown)
    val (_, resourceOut) = scripted("resource-out", Unknown, resourceOut = true)
    val (_, boundHit) = scripted("bound-hit", Unknown, boundHit = true)

    val none = PortfolioSolverFactory(program)(Seq(plain)).getNewSolver()
    assert(none.check(Simple) == Unknown)
    assert(!none.resourceLimitReached && !none.unrollBoundReached)

    val out = PortfolioSolverFactory(program)(Seq(plain, resourceOut)).getNewSolver()
    assert(out.check(Simple) == Unknown)
    assert(out.resourceLimitReached && !out.unrollBoundReached)

    val bound = PortfolioSolverFactory(program)(Seq(plain, boundHit)).getNewSolver()
    assert(bound.checkAssumptions(Simple)(Set(x)) == Unknown)
    assert(!bound.resourceLimitReached && bound.unrollBoundReached)
  }

  test("The reasons describe the last check only") {
    var answer: SolverResponse[Nothing, Nothing] = Unknown
    var out = true
    class Changing extends ScriptedSolver(program, ctx, "changing", answer) {
      override def resourceLimitReached: Boolean = out
    }
    val changing = new Changing with TimeoutSolver
    val s = PortfolioSolverFactory(program)(Seq(
      SolverFactory.create[Changing & TimeoutSolver](program)("changing", () => changing))).getNewSolver()
    assert(s.check(Simple) == Unknown)
    assert(s.resourceLimitReached)

    // The solver now answers, but would still claim its earlier resource-out
    answer = Sat
    assert(s.check(Simple) == Sat)
    assert(!s.resourceLimitReached)
  }

  test("The evaluator answers ground constraints in a portfolio") {
    val (_, uf) = scripted("unknown", Unknown)
    val factory = PortfolioSolverFactory(program)(Seq(uf, evalFactory))
    val api = SimpleSolverAPI(factory)
    assert(api.solveVALID(BooleanLiteral(true)) == Some(true))
    assert(api.solveVALID(BooleanLiteral(false)) == Some(false))
    assert(api.solveVALID(Or(x, Not(x))) == None)
  }

  test("Every call is forwarded to every solver in order") {
    val (a, af) = scripted("a", Unknown)
    val (b, bf) = scripted("b", Unsat)
    val factory = PortfolioSolverFactory(program)(Seq(af, bf))
    val s = factory.getNewSolver()
    s.declare(x.toVal)
    s.push()
    s.assertCnstr(x)
    s.pop()
    s.reset()
    assert(s.checkAssumptions(Simple)(Set(Not(x))) == Unsat)
    assert(s.getResultSolver == Some(b))
    factory.reclaim(s)
    s.check(Simple) // waits for the reclaim to run

    val expected = Seq(s"declare ${x.id}", "push", s"assert $x", "pop", "reset", s"assume ${Not(x)}", "check", "free", "check")
    assert(a.calls.toSeq == expected)
    assert(b.calls.toSeq == expected)
  }

  test("Unsatisfiable cores come from the solver that answered") {
    val (_, a) = scripted("a", UnsatWithAssumptions(Set(x)).asInstanceOf[SolverResponse[Nothing, Nothing]])
    val s = PortfolioSolverFactory(program)(Seq(a)).getNewSolver()
    assert(s.checkAssumptions(UnsatAssumptions)(Set(x)) == UnsatWithAssumptions(Set(x)))
  }

  test("SMT-LIB file ids come from the first solver") {
    val (_, a) = scripted("a", Unknown)
    assert(PortfolioSolverFactory(program)(Seq(a)).getNewSolver().getSmtLibFileId.isEmpty)
    class Empty(override val program: PortfolioSolverSuite.this.program.type, override val context: Context)
      extends PortfolioSolver with TimeoutSolver { val solvers = Seq() }
    val empty = new Empty(program, ctx)
    assert(empty.getSmtLibFileId.isEmpty)
    assert(empty.check(Simple) == Unknown)
  }

  test("Debug messages, interrupts and frees reach every solver") {
    var debugged = Seq.empty[String]
    class Debugged(name: String) extends ScriptedSolver(program, ctx, name, Unknown) {
      override def dbg(msg: => Any): Unit = synchronized { debugged :+= s"$name: $msg" }
    }
    val a = new Debugged("a") with TimeoutSolver
    val b = new Debugged("b") with TimeoutSolver
    val factory = PortfolioSolverFactory(program)(Seq(
      SolverFactory.create[Debugged & TimeoutSolver](program)("a", () => a),
      SolverFactory.create[Debugged & TimeoutSolver](program)("b", () => b)))
    val s = factory.getNewSolver()
    s.dbg("hello")
    assert(debugged.sorted == Seq("a: hello", "b: hello"))
    s.interrupt()
    assert(a.interrupted && b.interrupted)
    s.free()
    s.check(Simple) // waits for the free to run
    assert(a.calls.contains("free") && b.calls.contains("free"))
  }

  test("A solver that doesn't stop after the interrupt is a fatal error that shows its stack") {
    val stopped = new java.util.concurrent.CountDownLatch(1)
    val (slow, _) = scripted("slow", { stopped.await(); Unknown })
    val (sat, _) = scripted("sat", Sat)
    class Impatient(override val program: PortfolioSolverSuite.this.program.type, override val context: Context)
      extends PortfolioSolver with TimeoutSolver {
      val solvers = Seq(slow, sat)
      override val stopTimeout = 200.millis
    }
    try {
      val error = intercept[FatalError](new Impatient(program, ctx).check(Simple))
      assert(error.msg.contains("Solver slow in portfolio did not stop within 200 milliseconds"))
      assert(error.msg.contains("CountDownLatch.await"), error.msg)
      assert(slow.interrupted && sat.interrupted)
    } finally {
      stopped.countDown()
    }
  }

  test("A solver that overflows the stack counts as unknown") {
    val (_, overflow) = scripted("overflow", throw new StackOverflowError)
    val (sat, sf) = scripted("sat", Sat)
    val s = PortfolioSolverFactory(program)(Seq(overflow, sf)).getNewSolver()
    assert(s.check(Simple) == Sat)
    assert(s.getResultSolver == Some(sat))

    val alone = PortfolioSolverFactory(program)(Seq(overflow)).getNewSolver()
    assert(alone.check(Simple) == Unknown)
  }

  test("A solver that throws OutOfMemoryError interrupts siblings and rethrows promptly") {
    val released = new java.util.concurrent.CountDownLatch(1)
    val finished = new java.util.concurrent.CountDownLatch(1)
    val releasedByInterrupt = new java.util.concurrent.atomic.AtomicBoolean(false)
    class Blocking extends ScriptedSolver(program, ctx, "blocking", {
      try releasedByInterrupt.set(released.await(10, java.util.concurrent.TimeUnit.SECONDS))
      finally finished.countDown()
      Unknown
    }) {
      override def interrupt() = { super.interrupt(); released.countDown() }
    }
    val blocking = new Blocking with TimeoutSolver
    val (oom, oomf) = scripted("oom", throw new OutOfMemoryError("heap"))
    val s = PortfolioSolverFactory(program)(Seq(
      SolverFactory.create[Blocking & TimeoutSolver](program)("blocking", () => blocking), oomf)).getNewSolver()
    val err = intercept[OutOfMemoryError](s.check(Simple))
    assert(err.getMessage == "heap")
    assert(blocking.interrupted && oom.interrupted)
    // Fatal errors rethrow without waiting for sibling futures to exit, so wait here before
    // checking that the blocking solver observed the interrupt.
    assert(finished.await(10, java.util.concurrent.TimeUnit.SECONDS), "The blocking solver did not finish after interrupt")
    assert(releasedByInterrupt.get, "The portfolio waited for the blocking solver after OOM")
  }

  test("A solver that throws OutOfMemoryError alone rethrows promptly") {
    val (_, oomf) = scripted("oom", throw new OutOfMemoryError("alone"))
    val s = PortfolioSolverFactory(program)(Seq(oomf)).getNewSolver()
    val err = intercept[OutOfMemoryError](s.check(Simple))
    assert(err.getMessage == "alone")
  }

  test("A solver that throws LinkageError rethrows promptly") {
    val (_, linkf) = scripted("linkage", throw new LinkageError("boom"))
    val s = PortfolioSolverFactory(program)(Seq(linkf)).getNewSolver()
    val err = intercept[LinkageError](s.check(Simple))
    assert(err.getMessage == "boom")
  }

  test("A solver that throws OutOfMemoryError during assertCnstr rethrows on check") {
    val releasedByInterrupt = new java.util.concurrent.atomic.AtomicBoolean(false)
    class AssertOOM extends ScriptedSolver(program, ctx, "assert-oom", Unknown) {
      override def assertCnstr(e: Expr): Unit = throw new OutOfMemoryError("assert-heap")
    }
    class Blocking extends ScriptedSolver(program, ctx, "blocking", Unknown) {
      override def interrupt() = { super.interrupt(); releasedByInterrupt.set(true) }
    }
    val assertOom = new AssertOOM with TimeoutSolver
    val blocking = new Blocking with TimeoutSolver
    val s = PortfolioSolverFactory(program)(Seq(
      SolverFactory.create[AssertOOM & TimeoutSolver](program)("assert-oom", () => assertOom),
      SolverFactory.create[Blocking & TimeoutSolver](program)("blocking", () => blocking))).getNewSolver()
    s.assertCnstr(x)
    val err = intercept[OutOfMemoryError](s.check(Simple))
    assert(err.getMessage == "assert-heap")
    assert(releasedByInterrupt.get)
  }
}
