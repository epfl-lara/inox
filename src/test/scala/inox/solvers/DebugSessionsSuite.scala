/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import org.scalatest.funsuite.AnyFunSuite

import java.io.File

/** With the `smt` and `tip` debug sections, solvers write their sessions to `smt-sessions/` and `tip-sessions/`. */
class DebugSessionsSuite extends AnyFunSuite {
  import inox.trees._
  import SolverResponses._

  class QuietReporter(sections: Set[DebugSection]) extends DefaultReporter(sections) {
    var warnings = 0
    override def doEmit(msg: Message): Unit = if (msg.severity == WARNING) warnings += 1
  }

  private def withSessions(name: String, sections: Set[DebugSection], solver: String = "smt-z3")
                          (body: (Context, QuietReporter) => Unit): Seq[String] = {
    val source = s"DebugSessionsSuite-$name-${System.nanoTime}.scala"
    val reporter = new QuietReporter(sections)
    val ctx = Context(reporter, new utils.InterruptManager(reporter),
      Options(Seq(optSelectedSolvers(Set(solver)), Main.optFiles(Seq(new File(source))))))
    def outputs = Seq(new File("smt-sessions"), new File("tip-sessions"))
      .flatMap(dir => Option(dir.listFiles()).toSeq.flatten)
      .filter(_.getName.contains(source))
    try {
      body(ctx, reporter)
      outputs.map(f => scala.io.Source.fromFile(f).mkString)
    } finally outputs.foreach(_.delete())
  }

  val fid = FreshIdentifier("inc")
  val x = ValDef.fresh("x", IntegerType())
  val inc = new FunDef(fid, Seq(), Seq(x), IntegerType(), Plus(x.toVariable, IntegerLiteral(1)), Seq())
  val program = InoxProgram(NoSymbols.withFunctions(Seq(inc)))
  val y = Variable.fresh("y", IntegerType())

  test("SMT-LIB and TIP sessions") {
    val sessions = withSessions("both", Set(smtlib.DebugSectionSMT, tip.DebugSectionTip)) { (ctx, _) =>
      val s = program.getSolver(ctx).getNewSolver()
      s.assertCnstr(Equals(FunctionInvocation(fid, Seq(), Seq(y)), IntegerLiteral(3)))
      assert(s.check(Model).isSAT)
      val p = Variable.fresh("p", BooleanType())
      s.assertCnstr(Implies(p, GreaterThan(y, IntegerLiteral(0))))
      assert(s.checkAssumptions(Simple)(Set(p)) == Sat)
      s.free()
    }
    val (smt, tipSessions) = sessions.partition(_.contains("; Options:"))
    assert(smt.nonEmpty && smt.forall(_.contains("check-sat")))
    assert(tipSessions.size == 1)
    assert(tipSessions.head.contains("check-sat") && tipSessions.head.contains("check-assumptions"))
  }

  test("TIP sessions skip dependent types and warn once") {
    val sessions = withSessions("dependent", Set(tip.DebugSectionTip)) { (ctx, reporter) =>
      val s = program.getSolver(ctx).getNewSolver()
      val r = ValDef.fresh("r", IntegerType())
      val pos = Variable.fresh("pos", RefinementType(r, GreaterThan(r.toVariable, IntegerLiteral(0))))
      s.assertCnstr(Equals(pos, y))
      s.assertCnstr(GreaterThan(y, IntegerLiteral(0)))
      s.assertCnstr(Equals(pos, IntegerLiteral(2)))
      assert(s.check(Simple) == Sat)
      s.free()
      assert(reporter.warnings == 1)
    }
    assert(sessions.size == 1)
    assert(sessions.head.contains("(assert (> y"))
    assert(!sessions.head.contains("pos"))
  }

  private def assumptionSession(solver: String): String = {
    val sessions = withSessions(solver, Set(smtlib.DebugSectionSMT), solver) { (ctx, _) =>
      val s = program.getSolver(ctx).getNewSolver()
      try {
        val p = Variable.fresh("p", BooleanType())
        s.assertCnstr(Implies(p, Equals(FunctionInvocation(fid, Seq(), Seq(y)), IntegerLiteral(3))))
        s.checkAssumptions(Model)(Set(p)) match {
          case SatWithModel(m) => assert(m.vars.get(y.toVal).contains(IntegerLiteral(2)))
          case res => fail(s"Expected a model but got $res")
        }
        assert(s.getSmtLibFileId.nonEmpty)
      } finally s.free()
    }
    assert(sessions.size == 1)
    sessions.head
  }

  test("SMT-LIB sessions record the commands sent to Princess") {
    val session = assumptionSession("smt-princess")
    assert(session.contains("(set-option :produce-models true)"))
    assert(session.contains("(push 1)") && session.contains("(check-sat)") && session.contains("(pop 1)"))
    assert(session.contains("(get-model)"))
  }

  test("smt-vik records a replayable SMT-LIB session") {
    assume(NativeImageFlags.WITH_VIK)
    val session = assumptionSession("smt-vik")
    assert(session.contains("(set-option :produce-models true)"))
    assert(session.contains("(check-sat-assuming"))
    assert(session.contains("(get-model)"))
  }

  test("vik solves in process with SMT debugging enabled") {
    assume(NativeImageFlags.WITH_VIK)
    val sessions = withSessions("vik-api", Set(smtlib.DebugSectionSMT), "vik") { (ctx, _) =>
      val s = program.getSolver(ctx).getNewSolver()
      try {
        s.assertCnstr(Equals(y, IntegerLiteral(2)))
        s.check(Model) match {
          case SatWithModel(m) => assert(m.vars(y.toVal) == IntegerLiteral(2))
          case res => fail(s"Expected a model, got $res")
        }
        assert(s.getSmtLibFileId.isEmpty)
      } finally s.free()
    }
    assert(sessions.isEmpty)
  }
}
