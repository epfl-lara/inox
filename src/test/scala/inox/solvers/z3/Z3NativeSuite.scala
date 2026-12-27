/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers.z3

import org.scalatest.funsuite.AnyFunSuite

import inox.solvers._

class Z3NativeSuite extends AnyFunSuite {
  import inox.trees._

  private val prog = InoxProgram(NoSymbols)
  private given prog.Semantics = prog.getSemantics
  private val unicodeCtx = TestContext.empty
  private val bmpCtx = unicodeCtx.withOpts(optStringsBMP(true))

  private class TestZ3Solver(
    override val program: prog.type,
    override val context: Context,
    override protected val semantics: prog.Semantics
  ) extends AbstractZ3Solver {
    var reported = false
    var reportedTrace: Exception = null

    override protected def reportUnfreed(trace: Exception): Unit = {
      reported = true
      reportedTrace = trace
    }
  }

  test("Failed construction on encoding conflict does not report unfreed on finalization") {
    assume(SolverFactory.hasNativeZ3)
    var failed: TestZ3Solver = null
    val full = new TestZ3Solver(prog, unicodeCtx, prog.getSemantics)
    try {
      assertThrows[Z3Native.EncodingConflictException] {
        new TestZ3Solver(prog, bmpCtx, prog.getSemantics) {
          override protected lazy val maxStringChar: Int = {
            failed = this
            inox.solvers.maxStringChar(bmpCtx.options)
          }
        }
      }
      assert(failed ne null)
      failed.finalize()
      assert(!failed.reported)
    } finally {
      full.free()
    }
    // The encoding holder count must remain balanced after the failed construction.
    val bmp = new TestZ3Solver(prog, bmpCtx, prog.getSemantics)
    bmp.free()
  }

  test("Freed solver does not report unfreed on finalization") {
    assume(SolverFactory.hasNativeZ3)
    val s = new TestZ3Solver(prog, unicodeCtx, prog.getSemantics)
    s.free()
    s.free()
    s.finalize()
    assert(!s.reported)
  }

  test("Unfreed solver reports on finalization and releases its encoding") {
    assume(SolverFactory.hasNativeZ3)
    val s = new TestZ3Solver(prog, unicodeCtx, prog.getSemantics)
    s.finalize()
    assert(s.reported)
    assert(s.reportedTrace ne null)
    assert(s.z3 eq null)
    // `finalize()` must have released the unicode encoding so BMP can be acquired immediately.
    val bmp = new TestZ3Solver(prog, bmpCtx, prog.getSemantics)
    bmp.free()
  }

  test("Encoding conflict through SolverFactory does not warn when finalized") {
    assume(SolverFactory.hasNativeZ3)
    for (name <- Seq("nativez3", "unrollz3")) {
      val ctx = TestContext(Options(Seq(optSelectedSolvers(Set(name)))))
      val conflictCtx = ctx.withOpts(optStringsBMP(true))
      val full = prog.getSolver(ctx).getNewSolver()
      try {
        assertThrows[Z3Native.EncodingConflictException] {
          prog.getSolver(conflictCtx).getNewSolver()
        }
      } finally {
        full.free()
      }
      System.gc()
      System.runFinalization()
      val bmp = prog.getSolver(conflictCtx).getNewSolver()
      bmp.free()
    }
  }
}
