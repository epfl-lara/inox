/* Copyright 2009-2018 EPFL, Lausanne */

package inox

import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.concurrent._
import org.scalatest.matchers.should.Matchers
import org.scalatest.{CancelAfterFailure, Tag, exceptions}
import utils._

trait TestSuite extends AnyFunSuite with Matchers with TimeLimits {

  protected def configurations: Seq[Seq[OptionValue[?]]] = Seq(Seq.empty)

  protected def createContext(options: Options): Context = inox.TestContext(options)

  protected def includeTest(name: String, ctx: Context): Boolean = true

  protected def runWithContext(ctx: Context)(body: => Unit): Unit = body

  private val counter = new UniqueCounter[Unit]
  counter.nextGlobal // Start at 1

  protected def optionsString(options: Options): String = {
    "solvr=" + options.findOptionOrDefault(optSelectedSolvers).head + " " +
    "lucky=" + options.findOptionOrDefault(solvers.unrolling.optFeelingLucky) + " " +
    "check=" + options.findOptionOrDefault(solvers.optCheckModels) + " " +
    "assum=" + options.findOptionOrDefault(solvers.unrolling.optUnrollAssumptions)
  }

  protected def test(name: String, tags: Tag*)(body: Context ?=> Unit): Unit =
    test(name, _ => Test, tags*)(body)

  sealed abstract class FilterStatus
  case object Test extends FilterStatus
  case object Ignore extends FilterStatus
  case object Skip extends FilterStatus
  case class WithContext(ctx: Context) extends FilterStatus

  protected def test(name: String, filter: Context => FilterStatus, tags: Tag*)(body: Context ?=> Unit): Unit = {
    // Workaround for a compiler crash caused by calling super.ignore
    def superIgnore(self: AnyFunSuite, testName: String)(body: => Unit): Unit =
      self.ignore(testName)(body)
    // Ditto
    def superTest(self: AnyFunSuite, testName: String)(body: => Unit): Unit =
      self.test(testName)(body)

    for {
      config <- configurations
      ctx = createContext(Options(config))
      if includeTest(name, ctx)
    } {
      import ctx.reporter

      filter(ctx) match {
        case status @ (Test | Ignore | _: WithContext) =>
          val newCtx = status match {
            case WithContext(newCtx) => newCtx
            case _ => ctx
          }

          val index = counter.nextGlobal
          if (status == Ignore || newCtx.options.findOptionOrDefault(optSelectedSolvers).exists { sname =>
            (sname == "nativez3" || sname == "unrollz3" || sname == "nativez3-opt") && !solvers.SolverFactory.hasNativeZ3 ||
            (sname == "smt-z3" || sname == "smt-z3-opt") && !solvers.SolverFactory.hasZ3 ||
            sname == "smt-cvc4" && !solvers.SolverFactory.hasCVC4
          }) {
            superIgnore(this, f"$index%3d: $name ${optionsString(newCtx.options)}")(())
          } else {
            try {
              val testName = f"$index%3d: $name ${optionsString(newCtx.options)}"
              superTest(this, testName) {
                TestSuite.countingCache(getClass.getName, testName, newCtx) {
                  runWithContext(newCtx)(body(using newCtx))
                }
              }
            } catch {
              case err: FatalError =>
                reporter.error(err.msg)
                // If you got here while debugging the tests, use your debugger
                // to inspect the reporter (which should be of type TestSilentReporter)
                // "lastErrors" field.
                throw new exceptions.TestFailedException(err, 5)
            }
          }
        case Skip =>
      }
    }
  }

  protected def ignore(name: String, tags: Tag*)(body: Context ?=> Unit): Unit =
    test(name, _ => Ignore, tags*)(body)

  protected def ignore(name: String, filter: Context => FilterStatus, tags: Tag*)(body: Context ?=> Unit): Unit =
    test(name, ctx => filter(ctx) match {
      case Skip => Skip
      case _ => Ignore
    }, tags*)(body)
}

object TestSuite {
  /** The directory where the tests write the hits and misses of the SMT-LIB cache of each test,
    * when the cache is on, so that their durations can be compared with those of runs where the
    * solved all their queries: one tab-separated file per JVM, of lines with the suite, the test (as
    * in the JUnit reports), the hits, the misses, and the nanoseconds that the cache saved and that
    * the solvers spent solving again what it answered (see [[solvers.smtlib.SMTCache.Stats]]).
    */
  val smtCacheStatsDir = new java.io.File("target/smt-cache-tests")

  private lazy val statsFile: java.io.PrintWriter = {
    smtCacheStatsDir.mkdirs()
    val name = s"${System.currentTimeMillis()}-${scala.util.Random.alphanumeric.take(16).mkString}.tsv"
    new java.io.PrintWriter(new java.io.FileWriter(new java.io.File(smtCacheStatsDir, name)))
  }

  private def countingCache(suite: String, test: String, ctx: Context)(body: => Unit): Unit =
    if (solvers.smtlib.SMTCache.forContext(ctx).isEmpty) body
    else {
      solvers.smtlib.SMTCache.track(ctx)
      try body
      finally solvers.smtlib.SMTCache.untrack(ctx).foreach { stats =>
        statsFile.synchronized {
          statsFile.println(Seq(suite, test, stats.hits, stats.misses, stats.saved, stats.replayed).mkString("\t"))
          statsFile.flush()
        }
      }
    }
}
