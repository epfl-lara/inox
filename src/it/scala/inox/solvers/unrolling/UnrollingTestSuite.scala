/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

/** Base trait of the unrolling suites.
  *
  * The unrolling engine (function, lambda, quantifier and type templates, interpretations, model
  * finding) is shared by every solver, and the solver suites in `src/test` check that the
  * solvers agree on the encoding and model extraction underneath it. The unrolling suites run
  * every combination of the options that affect unrolling on `smt-z3` by default. They also
  * run the cases supported by Vik within its work limits. Use `-Dinox.unrolling.solver=<name>`
  * to run the suites with a single solver.
  */
trait UnrollingTestSuite extends TestSuite {
  import UnrollingTestSuite._

  /** The combinations of unrolling options each test runs with. */
  protected def optionMatrix: Seq[Seq[OptionValue[?]]] = fullMatrix

  protected final def configuredSolvers: Seq[String] = selectedSolver match {
    case Some(solver) => Seq(solver)
    case None if NativeImageFlags.WITH_VIK => Seq("smt-z3", "smt-vik")
    case None => Seq("smt-z3")
  }

  override def configurations = for {
    solver <- configuredSolvers
    opts <- optionMatrix
  } yield {
    Seq(
      optSelectedSolvers(Set(solver)),
      optIgnoreModels(false),
      optTimeout(300),
      ast.optPrintUniqueIds(true)
    ) ++ opts
  }

  protected final def isVikRegression(options: Options): Boolean =
    selectedSolver.isEmpty && options.findOptionOrDefault(optSelectedSolvers) == Set("smt-vik")

  override protected def createContext(options: Options): Context =
    if (isVikRegression(options)) {
      super.createContext(options ++ Seq(smtlib.optVikRlimit(32), optUnrollBound(32)))
    } else {
      super.createContext(options)
    }

  override protected def includeTest(name: String, ctx: Context): Boolean =
    super.includeTest(name, ctx) &&
      (!isVikRegression(ctx.options) || VikIntegrationTests.includes(getClass.getSimpleName, name, ctx.options))

  override protected def runWithContext(ctx: Context)(body: => Unit): Unit =
    if (isVikRegression(ctx.options)) {
      new utils.TimeoutFor(ctx.interruptManager).interruptAfter(60000L)(super.runWithContext(ctx)(body))
      assert(!ctx.interruptManager.isInterrupted, "Vik integration test reached its 60-second timeout")
    } else {
      super.runWithContext(ctx)(body)
    }

  override protected def optionsString(options: Options): String = {
    super.optionsString(options) +
    " assck=" + options.findOptionOrDefault(optAssumeChecked) +
    " model=" + options.findOptionOrDefault(optModelFinding)
  }
}

object UnrollingTestSuite {
  private lazy val selectedSolver = Option(System.getProperty("inox.unrolling.solver"))

  /** All combinations of one value from each dimension. */
  def combinations(dimensions: Seq[OptionValue[?]]*): Seq[Seq[OptionValue[?]]] =
    dimensions.foldLeft(Seq(Seq.empty[OptionValue[?]])) { (acc, dimension) =>
      for (opts <- acc; opt <- dimension) yield opts :+ opt
    }

  def both(opt: FlagOptionDef): Seq[OptionValue[?]] = Seq(opt(false), opt(true))

  /** Every combination of the options that affect unrolling. */
  val fullMatrix: Seq[Seq[OptionValue[?]]] = combinations(
    both(optCheckModels),
    both(optFeelingLucky),
    both(optUnrollAssumptions),
    both(optAssumeChecked),
    Seq(optModelFinding(0), optModelFinding(1))
  )
}
