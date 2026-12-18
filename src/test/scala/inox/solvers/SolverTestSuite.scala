/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import org.scalatest.funsuite.AnyFunSuite

/** Theories and constructs a test can require from a solver.
  *
  * A test declares the features it uses and only runs on the solvers that support all of
  * them (see [[SolverTestSuite.solvers]]).
  */
enum Feature {
  /** Mathematical integers (`BigInt`), including division and modulo. */
  case Integers
  /** Real numbers (fractions). */
  case Reals
  /** Bit-vector casts, bitwise operations, comparisons and division at any width.
    * Bit-vector literals, addition and multiplication are supported everywhere.
    */
  case BitVectors
  /** Conversions between bit-vectors and integers. */
  case BitVectorIntConversions
  /** IEEE floating point numbers. */
  case FloatingPoint
  /** Strings. */
  case Strings
  /** Sets. */
  case Sets
  /** Bags, with multiplicities, additions and equalities. */
  case Bags
  /** Equalities between bag unions, differences and intersections. */
  case BagAlgebra
  /** Maps. */
  case Maps
  /** Sets nested within maps, which Z3 returns as lambdas in models. */
  case NestedArrays
  /** Algebraic datatypes. */
  case ADTs
  /** First-class functions (lambdas and applications). */
  case Functions
  /** Universal quantifiers. */
  case Quantifiers
  /** Type parameters, encoded as uninterpreted sorts. */
  case TypeParameters
  /** Forgetting every constraint with `reset`. */
  case Reset
}

object SolverTestSuite {
  import Feature._

  /** A solver checked by the solver suites, with the features it doesn't support, the tests it
    * fails because of known bugs (test name -> reason), and the tests whose checks it only passes
    * on ground expressions (see [[SolverTestSuite.check]]), how many checks it solves in one
    * query, whether it runs in a JVM of its own (see [[jvmProcessTests]]), and the tests it skips
    * to save time, although it passes them (test name -> reason).
    */
  case class SolverInfo(
    name: String,
    available: () => Boolean,
    unsupported: Set[Feature],
    knownIssues: Map[String, String] = Map.empty,
    groundOnly: Map[String, String] = Map.empty,
    batchSize: Int = 8,
    startsJvm: Boolean = false,
    skipped: Map[String, String] = Map.empty
  ) {
    def supports(features: Seq[Feature]): Boolean = features.forall(f => !unsupported(f))
  }

  /** The models of functions over bit-vectors that [[ModelExtractionSuite]] extracts. */
  private val bitVectorFunctionModels = Seq("(Int) => Int", "(Int) => Short", "(Int) => Boolean").map("Model extraction of " + _)

  private val cvcKnownIssues = Map(
    "Map Merges" -> "returns Unknown on the quantified axiom that encodes merges",
  )
  private val cvcGroundOnly = Map(
    "Bag Operations with repeated keys" -> "returns Unknown for differences of bags with variable elements",
    "Map Operations" -> "returns Unknown for constant maps with a variable default",
  )

  private val princess = SolverInfo("princess", () => true,
    Set(FloatingPoint, Sets, BagAlgebra, Maps, NestedArrays, Reset),
    knownIssues = Map(
      "Simple Bag Operations" -> "struggles with bit-vector keys in bags, as in sets and maps",
      "Bag with several multiplicities" -> "returns Unknown after about two minutes",
      "Function returning bags" -> "crashes (None.get) extracting a function whose results are bags",
      "Function call over bit-vectors" -> "hangs on function calls over bit-vectors",
    ) ++ bitVectorFunctionModels.map(_ -> "returns models of functions over bit-vectors that falsify the constraint"))

  /** The slowest string tests, which smt-princess skips: it encodes strings as lists of characters
    * (see [[theories.StringEncoder]]), on which they take minutes. smt-vik, which encodes them as
    * well but runs them quickly, tests the encoding fully, and smt-princess only on its minimum,
    * the string operations on one plain string and the cheap model tests. */
  private val smtPrincessStringsSkipped: Map[String, String] =
    (StringSemanticsSuite.specialStrings.filter(_ != "abc").map(StringSemanticsSuite.operationsTest) ++ Seq(
      "String Models with non-ASCII characters",
      "Substrings out of bounds",
      "Surrogates are characters of their own",
    )).map(_ -> "the encoding of strings is tested on smt-vik").toMap

  private val vik = SolverInfo("smt-vik", () => NativeImageFlags.WITH_VIK,
    // Times out on the equalities of intersections of bags, and takes minutes on arrays of arrays
    Set(FloatingPoint, BagAlgebra, NestedArrays),
    startsJvm = true,
    knownIssues = Map(
      "Symbolic BigInt Remainder" -> "requires a symbolic divisor",
      "Symbolic BigInt Division" -> "requires a symbolic divisor",
      "Real Equality and Division" -> "requires division by a symbolic real",
      "BigInt Division by Zero" -> "requires division by a symbolic integer or zero",
      "BigInt Remainder by Zero" -> "requires a symbolic divisor",
      "BigInt Modulo by Zero" -> "requires a symbolic divisor",
      "Real Division by Zero" -> "requires division by a symbolic real",
      "Partial Operations under Lambdas" -> "requires integer division by a symbolic divisor",
      "Real equality in generic functions" -> "requires nonlinear real multiplication",
      "Models of lambdas over bags" -> "returns Unknown for a model with a lambda capturing a bag",
      "Signed bit-vector multiplication distributes over addition" -> "times out on symbolic multiplication",
      "Unsigned bit-vector multiplication distributes over addition" -> "times out on symbolic multiplication",
      "Bags within recursive ADTs" -> "times out in its arithmetic on bags within datatypes",
      "Bags within recursive ADTs in function calls" -> "times out in its arithmetic on bags within datatypes",
      "An inductive step over bag equalities, which are assumed and refuted" -> "times out in its arithmetic on bags within datatypes",
    ),
    groundOnly = Map(
      "BigInt Arithmetic" -> "requires symbolic multiplication when literals are lifted",
      "BigInt Division, Remainder and Modulo" -> "requires a symbolic divisor when literals are lifted",
      "Real Arithmetic" -> "requires symbolic multiplication when literals are lifted",
    ))

  /** Every solver whose encoding and model extraction are tested.
    *
    * These solvers must agree on every feature they support. The unrolling suites (in `src/it`)
    * exercise the shared engine on Z3, and selected suites also run on Vik.
    */
  val solvers: Seq[SolverInfo] = Seq(
    SolverInfo("nativez3", () => SolverFactory.hasNativeZ3,
      Set(FloatingPoint, Reset)),
    SolverInfo("unrollz3", () => SolverFactory.hasNativeZ3,
      Set(FloatingPoint, Reset)),
    SolverInfo("smt-z3", () => SolverFactory.hasZ3,
      Set()),
    SolverInfo("smt-cvc4", () => SolverFactory.hasCVC4,
      Set(FloatingPoint, BagAlgebra, NestedArrays),
      knownIssues = cvcKnownIssues,
      groundOnly = cvcGroundOnly),
    SolverInfo("smt-cvc5", () => SolverFactory.hasCVC5,
      Set(BagAlgebra, NestedArrays),
      knownIssues = cvcKnownIssues,
      groundOnly = cvcGroundOnly),
    SolverInfo("smt-bitwuzla", () => SolverFactory.hasBitwuzla,
      Set(Integers, Reals, BitVectorIntConversions, Strings, Sets, Bags, BagAlgebra, ADTs, TypeParameters, Reset)),
    princess,
    princess.copy(name = "smt-princess", available = () => NativeImageFlags.WITH_PRINCESS,
      unsupported = princess.unsupported - Reset, startsJvm = true,
      skipped = smtPrincessStringsSkipped,
      // Times out on conjunctions of checks over the strings of the string encoder, which it solves
      // quickly one by one
      batchSize = 1),
    vik,
    vik.copy(name = "vik", startsJvm = false, skipped = Map(
      "Bags within closures" -> "the API takes much longer on this bag equality in the parallel suite",
    )),
  )

  /** Limits how many tests of the solvers that run in a JVM of their own (see
    * [[SolverInfo.startsJvm]]) run at once, over all suites, to one per processor.
    *
    * The suites run in parallel, as do the tests of each suite, and each test of these solvers
    * takes a process of its own: without a limit, dozens of solver JVMs run at once, each of which
    * compiles the solver anew, and they compete for the processors with each other and with the
    * tests of the other solvers. With one test per processor, the processes that the solvers leave
    * for others (see [[smtlib.ProcessPool]]) are enough for the next tests, which then reuse warmed
    * up JVMs.
    */
  private[solvers] val jvmProcessTests = new java.util.concurrent.Semaphore(
    Runtime.getRuntime.availableProcessors.max(1), true)

  private[solvers] def limitingJvmProcesses[A](info: SolverInfo)(body: => A): A =
    if (!info.startsJvm) body
    else {
      jvmProcessTests.acquire()
      try body finally jvmProcessTests.release()
    }

  /** Solvers whose absence fails the tests instead of ignoring them, set with
    * `-Dinox.require-solvers=smt-z3,smt-cvc5` (or `all`).
    */
  lazy val requiredSolvers: Set[String] =
    Option(System.getProperty("inox.require-solvers")).toSet
      .flatMap(_.split(",").map(_.trim).filter(_.nonEmpty))
      .flatMap(name => if (name == "all") solvers.map(_.name) else Seq(name))
}

/** Runs each test once per solver of [[SolverTestSuite.solvers]] that supports the features
  * the test requires.
  *
  * Tests that fail on a solver because of a known bug are ignored and list the bug in their name.
  * A solver that isn't installed shows up as ignored tests, unless it is listed in
  * `inox.require-solvers`, in which case its tests fail.
  *
  * The tests of a suite run in parallel (each on its own instance of the suite), since a suite's
  * slowest solvers would otherwise run one after another.
  */
trait SolverTestSuite extends AnyFunSuite with org.scalatest.ParallelTestExecution {
  import SolverTestSuite._
  import inox.trees._
  import SolverResponses._

  /** The symbols of the program the tests are solved in. */
  protected def symbols: Symbols = NoSymbols
  protected final lazy val program: InoxProgram = InoxProgram(symbols)
  protected given PrinterOptions = PrinterOptions(symbols = Some(symbols))

  /** Checks that take longer than this fail with Unknown instead of hanging the suite. */
  protected def checkTimeout: scala.concurrent.duration.Duration = scala.concurrent.duration.Duration(120, "s")

  /** The solvers of the suite's program. (An alias, as the exhaustivity checker can't decompose the
    * refinement in a type argument, such as that of the pending checks.) */
  protected type ProgramSolver = SimpleSolverAPI { val program: InoxProgram }

  protected def solver(ctx: Context): ProgramSolver =
    SimpleSolverAPI(program.getSolver(ctx).withTimeout(checkTimeout))

  /** Checks that the value the solver finds for `e` is `expected`.
    *
    * `e` is checked twice: as is, and with each of its literals replaced by a variable equal to
    * it. Ground expressions are mostly evaluated by the simplifier before they reach the solver,
    * so only the second form checks how the solver encodes and evaluates each operation.
    *
    * Both forms are checked when the test ends, together with the test's other checks: one query
    * per [[SolverInfo.batchSize]] checks instead of one per check keeps the suites fast.
    *
    * `e` must also evaluate to `expected` with the recursive evaluator when it has no free
    * variables, so that the evaluator and the solvers agree, and survive a round trip through the
    * serializer.
    */
  protected def check(s: ProgramSolver, e: Expr, expected: Expr): Unit = {
    // Expressions with free variables, such as the encoding of FPToBinary, have no value to evaluate to
    if (exprOps.variablesOf(e).isEmpty) {
      evaluator.eval(e) match {
        case evaluators.EvaluationResults.Successful(value) =>
          assert(value == expected, s"for '$e' with the evaluator")
        case got => fail(s"Evaluation of '$e' failed with $got.")
      }
    }

    assert(serializer.deserialize[Expr](serializer.serialize(e)) == e, s"for '$e' after serialization")

    val tpe = e.getType(using symbols)
    solveLater(s, PendingCheck(Variable.fresh("v", tpe), e, Map.empty, expected))

    val (symbolic, literals) = liftLiterals(e)
    if (literals.nonEmpty && !groundOnly.value) {
      solveLater(s, PendingCheck(Variable.fresh("v", tpe), symbolic, literals, expected))
    }
  }

  /** A check that `e`, where each variable of `literals` equals its literal, has the value `expected`. */
  private case class PendingCheck(v: Variable, e: Expr, literals: Map[Expr, Variable], expected: Expr) {
    def constraint: Expr = andJoin(literals.toSeq.map { case (lit, x) => Equals(x, lit) } :+ Equals(v, e))
    def description: String =
      if (literals.isEmpty) s"'$e'"
      else s"'$e' where ${literals.map { case (l, x) => s"$x = $l" }.mkString(", ")}"
  }

  private lazy val evaluator = program.getEvaluator(TestContext.empty)
  private lazy val serializer = utils.Serializer(inox.trees)

  private def solveLater(s: ProgramSolver, c: PendingCheck): Unit =
    pendingChecks.value match {
      case Some(pending) => pending += s -> c
      case None => solveChecks(s, Seq(c))
    }

  /** Solves `checks` in one query, and each check on its own when that query fails to pinpoint it. */
  private def solveChecks(s: ProgramSolver, checks: Seq[PendingCheck]): Unit = {
    s.solveSAT(andJoin(checks.map(_.constraint))) match {
      case SatWithModel(model) =>
        for (c <- checks) {
          assert(model.vars.get(c.v.toVal) == Some(c.expected), s"for ${c.description}")
        }
      case got if checks.size == 1 =>
        fail(s"Solving of ${checks.head.description} failed with $got.")
      case _ =>
        checks.foreach(c => solveChecks(s, Seq(c)))
    }
  }

  /** The checks of the running test that remain to be solved. */
  private val pendingChecks =
    new scala.util.DynamicVariable[Option[scala.collection.mutable.ArrayBuffer[(ProgramSolver, PendingCheck)]]](None)

  /** Runs `body`, then solves the checks it made. */
  private def withBatchedChecks(batchSize: Int)(body: => Unit): Unit = {
    val pending = scala.collection.mutable.ArrayBuffer.empty[(ProgramSolver, PendingCheck)]
    pendingChecks.withValue(Some(pending))(body)
    for ((s, checks) <- pending.groupBy(_._1); batch <- checks.map(_._2).grouped(batchSize)) {
      solveChecks(s, batch.toSeq)
    }
  }

  /** Whether the running test only checks ground expressions (see [[SolverInfo.groundOnly]]). */
  private val groundOnly = new scala.util.DynamicVariable(false)

  /** Replaces the literals of `e` with fresh variables, and returns the variable of each literal. */
  protected def liftLiterals(e: Expr): (Expr, Map[Expr, Variable]) = {
    var literals = Map.empty[Expr, Variable]
    val lifted = exprOps.postMap {
      case lit: Literal[?] =>
        Some(literals.getOrElse(lit, {
          val x = Variable.fresh(s"lit${literals.size}", lit.getType(using symbols))
          literals += lit -> x
          x
        }))
      case _ => None
    }(e)
    (lifted, literals)
  }

  /** Options shared by all tests of the suite. */
  protected def options: Seq[OptionValue[?]] = Seq.empty

  protected def solverInfos: Seq[SolverInfo] = solvers

  protected def contextFor(solver: String): Context = {
    val ctx = TestContext(Options(options :+ optSelectedSolvers(Set(solver))))
    // The largest string and bag model checks take over a billion Vik work units.
    if (solver == "vik") ctx.withOpts(smtlib.optVikRlimit(2048)) else ctx
  }

  /** Registers `body` once per solver that supports all of `requires`. */
  protected def test(name: String, requires: Feature*)(body: Context => Unit): Unit =
    register(name, solverInfos.filter(_.supports(requires)))(body)

  /** Registers `body` once per solver that does not support `feature`. */
  protected def testWithout(name: String, feature: Feature)(body: Context => Unit): Unit =
    register(name, solverInfos.filterNot(_.supports(Seq(feature))))(body)

  private def register(name: String, infos: Seq[SolverInfo])(body: Context => Unit): Unit = {
    // Workaround for a compiler crash caused by calling super.test
    def superTest(self: AnyFunSuite, name: String)(body: => Unit): Unit = self.test(name)(body)
    def superIgnore(self: AnyFunSuite, name: String)(body: => Unit): Unit = self.ignore(name)(body)

    for (info <- infos) {
      val testName = s"$name solver=${info.name}"
      if (info.knownIssues.contains(name)) {
        superIgnore(this, s"$testName (known issue: ${info.knownIssues(name)})")(())
      } else if (info.skipped.contains(name)) {
        superIgnore(this, s"$testName (skipped: ${info.skipped(name)})")(())
      } else if (info.available() && info.groundOnly.contains(name)) {
        superTest(this, s"$testName (ground checks only: ${info.groundOnly(name)})") {
          limitingJvmProcesses(info) {
            groundOnly.withValue(true)(withBatchedChecks(info.batchSize)(body(contextFor(info.name))))
          }
        }
      } else if (info.available()) {
        superTest(this, testName)(limitingJvmProcesses(info)(withBatchedChecks(info.batchSize)(body(contextFor(info.name)))))
      } else if (requiredSolvers(info.name)) {
        superTest(this, testName)(fail(s"Solver ${info.name} is required but isn't available"))
      } else {
        superIgnore(this, testName)(())
      }
    }
  }
}
