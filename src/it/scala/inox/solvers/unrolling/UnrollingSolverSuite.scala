/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

/** Checks the unrolling solver's options and the parts of its procedure that the scripts of the
  * other unrolling suites don't reach: checks without model guidance, lucky models, unrolling
  * bounds and factors, quantifiers outside of the supported fragment, the finite range check,
  * the equality of functions without arguments, closures under conditions, declarations,
  * pushes and pops, and the debug output.
  */
class UnrollingSolverSuite extends UnrollingTestSuite with DatastructureUtils {
  import inox.trees._
  import inox.trees.dsl._
  import SolverResponses._

  // Several tests compare functions, which needs a function equality other than the default
  override def configurations = configuredSolvers.map { solver =>
    Seq(optSelectedSolvers(Set(solver)), optTimeout(300), optFunctionEquality(FunctionEquality.Intensional))
  }

  override protected def optionsString(options: Options): String =
    "solvr=" + options.findOptionOrDefault(optSelectedSolvers).head

  val I = IntegerType()
  def int(i: Int): Expr = IntegerLiteral(i)

  /** `down(x) = if (x > 0) down(x - 1) else 0`, which is 0 everywhere but needs `x` unfoldings. */
  val downID = FreshIdentifier("down")
  val down = mkFunDef(downID)() { _ => (
    Seq("x" :: I), I, { case Seq(x) =>
      if_ (x > int(0)) {
        E(downID)(x - int(1))
      } else_ {
        int(0)
      }
    })
  }

  val lengthID = FreshIdentifier("length")
  val lengthFd = mkFunDef(lengthID)("A") { case Seq(aT) => (
    Seq("l" :: T(listID)(aT)), I, { case Seq(l) =>
      if_ (l `is` consID) {
        int(1) + E(lengthID)(aT)(l.getField(tail))
      } else_ {
        int(0)
      }
    })
  }

  /** `constant() = () => 1`, a lambda that only exists once `constant` is unfolded. */
  val constantID = FreshIdentifier("constant")
  val constant = mkFunDef(constantID)() { _ => (
    Seq(), FunctionType(Seq(), I), { _ => Lambda(Seq(), int(1)) })
  }

  /** `pick(n, c) = if (n > 0) pick(n - 1, c) else (a => a + c)`, whose unfoldings each define the
    * same lambda, on a path of their own. */
  val pickID = FreshIdentifier("pick")
  val pick = mkFunDef(pickID)() { _ => (
    Seq("n" :: I, "c" :: I), I =>: I, { case Seq(n, c) =>
      if_ (n > int(0)) {
        E(pickID)(n - int(1), c)
      } else_ {
        \("a" :: I)(a => a + c)
      }
    })
  }

  /** `force(k) = k()`, which applies the argument-less function it is given. */
  val forceID = FreshIdentifier("force")
  val force = mkFunDef(forceID)() { _ => (
    Seq("k" :: FunctionType(Seq(), I)), I, { case Seq(k) => Application(k, Seq()) })
  }

  /** `guarded(z) = () => if (z > 0) error else z`, a lambda that only exists once `guarded` is
    * unfolded, and whose body may fail, so that it isn't normalized to `() => z`. */
  val guardedID = FreshIdentifier("guarded")
  val guarded = mkFunDef(guardedID)() { _ => (
    Seq("z" :: I), FunctionType(Seq(), I), { case Seq(z) =>
      Lambda(Seq(), IfExpr(z > int(0), Error(I, "positive"), z))
    })
  }

  given symbols: Symbols = baseSymbols.withFunctions(Seq(down, lengthFd, constant, pick, force, guarded))
  val program = InoxProgram(symbols)

  /** Checks `expr` under `config`, with the options of the test and `opts`. */
  def check(expr: Expr, config: CheckConfiguration, opts: OptionValue[?]*)(using ctx: Context): SolverResponse[program.Model, Set[Expr]] =
    checkAssuming(expr, Configuration(model = config == Model, unsatAssumptions = false), opts*)

  /** Checks `expr` under `config`, with no assumptions. */
  def checkAssuming(expr: Expr, config: Configuration, opts: OptionValue[?]*)(using ctx: Context): SolverResponse[program.Model, Set[Expr]] = {
    val factory = program.getSolver(ctx.withOpts(opts*))
    val solver = factory.getNewSolver()
    try {
      solver.assertCnstr(expr)
      solver.checkAssumptions(config)(Set.empty)
    } finally {
      factory.reclaim(solver)
    }
  }

  def value(model: program.Model, v: Variable): Expr =
    model.vars.getOrElse(v.toVal, fail(s"No value for $v in $model"))

  def errors(using ctx: Context): List[String] = ctx.reporter.asInstanceOf[TestSilentReporter].lastErrors

  val x = Variable.fresh("x", I)
  val y = Variable.fresh("y", I)

  test("checks without models unroll until the proof check fails") {
    // The first search, with blocked calls, is unsatisfiable, as `down(x)` is blocked for `x > 3`.
    val clause = E(downID)(x) === int(0) && x > int(3)
    assert(check(clause, Simple, optIgnoreModels(true)) == Sat)
    // A model is requested but ignored, so the solver answers with an empty one
    check(clause, Model, optIgnoreModels(true)) match {
      case SatWithModel(model) => assert(model.vars.isEmpty)
      case res => fail(s"Expected an empty model, got $res")
    }
  }

  test("checks without models find unsatisfiable unrollings") {
    val clause = E(downID)(x) === y && y > int(0) && x <= int(3)
    assert(check(clause, Simple, optIgnoreModels(true)) == Unsat)
    assert(check(clause, Simple, optIgnoreModels(true), optUnrollAssumptions(true)) == Unsat)
    checkAssuming(clause, Configuration(model = false, unsatAssumptions = true), optIgnoreModels(true)) match {
      case UnsatWithAssumptions(_) =>
      case res => fail(s"Expected unsat assumptions, got $res")
    }
  }

  test("satisfiable unrollings with and without lucky models") {
    // Every `x > 0` satisfies the clause, so any model of the proof check, which leaves the
    // calls inside of `down` uninterpreted, is valid.
    for (lucky <- Seq(false, true)) {
      check(E(downID)(x) === int(0) && x > int(5), Model, optFeelingLucky(lucky)) match {
        case SatWithModel(model) => value(model, x) match {
          case IntegerLiteral(n) => assert(n > 5)
          case v => fail(s"Unexpected value $v")
        }
        case res => fail(s"Expected a model, got $res (lucky = $lucky)")
      }
    }
    assert(check(E(downID)(x) === int(0) && x > int(5), Simple, optFeelingLucky(true)) == Sat)
  }

  test("unlucky models keep unrolling") {
    val l = Variable.fresh("l", T(listID)(I))
    check(E(lengthID)(I)(l) === int(3), Model, optFeelingLucky(true), optCheckModels(true)) match {
      case SatWithModel(model) =>
        val evaluated = program.getEvaluator.eval(E(lengthID)(I)(value(model, l)), model)
        assert(evaluated.result == Some(int(3)))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("lucky models whose validation times out leave the counterexample to the search") {
    // The validation of every lucky model is given up at once, so the model comes from the search
    val l = Variable.fresh("l", T(listID)(I))
    check(E(lengthID)(I)(l) === int(3), Model, optFeelingLucky(true), optLuckyTimeout(0), optCheckModels(true)) match {
      case SatWithModel(model) =>
        val evaluated = program.getEvaluator.eval(E(lengthID)(I)(value(model, l)), model)
        assert(evaluated.result == Some(int(3)))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("lucky models whose validation exceeds the lucky work leave the counterexample to the search") {
    // With resource limits, the lucky work bounds the validation instead of the timeout: the
    // smallest work allows a single function call, too few to evaluate the length of the list
    val l = Variable.fresh("l", T(listID)(I))
    check(E(lengthID)(I)(l) === int(3), Model, optFeelingLucky(true), optLuckyWork(0.0), optLuckyTimeout(0),
        smtlib.optZ3Rlimit(10), smtlib.optCVC4Rlimit(10), smtlib.optCVC5Rlimit(10), optCheckModels(true)) match {
      case SatWithModel(model) =>
        val evaluated = program.getEvaluator.eval(E(lengthID)(I)(value(model, l)), model)
        assert(evaluated.result == Some(int(3)))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("models give types to the type parameters they leave empty") {
    // Only models in which `U` is empty satisfy the clause, and `V` has values
    val U = TypeParameter.fresh("U")
    val V = TypeParameter.fresh("V")
    val g = Variable.fresh("g", U =>: I)
    val clause = forall("w" :: U)(w => g(w) > g(w)) && !forall("w" :: V)(_ => BooleanLiteral(false))
    for (checkModels <- Seq(false, true)) {
      check(clause, Model, optCheckModels(checkModels)) match {
        case SatWithModel(model) =>
          assert(model.types.keySet == Set(U))
          assert(program.getEvaluator.eval(clause, model).result == Some(BooleanLiteral(true)))
          assert(model.toString.contains("type " + U.id.name))
        case res => fail(s"Expected a model, got $res (check models = $checkModels)")
      }
    }
  }

  test("models with empty type parameters are found before everything is unrolled") {
    // `length(l)` unrolls forever, but the model check already shows that only an empty `U`
    // satisfies the clause
    val U = TypeParameter.fresh("U")
    val l = Variable.fresh("l", T(listID)(I))
    val clause = forall("w" :: U)(_ => BooleanLiteral(false)) && E(lengthID)(I)(l) >= int(0)
    check(clause, Model, optTimeout(5)) match {
      case SatWithModel(model) => assert(model.types.keySet == Set(U))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("the unrolling bound stops the search") {
    val clause = E(downID)(x) === y && y > int(0) && x <= int(5)
    for (bound <- Seq(0, 1, 3)) {
      assert(check(clause, Simple, optUnrollBound(bound)) == Unknown, s"bound = $bound")
    }
    assert(check(clause, Simple, optUnrollBound(10)) == Unsat)
    assert(check(clause, Simple, optUnrollBound(-1)) == Unsat)

    val l = Variable.fresh("l", T(listID)(I))
    assert(check(E(lengthID)(I)(l) === int(4), Simple, optUnrollBound(2)) == Unknown)
    assert(check(E(lengthID)(I)(l) === int(4), Simple, optUnrollBound(10)) == Sat)
  }

  test("the unrolling factor unfolds several times between checks") {
    val clause = E(downID)(x) === y && y > int(0) && x <= int(5)
    for (factor <- Seq(1, 2, 7)) {
      assert(check(clause, Simple, optUnrollFactor(factor)) == Unsat, s"factor = $factor")
    }
    // With 3 unfoldings per round, a bound of 2 rounds suffices
    assert(check(clause, Simple, optUnrollFactor(3), optUnrollBound(2)) == Unsat)
  }

  test("models of quantifiers over function calls aren't trusted") {
    // `down` is 0 everywhere, but models can't show that a quantifier over calls holds.
    val clause = forall("z" :: I)(z => E(downID)(z) === int(0))
    assert(check(clause, Model) == Unknown)
    assert(check(clause, Model, optSilentErrors(false)) == Unknown)
    assert(errors.exists(_.contains("does not fit in supported fragment")), errors)
    assert(errors.exists(_.contains("complex matchers")), errors)
  }

  test("models of quantifiers over lambdas aren't trusted") {
    val f = Variable.fresh("f", I =>: I)
    val clause = f === \("a" :: I)(a => a + int(1)) && forall("z" :: I)(z => f(z) > z)
    assert(check(clause, Model) == Unknown)
  }

  test("models of quantifiers over free functions are trusted") {
    val f = Variable.fresh("f", I =>: I)
    val clause = forall("z" :: I)(z => f(z) === int(1)) && f(x) === y
    check(clause, Model, optCheckModels(true)) match {
      case SatWithModel(model) => assert(value(model, y) == int(1))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("quantifiers with matchers under conditions go through the finite range check") {
    // The matcher `f(f(z))` is only instantiated in the next generation, behind `z > 0`, so a
    // model of the first search must be checked against the matchers that were ignored.
    val f = Variable.fresh("f", I =>: I)
    val body = forall("z" :: I)(z => (z > int(0)) ==> (f(f(z)) === z))
    for (checkModels <- Seq(false, true)) {
      check(body && f(int(1)) === int(2), Model, optCheckModels(checkModels)) match {
        case SatWithModel(model) =>
          val fv = value(model, f)
          val eval = program.getEvaluator
          assert(eval.eval(Application(fv, Seq(int(1))), model).result == Some(int(2)))
          assert(eval.eval(Application(fv, Seq(int(2))), model).result == Some(int(1)))
        case Unknown =>
        case res => fail(s"Expected a model, got $res (checkModels = $checkModels)")
      }
    }
    // f(f(1)) = 1 and f(1) = 2 imply f(2) = 1, so f(f(2)) = 2 contradicts f(2) = 3
    assert(check(body && f(int(1)) === int(2) && f(int(2)) === int(3), Simple) == Unsat)
    assert(check(body && f(int(1)) === int(2) && f(int(2)) === int(3), Simple, optUnrollAssumptions(true)) == Unsat)
  }

  test("quantified bodies with conditional calls go through the finite range check") {
    val f = Variable.fresh("f", I =>: I)
    val body = forall("z" :: I)(z => if_ (z > int(0)) { f(z) === E(downID)(z) } else_ { f(z) === z })
    check(body && f(x) === y && x > int(2), Model) match {
      case SatWithModel(model) => assert(value(model, y) == int(0))
      case Unknown =>
      case res => fail(s"Expected a model, got $res")
    }
    assert(check(body && f(int(3)) === int(1), Simple) == Unsat)
    assert(check(body && f(int(-3)) === int(-3), Simple) != Unsat)
  }

  // Free functions with refined results get type constraints, which relate them to the
  // argument-less lambdas of their type, whether these come before or after them.
  val posVd = ValDef.fresh("v", I)
  val argless = Variable.fresh("f", FunctionType(Seq(), RefinementType(posVd, posVd.toVariable > int(0))))
  val arglessLambda = Lambda(Seq(), y)

  test("argument-less functions are compared with the lambdas of their type") {
    val f = argless
    val ly = arglessLambda
    // Inox compares lambdas structurally, so `f` may be a lambda that returns `y` differently
    assert(check(Application(f, Seq()) === y && !(f === ly), Simple) == Sat)
    assert(check(!(ly === f) && Application(f, Seq()) === y, Simple) == Sat)
    assert(check(!(E(constantID)() === f) && Application(f, Seq()) === int(1), Simple) == Sat)

    assert(check(Application(f, Seq()) === y && f === ly && y <= int(0), Simple) == Unsat)
    assert(check(Application(f, Seq()) === int(2) && f === E(constantID)(), Simple) == Unsat)
    check(Application(f, Seq()) === y && f === ly, Model, optCheckModels(true)) match {
      case SatWithModel(model) => value(model, y) match {
        case IntegerLiteral(n) => assert(n > 0)
        case v => fail(s"Unexpected value $v")
      }
      case res => fail(s"Expected a model, got $res")
    }
  }

  // A free function that returns the value of a pure lambda isn't that lambda when it is another
  // lambda, such as `() => if (false) error else y`, even once the pure lambda is applied. The
  // solver may not find such a model, but it must not refute these queries.
  test("argument-less functions may return the value of a pure lambda without being equal to it") {
    val f = Variable.fresh("f", FunctionType(Seq(), I))
    val ly = arglessLambda
    assert(check(Application(f, Seq()) === y && !(f === ly) && E(forceID)(ly) === y, Simple) != Unsat)
    // `f` is a lambda that the unrolling only finds later
    val later = Application(f, Seq()) === y && !(f === ly) && E(forceID)(ly) === y && f === E(guardedID)(y)
    check(later, Model, optCheckModels(true)) match {
      case SatWithModel(model) => assert(value(model, y) match {
        case IntegerLiteral(n) => n <= 0
        case _ => false
      })
      case res => fail(s"Expected a model, got $res")
    }
  }

  // Argument-less free functions are extracted from the value of their application, here as
  // `() => 1`, which equals `() => y` when `y` is 1. Their models must still differ from the
  // lambdas they are distinct from, or they contradict the query.
  test("models of argument-less functions differ from the lambdas they are distinct from") {
    val f = argless
    val ly = arglessLambda
    val clauses = Seq(
      Application(f, Seq()) === y && !(f === ly),
      !(ly === f) && Application(f, Seq()) === y,
      !(E(constantID)() === f) && Application(f, Seq()) === int(1),
    )
    for (clause <- clauses) {
      check(clause, Model, optCheckModels(true)) match {
        case SatWithModel(model) =>
          val bindings = model.vars.toSeq.map { case (vd, v) => vd -> v }
          val evaluated = program.getEvaluator.eval(bindings.foldRight(clause) { case ((vd, v), e) => Let(vd, v, e) }, model)
          assert(evaluated.result == Some(BooleanLiteral(true)), clause)
        case res => fail(s"Expected a model for $clause, got $res")
      }
    }
  }

  // Functions on `Unit` agree with a lambda on every input once they agree on `()`, like functions
  // with no parameters: distinguishing inputs relate them under extensional equality, and models
  // keep them structurally distinct under intensional equality.
  test("functions on Unit are compared with the lambdas of their type like argument-less ones") {
    val fu = Variable.fresh("fu", FunctionType(Seq(UnitType()), RefinementType(posVd, posVd.toVariable > int(0))))
    val lu = Lambda(Seq(ValDef.fresh("u", UnitType())), y)
    val clause = Application(fu, Seq(UnitLiteral())) === y && !(fu === lu)
    assert(check(clause, Simple, optFunctionEquality(FunctionEquality.Extensional)) == Unsat)
    check(clause, Model, optCheckModels(true)) match {
      case SatWithModel(model) =>
        val bindings = model.vars.toSeq.map { case (vd, v) => vd -> v }
        val evaluated = program.getEvaluator.eval(bindings.foldRight(clause) { case ((vd, v), e) => Let(vd, v, e) }, model)
        assert(evaluated.result == Some(BooleanLiteral(true)))
      case res => fail(s"Expected a model, got $res")
    }
  }

  // Argument-less lambdas whose bodies may fail: an error, a division and an assumption. Their
  // bodies aren't lifted out of the lambdas (see `normalizeStructure`), so argument-less functions
  // are only equal to them when they are these lambdas, which then must not fail.
  val failing = Variable.fresh("g", FunctionType(Seq(), I))
  def failingModel(clause: Expr, opts: OptionValue[?]*)(using ctx: Context): Unit =
    check(clause, Model, (optCheckModels(true) +: opts)*) match {
      case SatWithModel(model) =>
        val bindings = model.vars.toSeq.map { case (vd, v) => vd -> v }
        // The model is evaluated under the same options, which decide how lambdas are normalized
        val evaluated = program.getEvaluator(ctx.withOpts(opts*)).eval(bindings.foldRight(clause) { case ((vd, v), e) => Let(vd, v, e) }, model)
        assert(evaluated.result == Some(BooleanLiteral(true)), clause)
      case res => fail(s"Expected a model for $clause, got $res")
    }

  test("argument-less lambdas that fail") {
    val g = Application(failing, Seq())
    val error = Lambda(Seq(), Error(I, "error"))
    val division = Lambda(Seq(), Division(int(1), y))
    val assumption = Lambda(Seq(), Assume(y > int(0), y))

    for (l <- Seq(error, division, assumption)) {
      failingModel(g === int(0) && !(failing === l))
      failingModel(g === int(0) && !(failing === l) && y === int(0))
    }

    assert(check(g === int(0) && failing === error, Simple) == Unsat)
    assert(check(g === int(2) && failing === division && y === int(1), Simple) == Unsat)
    failingModel(g === int(1) && failing === division && y === int(1))
    assert(check(g === int(0) && failing === assumption && y === int(0), Simple) == Unsat)
    assert(check(g === int(2) && failing === assumption && y === int(1), Simple) == Unsat)
    // The model of `g` is `() => assume(true, 1)`, which must keep the structure of `assumption`
    failingModel(g === int(1) && failing === assumption && y === int(1))
  }

  test("argument-less lambdas that fail under assume-checked") {
    val g = Application(failing, Seq())
    val error = Lambda(Seq(), Error(I, "error"))
    val division = Lambda(Seq(), Division(int(1), y))
    val assumption = Lambda(Seq(), Assume(y > int(0), y))

    for (l <- Seq(error, assumption)) {
      failingModel(g === int(0) && !(failing === l), optAssumeChecked(true))
    }
    // The division is lifted out of its lambda, so `g` must differ from its result, which the
    // solver may choose at a division by zero, whose model then fails
    assert(check(g === int(0) && !(failing === division), Simple, optAssumeChecked(true)) != Unsat)

    assert(check(g === int(0) && failing === error, Simple, optAssumeChecked(true)) == Unsat)
    assert(check(g === int(2) && failing === division && y === int(1), Simple, optAssumeChecked(true)) == Unsat)
    failingModel(g === int(1) && failing === division && y === int(1), optAssumeChecked(true))
    failingModel(g === int(1) && failing === assumption && y === int(1), optAssumeChecked(true))
  }

  test("closures under path conditions") {
    // The lambda's closure `down(x)` is only defined when `x > 0`
    val g = Variable.fresh("g", I =>: I)
    val lambda = if_ (x > int(0)) {
      \("a" :: I)(a => a + E(downID)(x))
    } else_ {
      \("a" :: I)(a => a - int(1))
    }
    val clause = let("g" :: (I =>: I), lambda)(g => g(int(1)) === y)
    check(clause && x > int(2), Model, optCheckModels(true)) match {
      case SatWithModel(model) => assert(value(model, y) == int(1))
      case res => fail(s"Expected a model, got $res")
    }
    check(clause && x < int(0), Model, optCheckModels(true)) match {
      case SatWithModel(model) => assert(value(model, y) == int(0))
      case res => fail(s"Expected a model, got $res")
    }
    assert(check(clause && x > int(2) && x < int(6) && !(y === int(1)), Simple) == Unsat)
  }

  test("closures under conditions inside of lambdas") {
    // `down(x)` doesn't depend on the parameter, so it is lifted out of the lambda, together
    // with the condition under which the lambda's body evaluates it.
    val g = Variable.fresh("g", I =>: I)
    val lambda = \("a" :: I)(a => if_ (x > int(0)) { a + E(downID)(x) } else_ { a })
    val clause = g === lambda && g(int(1)) === y
    for (bound <- Seq(-3, 3)) {
      check(clause && x === int(bound), Model, optCheckModels(true)) match {
        case SatWithModel(model) => assert(value(model, y) == int(1))
        case res => fail(s"Expected a model, got $res")
      }
      assert(check(clause && x === int(bound) && !(y === int(1)), Simple) == Unsat)
    }
  }

  test("lambdas defined on different paths are equal when their closures are") {
    val c = Variable.fresh("c", I)
    val d = Variable.fresh("d", I)
    val bounded = x >= int(0) && x <= int(3) && y >= int(0) && y <= int(3)
    assert(check(bounded && !(E(pickID)(x, c) === E(pickID)(y, c)), Simple) == Unsat)
    assert(check(bounded && E(pickID)(x, c) === E(pickID)(y, d) && !(c === d), Simple) == Unsat)
    check(bounded && !(E(pickID)(x, c) === E(pickID)(y, d)), Model, optCheckModels(true)) match {
      case SatWithModel(model) => assert(value(model, c) != value(model, d))
      case res => fail(s"Expected a model, got $res")
    }
  }

  test("copies of a lambda on different paths add a constant number of clauses") {
    // Each unfolding of `pick` defines a copy of the same lambda. The copies are equated through a
    // shared symbol, rather than to each other, so the unfoldings don't grow with the previous ones.
    class RecordingReporter extends DefaultReporter(Set(DebugSectionSolver)) {
      val messages = scala.collection.mutable.ListBuffer.empty[String]
      override def doEmit(msg: Message): Unit = messages += msg.msg.toString
      override def doEmit(msg: ProgressMessage, prevLength: Int): String = msg.msg.toString
    }
    val unfolding = """Unrolling behind pick\(.*\(([0-9]+)\)""".r
    val c = Variable.fresh("c", I)
    for (equality <- FunctionEquality.values) {
      val reporter = new RecordingReporter
      given Context = Context(reporter, new utils.InterruptManager(reporter), summon[Context].options)
      val res = check(E(pickID)(x, c)(int(0)) === y && x === int(8), Model, optFunctionEquality(equality))
      assert(res.isSAT, s"Unexpected result $res under $equality")
      val sizes = reporter.messages.toSeq.collect { case unfolding(size) => size.toInt }
      assert(sizes.size >= 9, s"Unexpected unfoldings $sizes under $equality")
      assert(sizes.tail.distinct.size == 1, s"Unfoldings grow under $equality: $sizes")
    }
  }

  test("declared variables are constrained by their types") {
    val vd = ValDef.fresh("v", I)
    val pos = ValDef.fresh("p", RefinementType(vd, E(downID)(vd.toVariable) === int(0) && vd.toVariable > int(2)))
    val factory = program.getSolver(summon[Context])
    val solver = factory.getNewSolver()
    try {
      solver.declare(pos)
      solver.assertCnstr(pos.toVariable < int(5))
      solver.check(Model) match {
        case SatWithModel(model) => model.vars(pos) match {
          case IntegerLiteral(n) => assert(n > 2 && n < 5)
          case v => fail(s"Unexpected value $v")
        }
        case res => fail(s"Expected a model, got $res")
      }
      solver.assertCnstr(pos.toVariable < int(3))
      assert(solver.check(Simple) == Unsat)
    } finally {
      factory.reclaim(solver)
    }
  }

  test("quantifiers and lambdas across pushes, pops and resets") {
    val f = Variable.fresh("f", I =>: I)
    val g = Variable.fresh("g", I =>: I)
    val factory = program.getSolver(summon[Context])
    val solver = factory.getNewSolver()
    try {
      solver.assertCnstr(f(int(1)) === int(2))
      solver.push()
      solver.assertCnstr(forall("z" :: I)(z => f(z) === int(1)))
      assert(solver.check(Simple) == Unsat)
      solver.pop()
      assert(solver.check(Simple) == Sat)

      solver.push()
      solver.assertCnstr(g === \("a" :: I)(a => a + int(1)) && g(x) === f(x) && x === int(1))
      solver.assertCnstr(forall("z" :: I)(z => (z > int(5)) ==> (f(z) === g(z))))
      // The quantifier relates `f` to a lambda, so its models aren't trusted
      assert(solver.check(Model) == Unknown)
      solver.assertCnstr(f(int(7)) === int(7))
      assert(solver.check(Simple) == Unsat)
      solver.pop()
      assert(solver.check(Simple) == Sat)

      solver.reset()
      solver.assertCnstr(forall("z" :: I)(z => f(z) === int(1)))
      assert(solver.check(Simple) == Sat)
      solver.assertCnstr(f(int(1)) === int(2))
      assert(solver.check(Simple) == Unsat)
    } finally {
      factory.reclaim(solver)
    }
  }

  test("scopes survive quantifier promotion and set declarations") {
    val f = Variable.fresh("f", I =>: I)
    val s = Variable.fresh("s", SetType(IntegerType()))
    // The matcher `f(f(z))` is ignored at first, so the search promotes the quantifier
    val body = forall("z" :: I)(z => (z > int(0)) ==> (f(f(z)) === z))
    val factory = program.getSolver(summon[Context])
    val solver = factory.getNewSolver()
    try {
      for (_ <- 1 to 2) {
        solver.push()
        solver.assertCnstr(body && f(int(1)) === int(2) && f(int(2)) === int(3))
        assert(solver.check(Simple) == Unsat)
        solver.pop()

        // The first set in a scope declares the set sort, which must outlive the scope
        solver.push()
        solver.assertCnstr(ElementOfSet(int(1), s) && Not(ElementOfSet(int(1), s)))
        assert(solver.check(Simple) == Unsat)
        solver.pop()
      }
    } finally {
      factory.reclaim(solver)
    }
  }

  test("debug output of the unrolling procedure") {
    // Everything that the procedure logs is only built when the solver section is debugged
    class RecordingReporter extends DefaultReporter(Set(DebugSectionSolver)) {
      val messages = scala.collection.mutable.ListBuffer.empty[String]
      override def doEmit(msg: Message): Unit = messages += msg.msg.toString
      override def doEmit(msg: ProgressMessage, prevLength: Int): String = msg.msg.toString
    }
    val reporter = new RecordingReporter
    given ctx: Context = Context(reporter, new utils.InterruptManager(reporter), summon[Context].options)

    val f = Variable.fresh("f", I =>: I)
    val l = Variable.fresh("l", T(listID)(I))
    val vd = ValDef.fresh("v", I)
    val pos = Variable.fresh("p", RefinementType(vd, vd.toVariable > int(0)))
    val queries: Seq[(Expr, Seq[OptionValue[?]], SolverResponse[?, ?] => Boolean)] = Seq(
      (E(downID)(x) === y && y > int(0) && x <= int(3), Seq(), _ == Unsat),
      (E(downID)(x) === int(0) && x > int(5), Seq(optFeelingLucky(true)), _.isSAT),
      (E(lengthID)(I)(l) === int(2), Seq(optModelFinding(1), optUnrollAssumptions(true)), _.isSAT),
      (forall("z" :: I)(z => (z > int(0)) ==> (f(f(z)) === z)) && f(int(1)) === int(2) && f(int(2)) === int(3), Seq(), _ == Unsat),
      (forall("z" :: I)(z => f(z) === pos) && f(x) === int(0), Seq(optCheckModels(true)), _ == Unsat),
      (let("g" :: (I =>: I), \("a" :: I)(a => a + E(downID)(x)))(g => g(int(1)) === y) && x === int(2), Seq(optCheckModels(true)), _.isSAT),
      (!(E(constantID)() === Lambda(Seq(), y)) && y === int(2), Seq(), _.isSAT),
      (E(downID)(x) === y && y > int(0) && x <= int(3), Seq(optIgnoreModels(true)), _ == Unsat),
    )
    for ((query, opts, expected) <- queries) {
      reporter.messages.clear()
      val res = check(query, Model, opts*)
      assert(expected(res), s"Unexpected result $res for $query")
      assert(reporter.messages.nonEmpty, query)
    }
  }
}
