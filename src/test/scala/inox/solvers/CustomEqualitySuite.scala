/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import Feature._

/** Equalities on quotients (`IsQuotient`): the sorts of a program, and
  * those of the encodings of bags on the solvers that use the `BagEncoder`, and of reals and sets
  * on Princess.
  *
  * Structurally different values that the equality relates (e.g. the encodings of `a ∪ b` and
  * `b ∪ a`) must be equal wherever they appear: nested within tuples and ADTs, including sorts that
  * recurse through other sorts, as arguments of functions, within closures, and so on. Models are
  * checked by evaluation, so a spurious counterexample fails the test instead of returning
  * `Unknown`, and the evaluator must agree with the solvers.
  */
class CustomEqualitySuite extends SolverTestSuite {
  import inox.trees.{given, _}
  import inox.trees.dsl.{given, _}
  import SolverResponses._

  val boxID = FreshIdentifier("Box")
  val boxCons = FreshIdentifier("Box")
  val boxSort = mkSort(boxID)() { _ =>
    Seq((boxCons, Seq(ValDef(FreshIdentifier("b"), BagType(IntegerType())))))
  }

  val countID = FreshIdentifier("count")
  val countFd = mkFunDef(countID)() { _ => (
    Seq("x" :: BagType(IntegerType())), IntegerType(), {
      case Seq(x) => MultiplicityInBag(E(BigInt(1)), x)
    })
  }

  val pickID = FreshIdentifier("pick")
  val pickFd = mkFunDef(pickID)() { _ => (
    Seq("x" :: BagType(IntegerType())), IntegerType(), {
      case Seq(x) =>
        val r = "r" :: IntegerType()
        exprOps.uninterpretedCall("pick", Seq(), Seq(x.asInstanceOf[Variable].toVal),
          RefinementType(r, r.toVariable > MultiplicityInBag(E(BigInt(1)), x)))
    })
  }

  val listID = FreshIdentifier("List")
  val consID = FreshIdentifier("Cons")
  val nilID = FreshIdentifier("Nil")
  val headID = FreshIdentifier("head")
  val tailID = FreshIdentifier("tail")
  val listSort = mkSort(listID)("A") { case Seq(aT) => Seq(
    (nilID, Seq()),
    (consID, Seq(ValDef(headID, aT), ValDef(tailID, T(listID)(aT)))))
  }

  /** Whether `x` is an element of `l`, which compares elements with the equality of `A`. */
  val containsID = FreshIdentifier("contains")
  val containsFd = mkFunDef(containsID)("A") { case Seq(aT) => (
    Seq("l" :: T(listID)(aT), "x" :: aT), BooleanType(), {
      case Seq(l, x) =>
        (l `is` consID) && (Equals(l.getField(headID), x) || E(containsID)(aT)(l.getField(tailID), x))
    })
  }

  /** The sum of the multiplicities of 1 in the bags of `l`. */
  val totalID = FreshIdentifier("total")
  val totalFd = mkFunDef(totalID)() { _ => (
    Seq("l" :: T(listID)(BagType(IntegerType()))), IntegerType(), {
      case Seq(l) =>
        if_ (l `is` consID) {
          MultiplicityInBag(E(BigInt(1)), l.getField(headID)) + E(totalID)(l.getField(tailID))
        } else_ {
          E(BigInt(0))
        }
    })
  }

  /** The elements of `l`. */
  val contentID = FreshIdentifier("content")
  val contentFd = mkFunDef(contentID)() { _ => (
    Seq("l" :: T(listID)(IntegerType())), BagType(IntegerType()), {
      case Seq(l) =>
        if_ (l `is` consID) {
          BagAdd(E(contentID)(l.getField(tailID)), l.getField(headID))
        } else_ {
          FiniteBag(Seq(), IntegerType())
        }
    })
  }

  /** The two lists that `split` makes of `l`, which have the elements of `l` together. */
  def halves(l: Expr): Expr = {
    val LT = T(listID)(IntegerType())
    val t = Variable.fresh("t", TupleType(Seq(LT, LT)))
    if_ ((l `is` consID) && (l.getField(tailID) `is` consID)) {
      Let(t.toVal, E(splitID)(l.getField(tailID).getField(tailID)), Tuple(Seq(
        ADT(consID, Seq(IntegerType()), Seq(l.getField(headID), TupleSelect(t, 1))),
        ADT(consID, Seq(IntegerType()), Seq(l.getField(tailID).getField(headID), TupleSelect(t, 2))))))
    } else_ {
      Tuple(Seq(l, ADT(nilID, Seq(IntegerType()), Seq())))
    }
  }
  def sameContent(l: Expr, res: Expr): Expr =
    Equals(E(contentID)(l), BagUnion(E(contentID)(TupleSelect(res, 1)), E(contentID)(TupleSelect(res, 2))))

  /** `l` split into two lists, where its recursive calls are assumed to preserve the elements. */
  lazy val splitID = FreshIdentifier("split")
  lazy val splitFd = mkFunDef(splitID)() { _ => (
    Seq("l" :: T(listID)(IntegerType())), TupleType(Seq(T(listID)(IntegerType()), T(listID)(IntegerType()))), {
      case Seq(l) =>
        val res = Variable.fresh("res", TupleType(Seq(T(listID)(IntegerType()), T(listID)(IntegerType()))))
        Let(res.toVal, halves(l), Assume(sameContent(l, res), res))
    })
  }

  /** The multiplicity of 1 in `x`, behind `n` recursive calls. No number of unfoldings relates the
    * calls on two bags when `n` is free. */
  val deepID = FreshIdentifier("deep")
  val deepFd = mkFunDef(deepID)() { _ => (
    Seq("x" :: BagType(IntegerType()), "n" :: IntegerType()), IntegerType(), {
      case Seq(x, n) =>
        if_ (n <= E(BigInt(0))) { MultiplicityInBag(E(BigInt(1)), x) } else_ { E(deepID)(x, n - E(BigInt(1))) }
    })
  }

  /** `x`, behind `n` recursive calls. */
  val keepID = FreshIdentifier("keep")
  val keepFd = mkFunDef(keepID)() { _ => (
    Seq("x" :: BagType(IntegerType()), "n" :: IntegerType()), BagType(IntegerType()), {
      case Seq(x, n) => if_ (n <= E(BigInt(0))) { x } else_ { E(keepID)(x, n - E(BigInt(1))) }
    })
  }

  /** Two functions that call `deep`, so that its calls are unfolded after their own. */
  val leftID = FreshIdentifier("left")
  val rightID = FreshIdentifier("right")
  val Seq(leftFd, rightFd) = Seq(leftID, rightID).map(id => mkFunDef(id)() { _ => (
    Seq("x" :: BagType(IntegerType()), "n" :: IntegerType()), IntegerType(), {
      case Seq(x, n) => E(deepID)(x, n)
    })
  })

  /** Whether `x` and `y` are equal, behind two calls, so that their equality is unfolded after the
    * calls of the formula. */
  val sameID = FreshIdentifier("same")
  val laterID = FreshIdentifier("later")
  val sameFd = mkFunDef(sameID)() { _ => (
    Seq("x" :: BagType(IntegerType()), "y" :: BagType(IntegerType())), BooleanType(), {
      case Seq(x, y) => Equals(x, y)
    })
  }
  val laterFd = mkFunDef(laterID)() { _ => (
    Seq("x" :: BagType(IntegerType()), "y" :: BagType(IntegerType())), BooleanType(), {
      case Seq(x, y) => E(sameID)(x, y)
    })
  }

  // Key(n, tag): keys are equal when their `n` are, whatever their `tag`
  val keyID = FreshIdentifier("Key")
  val keyCons = FreshIdentifier("Key")
  val keyNID = FreshIdentifier("n")
  val keyTagID = FreshIdentifier("tag")
  val keyEqID = FreshIdentifier("keyEq")
  val rawKeyID = FreshIdentifier("RawKey")
  val rawKeyCons = FreshIdentifier("RawKey")
  val keyRawID = FreshIdentifier("raw")
  val rawKeySort = mkSort(rawKeyID)() { _ =>
    Seq((rawKeyCons, Seq(ValDef(keyNID, IntegerType()), ValDef(keyTagID, IntegerType()))))
  }
  val keySort = mkSort(keyID, IsQuotient(keyEqID))() { _ => Seq((keyCons, Seq(ValDef(keyRawID, T(rawKeyID)())))) }
  val keyEqFd = mkFunDef(keyEqID)() { _ => (
    Seq("x" :: T(rawKeyID)(), "y" :: T(rawKeyID)()), BooleanType(), {
      case Seq(x, y) => Equals(x.getField(keyNID), y.getField(keyNID))
    })
  }

  // Tagged(elems, tag): equal when they have the same elements, whatever their `tag`, which the
  // equality function says with a quantifier
  val taggedID = FreshIdentifier("Tagged")
  val taggedCons = FreshIdentifier("Tagged")
  val elemsID = FreshIdentifier("elems")
  val tagID = FreshIdentifier("tag")
  val taggedEqID = FreshIdentifier("taggedEq")
  val rawTaggedID = FreshIdentifier("RawTagged")
  val rawTaggedCons = FreshIdentifier("RawTagged")
  val taggedRawID = FreshIdentifier("raw")
  val rawTaggedSort = mkSort(rawTaggedID)() { _ =>
    Seq((rawTaggedCons, Seq(ValDef(elemsID, SetType(IntegerType())), ValDef(tagID, IntegerType()))))
  }
  val taggedSort = mkSort(taggedID, IsQuotient(taggedEqID))() { _ => Seq((taggedCons, Seq(ValDef(taggedRawID, T(rawTaggedID)())))) }
  val taggedEqFd = mkFunDef(taggedEqID)() { _ => (
    Seq("x" :: T(rawTaggedID)(), "y" :: T(rawTaggedID)()), BooleanType(), {
      case Seq(x, y) => forall("k" :: IntegerType())(k =>
        ElementOfSet(k, x.getField(elemsID)) === ElementOfSet(k, y.getField(elemsID)))
    })
  }

  /** Whether 1 is an element of `x`, behind `n` recursive calls. */
  val deepTaggedID = FreshIdentifier("deepTagged")
  val deepTaggedFd = mkFunDef(deepTaggedID)() { _ => (
    Seq("x" :: T(taggedID)(), "n" :: IntegerType()), BooleanType(), {
      case Seq(x, n) =>
        if_ (n <= E(BigInt(0))) { ElementOfSet(E(BigInt(1)), x.getField(taggedRawID).getField(elemsID)) } else_ { E(deepTaggedID)(x, n - E(BigInt(1))) }
    })
  }

  /** Whether `x` and `y` are equal, where the equality is in the body of a function. */
  val sameTaggedID = FreshIdentifier("sameTagged")
  val sameTaggedFd = mkFunDef(sameTaggedID)() { _ => (
    Seq("x" :: T(taggedID)(), "y" :: T(taggedID)()), BooleanType(), {
      case Seq(x, y) => Equals(x, y)
    })
  }

  val wrapID = FreshIdentifier("Wrap")
  val wrapCons = FreshIdentifier("Wrap")
  val wrapSort = mkSort(wrapID)() { _ => Seq((wrapCons, Seq(ValDef(FreshIdentifier("key"), T(keyID)())))) }

  // Tree = Node(kids: List[Tree]) | Leaf(key: Key), which recurses through `List`
  val treeID = FreshIdentifier("Tree")
  val nodeID = FreshIdentifier("Node")
  val leafID = FreshIdentifier("Leaf")
  val treeSort = mkSort(treeID)() { _ => Seq(
    (nodeID, Seq(ValDef(FreshIdentifier("kids"), T(listID)(T(treeID)())))),
    (leafID, Seq(ValDef(FreshIdentifier("key"), T(keyID)()))))
  }

  // T1 = C1(T2) | D1(Key) and T2 = C2(T1) | D2: only T1 holds a key directly
  val t1ID = FreshIdentifier("T1")
  val c1ID = FreshIdentifier("C1")
  val d1ID = FreshIdentifier("D1")
  val t2ID = FreshIdentifier("T2")
  val c2ID = FreshIdentifier("C2")
  val d2ID = FreshIdentifier("D2")
  val t1Sort = mkSort(t1ID)() { _ => Seq(
    (c1ID, Seq(ValDef(FreshIdentifier("t2"), T(t2ID)()))),
    (d1ID, Seq(ValDef(FreshIdentifier("key"), T(keyID)()))))
  }
  val t2Sort = mkSort(t2ID)() { _ => Seq(
    (c2ID, Seq(ValDef(FreshIdentifier("t1"), T(t1ID)()))),
    (d2ID, Seq()))
  }

  // Callback[X](f: X => Int): functions are compared through their identifiers, whatever they take
  val callbackID = FreshIdentifier("Callback")
  val callbackSort = mkSort(callbackID)("X") { case Seq(x) =>
    Seq((FreshIdentifier("Callback"), Seq(ValDef(FreshIdentifier("f"), FunctionType(Seq(x), IntegerType())))))
  }

  // Dep(p: (k: Key, Int)) and Refined(k: { k: Key | true }): keys under the bound variables of dependent types
  val depID = FreshIdentifier("Dep")
  val depCons = FreshIdentifier("Dep")
  val depSort = mkSort(depID)() { _ =>
    Seq((depCons, Seq(ValDef(FreshIdentifier("p"), SigmaType(Seq(ValDef.fresh("k", T(keyID)())), IntegerType())))))
  }
  val refinedID = FreshIdentifier("Refined")
  val refinedCons = FreshIdentifier("Refined")
  val refinedSort = mkSort(refinedID)() { _ =>
    Seq((refinedCons, Seq(ValDef(FreshIdentifier("k"), RefinementType(ValDef.fresh("k", T(keyID)()), BooleanLiteral(true))))))
  }

  // Point(v): the type of its equivalence says what it is with a quantifier, which has no
  // instance in the queries below, as no term is of the form `k == v`
  val pointID = FreshIdentifier("Point")
  val pointCons = FreshIdentifier("Point")
  val pointVID = FreshIdentifier("v")
  val pointEqID = FreshIdentifier("pointEq")
  val rawPointID = FreshIdentifier("RawPoint")
  val rawPointCons = FreshIdentifier("RawPoint")
  val pointRawID = FreshIdentifier("raw")
  val rawPointSort = mkSort(rawPointID)() { _ => Seq((rawPointCons, Seq(ValDef(pointVID, IntegerType())))) }
  val pointSort = mkSort(pointID, IsQuotient(pointEqID))() { _ => Seq((pointCons, Seq(ValDef(pointRawID, T(rawPointID)())))) }
  val pointEqFd = {
    val Seq(x, y) = Seq("x", "y").map(n => ValDef.fresh(n, T(rawPointID)()))
    val r = ValDef.fresh("r", BooleanType())
    val k = ValDef.fresh("k", IntegerType())
    new FunDef(pointEqID, Seq(), Seq(x, y),
      RefinementType(r, Equals(r.toVariable, Forall(Seq(k),
        Equals(Equals(k.toVariable, x.toVariable.getField(pointVID)), Equals(k.toVariable, y.toVariable.getField(pointVID)))))),
      Equals(x.toVariable.getField(pointVID), y.toVariable.getField(pointVID)), Seq())
  }

  override protected def symbols: Symbols =
    NoSymbols.withSorts(Seq(boxSort, listSort, rawKeySort, keySort, rawTaggedSort, taggedSort, wrapSort, treeSort, t1Sort, t2Sort, callbackSort, depSort, refinedSort, rawPointSort, pointSort)).withFunctions(
      Seq(countFd, pickFd, containsFd, totalFd, deepFd, keepFd, leftFd, rightFd, sameFd, laterFd, keyEqFd, taggedEqFd, deepTaggedFd, sameTaggedFd, contentFd, splitFd, pointEqFd))
  given Symbols = symbols

  override protected def solverInfos = super.solverInfos.map { info =>
    // Princess unrolls the quantified bag equality slowly: even "Bag equality" takes ~20s,
    // and nested equalities take minutes, so only its real (and set) equalities are tested here.
    if (info.name == "princess" || info.name == "smt-princess") info.copy(
      unsupported = info.unsupported + Bags,
      knownIssues = info.knownIssues +
        ("Real equality under quantifiers" -> "a single satisfiability check doesn't terminate"))
    // cvc4 and cvc5 share the `BagEncoder`, and bag equalities are slow on cvc4, so only cvc5 runs these.
    else if (info.name == "smt-cvc4") info.copy(unsupported = info.unsupported + Bags)
    else if (info.name == "smt-cvc5") info.copy(knownIssues = info.knownIssues +
      ("Models of lambdas over bags" -> ("the model of a lambda is an application of the lambdas that structure " +
        "normalization lifts out of its body (here, the `Node` of a bag union), so it isn't structurally equal " +
        "to the lambda and model checking rejects it")))
    else info
  }

  // Models are checked by evaluation below, so that invalid models aren't hidden as `Unknown`.
  // Closures are compared structurally, up to the custom equality of their captured values, which
  // needs the intensional semantics of function equality.
  override protected def options = Seq(optCheckModels(false),
    unrolling.optFunctionEquality(unrolling.FunctionEquality.Intensional))

  private def withSolver(ctx: Context)(body: Solver { val program: InoxProgram } => Unit): Unit = {
    val factory = program.getSolver(ctx)
    val s = factory.getNewSolver()
    try body(s) finally factory.reclaim(s)
  }

  /** Checks that `e` is valid. */
  def valid(ctx: Context, e: Expr): Unit = solver(ctx).solveSAT(Not(e)) match {
    case Unsat => // OK
    case SatWithModel(model) => fail(s"Found a counterexample to valid formula ${e.asString}: ${model.vars}")
    case res => fail(s"Couldn't prove ${e.asString}, got $res")
  }

  /** Checks that `e` has a model, and that it is valid.
    *
    * Models that satisfy a positive custom equality (e.g. bag equality, which is quantified)
    * can't be certified by quantifier instantiation alone, so we let the solver check its
    * models by evaluation, as with `--check-models`.
    */
  def satisfiable(ctx: Context, e: Expr): Unit = solver(ctx.withOpts(optCheckModels(true))).solveSAT(e) match {
    case SatWithModel(model) => checkModel(ctx, e, model)
    case res => fail(s"Couldn't find a model for ${e.asString}, got $res")
  }

  /** Checks that the solver neither proves `e` nor finds an invalid model for it.
    *
    * Used where a solver may legitimately give up, e.g. on unsupported features.
    */
  def notRefuted(ctx: Context, e: Expr): Unit = solver(ctx).solveSAT(e) match {
    case Unsat => fail(s"Satisfiable formula ${e.asString} was found unsatisfiable")
    case SatWithModel(model) => checkModel(ctx, e, model)
    case _ => // OK
  }

  /** Checks that the solver neither finds a counterexample to valid `e` (nor an invalid model). */
  def notDisproved(ctx: Context, e: Expr): Unit = solver(ctx).solveSAT(Not(e)) match {
    case SatWithModel(model) => fail(s"Found a counterexample to valid formula ${e.asString}: ${model.vars}")
    case _ => // OK
  }

  def checkModel(ctx: Context, e: Expr, model: inox.Model): Unit = {
    val vars = model.vars.asInstanceOf[Map[ValDef, Expr]].map { case (vd, v) => vd.toVariable -> v }
    program.getEvaluator(ctx).eval(exprOps.replaceFromSymbols(vars, e)).result match {
      case Some(BooleanLiteral(true)) => // OK
      case res => fail(s"Invalid model ${vars.map(p => p._1.asString + " -> " + p._2.asString).mkString(", ")} for ${e.asString}: evaluates to $res")
    }
  }

  val BT = BagType(IntegerType())
  val a = Variable.fresh("a", BT)
  val b = Variable.fresh("b", BT)
  val one = E(BigInt(1))
  val two = E(BigInt(2))
  val ab = BagUnion(a, b)
  val ba = BagUnion(b, a)
  def bag(ks: Int*): Expr = FiniteBag(ks.map(k => E(BigInt(k)) -> one), IntegerType())
  def tup(e: Expr): Expr = Tuple(Seq(e, one))
  def box(e: Expr): Expr = ADT(boxCons, Seq(), Seq(e))
  /** A constant function whose closure holds the value of `e`. */
  def const(e: Expr): Expr = {
    val v = Variable.fresh("v", e.getType)
    Let(v.toVal, e, \("x" :: IntegerType())(_ => v))
  }

  // The equality is stated by the type of its equivalence where it holds, and its unfolding is
  // deferred: the models that the type allows are refuted once the equality and the call are
  // unfolded, when the model fails its check, or its quantifier can't be trusted
  test("Exactly typed equalities are unfolded once a model needs them", ADTs) { ctx =>
    val p = Variable.fresh("p", IntegerType())
    val q = Variable.fresh("q", IntegerType())
    def point(v: Expr) = ADT(pointCons, Seq(), Seq(ADT(rawPointCons, Seq(), Seq(v))))
    val eq = Equals(point(p), point(q))
    for (checkModels <- Seq(true, false)) {
      valid(ctx.withOpts(optAssumeChecked(true), optCheckModels(checkModels)), Implies(eq, Equals(p, q)))
    }
  }

  test("Bag equality", Bags) { ctx =>
    valid(ctx, Equals(ab, ba))
  }

  test("Bag equality within tuples", Bags) { ctx =>
    valid(ctx, Equals(tup(ab), tup(ba)))
    satisfiable(ctx, And(Equals(tup(a), tup(b)), Equals(MultiplicityInBag(one, a), one)))
  }

  test("Bag equality within ADTs", Bags, ADTs) { ctx =>
    valid(ctx, Equals(box(ab), box(ba)))
    valid(ctx, Implies(Equals(box(a), box(b)), Equals(MultiplicityInBag(one, a), MultiplicityInBag(one, b))))
    satisfiable(ctx, And(Equals(box(a), box(b)), Equals(MultiplicityInBag(one, a), one)))
  }

  test("Bag equality within ADTs after a pop", Bags, ADTs) { ctx =>
    // the equality symbol of `Box` and the template that defines it outlive the pop
    withSolver(ctx) { s =>
      s.push()
      s.assertCnstr(Not(Equals(box(ab), box(ba))))
      assert(s.check(Simple).isUNSAT)
      s.pop()
      s.assertCnstr(Not(Equals(box(ba), box(ab))))
      val res = s.check(Simple)
      assert(res.isUNSAT, s"expected UNSAT, got $res")
    }
  }

  test("Bag arguments of functions", Bags) { ctx =>
    valid(ctx, Equals(FunctionInvocation(countID, Seq(), Seq(ab)), FunctionInvocation(countID, Seq(), Seq(ba))))
  }

  test("Bag arguments of functions with a refined uninterpreted call", Bags) { ctx =>
    valid(ctx, Equals(FunctionInvocation(pickID, Seq(), Seq(ab)), FunctionInvocation(pickID, Seq(), Seq(ba))))
  }

  // The calls of `deep` on equal bags are only equal by the congruence of the function: unfolding
  // them never ends, so a bound on the unfoldings turns a missing congruence into a failure.
  val n = Variable.fresh("n", IntegerType())
  def deep(x: Expr, k: Expr = n): Expr = FunctionInvocation(deepID, Seq(), Seq(x, k))
  def bounded(ctx: Context): Context = ctx.withOpts(unrolling.optUnrollBound(10))

  test("Congruence of functions over bags", Bags) { ctx =>
    valid(bounded(ctx), Implies(Equals(a, b), Equals(deep(a), deep(b))))
    notRefuted(bounded(ctx), And(Not(Equals(a, b)), Not(Equals(deep(a), deep(b)))))
  }

  test("Congruence of functions over bags that are called after the equality", Bags) { ctx =>
    valid(bounded(ctx), Implies(Equals(a, b),
      Equals(FunctionInvocation(leftID, Seq(), Seq(a, n)), FunctionInvocation(rightID, Seq(), Seq(b, n)))))
  }

  test("Congruence of functions over bags that are called before the equality", Bags) { ctx =>
    valid(bounded(ctx), Implies(FunctionInvocation(laterID, Seq(), Seq(a, b)), Equals(deep(a), deep(b))))
  }

  test("Congruence of functions over the bags of congruent calls", Bags) { ctx =>
    val m = Variable.fresh("m", IntegerType())
    def keep(x: Expr): Expr = FunctionInvocation(keepID, Seq(), Seq(x, m))
    valid(bounded(ctx), Implies(Equals(a, b), Equals(deep(keep(a)), deep(keep(b)))))
  }

  // The equality of the boxes compares their fields, which only the solver knows to be `a` and `b`.
  test("Congruence of functions over bags within ADTs", Bags, ADTs) { ctx =>
    valid(bounded(ctx), Implies(Equals(box(a), box(b)), Equals(deep(a), deep(b))))
  }

  // Without models, the proof checks get every congruence that waits for one.
  test("Congruence of functions over bags without models", Bags) { ctx =>
    valid(bounded(ctx).withOpts(optIgnoreModels(true)), Implies(Equals(a, b), Equals(deep(a), deep(b))))
  }

  test("Bag arguments of free functions", Bags, Functions) { ctx =>
    val g = Variable.fresh("g", FunctionType(Seq(BT), IntegerType()))
    valid(ctx, Equals(Application(g, Seq(ab)), Application(g, Seq(ba))))
    val distinct = And(
      Equals(Application(g, Seq(BagUnion(bag(2), bag(1)))), one),
      Not(Equals(Application(g, Seq(bag(3))), one)))
    satisfiable(ctx, distinct)
  }

  test("Bag results of free functions", Bags, Functions) { ctx =>
    val g = Variable.fresh("g", FunctionType(Seq(IntegerType()), BT))
    valid(ctx, Equals(BagUnion(Application(g, Seq(one)), a), BagUnion(a, Application(g, Seq(one)))))
  }

  test("Bags within closures", Bags, Functions) { ctx =>
    valid(ctx, Equals(const(ab), const(ba)))
    satisfiable(ctx, Not(Equals(const(a), const(b))))
    satisfiable(ctx, And(Equals(const(a), const(b)), Equals(MultiplicityInBag(one, a), one)))
  }

  test("Bags within maps", Bags, Maps) { ctx =>
    val e = Equals(MapApply(FiniteMap(Seq(one -> ab), bag(), IntegerType(), BT), one), ba)
    // CVC has constant maps of literals only, which the value of a quotient is not
    if (ctx.options.findOptionOrDefault(optSelectedSolvers).head == "smt-cvc5") notDisproved(ctx, e)
    else valid(ctx, e)
  }

  test("Bags as set elements and map keys", Bags, Sets, Maps) { ctx =>
    // Solvers compare set elements and map keys structurally, so these are rejected
    // (or solved natively), but never answered wrongly.
    notDisproved(ctx, ElementOfSet(ba, FiniteSet(Seq(ab), BT)))
    notDisproved(ctx, Equals(MapApply(FiniteMap(Seq(ab -> one), two, BT, IntegerType()), ba), one))
    notRefuted(ctx, And(Equals(FiniteSet(Seq(ab), BT), FiniteSet(Seq(ba), BT)), Not(Equals(a, b))))
    notRefuted(ctx, And(
      Equals(FiniteMap(Seq(ab -> one), two, BT, IntegerType()), FiniteMap(Seq(ba -> one), two, BT, IntegerType())),
      Not(Equals(a, b))))
    notDisproved(ctx, Equals(FiniteMap(Seq(one -> ab), bag(), IntegerType(), BT), FiniteMap(Seq(one -> ba), bag(), IntegerType(), BT)))
  }

  val r = Variable.fresh("r", RealType())
  val half = FractionLiteral(1, 2)
  val twice = FractionLiteral(2, 1)

  test("Real equality within tuples", Reals) { ctx =>
    valid(ctx, Equals(tup(Plus(r, r)), tup(Times(twice, r))))
    satisfiable(ctx, And(Equals(tup(Plus(r, r)), tup(Times(twice, r))), Equals(r, half)))
  }

  test("Reals within closures", Reals, Functions) { ctx =>
    valid(ctx, Equals(const(Plus(r, r)), const(Times(twice, r))))
    satisfiable(ctx, And(Equals(const(Plus(r, r)), const(Times(twice, r))), Equals(r, half)))
  }

  test("Real arguments of free functions", Reals, Functions) { ctx =>
    val h = Variable.fresh("h", FunctionType(Seq(RealType()), IntegerType()))
    valid(ctx, Equals(Application(h, Seq(Plus(r, r))), Application(h, Seq(Times(twice, r)))))
  }

  test("Set equality within tuples", Sets) { ctx =>
    val s = Variable.fresh("s", SetType(IntegerType()))
    val t = Variable.fresh("t", SetType(IntegerType()))
    valid(ctx, Equals(tup(SetUnion(s, t)), tup(SetUnion(t, s))))
  }

  def nil(tpe: Type): Expr = ADT(nilID, Seq(tpe), Seq())
  def cons(h: Expr, t: Expr): Expr = ADT(consID, Seq(h.getType), Seq(h, t))
  def list(es: Expr*): Expr = es.foldRight(nil(es.head.getType))(cons)
  def contains(l: Expr, x: Expr): Expr = FunctionInvocation(containsID, Seq(x.getType), Seq(l, x))
  def total(l: Expr): Expr = FunctionInvocation(totalID, Seq(), Seq(l))
  def count(e: Expr): Expr = MultiplicityInBag(one, e)

  test("Bags within recursive ADTs", Bags, ADTs) { ctx =>
    valid(ctx, Equals(list(a, ab), list(a, ba)))
    valid(ctx, Not(Equals(list(ab), list(ab, ab))))
    val l = Variable.fresh("l", T(listID)(BT))
    val m = Variable.fresh("m", T(listID)(BT))
    valid(ctx, Implies(And(Equals(l, cons(ab, m)), Equals(m, list(a))), Equals(l, list(ba, a))))
    satisfiable(ctx, andJoin(Seq(Equals(l, m), IsConstructor(l, consID), Equals(count(ADTSelector(l, headID)), two))))
    satisfiable(ctx, And(Not(Equals(l, m)), Equals(total(l), total(m))))
  }

  test("Bags within recursive ADTs in function calls", Bags, ADTs) { ctx =>
    valid(ctx, Equals(total(list(ab, a)), total(list(ba, a))))
    val l = Variable.fresh("l", T(listID)(BT))
    valid(ctx, Implies(Equals(l, list(ab, b)), Equals(total(l), Plus(count(a), Times(two, count(b))))))
  }

  test("Bag equality in generic functions", Bags, ADTs) { ctx =>
    valid(ctx, contains(list(ab), ba))
    valid(ctx, Implies(contains(list(a), b), Equals(count(a), count(b))))
  }

  test("Real equality in generic functions", Reals, ADTs) { ctx =>
    valid(ctx, contains(list(half, Plus(r, r)), Times(twice, r)))
    val nonlinear = And(contains(list(Plus(r, r)), r), Equals(Times(r, r), r))
    satisfiable(ctx, nonlinear)
    valid(ctx, Equals(list(Plus(r, half)), list(Plus(half, r))))
  }

  test("Bag equality under quantifiers", Bags, Functions, Quantifiers) { ctx =>
    val g = Variable.fresh("g", FunctionType(Seq(IntegerType()), BT))
    val h = Variable.fresh("h", FunctionType(Seq(IntegerType()), BT))
    val x = Variable.fresh("x", IntegerType())
    valid(ctx, Implies(
      Forall(Seq(x.toVal), Equals(Application(g, Seq(x)), Application(h, Seq(x)))),
      Equals(BagUnion(Application(g, Seq(one)), a), BagUnion(a, Application(h, Seq(one))))))
    valid(ctx, Implies(
      Forall(Seq(x.toVal), Equals(tup(Application(g, Seq(x))), tup(ab))),
      Equals(tup(Application(g, Seq(two))), tup(ba))))
  }

  test("Quantifiers over bags", Bags, Functions, Quantifiers) { ctx =>
    val f = Variable.fresh("f", FunctionType(Seq(BT), IntegerType()))
    val s = Variable.fresh("s", BT)
    valid(ctx, Implies(
      Forall(Seq(s.toVal), Equals(Application(f, Seq(s)), count(s))),
      Equals(Application(f, Seq(ab)), Application(f, Seq(ba)))))
    valid(ctx, Implies(
      Forall(Seq(s.toVal), Equals(Application(f, Seq(s)), count(s))),
      Equals(Application(f, Seq(ab)), count(ba))))
    val F = Variable.fresh("F", FunctionType(Seq(TupleType(Seq(BT, IntegerType()))), IntegerType()))
    val p = Variable.fresh("p", TupleType(Seq(BT, IntegerType())))
    valid(ctx, Implies(
      Forall(Seq(p.toVal), Equals(Application(F, Seq(p)), count(TupleSelect(p, 1)))),
      Equals(Application(F, Seq(tup(ab))), Application(F, Seq(tup(ba))))))
  }

  test("Quantifiers over ADTs of bags", Bags, ADTs, Functions, Quantifiers) { ctx =>
    val f = Variable.fresh("f", FunctionType(Seq(T(boxID)()), IntegerType()))
    val y = Variable.fresh("y", T(boxID)())
    valid(ctx, Implies(
      Forall(Seq(y.toVal), GreaterThan(Application(f, Seq(y)), Application(f, Seq(box(bag()))))),
      GreaterThan(Application(f, Seq(box(ab))), Application(f, Seq(box(BagUnion(bag(), bag())))))))
  }

  test("Higher-order functions over bags", Bags, Functions) { ctx =>
    val H = Variable.fresh("H", FunctionType(Seq(FunctionType(Seq(IntegerType()), BT)), IntegerType()))
    valid(ctx, Equals(Application(H, Seq(const(ab))), Application(H, Seq(const(ba)))))
    val k = Variable.fresh("k", FunctionType(Seq(BT), FunctionType(Seq(BT), IntegerType())))
    valid(ctx, Equals(Application(Application(k, Seq(ab)), Seq(a)), Application(Application(k, Seq(ba)), Seq(a))))
    val g = Variable.fresh("g", FunctionType(Seq(IntegerType()), BT))
    val f = Variable.fresh("f", FunctionType(Seq(BT), IntegerType()))
    valid(ctx, Equals(
      Application(f, Seq(BagUnion(Application(g, Seq(one)), a))),
      Application(f, Seq(BagUnion(a, Application(g, Seq(one)))))))
  }

  test("Lambdas over bags", Bags, Functions) { ctx =>
    val s = Variable.fresh("s", BT)
    val lam = Lambda(Seq(s.toVal), count(BagUnion(s, a)))
    valid(ctx, Equals(Application(lam, Seq(ab)), Application(lam, Seq(ba))))
    val f = Variable.fresh("f", FunctionType(Seq(BT), IntegerType()))
    valid(ctx, Implies(Equals(f, lam), Equals(Application(f, Seq(ab)), Application(f, Seq(ba)))))
    val p = Variable.fresh("p", TupleType(Seq(BT, IntegerType())))
    val tl = Lambda(Seq(p.toVal), count(TupleSelect(p, 1)))
    valid(ctx, Equals(Application(tl, Seq(tup(ab))), Application(tl, Seq(tup(ba)))))
  }

  test("Models of lambdas over bags", Bags, Functions) { ctx =>
    val s = Variable.fresh("s", BT)
    val lam = Lambda(Seq(s.toVal), count(BagUnion(s, a)))
    val f = Variable.fresh("f", FunctionType(Seq(BT), IntegerType()))
    satisfiable(ctx, And(Equals(f, lam), Equals(Application(f, Seq(ab)), two)))
  }

  test("Reals in higher-order functions", Reals, Functions) { ctx =>
    val k = Variable.fresh("k", FunctionType(Seq(RealType()), FunctionType(Seq(RealType()), IntegerType())))
    valid(ctx, Equals(Application(Application(k, Seq(Plus(r, r))), Seq(r)), Application(Application(k, Seq(Times(twice, r))), Seq(r))))
  }

  test("Real equality under quantifiers", Reals, Functions, Quantifiers) { ctx =>
    val g = Variable.fresh("g", FunctionType(Seq(IntegerType()), TupleType(Seq(RealType(), IntegerType()))))
    val x = Variable.fresh("x", IntegerType())
    notDisproved(ctx, Implies(
      Forall(Seq(x.toVal), Equals(Application(g, Seq(x)), tup(Plus(r, r)))),
      Equals(Application(g, Seq(one)), tup(Times(twice, r)))))
  }

  /** Random formulas over bags nested within tuples, ADTs and closures.
    *
    * Z3 encodes bags natively, without custom equalities, so its answers are a reference for the
    * solvers that use the `BagEncoder`: they must never contradict it, and their models must
    * evaluate to true.
    */
  test("Random bag formulas agree with Z3", Bags, ADTs, Functions) { ctx =>
    val reference = "smt-z3"
    val name = ctx.options.findOptionOrDefault(optSelectedSolvers).head
    if (name == "smt-cvc5" && SolverFactory.hasZ3) {
      val rnd = new scala.util.Random(42)
      val c = Variable.fresh("c", BT)
      def pick[A](as: A*): A = as(rnd.nextInt(as.size))
      def bagTerm(depth: Int): Expr =
        if (depth == 0 || rnd.nextInt(3) == 0) pick(a, b, c, bag(), bag(1), bag(1, 2))
        else pick(0, 1, 2) match {
          case 0 => BagUnion(bagTerm(depth - 1), bagTerm(depth - 1))
          case 1 => BagAdd(bagTerm(depth - 1), pick(one, two))
          case 2 => pick(a, b, c)
        }
      def wrap(k: Int, e: Expr): Expr = k match {
        case 0 => e
        case 1 => tup(e)
        case 2 => box(e)
        case 3 => list(e, a)
        case 4 => const(e)
      }
      def atom: Expr = pick(0, 0, 1, 2) match {
        case 0 =>
          val k = rnd.nextInt(5)
          Equals(wrap(k, bagTerm(2)), wrap(k, bagTerm(2)))
        case 1 => Equals(MultiplicityInBag(pick(one, two), bagTerm(2)), pick(E(BigInt(0)), one, two))
        case 2 => GreaterEquals(count(bagTerm(2)), count(bagTerm(2)))
      }
      def literal: Expr = if (rnd.nextBoolean()) atom else Not(atom)

      def solve(solverName: String, e: Expr) = {
        val sctx = contextFor(solverName).withOpts(optCheckModels(false))
        SimpleSolverAPI(program.getSolver(sctx).withTimeout(scala.concurrent.duration.Duration(2, "s"))).solveSAT(e)
      }

      var decided = 0
      val formulas = (1 to 12).map { i =>
        rnd.setSeed(42L * i)
        andJoin(Seq.fill(2 + rnd.nextInt(2))(literal))
      }
      for (e <- formulas) {
        val res = solve(name, e)
        val ref = solve(reference, e)
        res match {
          case SatWithModel(model) => checkModel(ctx, e, model)
          case _ =>
        }
        (res, ref) match {
          case (Unsat, SatWithModel(model)) =>
            fail(s"${e.asString} was found unsatisfiable, but $reference found ${model.vars}")
          case (SatWithModel(model), Unsat) =>
            fail(s"$reference found ${e.asString} unsatisfiable, but got ${model.vars}")
          case (Unsat | SatWithModel(_), Unsat | SatWithModel(_)) => decided += 1
          case _ =>
        }
      }
      info(s"$decided of ${formulas.size} formulas decided by both solvers")
    }
  }

  val KT = T(keyID)()
  def key(n: Int, tag: Int): Expr = ADT(keyCons, Seq(), Seq(ADT(rawKeyCons, Seq(), Seq(E(BigInt(n)), E(BigInt(tag))))))
  def wrap(k: Expr): Expr = ADT(wrapCons, Seq(), Seq(k))
  def leaf(k: Expr): Expr = ADT(leafID, Seq(), Seq(k))
  def node(kids: Expr*): Expr = ADT(nodeID, Seq(), Seq(kids.foldRight(nil(T(treeID)()))(cons)))
  def c1(e: Expr): Expr = ADT(c1ID, Seq(), Seq(e))
  def d1(e: Expr): Expr = ADT(d1ID, Seq(), Seq(e))
  def c2(e: Expr): Expr = ADT(c2ID, Seq(), Seq(e))

  val k1 = Variable.fresh("k1", KT)
  val k2 = Variable.fresh("k2", KT)
  /** `k1` and `k2` are equal, but not structurally. */
  val equalKeys = And(Equals(k1.getField(keyRawID).getField(keyNID), k2.getField(keyRawID).getField(keyNID)), Not(Equals(k1.getField(keyRawID).getField(keyTagID), k2.getField(keyRawID).getField(keyTagID))))
  val distinctKeys = Not(Equals(k1.getField(keyRawID).getField(keyNID), k2.getField(keyRawID).getField(keyNID)))
  val (key1, key1b, key2) = (key(1, 0), key(1, 5), key(2, 0))

  /** The ways to hold a key in a value whose sort has no custom equality. */
  val keyHolders: Seq[(String, Expr => Expr)] = Seq(
    "a field" -> wrap,
    "a tuple" -> tup,
    "a list" -> (k => list(k)),
    "a list of fields" -> (k => list(wrap(k))),
    "a sort that recurses through a list" -> (k => node(leaf(k))),
    "a list of such a sort" -> (k => list(node(leaf(k)))),
    "mutually recursive sorts, from the one without a key" -> (k => c2(c1(c2(d1(k))))),
    "mutually recursive sorts, from the one with a key" -> (k => c1(c2(d1(k)))),
    "a dependent pair" -> (k => ADT(depCons, Seq(), Seq(Tuple(Seq(k, one))))),
    "a refinement" -> (k => ADT(refinedCons, Seq(), Seq(k))),
  )

  def evaluatesTo(ctx: Context, e: Expr, expected: Boolean): Unit =
    program.getEvaluator(ctx).eval(e).result match {
      case Some(BooleanLiteral(`expected`)) => // OK
      case res => fail(s"${e.asString} should evaluate to $expected, got $res")
    }

  for ((name, hold) <- keyHolders) {
    test(s"Key equality within $name", ADTs, Integers) { ctx =>
      valid(ctx, Implies(equalKeys, Equals(hold(k1), hold(k2))))
      valid(ctx, Implies(distinctKeys, Not(Equals(hold(k1), hold(k2)))))
    }

    // Ground formulas are decided by evaluation
    test(s"Ground key equality within $name") { ctx =>
      valid(ctx, Equals(hold(key1), hold(key1b)))
      valid(ctx, Not(Equals(hold(key1), hold(key2))))
    }

    test(s"Evaluation of key equality within $name") { ctx =>
      evaluatesTo(ctx, Equals(hold(key1), hold(key1b)), true)
      evaluatesTo(ctx, Equals(hold(key1), hold(key2)), false)
    }
  }

  test("Key equality within sorts met in either order", ADTs, Integers) { ctx =>
    // the sort that recurses through another one, and that other one, in the same query
    valid(ctx, Implies(equalKeys, And(Equals(node(leaf(k1)), node(leaf(k2))), Equals(list(leaf(k1)), list(leaf(k2))))))
    valid(ctx, Implies(equalKeys, And(Equals(c2(d1(k1)), c2(d1(k2))), Equals(c1(c2(d1(k1))), c1(c2(d1(k2)))))))
  }

  // The equality of the bags of the `BagEncoder` is quantified. Where it must not hold, the
  // solver needs the element that tells the bags apart to unfold `content` on the right lists,
  // and where it is assumed, of the recursive call, it needs the instances of the quantifier.
  test("An inductive step over bag equalities, which are assumed and refuted", Bags, ADTs) { ctx =>
    val l = Variable.fresh("l", T(listID)(IntegerType()))
    val res = Variable.fresh("res", TupleType(Seq(T(listID)(IntegerType()), T(listID)(IntegerType()))))
    valid(ctx, Let(res.toVal, halves(l), sameContent(l, res)))
  }

  // The equality function of `Tagged` quantifies. Its equalities are kept by the simplifier, and
  // the quantifier is instantiated where an equality holds and gives an element that tells the
  // sides apart where it doesn't, also when the equality has no polarity or is in a function.
  val TT = T(taggedID)()
  val s = Variable.fresh("s", TT)
  val t = Variable.fresh("t", TT)
  def member(k: Int, x: Expr): Expr = ElementOfSet(E(BigInt(k)), x.getField(taggedRawID).getField(elemsID))
  def tagged(elems: Expr, tag: Int): Expr = ADT(taggedCons, Seq(), Seq(ADT(rawTaggedCons, Seq(), Seq(elems, E(BigInt(tag))))))

  test("A quantified equality that holds is instantiated", ADTs, Sets, Quantifiers) { ctx =>
    valid(ctx, Implies(Equals(s, t), Equals(member(3, s), member(3, t))))
    valid(ctx, Implies(And(Equals(s, t), member(3, s)), member(3, t)))
    // through the rules of the equality symbol
    val u = Variable.fresh("u", TT)
    valid(ctx, Implies(And(Equals(s, t), Equals(t, u)), Equals(member(3, s), member(3, u))))
  }

  test("A quantified equality that doesn't hold has an element that tells its sides apart", ADTs, Sets, Quantifiers) { ctx =>
    val es = Variable.fresh("es", SetType(IntegerType()))
    valid(ctx, Equals(tagged(es, 1), tagged(es, 2)))
    valid(ctx, Implies(Equals(s.getField(taggedRawID).getField(elemsID), t.getField(taggedRawID).getField(elemsID)), Equals(s, t)))
    notRefuted(ctx, Not(Equals(s, t)))
    // equal values of a quotient are one class, which has one representative
    valid(ctx, Implies(Equals(s, t), Equals(s.getField(taggedRawID).getField(tagID), t.getField(taggedRawID).getField(tagID))))
  }

  test("A quantified equality without a polarity", ADTs, Sets, Quantifiers) { ctx =>
    val p = Variable.fresh("p", BooleanType())
    valid(ctx, Implies(And(Equals(p, Equals(s, t)), p), Equals(member(3, s), member(3, t))))
    valid(ctx, Implies(And(Equals(p, Equals(s, t)), Equals(s.getField(taggedRawID).getField(elemsID), t.getField(taggedRawID).getField(elemsID))), p))
  }

  test("A quantified equality in the body of a function", ADTs, Sets, Quantifiers) { ctx =>
    def same(x: Expr, y: Expr): Expr = FunctionInvocation(sameTaggedID, Seq(), Seq(x, y))
    valid(ctx, Implies(same(s, t), Equals(member(3, s), member(3, t))))
    valid(ctx, Implies(Equals(s.getField(taggedRawID).getField(elemsID), t.getField(taggedRawID).getField(elemsID)), same(s, t)))
  }

  test("A call of a quantified equality function", ADTs, Sets, Quantifiers) { ctx =>
    def eq(x: Expr, y: Expr): Expr = FunctionInvocation(taggedEqID, Seq(), Seq(x, y).map(_.getField(taggedRawID)))
    valid(ctx, Implies(eq(s, t), Equals(member(3, s), member(3, t))))
    valid(ctx, Implies(Equals(s.getField(taggedRawID).getField(elemsID), t.getField(taggedRawID).getField(elemsID)), eq(s, t)))
    valid(ctx, Equals(eq(s, t), Equals(s, t)))
  }

  test("Congruence of functions over a quantified equality", ADTs, Sets, Quantifiers) { ctx =>
    def deep(x: Expr): Expr = FunctionInvocation(deepTaggedID, Seq(), Seq(x, n))
    valid(bounded(ctx), Implies(Equals(s, t), Equals(deep(s), deep(t))))
    notRefuted(bounded(ctx), And(Not(Equals(s, t)), Not(Equals(deep(s), deep(t)))))
  }

  test("Evaluation of key equality within sets and maps") { ctx =>
    val WT = T(wrapID)()
    evaluatesTo(ctx, ElementOfSet(wrap(key1b), FiniteSet(Seq(wrap(key1)), WT)), true)
    evaluatesTo(ctx, ElementOfSet(wrap(key2), FiniteSet(Seq(wrap(key1)), WT)), false)
    evaluatesTo(ctx, Equals(FiniteSet(Seq(wrap(key1), wrap(key1b)), WT), FiniteSet(Seq(wrap(key1b)), WT)), true)
    evaluatesTo(ctx, Equals(MapApply(FiniteMap(Seq(wrap(key1) -> one), two, WT, IntegerType()), wrap(key1b)), one), true)
    val byValue = FiniteMap(Seq(one -> key1), key2, IntegerType(), KT)
    evaluatesTo(ctx, Equals(byValue, FiniteMap(Seq(one -> key1b), key2, IntegerType(), KT)), true)
    evaluatesTo(ctx, Equals(byValue, FiniteMap(Seq(), key2, IntegerType(), KT)), false)
  }
}
