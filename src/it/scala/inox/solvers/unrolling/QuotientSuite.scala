/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

/** Quotients (see [[ast.Definitions.IsQuotient]]): values whose equality is an equivalence of their
  * representations, which the solvers compare with their own equality. */
class QuotientSuite extends UnrollingTestSuite {
  import trees._
  import dsl._
  import SolverResponses._


  // R: a pair, whose order doesn't matter in Q
  val pairID = FreshIdentifier("Pair")
  val aID = FreshIdentifier("a"); val bID = FreshIdentifier("b")
  val pairSort = mkSort(pairID)() { _ => Seq((pairID, Seq(ValDef(aID, IntegerType()), ValDef(bID, IntegerType())))) }
  val R = T(pairID)()

  val eqvID = FreshIdentifier("eqv")
  val eqvFd = mkFunDef(eqvID)() { _ => (Seq("x" :: R, "y" :: R), BooleanType(), { case Seq(x, y) =>
    (x.getField(aID) === y.getField(aID) && x.getField(bID) === y.getField(bID)) ||
    (x.getField(aID) === y.getField(bID) && x.getField(bID) === y.getField(aID)) }) }

  // Q: unordered pairs
  val qID = FreshIdentifier("UPair"); val absID = FreshIdentifier("abs"); val repID = FreshIdentifier("rep")
  val qeqvID = FreshIdentifier("qeqv")
  val qSort = mkSort(qID, IsQuotient(eqvID))() { _ => Seq((absID, Seq(ValDef(repID, R)))) }
  val Q = T(qID)()
  // the equivalence of the representatives of two values, which is their equality
  val qeqvFd = mkFunDef(qeqvID)() { _ => (Seq("q1" :: Q, "q2" :: Q), BooleanType(), { case Seq(q1, q2) =>
    E(eqvID)(q1.getField(repID), q2.getField(repID)) }) }
  def abs(r: Expr): Expr = ADT(absID, Seq(), Seq(r))

  // A function on Q that respects the equivalence
  val sumID = FreshIdentifier("sum")
  val sumFd = mkFunDef(sumID)() { _ => (Seq("q" :: Q), IntegerType(), { case Seq(q) =>
    q.getField(repID).getField(aID) + q.getField(repID).getField(bID) }) }

  // The smaller element of a pair
  val minID = FreshIdentifier("min")
  val minFd = mkFunDef(minID)() { _ => (Seq("q" :: Q), IntegerType(), { case Seq(q) =>
    val r = q.getField(repID)
    if_ (r.getField(aID) <= r.getField(bID)) { r.getField(aID) } else_ { r.getField(bID) } }) }

  // A function that builds a value of the quotient from another
  val swapID = FreshIdentifier("swap")
  val swapFd = mkFunDef(swapID)() { _ => (Seq("q" :: Q), Q, { case Seq(q) =>
    abs(ADT(pairID, Seq(), Seq(q.getField(repID).getField(bID), q.getField(repID).getField(aID)))) }) }

  // A generic quotient: pairs of `T` in any order
  val gpairID = FreshIdentifier("GPair")
  val gaID = FreshIdentifier("a"); val gbID = FreshIdentifier("b")
  val gpairSort = mkSort(gpairID)("T") { case Seq(t) => Seq((gpairID, Seq(ValDef(gaID, t), ValDef(gbID, t)))) }
  val geqvID = FreshIdentifier("geqv")
  val geqvFd = mkFunDef(geqvID)("T") { case Seq(t) => (Seq("x" :: T(gpairID)(t), "y" :: T(gpairID)(t)), BooleanType(), { case Seq(x, y) =>
    (x.getField(gaID) === y.getField(gaID) && x.getField(gbID) === y.getField(gbID)) ||
    (x.getField(gaID) === y.getField(gbID) && x.getField(gbID) === y.getField(gaID)) }) }
  val gqID = FreshIdentifier("GUPair"); val gabsID = FreshIdentifier("gabs"); val grepID = FreshIdentifier("grep")
  val gqeqvID = FreshIdentifier("gqeqv")
  val gqSort = mkSort(gqID, IsQuotient(geqvID))("T") { case Seq(t) => Seq((gabsID, Seq(ValDef(grepID, T(gpairID)(t))))) }
  val gqeqvFd = mkFunDef(gqeqvID)("T") { case Seq(t) => (Seq("x" :: T(gqID)(t), "y" :: T(gqID)(t)), BooleanType(), { case Seq(x, y) =>
    E(geqvID)(t)(x.getField(grepID), y.getField(grepID)) }) }
  def gabs(t: Type, a: Expr, b: Expr): Expr = ADT(gabsID, Seq(t), Seq(ADT(gpairID, Seq(t), Seq(a, b))))

  // A list, whose equality compares its elements with theirs
  val listID = FreshIdentifier("List"); val consID = FreshIdentifier("Cons"); val nilID = FreshIdentifier("Nil")
  val headID = FreshIdentifier("head"); val tailID = FreshIdentifier("tail")
  val listSort = mkSort(listID)("A") { case Seq(a) => Seq((nilID, Seq()), (consID, Seq(ValDef(headID, a), ValDef(tailID, T(listID)(a))))) }
  def cons(t: Type, h: Expr, tl: Expr): Expr = ADT(consID, Seq(t), Seq(h, tl))
  def nil(t: Type): Expr = ADT(nilID, Seq(t), Seq())

  // A representation with an invariant: ordered pairs, which are equivalent when their sums are
  val opairID = FreshIdentifier("OPair"); val oinvID = FreshIdentifier("oinv")
  val oaID = FreshIdentifier("a"); val obID = FreshIdentifier("b")
  val oinvFd = mkFunDef(oinvID)() { _ => (Seq("x" :: T(opairID)()), BooleanType(), { case Seq(x) => x.getField(oaID) <= x.getField(obID) }) }
  val opairSort = mkSort(opairID, HasADTInvariant(oinvID))() { _ => Seq((opairID, Seq(ValDef(oaID, IntegerType()), ValDef(obID, IntegerType())))) }
  val oeqvID = FreshIdentifier("oeqv")
  val oeqvFd = mkFunDef(oeqvID)() { _ => (Seq("x" :: T(opairID)(), "y" :: T(opairID)()), BooleanType(), { case Seq(x, y) =>
    x.getField(oaID) + x.getField(obID) === y.getField(oaID) + y.getField(obID) }) }
  val oqID = FreshIdentifier("Sum"); val oabsID = FreshIdentifier("oabs"); val orepID = FreshIdentifier("orep")
  val oqeqvID = FreshIdentifier("oqeqv")
  val oqSort = mkSort(oqID, IsQuotient(oeqvID))() { _ => Seq((oabsID, Seq(ValDef(orepID, T(opairID)())))) }
  val oqeqvFd = mkFunDef(oqeqvID)() { _ => (Seq("x" :: T(oqID)(), "y" :: T(oqID)()), BooleanType(), { case Seq(x, y) =>
    E(oeqvID)(x.getField(orepID), y.getField(orepID)) }) }

  // An equivalence that is recursive: integer lists as sets, which are equivalent when each one has
  // the elements of the other
  val IL = T(listID)(IntegerType())
  val containsID = FreshIdentifier("contains")
  val containsFd = mkFunDef(containsID)() { _ => (Seq("l" :: IL, "x" :: IntegerType()), BooleanType(), { case Seq(l, x) =>
    (l `is` consID) && (l.getField(headID) === x || E(containsID)(l.getField(tailID), x)) }) }
  val subsetID = FreshIdentifier("subset")
  val subsetFd = mkFunDef(subsetID)() { _ => (Seq("l1" :: IL, "l2" :: IL), BooleanType(), { case Seq(l1, l2) =>
    !(l1 `is` consID) || (E(containsID)(l2, l1.getField(headID)) && E(subsetID)(l1.getField(tailID), l2)) }) }
  val seqvID = FreshIdentifier("seqv")
  val seqvFd = mkFunDef(seqvID)() { _ => (Seq("l1" :: IL, "l2" :: IL), BooleanType(), { case Seq(l1, l2) =>
    E(subsetID)(l1, l2) && E(subsetID)(l2, l1) }) }
  val sqID = FreshIdentifier("LSet"); val sabsID = FreshIdentifier("sabs"); val srepID = FreshIdentifier("srep")
  val sqeqvID = FreshIdentifier("sqeqv")
  val sqSort = mkSort(sqID, IsQuotient(seqvID))() { _ => Seq((sabsID, Seq(ValDef(srepID, IL)))) }
  val SQ = T(sqID)()
  val sqeqvFd = mkFunDef(sqeqvID)() { _ => (Seq("x" :: SQ, "y" :: SQ), BooleanType(), { case Seq(x, y) =>
    E(seqvID)(x.getField(srepID), y.getField(srepID)) }) }

  // Representations of several shapes: amounts of one or two parts, which are equal when their totals are
  val partsID = FreshIdentifier("Parts"); val oneID = FreshIdentifier("One"); val twoID = FreshIdentifier("Two")
  val wholeID = FreshIdentifier("whole"); val leftID = FreshIdentifier("left"); val rightID = FreshIdentifier("right")
  val partsSort = mkSort(partsID)() { _ => Seq(
    (oneID, Seq(ValDef(wholeID, IntegerType()))),
    (twoID, Seq(ValDef(leftID, IntegerType()), ValDef(rightID, IntegerType())))) }
  val AR = T(partsID)()
  val amountID = FreshIdentifier("Amount"); val aabsID = FreshIdentifier("aabs"); val arepID = FreshIdentifier("arep")
  val aeqvID = FreshIdentifier("aeqv"); val totalID = FreshIdentifier("total"); val partsTotalID = FreshIdentifier("partsTotal")
  val amountSort = mkSort(amountID, IsQuotient(aeqvID))() { _ => Seq((aabsID, Seq(ValDef(arepID, AR)))) }
  val AQ = T(amountID)()
  val partsTotalFd = mkFunDef(partsTotalID)() { _ => (Seq("x" :: AR), IntegerType(), { case Seq(x) =>
    if_ (x `is` oneID) { x.getField(wholeID) } else_ { x.getField(leftID) + x.getField(rightID) } }) }
  val totalFd = mkFunDef(totalID)() { _ => (Seq("x" :: AQ), IntegerType(), { case Seq(x) =>
    E(partsTotalID)(x.getField(arepID)) }) }
  val aeqvFd = mkFunDef(aeqvID)() { _ => (Seq("x" :: AR, "y" :: AR), BooleanType(), { case Seq(x, y) =>
    E(partsTotalID)(x) === E(partsTotalID)(y) }) }
  def one(e: Expr): Expr = ADT(aabsID, Seq(), Seq(ADT(oneID, Seq(), Seq(e))))
  def two(l: Expr, r: Expr): Expr = ADT(aabsID, Seq(), Seq(ADT(twoID, Seq(), Seq(l, r))))
  val insertID = FreshIdentifier("insert")
  val insertFd = mkFunDef(insertID)() { _ => (Seq("s" :: SQ, "x" :: IntegerType()), SQ, { case Seq(s, x) =>
    ADT(sabsID, Seq(), Seq(cons(IntegerType(), x, s.getField(srepID)))) }) }

  // A function that calls another on the representation of its argument
  val hasID = FreshIdentifier("has")
  val hasFd = mkFunDef(hasID)() { _ => (Seq("s" :: SQ, "x" :: IntegerType()), BooleanType(), { case Seq(s, x) =>
    E(containsID)(s.getField(srepID), x) }) }

  // An equivalence that quantifies: pairs with the same difference
  val dqID = FreshIdentifier("Diff"); val dabsID = FreshIdentifier("dabs"); val drepID = FreshIdentifier("drep")
  val deqvID = FreshIdentifier("deqv")
  def diff(e: Expr): Expr = e.getField(aID) - e.getField(bID)
  val deqvFd = mkFunDef(deqvID)() { _ => (Seq("x" :: R, "y" :: R), BooleanType(), { case Seq(x, y) =>
    forall("z" :: IntegerType())(z => (diff(x) === z) === (diff(y) === z)) }) }
  val dqSort = mkSort(dqID, IsQuotient(deqvID))() { _ => Seq((dabsID, Seq(ValDef(drepID, R)))) }

  val symbols = NoSymbols.withSorts(Seq(dqSort, pairSort, qSort, gpairSort, gqSort, listSort, opairSort, oqSort, sqSort, partsSort, amountSort))
    .withFunctions(Seq(deqvFd, eqvFd, sumFd, minFd, swapFd, geqvFd, oinvFd, oeqvFd, containsFd, subsetFd, seqvFd, insertFd, hasFd,
      qeqvFd, gqeqvFd, oqeqvFd, sqeqvFd, partsTotalFd, totalFd, aeqvFd))
  val program = InoxProgram(symbols)

  def pair(a: Int, b: Int) = ADT(pairID, Seq(), Seq(E(BigInt(a)), E(BigInt(b))))
  def unsat(e: Expr)(using Context) = {
    val res = SimpleSolverAPI(program.getSolver).solveSAT(e)
    assert(res.isUNSAT, res)
  }
  def notUnsat(e: Expr)(using Context) = {
    val res = SimpleSolverAPI(program.getSolver).solveSAT(e)
    assert(!res.isUNSAT, res)
  }
  def sat(e: Expr)(using Context) = {
    val res = SimpleSolverAPI(program.getSolver).solveSAT(e)
    res match {
      case SatWithModel(model) =>
        val evRes = program.getEvaluator.eval(e, model)
        assert(evRes.result == Some(BooleanLiteral(true)), s"$evRes in $model")
      case _ => fail(s"Expected a model, got $res")
    }
  }
  val x = Variable.fresh("x", R); val y = Variable.fresh("y", R)
  val q1 = Variable.fresh("q1", Q); val q2 = Variable.fresh("q2", Q)
  val s = Variable.fresh("s", SetType(Q))
  val f = Variable.fresh("f", FunctionType(Seq(Q), IntegerType()))

  test("swapped pairs are equal") { unsat(Not(abs(pair(1, 2)) === abs(pair(2, 1)))) }
  test("different pairs differ") { unsat(abs(pair(1, 2)) === abs(pair(1, 3))) }
  test("equivalent representations give equal values") { unsat(E(eqvID)(x, y) && Not(abs(x) === abs(y))) }
  test("equal values have equivalent representations") { unsat(abs(x) === abs(y) && Not(E(eqvID)(x, y))) }
  test("the representative is equivalent to the representation") { unsat(Not(E(eqvID)(abs(x).getField(repID), x))) }
  test("the representative of a construction satisfies the invariant of the representation") {
    val r = ADT(oabsID, Seq(), Seq(ADT(opairID, Seq(), Seq(E(BigInt(0)), E(BigInt(5)))))).getField(orepID)
    unsat(r.getField(oaID) > r.getField(obID))
  }
  test("the representative of a construction that is read out of a datatype") {
    unsat(Not(E(eqvID)(cons(Q, abs(x), nil(Q)).getField(headID).getField(repID), x)))
    val l = Variable.fresh("l", T(listID)(Q))
    unsat((l `is` consID) && l.getField(headID) === abs(x) && Not(E(eqvID)(l.getField(headID).getField(repID), x)))
  }
  test("values that nothing compares are related") {
    // by the congruence of `f`
    unsat(E(qeqvID)(abs(x), abs(y)) && Not(Application(f, Seq(abs(x))) === Application(f, Seq(abs(y)))))
  }
  test("values that nothing compares are related as elements") { ctx ?=>
    unsat(E(qeqvID)(q1, abs(x)) && ElementOfSet(q1, s) && Not(ElementOfSet(abs(x), s)))
  }
  test("a free value is the class of its representative") { unsat(Not(abs(q1.getField(repID)) === q1)) }
  test("free values with equivalent representatives are equal") {
    unsat(E(eqvID)(q1.getField(repID), q2.getField(repID)) && Not(q1 === q2))
  }
  test("membership") { ctx ?=>
    unsat(Not(ElementOfSet(abs(pair(2, 1)), FiniteSet(Seq(abs(pair(1, 2))), Q))))
  }
  test("sets count equal values once") { ctx ?=>
    unsat(Not(FiniteSet(Seq(abs(pair(1, 2)), abs(pair(2, 1))), Q) === FiniteSet(Seq(abs(pair(2, 1))), Q)))
  }
  test("membership in free sets") { ctx ?=>
    unsat(ElementOfSet(abs(x), s) && Not(ElementOfSet(abs(Tuple(Seq(x.getField(bID), x.getField(aID))) match {
      case _ => ADT(pairID, Seq(), Seq(x.getField(bID), x.getField(aID))) }), s)))
  }
  test("functions respect equality") { unsat(q1 === q2 && Not(E(sumID)(q1) === E(sumID)(q2))) }
  test("free functions respect equality") { unsat(Not(Application(f, Seq(abs(pair(1, 2)))) === Application(f, Seq(abs(pair(2, 1)))))) }
  test("functions that respect the equivalence") { unsat(Not(E(minID)(abs(pair(3, 1))) === E(BigInt(1)))) }
  test("functions of free values") { unsat(E(minID)(q1) > E(sumID)(q1) - E(minID)(q1)) }

  test("generic quotients") {
    val tp = TypeParameter.fresh("T")
    val a = Variable.fresh("a", tp); val b = Variable.fresh("b", tp)
    unsat(Not(gabs(tp, a, b) === gabs(tp, b, a)))
    unsat(Not(gabs(IntegerType(), x.getField(aID), x.getField(bID)) === gabs(IntegerType(), x.getField(bID), x.getField(aID))))
    sat(Not(gabs(tp, a, a) === gabs(tp, a, b)))
  }
  // the values of a type parameter don't tell whether the solver's model makes two quotients equal
  test("generic quotients that free functions and sets distinguish") { ctx ?=>
    val tp = TypeParameter.fresh("T")
    val a = Variable.fresh("a", tp); val b = Variable.fresh("b", tp)
    val p = Variable.fresh("p", FunctionType(Seq(T(gqID)(tp)), BooleanType()))
    unsat(Application(p, Seq(gabs(tp, a, b))) && Not(Application(p, Seq(gabs(tp, b, a)))))
    val gs = Variable.fresh("gs", SetType(T(gqID)(tp)))
    unsat(ElementOfSet(gabs(tp, a, b), gs) && Not(ElementOfSet(gabs(tp, b, a), gs)))
  }
  // unordered pairs of positive integers
  val positivePairs = {
    val i = ValDef.fresh("i", IntegerType())
    T(gqID)(RefinementType(i, i.toVariable > E(BigInt(0))))
  }
  def ipair(a: Int, b: Int): Expr = gabs(IntegerType(), E(BigInt(a)), E(BigInt(b)))
  test("free values of quotients of refined types") {
    val q = Variable.fresh("q", positivePairs)
    sat(q === ipair(1, 2))
    sat(q === ipair(1, 2) && q.getField(grepID).getField(gaID) === E(BigInt(1)))
    unsat(q === ipair(1, 0))
  }
  test("quantifiers over calls that read a quotient") {
    val sq = Variable.fresh("sq", SQ); val c = Variable.fresh("c", IntegerType())
    // the quantifier is instantiated for the elements of the representation that are looked up
    unsat(forall("e" :: IntegerType())(e => E(hasID)(sq, e) ==> (e > E(BigInt(0)))) &&
      E(containsID)(sq.getField(srepID), c) && c <= E(BigInt(0)))
  }
  test("quantifiers over quotients of refined types") {
    val h = Variable.fresh("h", FunctionType(Seq(T(gqID)(IntegerType())), IntegerType()))
    val all = forall("w" :: positivePairs)(w => Application(h, Seq(w)) === E(BigInt(1)))
    unsat(all && Not(Application(h, Seq(ipair(1, 2))) === E(BigInt(1))))
    notUnsat(all && Not(Application(h, Seq(ipair(1, 0))) === E(BigInt(1))))
  }
  test("quotients in other datatypes") {
    unsat(Not(cons(Q, abs(pair(1, 2)), nil(Q)) === cons(Q, abs(pair(2, 1)), nil(Q))))
    unsat(Not(Tuple(Seq(abs(x), E(BigInt(1)))) === Tuple(Seq(abs(ADT(pairID, Seq(), Seq(x.getField(bID), x.getField(aID)))), E(BigInt(1))))))
    val l = Variable.fresh("l", T(listID)(Q))
    sat((l `is` consID) && Not(l.getField(headID) === abs(x)) && E(eqvID)(l.getField(headID).getField(repID), y))
  }
  test("maps with quotient keys") { ctx ?=>
    // Princess doesn't support maps
    assume(ctx.options.findOptionOrDefault(optSelectedSolvers) != Set("princess"))
    // A map with a constant default, as cvc5 doesn't support those of free maps
    val m = FiniteMap(Seq(), E(BigInt(0)), Q, IntegerType())
    unsat(Not(MapApply(MapUpdated(m, abs(pair(1, 2)), E(BigInt(5))), abs(pair(2, 1))) === E(BigInt(5))))
    sat(MapApply(MapUpdated(MapUpdated(m, abs(x), E(BigInt(1))), q1, E(BigInt(2))), abs(x)) === E(BigInt(1)))
  }
  test("quotients across push and pop") { ctx ?=>
    val solver = program.getSolver.getNewSolver()
    try {
      solver.assertCnstr(Not(abs(x) === abs(y)))
      solver.push()
      solver.assertCnstr(E(eqvID)(x, y))
      assert(solver.check(Model).isUNSAT)
      solver.pop()
      assert(solver.check(Model).isSAT)
      solver.assertCnstr(x.getField(aID) === y.getField(bID) && x.getField(bID) === y.getField(aID))
      assert(solver.check(Model).isUNSAT)
    } finally solver.free()
  }

  test("ill-formed quotients") {
    // a quotient has one constructor with one field, and an equivalence on that field's type
    val badID = FreshIdentifier("Bad")
    val twoFields = mkSort(badID, IsQuotient(eqvID))() { _ => Seq((FreshIdentifier("bad"), Seq(ValDef(aID, R), ValDef(bID, R)))) }
    val wrongEqv = mkSort(badID, IsQuotient(sumID))() { _ => Seq((FreshIdentifier("bad"), Seq(ValDef(aID, R)))) }
    val ownEqv = mkSort(badID, IsQuotient(qeqvID))() { _ => Seq((FreshIdentifier("bad"), Seq(ValDef(aID, R)))) }
    val twoShapes = mkSort(badID, IsQuotient(eqvID))() { _ => Seq(
      (FreshIdentifier("bad"), Seq(ValDef(aID, R))), (FreshIdentifier("worse"), Seq(ValDef(bID, R)))) }
    for (sort <- Seq(twoFields, wrongEqv, ownEqv, twoShapes)) {
      val syms = NoSymbols.withSorts(Seq(pairSort, sort)).withFunctions(Seq(eqvFd, qeqvFd, sumFd, minFd))
      assert(scala.util.Try(syms.ensureWellFormed).isFailure, sort)
    }
  }

  test("distinct values") { sat(Not(q1 === q2)) }
  test("distinct constructions") { sat(Not(abs(x) === abs(y))) }
  test("equal values with different representations") { sat(abs(x) === abs(y) && Not(x === y)) }
  test("a function reads a built value as its representation") {
    // as in the evaluator: any member of the class gives the same result
    unsat(Not(E(minID)(abs(pair(3, 1))) === E(BigInt(1))))
    unsat(Not(E(sumID)(abs(x)) === x.getField(aID) + x.getField(bID)))
    unsat(Not(E(swapID)(abs(x)) === abs(ADT(pairID, Seq(), Seq(x.getField(bID), x.getField(aID))))))
  }
  test("a read of a built value is its representation") {
    // as in the evaluator, and in the functions, which respect the equivalence
    unsat(Not(abs(x).getField(repID) === x))
    unsat(Not(E(swapID)(abs(x)).getField(repID) === ADT(pairID, Seq(), Seq(x.getField(bID), x.getField(aID)))))
    unsat(Not(E(minID)(E(swapID)(E(swapID)(abs(pair(1, 2))))) === E(BigInt(1))))
    unsat(Not(E(swapID)(q1) === q1))
  }
  test("a value is related to itself") {
    // each list has its own elements, which the proofs that two lists are equivalent rest on when
    // the lists share a tail of any length
    val ls = Variable.fresh("ls", SQ); val i = Variable.fresh("i", IntegerType()); val j = Variable.fresh("j", IntegerType())
    unsat(Not(E(insertID)(E(insertID)(ls, i), j) === E(insertID)(E(insertID)(ls, j), i)))
    unsat(Not(E(insertID)(E(insertID)(ls, i), i) === E(insertID)(ls, i)))
    sat(Not(E(insertID)(ls, i) === ls))
  }
  test("representations of several shapes") {
    val i = Variable.fresh("i", IntegerType()); val j = Variable.fresh("j", IntegerType())
    val a1 = Variable.fresh("a1", AQ); val a2 = Variable.fresh("a2", AQ)
    val g = Variable.fresh("g", FunctionType(Seq(AQ), IntegerType()))
    unsat(Not(one(E(BigInt(3))) === two(E(BigInt(1)), E(BigInt(2)))))
    unsat(one(E(BigInt(3))) === two(E(BigInt(1)), E(BigInt(1))))
    unsat(Not(two(i, j) === two(j, i)))
    unsat(Not(two(i, j) === one(i + j)))
    unsat(a1 === a2 && Not(E(totalID)(a1) === E(totalID)(a2)))
    unsat(E(totalID)(a1) === E(totalID)(a2) && Not(a1 === a2))
    unsat(Not(Application(g, Seq(two(i, j))) === Application(g, Seq(one(i + j)))))
    unsat(Not(ElementOfSet(two(i, j), FiniteSet(Seq(one(j + i)), AQ))))
    // a built value is read as its representation, and another value as any member of its class
    def parts(e: Expr): Expr = e.getField(arepID)
    unsat(Not(parts(two(i, j)) `is` twoID))
    unsat(Not(E(partsTotalID)(parts(two(i, j))) === i + j))
    sat(a1 === two(i, j) && (parts(a1) `is` oneID))
    sat(a1 === one(i) && (parts(a1) `is` twoID) && Not(parts(a1).getField(leftID) === i))
    sat(Not(a1 === a2) && (parts(a1) `is` oneID) && (parts(a2) `is` twoID))
  }

  test("one equality at both polarities") {
    val c = Variable.fresh("c", BooleanType()); val d = Variable.fresh("d", BooleanType())
    val eq = ADT(dabsID, Seq(), Seq(x)) === ADT(dabsID, Seq(), Seq(y))
    sat(Not(diff(x) === diff(y)) && ((c && Not(eq)) || (d && eq)))
    unsat(diff(x) === diff(y) && (c || d) && (c || Not(d)) && ((c && Not(eq)) || (Not(c) && eq)))
    unsat(diff(x) === diff(y) && (c || d) && (c || Not(d)) && ((Not(c) && eq) || (c && Not(eq))))
  }

  test("the representative of a value that isn't known to be built is only equivalent") {
    val res = SimpleSolverAPI(program.getSolver).solveSAT(q1 === abs(x) && Not(q1.getField(repID) === x))
    assert(!res.isUNSAT, res)
    unsat(q1 === abs(x) && Not(E(eqvID)(q1.getField(repID), x)))
  }
  test("free values in sets") { ctx ?=>
    // Princess encodes sets, and stalls on the search for a free set of quotient values
    assume(ctx.options.findOptionOrDefault(optSelectedSolvers) != Set("princess"))
    sat(ElementOfSet(q1, s) && Not(ElementOfSet(q2, s)) && E(sumID)(q1) === E(sumID)(q2))
  }
  test("values of free functions") { ctx ?=>
    // Princess can't give the values of its functions at datatype results, such as those of `abs`
    assume(ctx.options.findOptionOrDefault(optSelectedSolvers) != Set("princess"))
    sat(Application(f, Seq(q1)) === E(BigInt(3)) && Not(Application(f, Seq(abs(x))) === E(BigInt(3))))
  }
  test("built values in models") { ctx ?=>
    assume(ctx.options.findOptionOrDefault(optSelectedSolvers) != Set("princess"))
    // a model shows a built value as a representative that is equivalent to its representation
    val g = Variable.fresh("g", FunctionType(Seq(AQ), IntegerType()))
    sat(Application(g, Seq(two(E(BigInt(1)), E(BigInt(2))))) === E(BigInt(1)) &&
      Not(Application(g, Seq(one(E(BigInt(5))))) === E(BigInt(1))))
    sat(Application(f, Seq(abs(pair(1, 2)))) === E(BigInt(3)) && Not(Application(f, Seq(abs(pair(3, 4)))) === E(BigInt(3))))
  }
}
