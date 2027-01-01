/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package ast

import org.scalatest.funsuite.AnyFunSuite

/** Operations of [[SymbolOps]] that the solvers and the simplifier don't reach. */
class SymbolOpsSuite extends AnyFunSuite with DatastructureUtils {
  import inox.trees._
  import inox.trees.dsl._

  val fid = FreshIdentifier("inc")
  val p = ValDef.fresh("p", IntegerType())
  val inc = new FunDef(fid, Seq(), Seq(p), IntegerType(), Plus(p.toVariable, IntegerLiteral(1)), Seq())
  val badId = FreshIdentifier("bad")
  val bad = new FunDef(badId, Seq(), Seq(p), IntegerType(), Division(IntegerLiteral(1), p.toVariable), Seq())

  given symbols: Symbols = baseSymbols.withFunctions(Seq(inc, bad))
  import symbols._

  val x = Variable.fresh("x", IntegerType())
  val b = Variable.fresh("b", BooleanType())
  given PrinterOptions = PrinterOptions(symbols = Some(symbols))

  test("Transitive interpretations of an expression") {
    val y = ValDef.fresh("y", IntegerType())
    def call(id: Identifier, arg: Expr) = UninterpretedCall(id, Seq(), Seq(arg), PiType(Seq(y), IntegerType()))
    val f = FreshIdentifier("f")
    val g = FreshIdentifier("g")
    val h = FreshIdentifier("h")
    // f calls g in its interpretation, and h isn't called
    val interpretations = Map(
      (f, Seq.empty[Type]) -> Lambda(Seq(y), call(g, y.toVariable)),
      (g, Seq.empty[Type]) -> Lambda(Seq(y), y.toVariable),
      (h, Seq.empty[Type]) -> Lambda(Seq(y), y.toVariable))
    assert(transitiveInterpretations(call(f, x), interpretations).keySet == Set(f -> Seq(), g -> Seq()))
    assert(transitiveInterpretations(FunctionInvocation(fid, Seq(), Seq(x)), interpretations).isEmpty)
    assert(transitiveInterpretations(call(h, x), Map.empty).isEmpty)
    // Recursive interpretations
    val loop = Map((f, Seq.empty[Type]) -> Lambda(Seq(y), call(f, y.toVariable)))
    assert(transitiveInterpretations(call(f, x), loop).keySet == Set(f -> Seq()))
  }

  test("Expressions that never get stuck, though they may diverge") {
    val n = ValDef.fresh("n", IntegerType())
    def fun(id: Identifier, body: Expr) = new FunDef(id, Seq(), Seq(n), IntegerType(), body, Seq())
    def call(id: Identifier, arg: Expr) = FunctionInvocation(id, Seq(), Seq(arg))
    val (loopId, evenId, oddId) = (FreshIdentifier("loop"), FreshIdentifier("even"), FreshIdentifier("odd"))
    val dec = Minus(n.toVariable, IntegerLiteral(1))
    val local = baseSymbols.withFunctions(Seq(
      inc, bad,
      fun(loopId, call(loopId, n.toVariable)),
      // even only gets stuck in odd, whose purity is computed assuming that of even
      fun(evenId, IfExpr(LessEquals(n.toVariable, IntegerLiteral(0)), IntegerLiteral(0), call(oddId, dec))),
      fun(oddId, Assume(GreaterEquals(n.toVariable, IntegerLiteral(0)), call(evenId, dec)))))
    assert(local.isPartiallyPure(call(fid, x)))
    assert(local.isPartiallyPure(call(loopId, x)))
    assert(!local.isPartiallyPure(call(badId, x)))
    assert(!local.isPure(call(loopId, x))(using solvers.PurityOptions.unchecked))
    // odd first, so that even is checked while odd is assumed pure
    assert(!local.isPartiallyPure(call(oddId, x)))
    assert(!local.isPartiallyPure(call(evenId, x)))
  }





  test("Selectors and constructions that their paths and invariants make safe never get stuck") {
    val unchecked = solvers.PurityOptions.unchecked
    val l = Variable.fresh("l", T(listID)(IntegerType()))
    val headOf = ADTSelector(l, head)
    // the path of a selector implies the constructor test of a conjunction, or of a double negation
    assert(isPure(IfExpr(And(IsConstructor(l, consID), b), headOf, IntegerLiteral(0)))(using unchecked))
    assert(isPure(Or(Not(IsConstructor(l, consID)), GreaterThan(headOf, IntegerLiteral(0))))(using unchecked))
    assert(!isPure(Or(IsConstructor(l, consID), GreaterThan(headOf, IntegerLiteral(0))))(using unchecked))
    // a construction whose invariant holds whatever its fields that aren't values are
    val (boxID, nonnegID) = (FreshIdentifier("Box"), FreshIdentifier("nonneg"))
    val (keyID, countID) = (FreshIdentifier("key"), FreshIdentifier("count"))
    val box = mkSort(boxID, HasADTInvariant(nonnegID))() { _ =>
      Seq((boxID, Seq(ValDef(keyID, IntegerType()), ValDef(countID, IntegerType())))) }
    val nonneg = mkFunDef(nonnegID)() { _ => (Seq("b" :: T(boxID)()), BooleanType(), {
      case Seq(bx) => bx.getField(countID) >= E(BigInt(0)) }) }
    val local = baseSymbols.withSorts(Seq(box)).withFunctions(Seq(nonneg))
    assert(local.isPure(ADT(boxID, Seq(), Seq(x, IntegerLiteral(1))))(using unchecked))
    assert(!local.isPure(ADT(boxID, Seq(), Seq(x, IntegerLiteral(-1))))(using unchecked))
    assert(!local.isPure(ADT(boxID, Seq(), Seq(IntegerLiteral(1), x)))(using unchecked))
  }

  test("The purity of nested constructions with an invariant takes linear time") {
    val unchecked = solvers.PurityOptions.unchecked
    // lists of non-negative integers, as the strings of the string encoder
    val (natsID, nilID, natConsID, natsInvID) =
      (FreshIdentifier("Nats"), FreshIdentifier("NatNil"), FreshIdentifier("NatCons"), FreshIdentifier("nats_inv"))
    val (natHead, natTail) = (FreshIdentifier("head"), FreshIdentifier("tail"))
    val nats = mkSort(natsID, HasADTInvariant(natsInvID))() { _ => Seq(
      (nilID, Seq()),
      (natConsID, Seq(ValDef(natHead, IntegerType()), ValDef(natTail, T(natsID)())))) }
    val natsInv = mkFunDef(natsInvID)() { _ => (Seq("l" :: T(natsID)()), BooleanType(), {
      case Seq(l) => l.is(natConsID) ==> (l.getField(natHead) >= E(BigInt(0))) }) }
    val local = baseSymbols.withSorts(Seq(nats)).withFunctions(Seq(natsInv))
    def list(n: Int, last: Expr): Expr =
      (1 to n).foldRight(last)((i, tl) => ADT(natConsID, Seq(), Seq(IntegerLiteral(i), tl)))
    // each construction once checked its tail again, which took 2^n steps (20 s here)
    val start = System.nanoTime
    assert(local.isPure(list(20, ADT(nilID, Seq(), Seq())))(using unchecked))
    assert(!local.isPure(list(20, ADT(natConsID, Seq(), Seq(IntegerLiteral(-1), ADT(nilID, Seq(), Seq())))))(using unchecked))
    assert(System.nanoTime - start < 5e9, "took more than 5 s")
  }

  test("Transformations and searches with path conditions") {
    val e = IfExpr(b, Plus(x, IntegerLiteral(1)), x)
    val swapped = transformWithOps(e)(
      (e, path, op) => e match {
        case IntegerLiteral(i) if path.conditions == Seq(b) => IntegerLiteral(i + 1)
        case _ => op.sup(e, path)
      },
      (tpe, path, op) => op.sup(tpe, path))
    assert(swapped == IfExpr(b, Plus(x, IntegerLiteral(2)), x))

    val replaced = transformWithPC(e, Path.empty) { (e, path, op) =>
      if (e == x && path.conditions.nonEmpty) IntegerLiteral(0) else op.sup(e, path)
    }
    assert(replaced == IfExpr(b, Plus(IntegerLiteral(0), IntegerLiteral(1)), IntegerLiteral(0)))
    assert(transformWithPC(e)((e, path, op) => op.sup(e, path)) == e)

    assert(existsWithPC(e, Path.empty)((e, path) => e == x && path.conditions == Seq(Not(b))))
    assert(!existsWithPC(e, Path.empty)((e, path) => e == x && path.conditions.isEmpty))
  }

  test("Simplifications by constructors") {
    val l = Variable.fresh("l", T(listID)(IntegerType()))
    val cons = ADT(consID, Seq(IntegerType()), Seq(x, ADT(nilID, Seq(IntegerType()), Seq())))
    assert(simplifyByConstructors(UMinus(IntegerLiteral(-2))) == IntegerLiteral(2))
    assert(simplifyByConstructors(ADTSelector(cons, head)) == x)
    assert(simplifyByConstructors(IsConstructor(cons, consID)) == isCons(cons, consID))
    assert(simplifyByConstructors(Implies(BooleanLiteral(false), b)) == BooleanLiteral(true))
    assert(simplifyByConstructors(Plus(IntegerLiteral(0), x)) == x)
    assert(simplifyByConstructors(Minus(x, IntegerLiteral(0))) == x)
    assert(simplifyByConstructors(Times(IntegerLiteral(1), x)) == x)
    val y = ValDef.fresh("y", IntegerType())
    assert(simplifyByConstructors(Application(Lambda(Seq(y), y.toVariable), Seq(x))) == x)
    assert(simplifyByConstructors(ADTSelector(l, head)) == ADTSelector(l, head))
  }

  test("Applications of assumed lambdas and tuple selections") {
    val y = ValDef.fresh("y", IntegerType())
    assert(application(Assume(b, Lambda(Seq(y), y.toVariable)), Seq(x)) == Assume(b, x))
    assert(tupleSelect(Tuple(Seq(x, b)), 2, 2) == b)
    assert(tupleSelect(x, 1, 1) == x)
    intercept[RuntimeException](tupleSelect(x, 2, true))
  }

  test("Inlining uninterpreted calls") {
    val uid = FreshIdentifier("u")
    val y = ValDef.fresh("y", IntegerType())
    val call = UninterpretedCall(uid, Seq(), Seq(x), IntegerType())
    val inlined = inlineUninterpreted(Plus(call, IntegerLiteral(1)),
      Map((uid, Seq()) -> Lambda(Seq(y), Times(y.toVariable, IntegerLiteral(2)))))
    inlined match {
      case Plus(Let(vd, `x`, Times(v, IntegerLiteral(two))), IntegerLiteral(one)) =>
        assert(v == vd.toVariable && two == 2 && one == 1)
      case e => fail(s"Unexpected inlining $e")
    }
    assert(inlineUninterpreted(call, Map.empty) == call)
  }

  test("Explanations of typing errors") {
    val badCall = FunctionInvocation(fid, Seq(), Seq(BooleanLiteral(true)))
    assert(explainTyping(badCall).contains("because inc was instantiated with"))
    val unknownCall = FunctionInvocation(FreshIdentifier("unknown"), Seq(), Seq(x))
    assert(explainTyping(unknownCall).contains("is of type"))
    val badCons = ADT(consID, Seq(IntegerType()), Seq(BooleanLiteral(true), ADT(nilID, Seq(IntegerType()), Seq())))
    assert(explainTyping(badCons).contains("because Cons was instantiated with"))
    val unknownCons = ADT(FreshIdentifier("Unknown"), Seq(), Seq())
    assert(explainTyping(unknownCons).contains("is of type"))
    assert(explainTyping(Plus(x, b)).contains("is of type"))
  }

  test("Ground simplifications") {
    val reporter = new TestSilentReporter
    given ctx: Context = Context(reporter, new utils.InterruptManager(reporter), Options.empty)
    given sem: symbols.Semantics = InoxProgram(symbols).getSemantics.asInstanceOf[symbols.Semantics]
    val e = Plus(FunctionInvocation(badId, Seq(), Seq(IntegerLiteral(0))), x)
    assert(simplifyGround(e, reportErrors = true) == e)
    assert(simplifyGround(Plus(FunctionInvocation(fid, Seq(), Seq(IntegerLiteral(1))), x)) == Plus(IntegerLiteral(2), x))
  }

  test("A quantifier isn't lifted out of the premise of an implication") {
    given solvers.PurityOptions = solvers.PurityOptions.unchecked
    val (vx, vy) = (ValDef.fresh("x", IntegerType()), ValDef.fresh("y", IntegerType()))
    // `forall x. (forall y. y == x) ==> false` holds, and `forall x, y. y != x` doesn't
    val premise = Forall(Seq(vy), Equals(vy.toVariable, vx.toVariable))
    assert(simpForall(Seq(vx), Implies(premise, BooleanLiteral(false))) ==
      Forall(Seq(vx), Not(premise)))
    // a quantifier is lifted out of the conclusion
    val conclusion = Forall(Seq(vy), GreaterThan(vy.toVariable, vx.toVariable))
    simpForall(Seq(vx), Implies(b, conclusion)) match {
      case Forall(params, Implies(`b`, _)) => assert(params.size == 2)
      case other => fail(s"unexpected $other")
    }
  }

  test("A quantifier over a type that may be empty isn't lifted out of a conjunction") {
    // unless the front-end has checked that nothing fails, none is (see below)
    given solvers.PurityOptions = solvers.PurityOptions.assumeChecked
    val vx = ValDef.fresh("x", IntegerType())
    val positive = GreaterThan(vx.toVariable, IntegerLiteral(0))
    // when T is empty, `forall x. (forall z: T. false) && x > 0` doesn't hold, and `forall z: T. false` does
    val vz = ValDef.fresh("z", TypeParameter.fresh("T"))
    val empty = Forall(Seq(vz), BooleanLiteral(false))
    assert(simpForall(Seq(vx), And(empty, positive)) == Forall(Seq(vx), And(empty, positive)))
    // a quantifier over integers is lifted
    val vy = ValDef.fresh("y", IntegerType())
    simpForall(Seq(vx), And(Forall(Seq(vy), GreaterThan(vy.toVariable, vx.toVariable)), positive)) match {
      case Forall(params, _: And) => assert(params.size == 2)
      case other => fail(s"unexpected $other")
    }
  }

  test("Assumptions are only lifted from where they are evaluated") {
    import solvers.PurityOptions
    val vx = ValDef.fresh("x", IntegerType())
    val lambda = Lambda(Seq(vx), Assume(b, vx.toVariable))
    // a lambda may not be applied
    assert(liftAssumptions(lambda)(using PurityOptions.unchecked) == (Seq(), lambda))
    assert(liftAssumptions(lambda)(using PurityOptions.assumeChecked) == (Seq(b), Lambda(Seq(vx), vx.toVariable)))
    // nothing was checked of the body of a lambda whose parameter type may be empty
    val vr = ValDef.fresh("r", RefinementType(vx, BooleanLiteral(false)))
    val refined = Lambda(Seq(vr), Assume(b, vr.toVariable))
    assert(liftAssumptions(refined)(using PurityOptions.assumeChecked) == (Seq(), refined))
    // a quantifier holds where its instances fail, as a pi type does, unless the front-end has
    // checked that nothing fails, and then it evaluates its body, unless its type is empty
    val positive = GreaterThan(vx.toVariable, IntegerLiteral(0))
    val assumed = Forall(Seq(vx), Assume(b, positive))
    assert(liftAssumptions(assumed)(using PurityOptions.unchecked) == (Seq(), assumed))
    assert(liftAssumptions(assumed)(using PurityOptions.assumeChecked) == (Seq(b), Forall(Seq(vx), positive)))
    val vz = ValDef.fresh("z", TypeParameter.fresh("T"))
    val vacuous = Forall(Seq(vz), Assume(b, BooleanLiteral(true)))
    assert(liftAssumptions(vacuous)(using PurityOptions.assumeChecked) == (Seq(), vacuous))
    // a conditional evaluates the assumption of a branch when its condition holds
    val c = Variable.fresh("c", BooleanType())
    val (lifted, rest) = liftAssumptions(IfExpr(c, Assume(b, x), x))(using PurityOptions.unchecked)
    assert(lifted == Seq(Implies(c, b)) && rest == IfExpr(c, x, x))
  }

  test("A quantifier whose body may fail holds where it fails, as a pi type does") {
    import solvers.PurityOptions
    val (vx, vy) = (ValDef.fresh("x", IntegerType()), ValDef.fresh("y", IntegerType()))
    // `forall x. assume(b, true)` holds when `b` doesn't, and `assume(b, true)` fails
    val unused = Assume(b, BooleanLiteral(true))
    assert(simpForall(Seq(vx), unused)(using PurityOptions.unchecked) == Forall(Seq(vx), unused))
    assert(simpForall(Seq(vx), unused)(using PurityOptions.assumeChecked) == unused)
    // the simplifier keeps the quantifier whatever its body is, and the solver drops it
    assert(simpForall(Seq(vx), b)(using PurityOptions.unchecked) == Forall(Seq(vx), b))
    // the variables that the body doesn't mention are still dropped when one is left
    val used = Assume(b, GreaterThan(vy.toVariable, IntegerLiteral(0)))
    assert(simpForall(Seq(vx, vy), used)(using PurityOptions.unchecked) == Forall(Seq(vy), used))
    // `forall x. (forall y. assume(y < y, true)) && x > 0` doesn't hold, and
    // `forall x, y. assume(y < y, true) && x > 0` does: no quantifier comes out of a conjunction
    val stuck = Forall(Seq(vy), Assume(LessThan(vy.toVariable, vy.toVariable), BooleanLiteral(true)))
    val positive = GreaterThan(vx.toVariable, IntegerLiteral(0))
    assert(simpForall(Seq(vx), And(stuck, positive))(using PurityOptions.unchecked) == Forall(Seq(vx), And(stuck, positive)))
    simpForall(Seq(vx), And(stuck, positive))(using PurityOptions.assumeChecked) match {
      case Forall(params, _: And) => assert(params.size == 2)
      case other => fail(s"unexpected $other")
    }
  }

  test("Normalizing a normalized lambda gives it back, also inside another one") {
    import solvers.PurityOptions
    import SymbolOps.NormalizationLifting
    given PurityOptions = PurityOptions.unchecked
    val (vx, vy) = (ValDef.fresh("x", IntegerType()), ValDef.fresh("y", IntegerType()))
    val z = Variable.fresh("z", IntegerType())
    // `z + 1` is lifted out of both lambdas, and the inner one captures the outer parameter
    val inner = Lambda(Seq(vy), Plus(Plus(vy.toVariable, vx.toVariable), Plus(z, IntegerLiteral(1))))
    val outer = Lambda(Seq(vx), Application(inner, Seq(Plus(z, IntegerLiteral(1)))))
    for (l <- Seq(inner, outer); lifting <- Seq(NormalizationLifting.Simple, NormalizationLifting.Pure)) {
      val (nl, _) = normalizeStructure(l, lifting)
      assert(normalizeStructure(nl, lifting)._1 == nl, nl)
    }
    // the inner lambda of the normalized outer one has the outer parameter as a free variable, after
    // which none of its own variables is named, except the dependency that is that variable
    val (Lambda(Seq(px), Application(nInner: Lambda, _)), _) = normalizeStructure(outer, NormalizationLifting.Simple): @unchecked
    val (Lambda(params, _), deps) = normalizeStructure(nInner, NormalizationLifting.Simple)
    assert(!params.exists(_.id == px.id))
    assert(deps.forall { case (v, e, _) => v.id != px.id || e == px.toVariable })
  }
}
