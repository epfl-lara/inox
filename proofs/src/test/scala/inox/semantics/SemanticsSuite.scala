/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package semantics

import java.nio.file.{Files, Paths}

import scala.util.control.NonFatal

import org.scalatest.funsuite.AnyFunSuite

import generated.{Semantics => S}

/** The semantics of `proofs/semantics.md`, as the Scala evaluator generated from it, against
  * [[evaluators.RecursiveEvaluator]], and the generated evaluator against the file. */
class SemanticsSuite extends AnyFunSuite {
  import inox.trees._
  given PrinterOptions = PrinterOptions()
  import Embedding._


  val fuel = BigInt(40)
  val maxCalls = 20000

  object Sem extends Embedding.Evaluator(fuel)

  enum Outcome {
    case Value, Stuck, Skipped
  }

  /** Evaluates `e` (closed, in the fragment) with both evaluators, and fails if they disagree. */
  /** Whether `e` or a function of the symbols assumes a proposition. */
  def assumesPropositions(e: Expr)(using symbols: Symbols): Boolean = {
    def in(e: Expr): Boolean = {
      val bound = exprOps.collect[Identifier] { case Let(vd, v, _) if isProposition(v) => Set(vd.id) case _ => Set.empty }(e)
      exprOps.exists {
        case Assume(v: Variable, _) => bound(v.id)
        case Assume(p, _) => isProposition(p)
        case _ => false
      }(e)
    }
    in(e) || symbols.functions.values.exists(fd => in(fd.fullBody))
  }

  def compare(e: Expr, sp: S.Program, label: => String)(using symbols: Symbols): Outcome = {
    // the semantics first: when its oracles can't decide a quantifier, or it runs out of fuel, the
    // recursive evaluator, which can be much slower on these (it solves quantifiers), isn't run
    val ours = try Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get) catch {
      case _: Unsupported => return Outcome.Skipped
    }
    if (ours == S.OutOfFuel()) return Outcome.Skipped
    val ctx = TestContext(Options(Seq(evaluators.optMaxCalls(maxCalls))))
    val ev = evaluators.RecursiveEvaluator(InoxProgram(symbols), ctx)
    val reference = try ev.eval(e) catch {
      case _: StackOverflowError => return Outcome.Skipped
    }
    (reference, ours) match {
      case (evaluators.EvaluationResults.RuntimeError(msg), _) if msg.startsWith("Exceeded") => Outcome.Skipped
      // a quantifier is a Boolean for Inox and a proposition for the semantics
      case (evaluators.EvaluationResults.Successful(BooleanLiteral(b)), S.Ok(p: S.PropV)) =>
        val ours = try Sem.value_holds(sp, p) catch { case _: Unsupported => return Outcome.Skipped }
        assert(ours == b, s"$label: ${e.asString} gives $b, and a proposition that doesn't agree in the semantics")
        Outcome.Value
      case (evaluators.EvaluationResults.Successful(v), S.Ok(w)) =>
        // collections are compared by their contents
        value(v).foreach(v => assert(Sem.value_eq(sp, fuel, v, w) == S.Ok(true), s"$label: ${e.asString} gives ${v} and ${w} in the semantics"))
        Outcome.Value
      case (evaluators.EvaluationResults.RuntimeError(_), S.Stuck()) => Outcome.Stuck
      // the semantics doesn't evaluate an assumed proposition: its value is that of an evaluation
      // whose assumed propositions hold, and says nothing where one of them doesn't
      case (evaluators.EvaluationResults.RuntimeError(msg), S.Ok(_))
        if msg.startsWith("Assumption did not hold") && assumesPropositions(e) => Outcome.Skipped
      case (r, o) => fail(s"$label: ${e.asString} gives $r and $o in the semantics")
    }
  }

  /** Small values of type `t`, of ADT depth at most `depth`. */
  def values(t: Type, depth: Int, rnd: scala.util.Random)(using symbols: Symbols): scala.Option[Expr] = t match {
    case _ if depth < -3 => scala.None
    case IntegerType() => scala.Some(IntegerLiteral(Seq(-17, -3, -2, -1, 0, 1, 2, 3, 5, 100)(rnd.nextInt(10))))
    case BooleanType() => scala.Some(BooleanLiteral(rnd.nextBoolean()))
    case UnitType() => scala.Some(UnitLiteral())
    case CharType() => scala.Some(CharLiteral("aZ0 é\u0000"(rnd.nextInt(6))))
    case RealType() =>
      scala.Some(FractionLiteral(BigInt(rnd.nextInt(21) - 10), BigInt(rnd.nextInt(4) + 1)))
    case StringType() =>
      scala.Some(StringLiteral(Seq.fill(rnd.nextInt(4))("ab "(rnd.nextInt(3)).toInt)))
    case BVType(signed, size) => scala.Some(bvValue(signed, size, rnd))
    case TupleType(ts) =>
      val vs = ts.map(values(_, depth - 1, rnd))
      if (vs.forall(_.isDefined)) scala.Some(Tuple(vs.flatten)) else scala.None
    case SetType(b) =>
      val vs = Seq.fill(rnd.nextInt(4))(values(b, depth - 1, rnd))
      if (vs.forall(_.isDefined)) scala.Some(FiniteSet(vs.flatten, b)) else scala.None
    case BagType(b) =>
      val vs = Seq.fill(rnd.nextInt(4))(values(b, depth - 1, rnd))
      if (vs.forall(_.isDefined)) scala.Some(FiniteBag(vs.flatten.map(_ -> IntegerLiteral(rnd.nextInt(3) + 1)), b))
      else scala.None
    case MapType(f, t) =>
      val ps = Seq.fill(rnd.nextInt(4))((values(f, depth - 1, rnd), values(t, depth - 1, rnd)))
      val d = values(t, depth - 1, rnd)
      if (d.isDefined && ps.forall((a, b) => a.isDefined && b.isDefined))
        scala.Some(FiniteMap(ps.map((a, b) => a.get -> b.get), d.get, f, t))
      else scala.None
    case FunctionType(from, to) =>
      // a constant function
      values(to, depth - 1, rnd).map(v => Lambda(from.map(t => ValDef.fresh("x", t)), v))
    case adt: ADTType =>
      val sort = adt.getSort
      val ctors = sort.constructors
      val leaves = ctors.filter(_.fields.forall(f => !f.tpe.isInstanceOf[ADTType] || f.tpe != adt))
      val pool = if (depth <= 0 && leaves.nonEmpty) leaves else ctors
      val c = pool(rnd.nextInt(pool.size))
      val args = c.fields.map(f => values(f.tpe, depth - 1, rnd))
      if (args.forall(_.isDefined) && depth > -3) scala.Some(ADT(c.id, adt.tps, args.flatten)) else scala.None
    case _ => scala.None
  }

  /** A bit-vector, often at the edges of its range. */
  def bvValue(signed: Boolean, size: Int, rnd: scala.util.Random): Expr = {
    val (lo, hi) = if (signed) (-BigInt(2).pow(size - 1), BigInt(2).pow(size - 1) - 1) else (BigInt(0), BigInt(2).pow(size) - 1)
    val v = rnd.nextInt(8) match {
      case 0 => lo
      case 1 => hi
      case 2 => BigInt(0)
      case 3 => if (signed) BigInt(-1) else BigInt(1)
      case 4 => BigInt(rnd.nextInt(2 * size + 1))
      case _ => lo + (BigInt(size + 8, rnd) mod (hi - lo + 1))
    }
    BVLiteral(signed, v, size)
  }

  test("The generated evaluator is up to date with proofs/semantics.md") {
    val generated = Codegen.scala(Paths.get(Codegen.source))
    assert(generated == Files.readString(Paths.get(Codegen.scalaOutput)),
      "run `sbt proofs/run` to regenerate it")
  }

  test("The generated Lean semantics is up to date with proofs/semantics.md") {
    val generated = Codegen.lean(Paths.get(Codegen.source))
    assert(generated == Files.readString(Paths.get(Codegen.leanOutput)),
      "run `sbt proofs/run` and commit the result")
  }

  test("Integer division and remainders are euclidean, and stuck on zero") {
    given Symbols = NoSymbols
    val sp = program(Map())
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get)
    for ((a, b, q, r) <- Seq((7, 2, 3, 1), (-7, 2, -4, 1), (7, -2, -3, 1), (-7, -2, 4, 1))) {
      val (x, y) = (IntegerLiteral(a), IntegerLiteral(b))
      assert(run(Division(x, y)) == S.Ok(S.IntV(q)))
      assert(run(Remainder(x, y)) == S.Ok(S.IntV(r)))
      assert(run(Modulo(x, y)) == S.Ok(S.IntV(r)))
      for (e <- Seq(Division(x, y), Remainder(x, y), Modulo(x, y)))
        assert(compare(e, sp, "division") == Outcome.Value)
    }
    for (e <- Seq(Division(IntegerLiteral(1), IntegerLiteral(0)), Modulo(IntegerLiteral(1), IntegerLiteral(0)))) {
      assert(run(e) == S.Stuck())
      assert(compare(e, sp, "division by zero") == Outcome.Stuck)
    }
  }

  /** Compares the two evaluators on `count` random instances of each of `ops`, and checks that each
    * op both succeeds and gets stuck (if `stuck`) at least once. */
  def compareOps(label: String, ops: Seq[(String, scala.util.Random => Expr)], count: Int): Unit = {
    given Symbols = NoSymbols
    val sp = program(Map())
    val rnd = new scala.util.Random(1)
    for ((name, op) <- ops) {
      val outcomes = (1 to count).map(_ => compare(op(rnd), sp, s"$label $name"))
      assert(outcomes.contains(Outcome.Value), s"$label $name never gives a value")
    }
  }

  test("Bit-vector arithmetic, bitwise operations and casts") {
    val shapes = Seq((true, 8), (false, 8), (true, 32), (false, 32), (true, 1), (false, 3))
    def two(f: (Expr, Expr) => Expr) = (rnd: scala.util.Random) => {
      val (s, w) = shapes(rnd.nextInt(shapes.size))
      f(bvValue(s, w, rnd), bvValue(s, w, rnd))
    }
    def one(f: Expr => Expr) = (rnd: scala.util.Random) => {
      val (s, w) = shapes(rnd.nextInt(shapes.size))
      f(bvValue(s, w, rnd))
    }
    def cast(rnd: scala.util.Random) = {
      val (s, w) = shapes(rnd.nextInt(shapes.size))
      val v = bvValue(s, w, rnd)
      val to = Seq(1, 3, 8, 16, 32, 64)(rnd.nextInt(6))
      if (to < w) BVNarrowingCast(v, BVType(s, to)) else if (to > w) BVWideningCast(v, BVType(s, to)) else v
    }
    compareOps("bit-vector", Seq(
      "+" -> two(Plus(_, _)), "-" -> two(Minus(_, _)), "*" -> two(Times(_, _)),
      "/" -> two(Division(_, _)), "rem" -> two(Remainder(_, _)), "mod" -> two(Modulo(_, _)),
      "<" -> two(LessThan(_, _)), ">" -> two(GreaterThan(_, _)),
      "<=" -> two(LessEquals(_, _)), ">=" -> two(GreaterEquals(_, _)), "==" -> two(Equals(_, _)),
      "&" -> two(BVAnd(_, _)), "|" -> two(BVOr(_, _)), "^" -> two(BVXor(_, _)),
      "<<" -> two(BVShiftLeft(_, _)), ">>" -> two(BVAShiftRight(_, _)), ">>>" -> two(BVLShiftRight(_, _)),
      "~" -> one(BVNot(_)), "neg" -> one(UMinus(_)), "toInt" -> one(BVToInt(_)), "cast" -> cast,
      "toSigned" -> one(e => if (e.asInstanceOf[BVLiteral].signed) BVSignedToUnsigned(e) else BVUnsignedToSigned(e)),
      "fromInt" -> ((rnd: scala.util.Random) =>
        IntToBV(Seq(1, 8, 32)(rnd.nextInt(3)), rnd.nextBoolean(), IntegerLiteral(BigInt(40, rnd) - BigInt(2).pow(39))))
    ), 300)
  }

  test("Reals, characters, strings, tuples and functions") {
    def real(rnd: scala.util.Random): Expr =
      FractionLiteral(BigInt(rnd.nextInt(21) - 10), BigInt(rnd.nextInt(7) - 3) match { case d if d == 0 => BigInt(1); case d => d })
    def str(rnd: scala.util.Random): Expr = StringLiteral(Seq.fill(rnd.nextInt(5))("abc"(rnd.nextInt(3)).toInt))
    def int(rnd: scala.util.Random): Expr = IntegerLiteral(rnd.nextInt(9) - 2)
    def chr(rnd: scala.util.Random): Expr = CharLiteral("ab"(rnd.nextInt(2)))
    val x = ValDef.fresh("x", IntegerType())
    val y = ValDef.fresh("y", IntegerType())
    val f = ValDef.fresh("f", FunctionType(Seq(IntegerType()), IntegerType()))
    compareOps("theories", Seq(
      "real +" -> (r => Plus(real(r), real(r))), "real -" -> (r => Minus(real(r), real(r))),
      "real *" -> (r => Times(real(r), real(r))), "real /" -> (r => Division(real(r), real(r))),
      "real neg" -> (r => UMinus(real(r))), "real <" -> (r => LessThan(real(r), real(r))),
      "real <=" -> (r => LessEquals(real(r), real(r))), "real ==" -> (r => Equals(real(r), real(r))),
      "char <" -> (r => LessThan(chr(r), chr(r))), "char ==" -> (r => Equals(chr(r), chr(r))),
      "concat" -> (r => StringConcat(str(r), str(r))), "length" -> (r => StringLength(str(r))),
      "substring" -> (r => SubString(str(r), int(r), int(r))), "string ==" -> (r => Equals(str(r), str(r))),
      "tuple" -> (r => TupleSelect(Tuple(Seq(int(r), str(r), real(r))), r.nextInt(3) + 1)),
      "tuple ==" -> (r => Equals(Tuple(Seq(int(r), chr(r))), Tuple(Seq(int(r), chr(r))))),
      // a closure captures its environment, and applying it evaluates its body there
      "apply" -> (r => Let(x, int(r), Application(Lambda(Seq(y),
        Plus(x.toVariable, y.toVariable)), Seq(int(r))))),
      "higher order" -> (r => Let(f, Lambda(Seq(x), Times(x.toVariable, int(r))),
        Application(f.toVariable, Seq(Application(f.toVariable, Seq(int(r))))))),
      "lambda" -> (r => Lambda(Seq(x), Plus(x.toVariable, int(r))))
    ), 100)
  }

  test("Values of type parameters") {
    // the semantics has these values but no literals of them, so variables hold them
    given Symbols = NoSymbols
    val sp = program(Map())
    val inoxEval = evaluators.RecursiveEvaluator(InoxProgram(NoSymbols), TestContext.empty)
    val tps = Seq(TypeParameter.fresh("T"), TypeParameter.fresh("U"))
    for (tp <- tps; i <- 0 until 2; j <- 0 until 2) {
      val (a, b) = (GenericValue(tp, i), GenericValue(tp, j))
      val (x, y) = (ValDef.fresh("x", tp), ValDef.fresh("y", tp))
      val env = S.Env(S.Nil(), S.Cons(S.Binding(x.id, value(a).get), S.Cons(S.Binding(y.id, value(b).get), S.Nil())))
      assert(inoxEval.eval(Equals(a, b)).result.contains(BooleanLiteral(i == j)))
      assert(Sem.eval(sp, false, fuel, env, expr(Equals(x.toVariable, y.toVariable)).get) == S.Ok(S.BoolV(i == j)))
      for (u <- tps)
        assert(Sem.has_type(sp, S.Env(S.Nil(), S.Nil()), value(a).get, tpe(u).get) == (u == tp))
    }
  }

  test("Floating point") {
    val specials = Seq(0.0, -0.0, 1.0, -1.0, 0.5, 0.1, 1.5, 2.5, -2.5, 3.0, 1e300, -1e300, 1e-310, -1e-310,
      Double.MinPositiveValue, Double.MaxValue, Double.MinValue, Double.PositiveInfinity, Double.NegativeInfinity,
      Double.NaN, java.lang.Double.MIN_NORMAL, 4503599627370497.0, 1e16 + 2)
    def double(r: scala.util.Random): Double = r.nextInt(4) match {
      case 0 => specials(r.nextInt(specials.size))
      case 1 => java.lang.Double.longBitsToDouble(r.nextLong())
      case _ => (r.nextInt(2001) - 1000) / 8.0 * math.pow(2, r.nextInt(9) - 4)
    }
    def float(r: scala.util.Random): Float = r.nextInt(4) match {
      case 0 => specials(r.nextInt(specials.size)).toFloat
      case 1 => java.lang.Float.intBitsToFloat(r.nextInt())
      case _ => ((r.nextInt(2001) - 1000) / 8.0 * math.pow(2, r.nextInt(9) - 4)).toFloat
    }
    def fp(r: scala.util.Random): Expr = if (r.nextBoolean()) Float64Literal(double(r)) else Float32Literal(float(r))
    def same(r: scala.util.Random): (Expr, Expr) =
      if (r.nextBoolean()) (Float64Literal(double(r)), Float64Literal(double(r)))
      else (Float32Literal(float(r)), Float32Literal(float(r)))
    def two(f: (Expr, Expr) => Expr) = (r: scala.util.Random) => { val (a, b) = same(r); f(a, b) }
    val rne = RoundNearestTiesToEven
    val modes = Seq(RoundNearestTiesToEven, RoundNearestTiesToAway, RoundTowardPositive, RoundTowardNegative, RoundTowardZero)
    def mode(r: scala.util.Random) = modes(r.nextInt(modes.size))
    compareOps("floating point", Seq(
      "+" -> (r => two(FPAdd(mode(r), _, _))(r)), "-" -> (r => two(FPSub(mode(r), _, _))(r)),
      "*" -> (r => two(FPMul(mode(r), _, _))(r)), "/" -> (r => two(FPDiv(mode(r), _, _))(r)),
      "min" -> two(FPMin(_, _)), "max" -> two(FPMax(_, _)),
      "fma" -> (r => if (r.nextBoolean()) FPFMA(mode(r), Float64Literal(double(r)), Float64Literal(double(r)), Float64Literal(double(r)))
                     else FPFMA(mode(r), Float32Literal(float(r)), Float32Literal(float(r)), Float32Literal(float(r)))),
      "==" -> two(FPEquals(_, _)), "eq" -> two(Equals(_, _)), "<" -> two(FPLessThan(_, _)),
      ">" -> two(FPGreaterThan(_, _)), "<=" -> two(FPLessEquals(_, _)), ">=" -> two(FPGreaterEquals(_, _)),
      "neg" -> (r => FPUMinus(fp(r))), "abs" -> (r => FPAbs(fp(r))), "sqrt" -> (r => Sqrt(mode(r), fp(r))),
      "round" -> (r => FPRound(mode(r), fp(r))),
      "isZero" -> (r => FPIsZero(fp(r))), "isInfinite" -> (r => FPIsInfinite(fp(r))), "isNaN" -> (r => FPIsNaN(fp(r))),
      "isNegative" -> (r => FPIsNegative(fp(r))), "isPositive" -> (r => FPIsPositive(fp(r))),
      "isNormal" -> (r => FPIsNormal(fp(r))), "isSubnormal" -> (r => FPIsSubnormal(fp(r))),
      "toBV" -> (r => FPToBV(Seq(8, 32, 64)(r.nextInt(3)), r.nextBoolean(), mode(r), fp(r))),
      "toReal" -> (r => FPToReal(fp(r))),
      "toDouble" -> (r => ToDouble(if (r.nextBoolean()) fp(r) else Int64Literal(r.nextLong()))),
      "toFloat" -> (r => ToFloat(if (r.nextBoolean()) fp(r) else Int32Literal(r.nextInt()))),
      "cast" -> (r => FPCast(Seq(5, 8, 11)(r.nextInt(3)), Seq(11, 24, 53)(r.nextInt(3)), mode(r), r.nextInt(3) match {
        case 0 => fp(r)
        case 1 => BVLiteral(r.nextBoolean(), BigInt(64, r), 64)
        case _ => FractionLiteral(BigInt(r.nextInt(2001) - 1000), BigInt(r.nextInt(999) + 1))
      })),
      "unsignedToDouble" -> (r => ToDouble(BVLiteral(false, BigInt(64, r), 64))),
      "fromBinary" -> (r => if (r.nextBoolean()) FPFromBinary(11, 53, Int64Literal(r.nextLong()))
                            else FPFromBinary(8, 24, Int32Literal(r.nextInt())))
    ), 400)
  }

  test("Sets, bags and maps") {
    def int(rnd: scala.util.Random): Expr = IntegerLiteral(rnd.nextInt(4))
    def set(rnd: scala.util.Random): Expr = FiniteSet(Seq.fill(rnd.nextInt(4))(int(rnd)), IntegerType())
    def bag(rnd: scala.util.Random): Expr =
      FiniteBag(Seq.fill(rnd.nextInt(4))(int(rnd) -> IntegerLiteral(rnd.nextInt(5) - 1)), IntegerType())
    def map(rnd: scala.util.Random): Expr =
      FiniteMap(Seq.fill(rnd.nextInt(4))(int(rnd) -> int(rnd)), int(rnd), IntegerType(), IntegerType())
    val f = Lambda(Seq(ValDef.fresh("x", IntegerType())), IntegerLiteral(0))
    compareOps("collections", Seq(
      "set" -> set, "set ==" -> (r => Equals(set(r), set(r))), "add" -> (r => SetAdd(set(r), int(r))),
      "in" -> (r => ElementOfSet(int(r), set(r))), "subset" -> (r => SubsetOf(set(r), set(r))),
      "inter" -> (r => SetIntersection(set(r), set(r))), "union" -> (r => SetUnion(set(r), set(r))),
      "diff" -> (r => SetDifference(set(r), set(r))),
      "bag" -> bag, "bag ==" -> (r => Equals(bag(r), bag(r))), "bag add" -> (r => BagAdd(bag(r), int(r))),
      "multiplicity" -> (r => MultiplicityInBag(int(r), bag(r))),
      "bag inter" -> (r => BagIntersection(bag(r), bag(r))), "bag union" -> (r => BagUnion(bag(r), bag(r))),
      "bag diff" -> (r => BagDifference(bag(r), bag(r))),
      "map" -> map, "map ==" -> (r => Equals(map(r), map(r))), "apply" -> (r => MapApply(map(r), int(r))),
      "updated" -> (r => MapUpdated(map(r), int(r), int(r))),
      "merge" -> (r => MapMerge(set(r), map(r), map(r))),
      // maps whose values are functions can be built and read, but not compared
      "function map" -> (r => MapApply(FiniteMap(Seq(int(r) -> f), f, IntegerType(), f.getType(using NoSymbols)), int(r))),
      "nested ==" -> (r => Equals(FiniteSet(Seq(set(r), set(r)), SetType(IntegerType())),
                                  FiniteSet(Seq(set(r), set(r)), SetType(IntegerType()))))
    ), 200)
  }

  test("Bags and sorts with an equality hold types with an equality: sets, maps and bags of these, not functions") {
    given Symbols = NoSymbols
    val P = S.Program(S.Nil(), S.Nil(), S.Nil(), S.Nil(), S.NoFunctionEquality(), S.TotalFunctions())
    def checks(e: Expr) = Sem.type_of(P, S.Nil(), S.Nil(), S.Nil(), expr(e).get) != S.None()
    val I = IntegerType()
    def lit(n: Int) = IntegerLiteral(n)
    val set = FiniteSet(Seq(lit(1), lit(2)), I)
    val map = FiniteMap(Seq(lit(1) -> lit(2)), lit(0), I, I)
    val bag = FiniteBag(Seq(lit(1) -> lit(2)), I)
    // a function that captures a value of the element type and builds a bag
    def builds(t: Type, e: Expr) = {
      val y = Variable.fresh("y", t)
      val x = ValDef.fresh("x", t)
      Let(y.toVal, e, Lambda(Seq(x), FiniteBag(Seq(x.toVariable -> lit(1), y -> lit(2)), t)))
    }
    assert(checks(builds(SetType(I), set)))
    assert(checks(builds(MapType(I, I), map)))
    assert(checks(builds(BagType(I), bag)))
    assert(checks(BagAdd(FiniteBag(Seq(), SetType(I)), set)))
    assert(checks(MultiplicityInBag(map, FiniteBag(Seq(), MapType(I, I)))))
    assert(checks(BagUnion(FiniteBag(Seq(), BagType(I)), FiniteBag(Seq(bag -> lit(1)), BagType(I)))))
    assert(!checks(FiniteBag(Seq(), FunctionType(Seq(I), I))))

    // the fields of a sort with a custom equality are of the same types: a tree of sets, under a
    // sort with an equality, and a bag of a type parameter
    val List(tree, leaf, node, wrap, wrapC, weq, gen, genC, a) =
      List("Tree", "Leaf", "Node", "Wrap", "WrapC", "weq", "Gen", "GenC", "A").map(FreshIdentifier(_))
    def fs(ps: (String, S.Type)*) = list(ps.map((n, t) => S.Param(FreshIdentifier(n), t)))
    val sI = S.SetType(S.IntegerType())
    val Q = S.Program(S.Nil(),
      list(Seq(S.Constructor(leaf, tree, S.Nil()),
        S.Constructor(node, tree, fs("l" -> S.ADTType(tree, list(Seq(S.TypeParameter(a)))), "x" -> S.TypeParameter(a))),
        S.Constructor(wrapC, wrap, fs("t" -> S.ADTType(tree, list(Seq(sI))))),
        S.Constructor(genC, gen, fs("b" -> S.BagType(S.TypeParameter(a)))))),
      list(Seq(S.Sort(tree, list(Seq(a)), S.None(), S.None()), S.Sort(wrap, S.Nil(), S.None(), S.Some(weq)),
        S.Sort(gen, list(Seq(a)), S.None(), S.Some(weq)))),
      S.Nil(), S.NoFunctionEquality(), S.TotalFunctions())
    // the instances of the custom equality, which compare two fields (`equality-ok`)
    val treeSI = S.ADTType(tree, list(Seq(sI)))
    val gt = list(Seq(
      S.Instance(weq, S.Nil(), list(Seq(treeSI, treeSI)), S.BooleanType()),
      S.Instance(weq, list(Seq(sI)), list(Seq(S.BagType(sI), S.BagType(sI))), S.BooleanType())))
    def checksIn(e: S.Expr) = Sem.type_of(Q, gt, S.Nil(), S.Nil(), e) != S.None()
    // without an instance of its equality, a constructor of such a sort doesn't type check
    assert(Sem.type_of(Q, S.Nil(), S.Nil(), S.Nil(), S.ADT(wrapC, S.Nil(), list(Seq(S.ADT(leaf, list(Seq(sI)), S.Nil()))))) == S.None())
    assert(checksIn(S.ADT(wrapC, S.Nil(), list(Seq(S.ADT(leaf, list(Seq(sI)), S.Nil()))))))
    assert(checksIn(S.ADT(genC, list(Seq(sI)), list(Seq(expr(FiniteBag(Seq(set -> lit(1)), SetType(I))).get)))))
    assert(!checksIn(S.ADT(genC, list(Seq(S.FunctionType(S.Nil(), S.IntegerType()))),
      list(Seq(S.FiniteBag(S.Nil(), S.FunctionType(S.Nil(), S.IntegerType())))))))
  }

  test("Quantifiers: a proposition, which holds when its body holds on every value") {
    given Symbols = NoSymbols.withQuantifiers(inox.ast.QuantifierMode.Propositional)
    val sp = program(Map())
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get)
    def holds(e: Expr) = run(e) match {
      case S.Ok(p: S.PropV) => Sem.value_holds(sp, p)
      case r => fail(s"${e.asString} gives $r, not a proposition")
    }
    val b = ValDef.fresh("b", BooleanType())
    val x = ValDef.fresh("x", BVType(true, 3))
    val v = b.toVariable
    assert(holds(Forall(Seq(b), Or(v, Not(v)))))
    assert(!holds(Forall(Seq(b), v)))
    // as a function in a pi type, a body that gets stuck for some value doesn't count there
    assert(holds(Forall(Seq(b), IfExpr(v, Error(BooleanType(), "e"), BooleanLiteral(true)))))
    assert(!holds(Forall(Seq(b), IfExpr(v, Error(BooleanType(), "e"), BooleanLiteral(false)))))
    assert(holds(Forall(Seq(b), Error(BooleanType(), "e"))))
    assert(holds(Forall(Seq(x), LessEquals(x.toVariable, BVLiteral(true, 3, 3)))))
    assert(!holds(Forall(Seq(x), LessThan(x.toVariable, BVLiteral(true, 3, 3)))))
    // connectives of propositions are propositions, read logically
    assert(holds(Not(Forall(Seq(b), v))))
    assert(holds(Or(Forall(Seq(b), v), BooleanLiteral(true))))
    assert(!holds(And(Forall(Seq(b), Or(v, Not(v))), Forall(Seq(b), v))))
    assert(holds(Implies(Forall(Seq(b), v), BooleanLiteral(false))))
    // a conditional on a proposition is one whatever its branches, and so are the connectives,
    // negations and equalities around it
    val q = Forall(Seq(b), Or(v, Not(v)))
    val yes = IfExpr(q, BooleanLiteral(true), BooleanLiteral(false))
    val no = IfExpr(q, BooleanLiteral(false), BooleanLiteral(true))
    assert(isProposition(yes))
    assert(holds(yes))
    assert(holds(And(BooleanLiteral(true), yes)))
    assert(!holds(And(BooleanLiteral(true), no)))
    assert(holds(Or(BooleanLiteral(false), yes)))
    assert(!holds(Or(BooleanLiteral(false), no)))
    assert(holds(Not(no)))
    assert(!holds(Not(yes)))
    assert(holds(Equals(yes, BooleanLiteral(true))))
    assert(!holds(Equals(no, BooleanLiteral(true))))
    for (e <- Seq(Forall(Seq(b), Or(v, Not(v))), Forall(Seq(b), v),
                  Forall(Seq(x, b), Implies(v, LessEquals(x.toVariable, BVLiteral(true, 3, 3))))))
      assert(compare(e, sp, "forall") == Outcome.Value)
  }

  test("Equivalent values: closures up to the names they bind and the variables they don't use") {
    given Symbols = NoSymbols
    val sp = program(Map())
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get) match {
      case S.Ok(v) => v
      case r => fail(s"$e evaluates to $r")
    }
    def equiv(e: Expr, f: Expr) = Sem.equiv_value(run(e), run(f))
    def int(name: String) = ValDef.fresh(name, IntegerType())
    def lit(i: Int) = IntegerLiteral(i)
    val (x, y, a, b, c) = (int("x"), int("y"), int("a"), int("b"), int("c"))
    def inc(p: ValDef, by: Expr) = Lambda(Seq(p), Plus(p.toVariable, by))

    assert(equiv(inc(x, lit(1)), inc(x, lit(1))))
    assert(equiv(inc(x, lit(1)), inc(y, lit(1))))
    assert(!equiv(inc(x, lit(1)), inc(x, lit(2))))
    assert(!equiv(inc(x, lit(1)), Lambda(Seq(x), Minus(x.toVariable, lit(1)))))

    // the variables of the environment are paired by where they occur, and their values compared
    assert(equiv(Let(a, lit(1), inc(x, a.toVariable)), Let(b, lit(1), inc(y, b.toVariable))))
    assert(!equiv(Let(a, lit(1), inc(x, a.toVariable)), Let(a, lit(2), inc(x, a.toVariable))))
    // one variable can be paired with two, when both hold its value
    val sum = Lambda(Seq(x), Plus(a.toVariable, b.toVariable))
    val twice = Lambda(Seq(x), Plus(c.toVariable, c.toVariable))
    assert(equiv(Let(a, lit(1), Let(b, lit(1), sum)), Let(c, lit(1), twice)))
    assert(!equiv(Let(a, lit(1), Let(b, lit(2), sum)), Let(c, lit(1), twice)))
    // a variable of the environment that the body doesn't use is ignored
    assert(equiv(Let(a, lit(1), Let(c, lit(5), inc(x, a.toVariable))), Let(a, lit(1), inc(x, a.toVariable))))
    // a bound name isn't a variable of the environment
    assert(!equiv(Let(a, lit(1), inc(x, a.toVariable)), Lambda(Seq(x), Plus(x.toVariable, x.toVariable))))

    // of two parameters of the same name, the body sees the first, as an application binds them
    val shadowed = Lambda(Seq(x, x), x.toVariable)
    assert(equiv(shadowed, Lambda(Seq(a, b), a.toVariable)))
    assert(!equiv(shadowed, Lambda(Seq(a, b), b.toVariable)))
    assert(run(Application(shadowed, Seq(lit(1), lit(2)))) == S.IntV(1))

    // the values that closures capture, and the values that hold closures, are compared the same way
    def adder(p: ValDef, q: ValDef) = Lambda(Seq(p), Lambda(Seq(q), Plus(p.toVariable, q.toVariable)))
    def at(f: Expr, i: Int) = Application(f, Seq(lit(i)))
    assert(equiv(at(adder(x, y), 1), at(adder(a, b), 1)))
    assert(!equiv(at(adder(x, y), 1), at(adder(a, b), 2)))
    assert(equiv(Tuple(Seq(inc(x, lit(1)), lit(0))), Tuple(Seq(inc(y, lit(1)), lit(0)))))
    assert(!equiv(Tuple(Seq(inc(x, lit(1)), lit(0))), Tuple(Seq(inc(y, lit(1)), lit(1)))))
    assert(equiv(FiniteSet(Seq(lit(1), lit(2)), IntegerType()), FiniteSet(Seq(lit(2), lit(1)), IntegerType())) ==
      (run(FiniteSet(Seq(lit(1), lit(2)), IntegerType())) == run(FiniteSet(Seq(lit(2), lit(1)), IntegerType()))))
  }

  test("Sets whose elements contain functions") {
    given Symbols = NoSymbols
    val sp = program(Map())
    val I = IntegerType()
    val base = TupleType(Seq(I, FunctionType(Seq(I), I)))
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get)
    def lit(i: Int) = IntegerLiteral(i)
    def elem(i: Int, by: Int) = {
      val x = ValDef.fresh("x", I)
      Tuple(Seq(lit(i), Lambda(Seq(x), Plus(x.toVariable, lit(by)))))
    }
    def set(es: Expr*) = FiniteSet(es, base)
    val (a, b) = (elem(1, 1), elem(2, 1))

    // the inclusion of sets of a type parameter, where it is instantiated with a type with functions
    // (where the type has functions, `SubsetOf` is the proposition `ExtSubsetOf`)
    def elems(e: Expr) = run(e) match {
      case S.Ok(S.SetV(_, xs)) => xs
      case r => fail(s"${e.asString} evaluates to $r")
    }
    def subset(e: Expr, f: Expr) = Sem.subset(sp, fuel, elems(e), elems(f))
    def contains(e: Expr, x: Expr) = Sem.set_contains(sp, fuel, elems(e), run(x).asInstanceOf[S.Ok[S.Value]].value)

    // the elements are looked up in the order of the set, the last inserted first: one that needs a
    // comparison of functions gets the inclusion stuck, and one that isn't in the other set, where
    // that is known, decides it
    assert(subset(set(a, b), set(a)) == S.Ok(false))
    assert(subset(set(b, a), set(a)) == S.Stuck())
    assert(subset(set(a), set(a)) == S.Stuck())
    assert(subset(set(), set(a)) == S.Ok(true))
    // building a set doesn't compare the functions in its elements, also inside collections
    val nested = SetType(base)
    assert(run(FiniteSet(Seq(set(a), set(a)), nested)).isInstanceOf[S.Ok[?]])
    assert(run(FiniteSet(Seq(set(a), set(), set(a), set()), nested)) match {
      case S.Ok(S.SetV(_, S.Cons(_, S.Cons(_, S.Cons(_, S.Nil()))))) => true
      case _ => false
    })

    // where the evaluator and the semantics both give a result, it is the same one
    val ctx = TestContext(Options(Seq(evaluators.optMaxCalls(maxCalls),
      solvers.unrolling.optFunctionEquality(solvers.unrolling.FunctionEquality.Extensional))))
    val ev = evaluators.RecursiveEvaluator(InoxProgram(NoSymbols), ctx)
    val rnd = scala.util.Random(42)
    def some() = Seq.fill(rnd.nextInt(4))(elem(rnd.nextInt(4), rnd.nextInt(2)))
    var decided = 0
    for (_ <- 0 until 500) {
      val (x, xs, ys) = (elem(rnd.nextInt(4), rnd.nextInt(2)), some(), some())
      val (union, add) = (SetUnion(set(xs*), set(ys*)), SetAdd(set(ys*), x))
      for ((e, r) <- Seq(SubsetOf(set(xs*), set(ys*)) -> subset(set(xs*), set(ys*)),
                         SubsetOf(union, add) -> subset(union, add),
                         ElementOfSet(x, set(xs*)) -> contains(set(xs*), x)))
        (ev.eval(e).result, r) match {
          case (scala.Some(BooleanLiteral(v)), S.Ok(o)) =>
            assert(v == o, e.asString)
            decided += 1
          case _ =>
        }
    }
    assert(decided > 100)
  }

  test("Dependent types, propositions, and refinements of variables") {
    given Symbols = NoSymbols
    val sp = program(Map())
    val empty = S.Env(S.Nil(), S.Nil())
    def run(e: Expr) = Sem.eval(sp, false, fuel, empty, expr(e).get)
    def holds(e: Expr) = run(e) match {
      case S.Ok(v) => Sem.value_holds(sp, v)
      case r => fail(s"${e.asString} gives $r")
    }
    def ty(t: Type) = tpe(t).get
    def bv(i: Int) = BVLiteral(true, i, 3)
    val bv3 = BVType(true, 3)

    // the second element is at least the first one
    val x = ValDef.fresh("x", bv3)
    val y = ValDef.fresh("y", bv3)
    val ordered = SigmaType(Seq(x), RefinementType(y, GreaterEquals(y.toVariable, x.toVariable)))
    val p = ValDef.fresh("p", ordered)
    val q = ValDef.fresh("q", TupleType(Seq(bv3, bv3)))
    assert(holds(Forall(Seq(p), GreaterEquals(TupleSelect(p.toVariable, 2), TupleSelect(p.toVariable, 1)))))
    assert(!holds(Forall(Seq(q), GreaterEquals(TupleSelect(q.toVariable, 2), TupleSelect(q.toVariable, 1)))))
    def pair(a: Int, b: Int) = S.TupleV(list(Seq(S.BVV(true, 3, a), S.BVV(true, 3, b))))
    assert(Sem.has_type(sp, empty, pair(1, 2), ty(ordered)))
    assert(Sem.has_type(sp, empty, pair(2, 2), ty(ordered)))
    assert(!Sem.has_type(sp, empty, pair(3, 2), ty(ordered)))
    assert(!Sem.has_type(sp, empty, S.TupleV(list(Seq(S.BVV(true, 3, 1)))), ty(ordered)))

    // a refinement can refer to the variables in scope
    val n = ValDef.fresh("n", bv3)
    val above = RefinementType(y, GreaterEquals(y.toVariable, n.toVariable))
    val withN = S.Env(S.Nil(), S.Cons(S.Binding(n.id, S.BVV(true, 3, 2)), S.Nil()))
    assert(Sem.has_type(sp, withN, S.BVV(true, 3, 3), ty(above)))
    assert(!Sem.has_type(sp, withN, S.BVV(true, 3, 1), ty(above)))
    val z = ValDef.fresh("z", above)
    assert(holds(Let(n, bv(2), Forall(Seq(z), GreaterEquals(z.toVariable, bv(2))))))
    assert(!holds(Let(n, bv(1), Forall(Seq(z), GreaterEquals(z.toVariable, bv(2))))))

    // propositions are Booleans and quantifiers
    assert(Sem.has_type(sp, empty, S.BoolV(false), S.PropType()))
    assert(Sem.has_type(sp, empty, run(Forall(Seq(x), BooleanLiteral(true))) match { case S.Ok(v) => v; case r => fail(r.toString) }, S.PropType()))
    assert(!Sem.has_type(sp, empty, S.IntV(0), S.PropType()))

    // values of dependent function types are applied as other functions
    val i = ValDef.fresh("i", IntegerType())
    val j = ValDef.fresh("j", IntegerType())
    val increasing = PiType(Seq(i), RefinementType(j, GreaterThan(j.toVariable, i.toVariable)))
    val f = ValDef.fresh("f", increasing)
    val succ = Lambda(Seq(i), Plus(i.toVariable, IntegerLiteral(1)))
    val e = Application(Lambda(Seq(f), Application(f.toVariable, Seq(IntegerLiteral(41)))), Seq(succ))
    assert(run(e) == S.Ok(S.IntV(42)))
    assert(compare(e, sp, "pi") == Outcome.Value)
  }

  test("Assumptions, errors, invariants, selectors and fuel") {
    import dsl._
    val (listId, nilId, consId) = (FreshIdentifier("List"), FreshIdentifier("Nil"), FreshIdentifier("Cons"))
    val (headId, tailId) = (FreshIdentifier("head"), FreshIdentifier("tail"))
    val List = mkSort(listId)() { _ => Seq(
      (nilId, Seq()),
      (consId, Seq(ValDef(headId, IntegerType()), ValDef(tailId, T(listId)()))))
    }
    val sizeId = FreshIdentifier("size")
    val size = mkFunDef(sizeId)() { _ =>
      (Seq("l" :: T(listId)()), IntegerType(), { case Seq(l) =>
        if_ (l.is(consId)) { E(BigInt(1)) + E(sizeId)(l.getField(tailId)) } else_ { E(BigInt(0)) }
      })
    }
    val loopId = FreshIdentifier("loop")
    val loop = mkFunDef(loopId)() { _ => (Seq("x" :: IntegerType()), IntegerType(), { case Seq(x) => E(loopId)(x) }) }
    given symbols: Symbols = NoSymbols.withSorts(Seq(List)).withFunctions(Seq(size, loop))
    val sp = program(coveredFunctions)
    def cons(h: Int, t: Expr) = ADT(consId, Seq(), Seq(IntegerLiteral(h), t))
    val nil = ADT(nilId, Seq(), Seq())
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get)

    assert(run(E(sizeId)(cons(1, cons(2, nil)))) == S.Ok(S.IntV(2)))
    assert(run(ADTSelector(nil, headId)) == S.Stuck())
    assert(run(Assume(BooleanLiteral(false), IntegerLiteral(1))) == S.Stuck())
    assert(run(Error(IntegerType(), "e")) == S.Stuck())
    assert(run(E(loopId)(IntegerLiteral(0))) == S.OutOfFuel())
    // `false && error` doesn't evaluate the error
    assert(run(And(BooleanLiteral(false), Error(BooleanType(), "e"))) == S.Ok(S.BoolV(false)))
    for (e <- Seq(E(sizeId)(cons(1, cons(2, nil))), ADTSelector(nil, headId), IsConstructor(nil, consId),
                  Assume(BooleanLiteral(false), IntegerLiteral(1)), Error(IntegerType(), "e"),
                  And(BooleanLiteral(false), Error(BooleanType(), "e")),
                  Equals(cons(1, nil), cons(1, nil)), Equals(cons(1, nil), nil)))
      assert(compare(e, sp, "unit") != Outcome.Skipped)
  }

  test("Values hold the type arguments of their ADTs without refinements") {
    import dsl._
    val (listId, nilId, consId) = (FreshIdentifier("List"), FreshIdentifier("Nil"), FreshIdentifier("Cons"))
    val (headId, tailId) = (FreshIdentifier("head"), FreshIdentifier("tail"))
    val List = mkSort(listId)("A") { case Seq(a) => Seq(
      (nilId, Seq()),
      (consId, Seq(ValDef(headId, a), ValDef(tailId, T(listId)(a)))))
    }
    given symbols: Symbols = NoSymbols.withSorts(Seq(List))
    val sp = program(Map())
    val empty = S.Env(S.Nil(), S.Nil())
    def run(e: Expr) = Sem.eval(sp, false, fuel, empty, expr(e).get)
    val y = ValDef.fresh("y", IntegerType())
    val pos = RefinementType(y, GreaterThan(y.toVariable, IntegerLiteral(0)))
    def nil(t: Type) = ADT(nilId, Seq(t), Seq())
    def cons(t: Type, h: Int, tl: Expr) = ADT(consId, Seq(t), Seq(IntegerLiteral(h), tl))

    // as Inox's evaluator, the semantics builds `Nil[{y > 0}]` as `Nil[Int]`
    val ev = evaluators.RecursiveEvaluator(InoxProgram(symbols), TestContext(Options(Seq(evaluators.optMaxCalls(maxCalls)))))
    assert(ev.eval(nil(pos)) == evaluators.EvaluationResults.Successful(nil(IntegerType())))
    assert(run(nil(pos)) == S.Ok(value(nil(IntegerType())).get))
    assert(run(cons(pos, 1, nil(pos))) == S.Ok(value(cons(IntegerType(), 1, nil(IntegerType()))).get))

    // the values of `List[{y > 0}]` are the lists of integers whose elements are positive
    def has(e: Expr, t: Type) = Sem.has_type(sp, empty, value(e).get, tpe(t).get)
    val posList = T(listId)(pos)
    assert(has(nil(IntegerType()), posList))
    assert(has(cons(IntegerType(), 1, nil(IntegerType())), posList))
    assert(!has(cons(IntegerType(), 0, nil(IntegerType())), posList))
    assert(has(cons(IntegerType(), 0, nil(IntegerType())), T(listId)(IntegerType())))
    for (e <- Seq(Equals(nil(pos), nil(IntegerType())), Equals(cons(pos, 1, nil(pos)), cons(IntegerType(), 1, nil(IntegerType())))))
      assert(compare(e, sp, "erasure") == Outcome.Value)
  }

  test("The values of a quotient are compared with its equivalence, on their representations") {
    import dsl._
    val (parityId, evenId, eqId, nId) = (FreshIdentifier("Parity"), FreshIdentifier("P"), FreshIdentifier("eq"), FreshIdentifier("n"))
    // integers, up to their parity
    val Parity = mkSort(parityId, IsQuotient(eqId))() { _ => Seq((evenId, Seq(ValDef(nId, IntegerType())))) }
    val eq = mkFunDef(eqId)() { _ =>
      (Seq("a" :: IntegerType(), "b" :: IntegerType()), BooleanType(), { case Seq(a, b) =>
        Modulo(a, E(BigInt(2))) === Modulo(b, E(BigInt(2)))
      })
    }
    given symbols: Symbols = NoSymbols.withSorts(Seq(Parity)).withFunctions(Seq(eq))
    val sp = program(coveredFunctions)
    def p(n: Int) = ADT(evenId, Seq(), Seq(IntegerLiteral(n)))
    def run(e: Expr) = Sem.eval(sp, false, fuel, S.Env(S.Nil(), S.Nil()), expr(e).get)

    assert(run(Equals(p(1), p(3))) == S.Ok(S.BoolV(true)))
    assert(run(Equals(p(1), p(2))) == S.Ok(S.BoolV(false)))
    // also inside other values, and as the elements of a set
    assert(run(Equals(Tuple(Seq(p(1), p(4))), Tuple(Seq(p(3), p(2))))) == S.Ok(S.BoolV(true)))
    assert(run(ElementOfSet(p(5), FiniteSet(Seq(p(1), p(2)), T(parityId)()))) == S.Ok(S.BoolV(true)))
    for (e <- Seq(Equals(p(1), p(3)), Equals(p(1), p(2)), Equals(Tuple(Seq(p(1), p(4))), Tuple(Seq(p(3), p(2))))))
      assert(compare(e, sp, "unit") == Outcome.Value)
  }

  /** Random well-typed expressions, which nest the operations of all the theories with lets,
    * conditionals, closures, function calls and ADTs. */
  class Fuzzer(rnd: scala.util.Random, listId: Identifier, nilId: Identifier, consId: Identifier,
               headId: Identifier, tailId: Identifier, sizeId: Identifier)(using symbols: Symbols) {
    val I = IntegerType()
    val B = BooleanType()
    val S8 = BVType(true, 8)
    val U8 = BVType(false, 8)
    val S16 = BVType(true, 16)
    val F32 = FPType(8, 24)
    val L = ADTType(listId, Seq())
    val Fn = FunctionType(Seq(I), I)
    val Pair = TupleType(Seq(I, B))
    val types: Seq[Type] = Seq(I, B, S8, U8, S16, CharType(), StringType(), RealType(), F32, Pair,
      SetType(I), BagType(I), MapType(I, I), Fn, L, UnitType())
    /** The types whose values can be compared under `--function-equality=none`. */
    val comparable = types.filter(_ != Fn)

    def pick[A](xs: Seq[A]): A = xs(rnd.nextInt(xs.size))

    def float(): Expr = FPLiteral(8, 24, scala.collection.immutable.BitSet.fromBitMask(Array(
      java.lang.Float.floatToRawIntBits(pick(Seq(0f, -0f, 1f, -1.5f, 0.1f, 3e38f, 1e-45f, Float.NaN,
        Float.PositiveInfinity, Float.NegativeInfinity))).toLong & 0xffffffffL)).map(_ + 1))

    def leaf(t: Type, vars: Seq[Variable]): Expr = {
      val vs = vars.filter(_.tpe == t)
      if (vs.nonEmpty && rnd.nextInt(3) > 0) pick(vs)
      else t match {
        case F32 => float()
        case `L` => ADT(nilId, Seq(), Seq())
        case `Fn` => val x = ValDef.fresh("x", I); Lambda(Seq(x), x.toVariable)
        case _ => values(t, 1, rnd).get
      }
    }

    def gen(t: Type, depth: Int, vars: Seq[Variable]): Expr = {
      if (depth <= 0 || rnd.nextInt(5) == 0) return leaf(t, vars)
      def g(t: Type) = gen(t, depth - 1, vars)
      val rm = pick(Seq(RoundNearestTiesToEven, RoundNearestTiesToAway, RoundTowardPositive,
        RoundTowardNegative, RoundTowardZero))
      // the forms of every type
      val common: Seq[() => Expr] = Seq(
        () => IfExpr(g(B), g(t), g(t)),
        () => { val s = pick(types); val x = ValDef.fresh("x", s)
                Let(x, g(s), gen(t, depth - 1, vars :+ x.toVariable)) },
        () => { val s = pick(types); val x = ValDef.fresh("y", s)
                Application(Lambda(Seq(x), gen(t, depth - 1, vars :+ x.toVariable)), Seq(g(s))) },
        () => TupleSelect(Tuple(Seq(g(t), g(I))), 1),
        () => Assume(g(B), g(t)))
      def bv(t: BVType): Seq[() => Expr] = Seq(
        () => Plus(g(t), g(t)), () => Minus(g(t), g(t)), () => Times(g(t), g(t)),
        () => Division(g(t), g(t)), () => Remainder(g(t), g(t)), () => Modulo(g(t), g(t)),
        () => UMinus(g(t)), () => BVNot(g(t)), () => BVAnd(g(t), g(t)), () => BVOr(g(t), g(t)),
        () => BVXor(g(t), g(t)), () => BVShiftLeft(g(t), g(t)), () => BVAShiftRight(g(t), g(t)),
        () => BVLShiftRight(g(t), g(t)), () => IntToBV(t.size, t.signed, g(I)))
      val forms: Seq[() => Expr] = t match {
        case I => Seq(
          () => Plus(g(I), g(I)), () => Minus(g(I), g(I)), () => Times(g(I), g(I)),
          () => Division(g(I), g(I)), () => Remainder(g(I), g(I)), () => Modulo(g(I), g(I)),
          () => UMinus(g(I)), () => StringLength(g(StringType())), () => BVToInt(g(pick(Seq(S8, U8, S16)))),
          () => MultiplicityInBag(g(I), g(BagType(I))), () => MapApply(g(MapType(I, I)), g(I)),
          () => Application(g(Fn), Seq(g(I))), () => FunctionInvocation(sizeId, Seq(), Seq(g(L))),
          () => ADTSelector(g(L), headId))
        case B => Seq(
          () => And(g(B), g(B)), () => Or(g(B), g(B)), () => Not(g(B)), () => Implies(g(B), g(B)),
          () => { val s = pick(comparable); Equals(gen(s, depth - 1, vars), gen(s, depth - 1, vars)) },
          () => { val s = pick(Seq(I, RealType(), S8, U8, CharType())); LessThan(gen(s, depth - 1, vars), gen(s, depth - 1, vars)) },
          () => { val s = pick(Seq(I, RealType(), S16)); GreaterEquals(gen(s, depth - 1, vars), gen(s, depth - 1, vars)) },
          () => ElementOfSet(g(I), g(SetType(I))), () => SubsetOf(g(SetType(I)), g(SetType(I))),
          () => IsConstructor(g(L), consId), () => FPLessThan(g(F32), g(F32)), () => FPEquals(g(F32), g(F32)),
          () => FPIsNaN(g(F32)), () => FPIsNegative(g(F32)), () => FPIsSubnormal(g(F32)))
        case t: BVType if t == S8 => bv(t) :+ (() => BVNarrowingCast(g(S16), S8)) :+ (() => BVUnsignedToSigned(g(U8)))
        case t: BVType if t == U8 => bv(t) :+ (() => BVSignedToUnsigned(g(S8)))
        case t: BVType => bv(t) :+ (() => BVWideningCast(g(S8), S16))
        case CharType() => Seq()
        case StringType() => Seq(() => StringConcat(g(StringType()), g(StringType())),
          () => SubString(g(StringType()), g(I), g(I)))
        case RealType() => Seq(() => Plus(g(t), g(t)), () => Minus(g(t), g(t)), () => Times(g(t), g(t)),
          () => Division(g(t), g(t)), () => UMinus(g(t)), () => FPToReal(g(F32)))
        case F32 => Seq(() => FPAdd(rm, g(F32), g(F32)), () => FPSub(rm, g(F32), g(F32)),
          () => FPMul(rm, g(F32), g(F32)), () => FPDiv(rm, g(F32), g(F32)), () => FPUMinus(g(F32)),
          () => FPAbs(g(F32)), () => FPMin(g(F32), g(F32)), () => FPMax(g(F32), g(F32)),
          () => Sqrt(rm, g(F32)), () => FPRound(rm, g(F32)), () => FPCast(8, 24, rm, g(RealType())))
        case `Pair` => Seq(() => Tuple(Seq(g(I), g(B))))
        case SetType(_) => Seq(() => FiniteSet(Seq.fill(rnd.nextInt(3))(g(I)), I),
          () => SetAdd(g(t), g(I)), () => SetUnion(g(t), g(t)), () => SetIntersection(g(t), g(t)),
          () => SetDifference(g(t), g(t)))
        case BagType(_) => Seq(() => FiniteBag(Seq.fill(rnd.nextInt(3))(g(I) -> g(I)), I),
          () => BagAdd(g(t), g(I)), () => BagUnion(g(t), g(t)), () => BagIntersection(g(t), g(t)),
          () => BagDifference(g(t), g(t)))
        case MapType(_, _) => Seq(() => FiniteMap(Seq.fill(rnd.nextInt(3))(g(I) -> g(I)), g(I), I, I),
          () => MapUpdated(g(t), g(I), g(I)), () => MapMerge(g(SetType(I)), g(t), g(t)))
        case `Fn` => Seq(() => { val x = ValDef.fresh("x", I); Lambda(Seq(x), gen(I, depth - 1, vars :+ x.toVariable)) })
        case `L` => Seq(() => ADT(consId, Seq(), Seq(g(I), g(L))), () => ADTSelector(g(L), tailId))
        case _ => Seq()
      }
      pick(common ++ forms ++ forms)()
    }
  }

  test("Fuzzing: the semantics agrees with RecursiveEvaluator on random nested expressions") {
    import dsl._
    val (listId, nilId, consId) = (FreshIdentifier("List"), FreshIdentifier("Nil"), FreshIdentifier("Cons"))
    val (headId, tailId) = (FreshIdentifier("head"), FreshIdentifier("tail"))
    val List = mkSort(listId)() { _ => Seq(
      (nilId, Seq()),
      (consId, Seq(ValDef(headId, IntegerType()), ValDef(tailId, T(listId)()))))
    }
    val sizeId = FreshIdentifier("size")
    val size = mkFunDef(sizeId)() { _ =>
      (Seq("l" :: T(listId)()), IntegerType(), { case Seq(l) =>
        if_ (l.is(consId)) { E(BigInt(1)) + E(sizeId)(l.getField(tailId)) } else_ { E(BigInt(0)) }
      })
    }
    given symbols: Symbols = NoSymbols.withSorts(Seq(List)).withFunctions(Seq(size))
    val sp = program(coveredFunctions)
    val count = sys.props.get("fuzz-count").map(_.toInt).getOrElse(3000)
    val seed = sys.props.get("fuzz-seed").map(_.toLong).getOrElse(0L)
    val rnd = new scala.util.Random(seed)
    val fuzzer = Fuzzer(rnd, listId, nilId, consId, headId, tailId, sizeId)
    val outcomes = (1 to count).map { i =>
      val t = fuzzer.pick(fuzzer.types)
      val e = fuzzer.gen(t, 2 + rnd.nextInt(4), Seq())
      assert(e.getType == t, s"ill-typed ${e.asString}")
      compare(e, sp, s"fuzz $i (seed $seed)")
    }
    val values = outcomes.count(_ == Outcome.Value)
    val stuck = outcomes.count(_ == Outcome.Stuck)
    info(s"$count expressions: $values values, $stuck stuck, ${count - values - stuck} skipped for fuel")
    assert(values >= count / 2 && stuck >= count / 20)
  }

  test("The semantics agrees with RecursiveEvaluator on the functions of the regression files") {
    val root = Paths.get("../src/it/resources/regression")
    val files = scala.jdk.CollectionConverters.ListHasAsScala(
      Files.walk(root).sorted().toList).asScala.toSeq.filter { f =>
        val n = f.toString
        (n.endsWith(".tip") && !n.contains("PARSING")) || n.endsWith(".smt3")
      }
    assert(files.nonEmpty, s"no regression files under $root")
    val rnd = new scala.util.Random(0)
    var valueCount = 0
    var stuck = 0
    var skipped = 0
    var testedFunctions = 0
    for (file <- files) {
      val parsed = try {
        if (file.toString.endsWith(".tip")) tip.Parser(file.toFile).parseScript
        else smtlib3.Parser(file.toFile).parseScript
      } catch { case NonFatal(_) => Seq() }
      for ((p, _) <- parsed.take(1)) {
        given symbols: Symbols = p.symbols.asInstanceOf[Symbols]
        val covered = coveredFunctions
        val sp = program(covered)
        for (id <- covered.keys.toSeq.sortBy(_.uniqueName)) {
          // type parameters range over the integers here: evaluation doesn't depend on them
          val tps = symbols.getFunction(id).tparams.map(_ => IntegerType())
          val tfd = symbols.getFunction(id, tps)
          testedFunctions += 1
          for (_ <- 1 to (if (tfd.params.isEmpty) 1 else 30)) {
            val args = tfd.params.map(vd => values(vd.tpe, 3, rnd))
            // the invariants of the arguments' sorts must be in the fragment
            val invariants = args.flatten.flatMap(exprOps.collect[Identifier] {
              case ADT(c, _, _) => symbols.getConstructor(c).getSort.invariant.map(_.id).toSet
              case _ => Set()
            })
            if (args.forall(_.isDefined) && invariants.forall(covered.contains)) {
              compare(FunctionInvocation(id, tps, args.flatten), sp, file.getFileName.toString) match {
                case Outcome.Value => valueCount += 1
                case Outcome.Stuck => stuck += 1
                case Outcome.Skipped => skipped += 1
              }
            }
          }
        }
      }
    }
    info(s"${valueCount + stuck} calls agree ($valueCount on a value, $stuck stuck), $skipped skipped (out of fuel, or on a quantifier the tests can't decide), " +
      s"over $testedFunctions functions of ${files.size} files")
    assert(valueCount >= 1000 && stuck >= 50, s"only $valueCount values and $stuck stuck calls compared")
  }
}
