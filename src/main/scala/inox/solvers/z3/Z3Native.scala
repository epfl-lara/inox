/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers.z3

import inox.collections.*


import com.microsoft.z3.Z3Exception
import Z3Native._
import utils._
import utils.CaseSplit.*
import z3.scala.{Z3Solver => ScalaZ3Solver, _}
import solvers._

import scala.collection.mutable.{Map => MutableMap}

case class UnsoundExtractionException(ast: Z3AST, msg: String)
  extends Exception("Can't extract " + ast + " : " + msg)

// This is just to factor out the things that are common in "classes that deal
// with a Z3 instance"
trait Z3Native extends ADTManagers with Interruptible { self: AbstractSolver =>
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  type Trees = Z3AST
  type Model = Z3Model

  protected val semantics: program.Semantics
  given givenSemantics: semantics.type = semantics

  @volatile
  private var interrupted = false

  /** The resource limit of each check (`--z3-rlimit`), in Z3's resource units, if one is set. */
  protected val rlimit: Option[Long] = smtlib.optZ3Rlimit.resourceUnits(context.options)

  private var resourceOut = false

  override def resourceLimitReached: Boolean = resourceOut

  // What each check spent, see `resourceUsage`
  private val resourceCounts = new scala.collection.mutable.ArrayBuffer[Long]

  override def resourceUsage: ResourceUsage = ResourceUsage(resourceCounts.toSeq)

  // The counter that `rlimit` bounds, among the statistics of a solver
  private def resourceCount(statistics: => Map[String, Any]): Option[Long] =
    tryZ3(statistics).flatMap(_.get("rlimit count")).collect {
      case i: Int => i.toLong & 0xFFFFFFFFL
      case l: Long => l & 0xFFFFFFFFL
      case d: Double => d.toLong & 0xFFFFFFFFL
    }

  /** Runs a check of Z3 and records what it spent, and whether it gave up (`None`) because of the resource limit.
    * Z3 gives the same reason ("canceled") when it is interrupted, e.g. by a timeout, which is
    * not a resource-out.
    */
  protected def recordResourceOut(reasonUnknown: => String, statistics: => Map[String, Any])
                                 (check: => Option[Boolean]): Option[Boolean] = {
    resourceOut = false
    val before = resourceCount(statistics)
    val res = try check finally {
      // Z3 counts in an unsigned 32-bit integer, which a check can't wrap more than once
      for (b <- before; a <- resourceCount(statistics)) resourceCounts += ((a - b) & 0xFFFFFFFFL)
    }
    if (res.isEmpty && rlimit.exists(_ > 0) && !interrupted) {
      val reason = tryZ3(reasonUnknown).getOrElse("").toLowerCase
      resourceOut = reason.contains("canceled") || reason.contains("resource")
    }
    res
  }

  @volatile private var needsFree = false
  private var traceE: Exception = null

  protected def unsound(ast: Z3AST, msg: String): Nothing =
    throw UnsoundExtractionException(ast, msg)

  protected def reportUnfreed(trace: Exception): Unit = {
    println("!! Solver " + this.getClass.getName + "[" + this.hashCode + "] not freed properly prior to GC:")
    if (trace ne null) trace.printStackTrace()
  }

  override def finalize(): Unit = {
    if (needsFree) freeInternal(fromFinalizer = true)
  }

  /** The string alphabet of Z3 (its `encoding` parameter), which stays set while this solver lives. */
  private val stringEncoding: String = if (maxStringChar == 0xFFFF) "bmp" else "unicode"

  /** Called when an array built pointwise with `(_ map f)` is encoded (see
    * `smtlib.Z3Target.ignoreSolver1()`). */
  protected def pointwiseArrays(): Unit = ()

  private def pointwiseMap(f: Z3FuncDecl, args: Z3AST*): Z3AST = {
    pointwiseArrays()
    z3.mkArrayMap(f, args*)
  }

  protected[z3] var z3: Z3Context = null
  private var encodingHolder: Thread = null

  Z3Native.lock.synchronized {
    val holder = Z3Native.acquireEncoding(stringEncoding)
    var ctx: Z3Context = null
    var initialized = false
    try {
      ctx = new Z3Context(
        "MODEL"             -> true,
        "TYPE_CHECK"        -> true
      )
      // @nv: This MUST take place AFTER Z3Context was created!!
      // Well... actually maybe not, but let's just leave it here to be sure
      toggleWarningMessages(true)
      z3 = ctx
      encodingHolder = holder
      initialized = true
    } finally {
      if (!initialized) {
        if (ctx ne null) {
          try ctx.delete() catch { case scala.util.control.NonFatal(_) => () }
        }
        Z3Native.releaseEncoding(stringEncoding, holder)
      }
    }
  }
  traceE = new Exception()
  needsFree = true

  private def freeInternal(fromFinalizer: Boolean): Unit = {
    interruptManager.unregisterForInterrupts(this)
    val (wasUnfreed, trace) = Z3Native.lock.synchronized {
      synchronized {
        val unfreed = needsFree
        val t = traceE
        if (z3 ne null) {
          z3.delete()
          z3 = null
        }
        if (encodingHolder ne null) {
          Z3Native.releaseEncoding(stringEncoding, encodingHolder)
          encodingHolder = null
        }
        needsFree = false
        traceE = null
        (unfreed, t)
      }
    }
    if (fromFinalizer && wasUnfreed) reportUnfreed(trace)
  }

  def free(): Unit = freeInternal(fromFinalizer = false)

  def interrupt(): Unit = synchronized {
    if ((z3 ne null) && !interrupted) {
      interrupted = true
      z3.interrupt()
    }
  }

  def functionDefToDecl(tfd: TypedFunDef): Z3FuncDecl = {
    functions.cachedB(tfd) {
      val sortSeq    = tfd.params.map(vd => typeToSort(vd.getType))
      val returnSort = typeToSort(tfd.getType)

      z3.mkFuncDecl(freshName(tfd.id.name), sortSeq, returnSort)
    }
  }

  /** A fresh first-order uninterpreted function. */
  def declareFunction(name: String, from: Seq[Type], to: Type): Z3FuncDecl =
    z3.mkFuncDecl(freshName(name), from.map(typeToSort), typeToSort(to))

  def declareVariable(v: Variable): Z3AST = variables.cachedB(v) {
    symbolToFreshZ3Symbol(v)
  }

  // ADT Manager
  private[z3] val adtManager = new ADTManager

  // Bijections between Inox Types/Functions/Ids to Z3 Sorts/Decls/ASTs
  private[z3] val functions = new IncrementalBijection[TypedFunDef, Z3FuncDecl]()

  // The symbols are named by the solver rather than with the identifiers' global ids
  private val symbolNames = new SymbolNames

  // @nv: Z3 uses identifiers of the shape 'k!\d+' to represent
  //      its array functions, so we have to make sure to avoid collisions!
  private def symbolBase(name: String): String = if (name == "k") "k0" else name
  private def freshName(name: String): String = symbolNames.fresh(symbolBase(name))
  private def idName(id: Identifier): String = symbolNames(id, symbolBase(id.name))
  private[z3] val lambdas   = new IncrementalBijection[FunctionType, Z3FuncDecl]()
  private[z3] val firstOrderFunctions = new IncrementalBijection[Identifier, Z3FuncDecl]()
  private[z3] val variables = new IncrementalBijection[Variable, Z3AST]()

  private[z3] val constructors = new IncrementalBijection[ConsType, Z3FuncDecl]()
  private[z3] val selectors    = new IncrementalBijection[(ConsType, Int), Z3FuncDecl]()
  private[z3] val testers      = new IncrementalBijection[ConsType, Z3FuncDecl]()

  private[z3] val sorts = new IncrementalMap[Type, Z3Sort]()

  // Z3 declarations belong to the context rather than to the solver's scopes, so they stay
  // valid after a pop. Keeping them lets the unrolling templates, which are encoded once
  // and reused across pops, refer to the same declarations as the formulas asserted later.
  def push(): Unit = ()

  def pop(): Unit = ()

  def reset(): Unit = {
    throw new CantResetException(this)
  }

  private def declareStructuralSort(t: Type): Unit = {
    adtManager.declareADTs(t, declareDatatypes)
  }

  private def declareDatatypes(adts: Seq[(Type, DataType)]): Unit = {
    import Z3Context.{ADTSortReference, RecursiveType, RegularSort}

    val indexMap: Map[Type, Int] = adts.map(_._1).zipWithIndex.toOrderedMap

    def typeToSortRef(tt: Type): ADTSortReference = {
      if (indexMap contains tt) {
        RecursiveType(indexMap(tt))
      } else {
        RegularSort(typeToSort(tt))
      }
    }

    // Define stuff
    val defs = for ((_, DataType(sym, cases)) <- adts) yield {(
      idName(sym),
      cases.map(c => idName(c.sym)),
      cases.map(c => c.fields.map { case (id, tpe) => (idName(id), typeToSortRef(tpe))})
    )}

    val resultingZ3Info = z3.mkADTSorts(defs)

    for ((z3Inf, (tpe, DataType(sym, cases))) <- resultingZ3Info zip adts) {
      sorts += (tpe -> z3Inf._1)
      assert(cases.size == z3Inf._2.size)

      for ((c, (consFun, testFun)) <- cases zip (z3Inf._2 zip z3Inf._3)) {
        testers += (c.tpe -> testFun)
        constructors += (c.tpe -> consFun)
      }

      for ((c, fieldFuns) <- cases zip z3Inf._4) {
        assert(c.fields.size == fieldFuns.size)

        for ((selFun, index) <- fieldFuns.zipWithIndex) {
          selectors += (c.tpe, index) -> selFun
        }
      }
    }
  }

  // Prepare some of the Z3 sorts, but *not* the tuple sorts; these are created on-demand.
  {
    var initialized = false
    try {
      sorts += CharType() -> z3.mkBVSort(16)
      sorts += IntegerType() -> z3.mkIntSort()
      sorts += RealType() -> z3.mkRealSort()
      sorts += BooleanType() -> z3.mkBoolSort()
      // Z3 strings, whose characters go up to 0x2FFFF, or 0xFFFF in the BMP (see `stringEncoding`)
      sorts += StringType() -> z3.mkString("").getSort
      initialized = true
    } finally {
      if (!initialized) free()
    }
  }

  interruptManager.registerForInterrupts(this)

  /** The largest character of strings (see `optStringsBMP`). */
  protected lazy val maxStringChar: Int = solvers.maxStringChar(options)

  // assumes prepareSorts has been called....
  protected def typeToSort(oldtt: Type): Z3Sort = oldtt match {
    case BooleanType() | IntegerType() | RealType() | CharType() | StringType() =>
      sorts(oldtt)

    case tt @ BVType(_, i) =>
      sorts.cached(tt) {
        z3.mkBVSort(i)
      }

    case tpe @ (_: ADTType  | _: TupleType | _: TypeParameter | UnitType()) =>
      if (!sorts.contains(tpe)) declareStructuralSort(tpe)
      sorts(tpe)

    case tt @ SetType(base) =>
      sorts.cached(tt) {
        declareStructuralSort(tt)
        z3.mkSetSort(typeToSort(base))
      }

    case tt @ BagType(base) =>
      typeToSort(MapType(base, IntegerType()))

    case tt @ MapType(from, to) =>
      sorts.cached(tt) {
        declareStructuralSort(tt)
        val fromSort = typeToSort(from)
        val toSort = typeToSort(to)

        z3.mkArraySort(fromSort, toSort)
      }

    case ft @ FunctionType(from, to) =>
      sorts.cached(ft) {
        val symbol = z3.mkStringSymbol(freshName(ft.toString))
        z3.mkUninterpretedSort(symbol)
      }

    case other =>
      unsupported(other)
  }

  protected[z3] def toZ3Formula(expr: Expr, bindings: Map[Variable, Z3AST] = OrderedMap.empty): Z3AST =
    toZ3(expr)(using bindings)

  /** Encodes `ex` as a Z3 AST.
    *
    * The cases are split by theory into the `toZ3Core`, `toZ3Arithmetic`, ... methods below, which
    * are tried in order (see [[utils.CaseSplit]]).
    */
  protected def toZ3(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST =
    toZ3Core(ex) otherwise toZ3Arithmetic(ex) otherwise toZ3BitVectors(ex) otherwise toZ3Collections(ex) otherwise
      toZ3Strings(ex) otherwise unsupported(ex)

  /** Variables, literals, booleans, functions, ADTs and tuples. */
  protected def toZ3Core(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST = ex match {
    case Let(vd, e, b) =>
      val re = toZ3(e)
      toZ3(b)(using bindings + (vd.toVariable -> re))

    case a @ Assume(cond, body) =>
      val (rc, rb) = (toZ3(cond), toZ3(body))
      z3.mkITE(rc, rb, z3.mkConst(freshName("fail"), typeToSort(body.getType)))

    case v: Variable => bindings.getOrElse(v,
      variables.cachedB(v)(z3.mkConst(freshName(v.id.name), typeToSort(v.getType)))
    )

    case ite @ IfExpr(c, t, e) => z3.mkITE(toZ3(c), toZ3(t), toZ3(e))
    case And(exs) => z3.mkAnd(exs.map(toZ3)*)
    case Or(exs) => z3.mkOr(exs.map(toZ3)*)
    case Implies(l, r) => z3.mkImplies(toZ3(l), toZ3(r))
    case Not(Equals(l, r)) => z3.mkDistinct(toZ3(l), toZ3(r))
    case Not(e) => z3.mkNot(toZ3(e))
    case bv @ BVLiteral(_, _, _) =>
      z3.mkNumeral(bv.copy(signed = true).toBigInt.toString, typeToSort(bv.getType))
    case IntegerLiteral(v) => z3.mkNumeral(v.toString, typeToSort(IntegerType()))
    case FractionLiteral(n, d) => z3.mkNumeral(s"$n / $d", typeToSort(RealType()))
    case CharLiteral(c) => z3.mkInt(c, typeToSort(CharType()))
    case BooleanLiteral(v) => if (v) z3.mkTrue() else z3.mkFalse()
    case Equals(l, r) => z3.mkEq(toZ3( l ), toZ3( r ) )
    case u : UnitLiteral =>
      typeToSort(u.getType)
      val constructor = constructors.toB(UnitCons)
      constructor()

    case t @ Tuple(es) =>
      val tpe @ TupleType(tps) = t.getType: @unchecked
      typeToSort(tpe)
      val constructor = constructors.toB(TupleCons(tps))
      constructor(es.map(toZ3)*)

    case ts @ TupleSelect(t, i) =>
      val tpe @ TupleType(tps) = t.getType: @unchecked
      typeToSort(tpe)
      val selector = selectors.toB((TupleCons(tps), i-1))
      selector(toZ3(t))

    case c @ ADT(id, tps, args) =>
      typeToSort(c.getType) // Making sure the sort is defined
      val constructor = constructors.toB(ADTCons(id, tps.map(_.getType)))
      constructor(args.map(toZ3)*)

    case c @ ADTSelector(cc, sel) =>
      val tpe @ ADTType(_, tps) = cc.getType: @unchecked
      typeToSort(tpe) // Making sure the sort is defined
      val selector = selectors.toB(ADTCons(c.constructor.id, tps) -> c.selectorIndex)
      selector(toZ3(cc))

    case IsConstructor(e, id) =>
      val tpe @ ADTType(_, tps) = e.getType: @unchecked
      typeToSort(tpe)
      val tester = testers.toB(ADTCons(id, tps))
      tester(toZ3(e))

    case f @ FunctionInvocation(id, tps, args) =>
      z3.mkApp(functionDefToDecl(getFunction(id, tps.map(_.getType))), args.map(toZ3)*)

    // first-order uninterpreted functions of the unrolling solver (see [[unrolling.Templates.mkFunction]])
    case UninterpretedCall(id, Seq(), args, FunctionType(from, to)) =>
      val funDecl = firstOrderFunctions.cachedB(id)(declareFunction(id.name, from, to))
      z3.mkApp(funDecl, args.map(toZ3)*)

    case fa @ Application(caller, args) =>
      val ft @ FunctionType(froms, to) = caller.getType: @unchecked
      val funDecl = lambdas.cachedB(ft) {
        val sortSeq    = (ft +: froms).map(tpe => typeToSort(tpe))
        val returnSort = typeToSort(to)

        z3.mkFuncDecl(freshName("dynLambda"), sortSeq, returnSort)
      }
      z3.mkApp(funDecl, (caller +: args).map(toZ3)*)

    case gv @ GenericValue(tp, id) =>
      typeToSort(tp)
      val constructor = constructors.toB(TypeParameterCons(tp))
      constructor(toZ3(IntegerLiteral(id)))

    case _ => unhandled
  }

  /** Integer, real and bit-vector arithmetic and comparisons. */
  protected def toZ3Arithmetic(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST = ex match {
    case Plus(l, r) => l.getType match {
      case BVType(_,_) => z3.mkBVAdd(toZ3(l), toZ3(r))
      case _ => z3.mkAdd(toZ3(l), toZ3(r))
    }
    case Minus(l, r) => l.getType match {
      case BVType(_,_) => z3.mkBVSub(toZ3(l), toZ3(r))
      case _ => z3.mkSub(toZ3(l), toZ3(r))
    }
    case Times(l, r) => l.getType match {
      case BVType(_,_) => z3.mkBVMul(toZ3(l), toZ3(r))
      case _ => z3.mkMul(toZ3(l), toZ3(r))
    }
    case Division(l, r) =>
      val (rl, rr) = (toZ3(l), toZ3(r))
      l.getType match {
        case BVType(true, _) => z3.mkBVSdiv(rl, rr)
        case BVType(false, _) => z3.mkBVUdiv(rl, rr)
        case _ => z3.mkDiv(rl, rr)
      }
    case Remainder(l, r) => l.getType match {
      case BVType(true, _) => z3.mkBVSrem(toZ3(l), toZ3(r))
      case BVType(false, _) => z3.mkBVUrem(toZ3(l), toZ3(r))
      // the remainder of the euclidean division
      case _ => z3.mkMod(toZ3(l), toZ3(r))
    }

    case Modulo(l, r) => l.getType match {
      case BVType(false, _) => z3.mkBVUrem(toZ3(l), toZ3(r))
      case BVType(true, _) => z3.mkBVSmod(toZ3(l), toZ3(r))
      case _ =>
        z3.mkMod(toZ3(l), toZ3(r))
    }

    case UMinus(e) => e.getType match {
      case BVType(_,_) => z3.mkBVNeg(toZ3(e))
      case _ => z3.mkUnaryMinus(toZ3(e))
    }

    case LessThan(l, r) => l.getType match {
      case IntegerType() => z3.mkLT(toZ3(l), toZ3(r))
      case RealType() => z3.mkLT(toZ3(l), toZ3(r))
      case BVType(true,_) => z3.mkBVSlt(toZ3(l), toZ3(r))
      case BVType(false,_) => z3.mkBVUlt(toZ3(l), toZ3(r))
      case CharType() => z3.mkBVUlt(toZ3(l), toZ3(r))
    }
    case LessEquals(l, r) => l.getType match {
      case IntegerType() => z3.mkLE(toZ3(l), toZ3(r))
      case RealType() => z3.mkLE(toZ3(l), toZ3(r))
      case BVType(true,_) => z3.mkBVSle(toZ3(l), toZ3(r))
      case BVType(false,_) => z3.mkBVUle(toZ3(l), toZ3(r))
      case CharType() => z3.mkBVUle(toZ3(l), toZ3(r))
    }
    case GreaterThan(l, r) => l.getType match {
      case IntegerType() => z3.mkGT(toZ3(l), toZ3(r))
      case RealType() => z3.mkGT(toZ3(l), toZ3(r))
      case BVType(true,_) => z3.mkBVSgt(toZ3(l), toZ3(r))
      case BVType(false,_) => z3.mkBVUgt(toZ3(l), toZ3(r))
      case CharType() => z3.mkBVUgt(toZ3(l), toZ3(r))
    }
    case GreaterEquals(l, r) => l.getType match {
      case IntegerType() => z3.mkGE(toZ3(l), toZ3(r))
      case RealType() => z3.mkGE(toZ3(l), toZ3(r))
      case BVType(true,_) => z3.mkBVSge(toZ3(l), toZ3(r))
      case BVType(false,_) => z3.mkBVUge(toZ3(l), toZ3(r))
      case CharType() => z3.mkBVUge(toZ3(l), toZ3(r))
    }

    case _ => unhandled
  }

  /** Bit-vector specific operations and conversions. */
  protected def toZ3BitVectors(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST = ex match {
    case BVNot(e) => z3.mkBVNot(toZ3(e))
    case BVAnd(l, r) => z3.mkBVAnd(toZ3(l), toZ3(r))
    case BVOr(l, r) => z3.mkBVOr(toZ3(l), toZ3(r))
    case BVXor(l, r) => z3.mkBVXor(toZ3(l), toZ3(r))
    case BVShiftLeft(l, r) => z3.mkBVShl(toZ3(l), toZ3(r))
    case BVAShiftRight(l, r) => z3.mkBVAshr(toZ3(l), toZ3(r))
    case BVLShiftRight(l, r) => z3.mkBVLshr(toZ3(l), toZ3(r))

    case c @ BVWideningCast(e, _)  =>
      val Some((from, to)) = c.cast: @unchecked
      val BVType(signed, _) = e.getType: @unchecked
      if (signed) z3.mkSignExt(to - from, toZ3(e))
      else z3.mkZeroExt(to - from, toZ3(e))

    case c @ BVNarrowingCast(e, _) =>
      val Some((from, to)) = c.cast: @unchecked
      z3.mkExtract(to - 1, 0, toZ3(e))

    case BVUnsignedToSigned(e) => toZ3(e)
    case BVSignedToUnsigned(e) => toZ3(e)

    case BVToInt(e) =>
      val BVType(signed, _) = e.getType: @unchecked
      z3.mkBV2Int(toZ3(e), signed)
    // Z3's `int2bv` takes the integer modulo 2^size, whose two's-complement reading gives signed results
    case IntToBV(size, _, e) => z3.mkInt2BV(size, toZ3(e))

    case _ => unhandled
  }

  /** Sets, bags and maps. */
  protected def toZ3Collections(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST = ex match {
    case f @ FiniteSet(elems, base) =>
      elems.foldLeft(z3.mkEmptySet(typeToSort(base.getType)))((ast, el) => z3.mkSetAdd(ast, toZ3(el)))

    case ElementOfSet(e, s) => z3.mkSetMember(toZ3(e), toZ3(s))

    case SubsetOf(s1, s2) => { pointwiseArrays(); z3.mkSetSubset(toZ3(s1), toZ3(s2)) }

    case SetIntersection(s1, s2) => { pointwiseArrays(); z3.mkSetIntersect(toZ3(s1), toZ3(s2)) }

    case SetUnion(s1, s2) => { pointwiseArrays(); z3.mkSetUnion(toZ3(s1), toZ3(s2)) }

    case SetAdd(s, e) => z3.mkSetAdd(toZ3(s), toZ3(e))

    case SetDifference(s1, s2) => { pointwiseArrays(); z3.mkSetDifference(toZ3(s1), toZ3(s2)) }

    /**
     * ===== Bag operations =====
     */
    case fb @ FiniteBag(elems, base) =>
      typeToSort(fb.getType)
      // Elements with a multiplicity of zero or less are not in the bag.
      toZ3(FiniteMap(elems.map { case (k, m) => k -> IfExpr(GreaterThan(m, IntegerLiteral(0)), m, IntegerLiteral(0)) }, IntegerLiteral(0), base, IntegerType()))

    case BagAdd(b, e) =>
      val (bag, elem) = (toZ3(b), toZ3(e))
      z3.mkStore(bag, elem, z3.mkAdd(z3.mkSelect(bag, elem), toZ3(IntegerLiteral(1))))

    case MultiplicityInBag(e, b) =>
      z3.mkSelect(toZ3(b), toZ3(e))

    case BagUnion(b1, b2) =>
      val plus = z3.getFuncDecl(OpAdd, typeToSort(IntegerType()), typeToSort(IntegerType()))
      pointwiseMap(plus, toZ3(b1), toZ3(b2))

    case BagIntersection(b1, b2) =>
      toZ3(BagDifference(b1, BagDifference(b1, b2)))

    case BagDifference(b1, b2) =>
      val BagType(base) = b1.getType: @unchecked
      val abs = z3.getAbsFuncDecl()
      val plus = z3.getFuncDecl(OpAdd, typeToSort(IntegerType()), typeToSort(IntegerType()))
      val minus = z3.getFuncDecl(OpSub, typeToSort(IntegerType()), typeToSort(IntegerType()))
      val div = z3.getFuncDecl(OpDiv, typeToSort(IntegerType()), typeToSort(IntegerType()))

      val all2 = z3.mkConstArray(typeToSort(base), z3.mkInt(2, typeToSort(IntegerType())))
      val withNeg = pointwiseMap(minus, toZ3(b1), toZ3(b2))
      pointwiseMap(div, pointwiseMap(plus, withNeg, pointwiseMap(abs, withNeg)), all2)

    /**
     * ===== Map operations =====
     */
    case al @ MapApply(a, i) =>
      z3.mkSelect(toZ3(a), toZ3(i))

    case al @ MapUpdated(a, i, e) =>
      z3.mkStore(toZ3(a), toZ3(i), toZ3(e))

    case FiniteMap(elems, default, keyTpe, valueType) =>
      val ar = z3.mkConstArray(typeToSort(keyTpe.getType), toZ3(default))

      elems.foldLeft(ar) {
        case (array, (k, v)) => z3.mkStore(array, toZ3(k), toZ3(v))
      }

    case MapMerge(mask, map1, map2) =>
      // TODO: This should move to scala-z3
      def getIteFuncDecl(valueTpe: Type) = {
        val valueSort = typeToSort(valueTpe)
        val app = z3.mkITE(
          z3.mkConst(freshName("b"), typeToSort(BooleanType())),
          z3.mkConst(freshName("v1"), valueSort),
          z3.mkConst(freshName("v2"), valueSort))
        z3.getASTKind(app) match {
          case Z3AppAST(decl, _) => decl
          case _ => error("Unexpected non-app AST " + app)
        }
      }

      val MapType(_, valueTpe) = map1.getType: @unchecked
      pointwiseMap(getIteFuncDecl(valueTpe), toZ3(mask), toZ3(map1), toZ3(map2))

    case _ => unhandled
  }

  protected def toZ3Strings(ex: Expr)(using bindings: Map[Variable, Z3AST]): Z3AST = ex match {
    case s: StringLiteral if s.value.exists(_ > maxStringChar) =>
      unsupported(ex, "string with characters outside of the alphabet (see --strings-bmp)")

    case s: StringLiteral =>
      // Z3 reads the `\u{...}` escapes of SMT-LIB string literals
      z3.mkString(StringUtils.encode(s.value))

    case StringLength(a) =>
      z3.mkSeqLength(toZ3(a))

    case StringConcat(a, b) =>
      z3.mkSeqConcat(toZ3(a), toZ3(b))

    case SubString(a, start, Plus(start2, length)) if start == start2 =>
      z3.mkSeqExtract(toZ3(a), toZ3(start), toZ3(length))

    case SubString(a, start, end) =>
      z3.mkSeqExtract(toZ3(a), toZ3(start), toZ3(Minus(end, start)))

    case _ => unhandled
  }

  // The uninterpreted functions of the closures of models, by function value (see `uniquateClosure`)
  private val closureIds: MutableMap[(Int, FunctionType), Identifier] = MutableOrderedMap.empty

  /** The value of `tree`, the values of the constants that stand for the functions it refers to
    * recursively, and the uninterpreted functions that its closures call (see
    * [[SymbolOps.uniquateClosure]]). Both are given as models of uninterpreted functions. */
  protected[z3] def fromZ3Formula(model: Z3Model, tree: Z3AST, tpe: Type): (Expr, Map[Identifier, Expr], Map[Identifier, Lambda]) = {
    val z3ToFunctionConstants: MutableMap[Z3AST, UninterpretedCall] = MutableOrderedMap.empty
    val z3ToLambdas: MutableMap[Z3AST, Lambda] = MutableOrderedMap.empty
    val closures: MutableMap[Identifier, Lambda] = MutableOrderedMap.empty

    def rec(t: Z3AST, tpe: Type, seen: Set[Z3AST]): Expr = {
      val kind = z3.getASTKind(t)
      if (tpe == StringType() && com.microsoft.z3.Native.isString(z3.ptr, t.ptr)) {
        val size = com.microsoft.z3.Native.getStringLength(z3.ptr, t.ptr)
        val chars = new Array[Int](size)
        com.microsoft.z3.Native.getStringContents(z3.ptr, t.ptr, size, chars)
        if (chars.exists(c => c < 0 || c > maxStringChar)) unsound(t, "string with characters outside of the alphabet")
        else StringLiteral(chars.toSeq)
      } else kind match {
        case Z3NumeralIntAST(Some(v)) =>
          tpe match {
            case BVType(signed, size) => BVLiteral(signed, BigInt(v), size)
            case CharType() => CharLiteral(v.toChar)
            case IntegerType() => IntegerLiteral(BigInt(v))
            case other => unsupported(other, s"Unexpected target type for value $v")
          }

        case Z3NumeralIntAST(None) =>
          val ts = t.toString
          tpe match {
            case BVType(signed, size) =>
              if (ts.startsWith("#b")) BVLiteral(signed, BigInt(ts.drop(2), 2), size)
              else if (ts.startsWith("#x")) BVLiteral(signed, BigInt(ts.drop(2), 16), size)
              else if (ts.startsWith("#")) throw new InternalSolverError("z3", s"Unexpected format for BV value: $ts")
              else BVLiteral(signed, BigInt(ts, 10), size)

            case IntegerType() =>
              if (ts.startsWith("#")) throw new InternalSolverError("z3", s"Unexpected format for Integer value: $ts")
              else IntegerLiteral(BigInt(ts, 10))

            case other => unsupported(other, s"Unexpected target type for value $ts")
          }

        case Z3NumeralRealAST(n: BigInt, d: BigInt) => FractionLiteral(n, d)

        case Z3AppAST(decl, args) =>
          val argsSize = args.size
          if (argsSize == 0 && (variables `containsB` t)) {
            variables.toA(t)
          } else if(functions `containsB` decl) {
            val tfd = functions.toA(decl)
            assert(tfd.params.size == argsSize)
            FunctionInvocation(tfd.id, tfd.tps, args.zip(tfd.params).map{ case (a, p) => rec(a, p.getType, seen) })
          } else if (constructors `containsB` decl) {
            constructors.toA(decl) match {
              case ADTCons(id, tps) =>
                ADT(id, tps, args zip getConstructor(id, tps).fields map { case (a, vd) => rec(a, vd.getType, seen) })

              case UnitCons =>
                UnitLiteral()

              case TupleCons(ts) =>
                tupleWrap(args.zip(ts).map { case (a, t) => rec(a, t, seen) })

              case TypeParameterCons(tp) =>
                val IntegerLiteral(n) = rec(args(0), IntegerType(), seen): @unchecked
                GenericValue(tp, n.toInt)
            }
          } else {
            tpe match {
              case ft: FunctionType if seen(t) => z3ToFunctionConstants.getOrElse(t, {
                val res = UninterpretedCall(FreshIdentifier("x", true), Seq.empty, Seq.empty, FunctionType(Seq.empty, ft))
                z3ToFunctionConstants(t) = res
                res
              })

              case ft @ FunctionType(fts, tt) => z3ToLambdas.getOrElse(t, {
                val n = t.toString.split("!").last.init.toInt
                val args = fts.map(tpe => ValDef.fresh("x", tpe, true))
                val lambda = (lambdas.getB(ft)
                  .flatMap(decl => model.getFuncInterpretations.find(_._1 == decl))
                  .map { case (_, mapping, elseValue) =>
                    val body = mapping.foldLeft(rec(elseValue, tt, seen + t)) { case (elze, (z3Args, z3Result)) =>
                      if (t == z3Args.head) {
                        val cond = andJoin((args zip z3Args.tail).map { case (vd, z3Arg) =>
                          Equals(vd.toVariable, rec(z3Arg, vd.getType, seen + t))
                        })

                        IfExpr(cond, rec(z3Result, tt, seen + t), elze)
                      } else {
                        elze
                      }
                    }

                    Lambda(args, body)
                  }.getOrElse(try {
                    simplestValue(ft, allowSolver = false).asInstanceOf[Lambda]
                  } catch {
                    case _: NoSimpleValue =>
                      Lambda(args, exprOps.freshUninterpretedCall("default", args, tt))
                  }))

                val id = closureIds.getOrElseUpdate(n -> ft, FreshIdentifier("f", true))
                val res = uniquateClosure(id, lambda)
                closures(id) = lambda
                z3ToLambdas(t) = res
                res
              })

              case MapType(from, to) =>
                model.getArrayValue(t) match {
                  case Some((z3map, z3default)) =>
                    val default = rec(z3default, to, seen)
                    val entries = z3map.map {
                      case (k,v) => (rec(k, from, seen), rec(v, to, seen))
                    }

                    FiniteMap(entries.toSeq, default, from, to)
                  case None => unsound(t, "invalid array AST")
                }

              case BagType(base) =>
                val fm @ FiniteMap(entries, default, from, IntegerType()) = rec(t, MapType(base, IntegerType()), seen): @unchecked
                if (default != IntegerLiteral(0)) {
                  unsound(t, "co-finite bag AST")
                }

                FiniteBag(entries, base)

              case tpe @ SetType(dt) =>
                model.getSetValue(t) match {
                  case None => unsound(t, "invalid set AST")
                  case Some((_, false)) => unsound(t, "co-finite set AST")
                  case Some((set, true)) =>
                    val elems = set.map(e => rec(e, dt, seen))
                    FiniteSet(elems.toSeq, dt)
                }

              case _ =>
                import Z3DeclKind._
                z3.getDeclKind(decl) match {
                  case OpTrue =>    BooleanLiteral(true)
                  case OpFalse =>   BooleanLiteral(false)
            //      case OpEq =>      Equals(rargs(0), rargs(1))
            //      case OpITE =>     IfExpr(rargs(0), rargs(1), rargs(2))
            //      case OpAnd =>     andJoin(rargs)
            //      case OpOr =>      orJoin(rargs)
            //      case OpIff =>     Equals(rargs(0), rargs(1))
            //      case OpXor =>     not(Equals(rargs(0), rargs(1)))
            //      case OpNot =>     not(rargs(0))
            //      case OpImplies => implies(rargs(0), rargs(1))
            //      case OpLE =>      LessEquals(rargs(0), rargs(1))
            //      case OpGE =>      GreaterEquals(rargs(0), rargs(1))
            //      case OpLT =>      LessThan(rargs(0), rargs(1))
            //      case OpGT =>      GreaterThan(rargs(0), rargs(1))
            //      case OpAdd =>     Plus(rargs(0), rargs(1))
            //      case OpSub =>     Minus(rargs(0), rargs(1))
                  case OpUMinus =>  UMinus(rec(args(0), tpe, seen))
            //      case OpMul =>     Times(rargs(0), rargs(1))
            //      case OpDiv =>     Division(rargs(0), rargs(1))
            //      case OpIDiv =>    Division(rargs(0), rargs(1))
            //      case OpMod =>     Modulo(rargs(0), rargs(1))

                  case other => unsound(t,
                      s"""|Don't know what to do with this declKind: $other
                          |Expected type: ${Option(tpe).map{_.asString}.getOrElse("")}
                          |Tree: $t
                          |The arguments are: $args""".stripMargin
                    )
                }
            }
          }
        case _ => unsound(t, "unexpected AST")
      }
    }

    val res = rec(tree, tpe, OrderedSet.empty)
    val interpretations = z3ToFunctionConstants.toOrderedMap.map { case (ast, c) => c.id -> (Lambda(Seq.empty, z3ToLambdas(ast)): Expr) }

    (res, interpretations, closures.toOrderedMap)
  }

  // Tries to convert a Z3AST into a *ground* Expr. Doesn't try very hard, because
  //   1) we assume Z3 simplifies ground terms, so why match for +, etc, and
  //   2) we use this precisely in one context, where we know function invocations won't show up, etc.
  protected[z3] def asGround(tree: Z3AST, tpe: Type): Option[Expr] = {

    def rec(t: Z3AST, tpe: Type): Expr = z3.getASTKind(t) match {
      case Z3NumeralIntAST(Some(v)) =>
        tpe match {
          case BVType(signed, size) => BVLiteral(signed, BigInt(v), size)
          case CharType() => CharLiteral(v.toChar)
          case _ => IntegerLiteral(BigInt(v))
        }

      case Z3NumeralIntAST(None) =>
        val ts = t.toString
        tpe match {
          case BVType(signed, size) =>
            if (ts.startsWith("#b")) BVLiteral(signed, BigInt(ts.drop(2), 2), size)
            else if (ts.startsWith("#x")) BVLiteral(signed, BigInt(ts.drop(2), 16), size)
            else if (ts.startsWith("#")) unsound(t, s"Unexpected format for BV value: $ts")
            else BVLiteral(signed, BigInt(ts, 10), size)

          case _ =>
            if (ts.startsWith("#")) unsound(t, s"Unexpected format for Integer value: $ts")
            else IntegerLiteral(BigInt(ts, 10))
        }

      case Z3NumeralRealAST(n: BigInt, d: BigInt) => FractionLiteral(n, d)

      case Z3AppAST(decl, args) => {
        val argsSize = args.size
        if (functions `containsB` decl) {
          val tfd = functions.toA(decl)
          FunctionInvocation(tfd.id, tfd.tps, (args zip tfd.params).map(p => rec(p._1, p._2.getType)))
        } else if (lambdas `containsB` decl) {
          val ft @ FunctionType(from, _) = lambdas.toA(decl)
          Application(rec(args.head, ft), (args.tail zip from).map(p => rec(p._1, p._2)))
        } else if (argsSize == 0 && (variables `containsB` t)) {
          variables.toA(t)
        } else if (argsSize == 1 && (testers `containsB` decl)) {
          testers.toA(decl) match {
            case c @ ADTCons(id, tps) => IsConstructor(rec(args(0), c.getType), id)
            case _ => BooleanLiteral(true)
          }
        } else if (argsSize == 1 && (selectors `containsB` decl)) {
          selectors.toA(decl) match {
            case (c @ ADTCons(id, tps), i) =>
              ADTSelector(rec(args(0), c.getType), getConstructor(id).fields(i).id)
            case (c @ TupleCons(tps), i) =>
              TupleSelect(rec(args(0), c.getType), i + 1)
            case _ => unsound(t, "Unexpected selector tree")
          }
        } else if (constructors `containsB` decl) {
          constructors.toA(decl) match {
            case c @ ADTCons(id, tps) =>
              ADT(id, tps, (args zip getConstructor(id, tps).fields).map(p => rec(p._1, p._2.getType)))
            case c @ TupleCons(tps) =>
              Tuple((args zip tps).map(p => rec(p._1, p._2)))
            case UnitCons => UnitLiteral()
            case _ => unsound(t, "Unexpected constructor tree")
          }
        } else {
          import Z3DeclKind._
          z3.getDeclKind(decl) match {
            case OpTrue => BooleanLiteral(true)
            case OpFalse => BooleanLiteral(false)
            case op => unsound(t, "Unexpected decl kind: " + op)
          }
        }
      }

      case _ => unsound(t, "Unexpected tree")
    }

    try {
      Some(rec(tree, tpe))
    } catch {
      case _: UnsoundExtractionException => None
    }
  }

  protected[z3] def softFromZ3Formula(model: Z3Model, tree: Z3AST, tpe: Type) : Option[(Expr, Map[Identifier, Expr], Map[Identifier, Lambda])] = {
    try {
      Some(fromZ3Formula(model, tree, tpe))
    } catch {
      case e: Unsupported => None
      case e: UnsoundExtractionException => None
      case n: java.lang.NumberFormatException => None
    }
  }

  def symbolToFreshZ3Symbol(v: Variable): Z3AST = {
    z3.mkConst(freshName(v.id.name), typeToSort(v.getType))
  }

  def extractNot(e: Z3AST): Option[Z3AST] = z3.getASTKind(e) match {
    case Z3AppAST(decl, args) => z3.getDeclKind(decl) match {
      case OpNot => Some(args.head)
      case _ => None
    }
    case _ => None
  }

  private[z3] class ModelExtractor(model: Z3Model) {
    private val innerInterpretations: MutableMap[Identifier, Expr] = MutableOrderedMap.empty
    private val innerClosures: MutableMap[Identifier, Lambda] = MutableOrderedMap.empty

    def apply(z3ast: Z3AST, tpe: Type): Expr = {
      val (e, cs, fs) = fromZ3Formula(model, z3ast, tpe)
      innerInterpretations ++= cs
      innerClosures ++= fs
      e
    }

    def get(z3ast: Z3AST, tpe: Type): Option[Expr] =
      softFromZ3Formula(model, z3ast, tpe).map { case (e, cs, fs) =>
        innerInterpretations ++= cs
        innerClosures ++= fs
        e
      }

    def interpretations = innerInterpretations.toOrderedMap

    /** The uninterpreted functions that the extracted closures call, at no type arguments. */
    def closures = innerClosures.toOrderedMap
  }

  def extractModel(model: Z3Model): program.Model = {
    val ex = new ModelExtractor(model)

    val vars = variables.aToB.flatMap {
      /** WARNING this code is very similar to Z3Unrolling.modelEval!!! */
      case (v,z3ID) => tryZ3Opt((v.getType match {
        case BooleanType() =>
          model.evalAs[Boolean](z3ID).map(BooleanLiteral.apply)

        case Int32Type() =>
          model.evalAs[Int](z3ID).map(Int32Literal(_)).orElse {
            model.eval(z3ID).flatMap(t => ex.get(t, Int32Type()))
          }

         /*
          * NOTE The following could be faster than the default case, but be carefull to
          *      fallback to the default when a BigInt doesn't fit in a regular Int.
          *
          * case IntegerType() =>
          *  model.evalAs[Int](z3ID).map(IntegerLiteral(_)).orElse {
          *    model.eval(z3ID).flatMap(ex.get(_, IntegerType()))
          *  }
          */

        case other => model.eval(z3ID).flatMap(t => ex.get(t, other))
      }).map(v.toVal -> _))
    }

    val interpretations: MutableMap[(Identifier, Seq[Type]), Expr] = MutableOrderedMap.empty
    interpretations ++= ex.interpretations.map(p => (p._1, Seq.empty[Type]) -> p._2)
    interpretations ++= ex.closures.map(p => (p._1, Seq.empty[Type]) -> p._2)

    inox.Model(program)(vars, interpretations.toOrderedMap)
  }

  def extractUnsatAssumptions(cores: Set[Z3AST]): Set[Expr] = {
    cores.flatMap { c =>
      variables.getA(c).orElse(z3.getASTKind(c) match {
        case Z3AppAST(decl, args) => z3.getDeclKind(decl) match {
          case OpNot => variables.getA(args.head)
          case _ => None
        }
        case ast => None
      })
    }
  }
}

object Z3Native {

  /** A native Z3 solver that needs a string alphabet that another solver of the same thread is using. */
  class EncodingConflictException(msg: String) extends Exception(msg)

  /** The monitor under which native solvers create and delete their Z3 contexts (see [[Z3Native]]).
    * The string alphabet below is guarded by the same monitor, which a solver that waits for the
    * alphabet releases (`wait`): the solvers that use the current alphabet can then be freed,
    * which they couldn't under a monitor of their own.
    */
  private[z3] val lock = new Object

  // Z3's string alphabet is a global parameter (`encoding`), which all the native Z3 solvers of the
  // process share. A solver sets it when it is created, and it can't change while a solver uses it:
  // a solver that needs the other alphabet waits until the solvers that use the current one are
  // freed. The solvers that wait for a change go first, so that they aren't starved. A thread that
  // holds a solver with the other alphabet would wait for itself, so it gets an exception instead.
  private var encoding: String = "unicode"
  private var encodingUsers: Int = 0
  private val encodingWaiters = MutableOrderedMap.empty[String, Int].withDefaultValue(0)
  private val encodingHolders = MutableOrderedMap.empty[(Thread, String), Int].withDefaultValue(0)

  /** Sets Z3's string alphabet to `enc` for a new solver, and returns the thread that holds it. */
  private[z3] def acquireEncoding(enc: String): Thread = lock.synchronized {
    val thread = Thread.currentThread
    if (encodingHolders.exists { case ((t, e), n) => t == thread && e != enc && n > 0 }) {
      throw new EncodingConflictException(
        s"Z3's string alphabet can't be set to $enc while this thread uses native Z3 solvers with $encoding strings")
    }
    // A thread that already holds the alphabet doesn't wait for the others.
    if (encodingHolders((thread, enc)) == 0) {
      def othersWaiting = encodingWaiters.exists { case (e, n) => e != enc && n > 0 }
      encodingWaiters(enc) += 1
      try {
        while (!(encodingUsers == 0 || (encoding == enc && !othersWaiting))) lock.wait()
      } finally {
        encodingWaiters(enc) -= 1
      }
    }
    if (encoding != enc) {
      com.microsoft.z3.Native.globalParamSet("encoding", enc)
      encoding = enc
    }
    encodingUsers += 1
    encodingHolders((thread, enc)) += 1
    thread
  }

  /** Releases the alphabet that `acquireEncoding` gave to `thread`. */
  private[z3] def releaseEncoding(enc: String, thread: Thread): Unit = lock.synchronized {
    encodingUsers -= 1
    encodingHolders((thread, enc)) -= 1
    if (encodingHolders((thread, enc)) == 0) encodingHolders -= ((thread, enc))
    lock.notifyAll()
  }

  def tryZ3[T](res: => T): Option[T] =
    // @nv: Z3 sometimes throws an exception when functions are called after Z3 has been canceled
    try { Some(res) } catch { case e: Z3Exception => None }

  def tryZ3Opt[T](res: => Option[T]): Option[T] =
    tryZ3(res).flatten

}