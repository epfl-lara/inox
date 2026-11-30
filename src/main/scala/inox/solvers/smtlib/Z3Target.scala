/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import _root_.smtlib.trees.Terms.{Identifier => SMTIdentifier, Let => SMTLet, _}
import _root_.smtlib.extensions.tip.Terms.{Lambda => SMTLambda, _}
import _root_.smtlib.trees.Commands.{FunDef => SMTFunDef, _}
import _root_.smtlib.trees.CommandsResponses.{Error => SMTError, _}
import _root_.smtlib.extensions.tip.Parser
import _root_.smtlib.extensions.tip.Lexer
import _root_.smtlib.lexer.Tokens
import _root_.smtlib.interpreters.Z3Interpreter
import _root_.smtlib.theories.Core.{Equals => SMTEquals, _}
import _root_.smtlib.theories.Operations._
import _root_.smtlib.theories._

import utils._
import utils.CaseSplit.*

// In millions of z3 resource units
// An Int, so that the limit in resource units can't overflow the Long it is computed in
object optZ3Rlimit extends IntOptionDef("z3-rlimit", -1, "<N>") {
  /** The limit in z3's resource units, which z3 takes as an unsigned 32-bit integer, if one is set. */
  def resourceUnits(options: Options): Option[Long] = {
    val rlimit = options.findOptionOrDefault(this).toLong * 1000000L min 0xFFFFFFFFL
    if (rlimit >= 0) Some(rlimit) else None
  }
}

trait Z3Target extends SMTLIBTarget with SMTLIBDebugger {
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  def targetName = "z3"

  // 0 is no limit
  override protected def checkResourceLimit: Option[Long] = optZ3Rlimit.resourceUnits(options).filter(_ > 0)

  protected def interpreterOpts = {
    Seq(
      "-in",
      "-smt2"
    ) ++ optZ3Rlimit.resourceUnits(options).map(rlimit => s"rlimit=$rlimit")
  }

  // the parser doesn't refer to the target, so that the processes left for other solvers don't
  // keep it alive
  protected type Z3Parser = Z3Target.Z3Parser

  override protected def answerParser(in: java.io.BufferedReader): _root_.smtlib.parser.Parser =
    new Z3Parser(new Lexer(in))

  // The processes are reused by solvers started with the same command line and string encoding,
  // as Z3 keeps its options when it is reset
  private def processKey: Seq[String] =
    (targetName +: interpreterOpts) :+ s"encoding=${if (maxStringChar == 0xFFFF) "bmp" else "default"}"

  protected val interpreter = {
    val opts = interpreterOpts
    takeIdle().getOrElse {
      reporter.debug("Invoking solver "+targetName+" with "+opts.mkString(" "))
      new PipelinedZ3Interpreter(targetName, opts.toArray, out => new Z3Parser(new Lexer(out)))
    }
  }

  // an idle process whose reset succeeded, the others are freed
  @scala.annotation.tailrec
  private def takeIdle(): Option[PipelinedZ3Interpreter] = ProcessPool.take(processKey) match {
    case Some(z3: PipelinedZ3Interpreter) if z3.awaitReset() => Some(z3)
    case Some(process) => process.free(); takeIdle()
    case None => None
  }

  override protected def recycle(): Boolean = interpreter match {
    // the process resets while it is idle, and the next solver to take it waits for that
    case z3: PipelinedZ3Interpreter =>
      z3.resetLater()
      ProcessPool.give(processKey, z3)
      true
    case _ => false
  }

  // Z3 version 4.5.1 has disabled producing unsat assumptions by default,
  // so make sure it is enabled at this point.
  emit(SetOption(ProduceUnsatAssumptions(true)))

  /* Z3 answers a check without scopes or assumptions with a non-incremental solver, whose models
   * give the variables that its preprocessing eliminated as terms. Equalities of arrays built with
   * `(_ map f)`, as for `s1.subsetOf(s2)` or `s1 ++ s2 == s3`, are left unevaluated in these terms,
   * so their values can't be extracted. Once such an array shows up, Z3 uses its incremental
   * solver, whose models evaluate them. The non-incremental solver is kept otherwise, as it is much
   * faster on floating point. The option outlives `reset`, so each solver sets it, and older
   * versions of Z3 that don't know it ignore it. */
  private var ignoringSolver1 = false
  private def setIgnoreSolver1(ignore: Boolean): Unit =
    emit(SetOption(AttributeOption(Attribute(SKeyword(Z3Target.ignoreSolver1), Some(SSymbol(ignore.toString))))), rawOut = true)
  setIgnoreSolver1(false)

  protected def ignoreSolver1(): Unit = if (!ignoringSolver1) {
    ignoringSolver1 = true
    setIgnoreSolver1(true)
  }

  // Under `--strings-bmp`, restrict the string alphabet to the BMP (the default `unicode` encoding
  // ranges up to 0x2FFFF, as SMT-LIB). Older versions of Z3 don't know the option, so we ignore
  // errors here.
  if (maxStringChar == 0xFFFF)
    emit(SetOption(AttributeOption(Attribute(SKeyword("encoding"), Some(SSymbol("bmp"))))), rawOut = true)


  protected class Version(val major: Int, val minor: Int, rest: String) extends Ordered[Version] {
    override def compare(that: Version): Int = {
      import scala.math.Ordering.Implicits._
      summon[Ordering[(Int, Int)]].compare((major, minor), (that.major, that.minor))
    }

    override def toString: String = s"$major.$minor.$rest"
  }

  protected object Version {
    def apply(major: Int, minor: Int): Version = new Version(major, minor, "")
  }

  protected lazy val version = emit(GetInfo(VersionInfoFlag())) match {
    case GetInfoResponseSuccess(VersionInfoResponse(version), _) =>
      val major +: minor +: rest = version.split("\\.").toSeq: @unchecked
      new Version(major.toInt, minor.toInt, rest.mkString("."))
    case r =>
      Version(0, 0) // We use 0.0 as an unknown default version
  }

  protected val extSym = SSymbol("_")

  protected lazy val setSort: SSymbol = {
    val s = SSymbol("InoxSet")
    val t = SSymbol("T")

    val arraySort = Sort(
      SMTIdentifier(SSymbol("Array")),
      Seq(Sort(SMTIdentifier(t)), BoolSort())
    )

    val cmd = DefineSort(s, Seq(t), arraySort)
    emit(cmd)
    s
  }

  override protected def computeSort(t: Type): Sort = t match {
    case SetType(base) =>
      declareSort(BooleanType())
      Sort(SMTIdentifier(setSort), Seq(declareSort(base)))
    case BagType(base) => declareSort(MapType(base, IntegerType()))
    case _ => super.computeSort(t)
  }

  // @nv: Z3 uses identifiers of the shape 'k!\d+' to represent
  //      its array functions, so we have to make sure to avoid collisions!
  override protected def symbolBase(id: Identifier): String =
    if (id.name == "k") "k0" else super.symbolBase(id)

  protected def extractSet(e: Expr): Expr = e match {
    case FiniteMap(els, dflt, base, _) =>
      if (dflt != BooleanLiteral(false)) unsupported(dflt, "Solver returned a co-finite set which is not supported")
      if (els.forall(p => isValue(p._2))) FiniteSet(els.collect { case (e, BooleanLiteral(true)) => e }, base)
      else els.foldRight(FiniteSet(Seq.empty, base): Expr) { case ((k, v), s) => IfExpr(v, SetAdd(s, k), s) }
    case s: FiniteSet => s
    case _ => unsupported(e, "Expecting set expression in this position")
  }

  override protected def fromSMT(t: Term, otpe: Option[Type] = None)(using context: Context): Expr =
    fromSMTZ3Core(t, otpe) otherwise fromSMTZ3Arrays(t, otpe) otherwise super.fromSMT(t, otpe)

  /** Z3-specific testers, unspecified values, strings and characters. */
  protected def fromSMTZ3Core(t: Term, otpe: Option[Type])(using context: Context): Expr = (t, otpe) match {
    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("is"), Seq(SSymbol(name))), None),
      Seq(e)
    ), _) if version >= Version(4, 6) && testers.containsB(SSymbol("is-" + name)) =>
      testers.toA(SSymbol("is-" + name)) match {
        case ac @ ADTCons(id, _) =>
          IsConstructor(fromSMT(e, ac.getType), id)
        case t =>
          unsupported(t, "woot? tester for non-adt type")
      }

    case (QualifiedIdentifier(SimpleIdentifier(SSymbol("#unspecified")), None), None) =>
      throw new MissformedSMTException(t, "Cannot extract #unspecified symbol when type is unknown")

    case (QualifiedIdentifier(SimpleIdentifier(SSymbol("#unspecified")), None), Some(tpe)) =>
      exprOps.freshUninterpretedCall("unspecified", Seq.empty, tpe)

    // the string of one character, which older versions of Z3 give as a bit-vector
    case (FunctionApplication(QualifiedIdentifier(SimpleIdentifier(SSymbol("seq.unit")), None), Seq(SHexadecimal(hex))), _) =>
      StringLiteral(Seq(hex.toInt))

    case (FunctionApplication(QualifiedIdentifier(SimpleIdentifier(SSymbol("seq.unit")), None),
        Seq(QualifiedIdentifier(SMTIdentifier(SSymbol("Char"), Seq(SNumeral(n))), None))), Some(StringType())) =>
      StringLiteral(Seq(n.toInt))

    case (FunctionApplication(QualifiedIdentifier(SimpleIdentifier(SSymbol("str.++")), None), strs), _) =>
      val strings = strs.map(fromSMT(_, Some(StringType())))
      if (strings.isEmpty) StringLiteral(Seq())
      else strings.reduceLeft(StringConcat(_, _))

    case (QualifiedIdentifier(SMTIdentifier(SSymbol("Char"), Seq(SNumeral(n))), None), Some(CharType())) =>
      CharLiteral(n.toChar)

    case _ => unhandled
  }

  /** Z3-specific array terms, which encode maps, sets and bags. */
  protected def fromSMTZ3Arrays(t: Term, otpe: Option[Type])(using context: Context): Expr = (t, otpe) match {
    case (QualifiedIdentifier(ExtendedIdentifier(SSymbol("as-array"), k: SSymbol), _), Some(tpe @ MapType(keyType, valueType))) =>
      val Some(Lambda(Seq(arg), body)) = context.getFunction(k, FunctionType(Seq(keyType), valueType)): @unchecked

      def extractCases(e: Expr): FiniteMap = e match {
        case Equals(argV, k) if valueType == BooleanType() && argV == arg.toVariable =>
          FiniteMap(Seq((k, BooleanLiteral(true))), BooleanLiteral(false), keyType, valueType)
        case IfExpr(Equals(argV, k), v, e) if argV == arg.toVariable =>
          val FiniteMap(elems, default, from, to) = extractCases(e)
          FiniteMap(elems :+ (k, v), default, from, to)
        case e => FiniteMap(Seq.empty, e, keyType, valueType)
      }
      extractCases(body)

    case (QualifiedIdentifier(ExtendedIdentifier(SSymbol("as-array"), k: SSymbol), _), Some(tpe @ SetType(base))) =>
      val fm @ FiniteMap(cases, dflt, _, _) = fromSMT(t, Some(MapType(base, BooleanType()))): @unchecked
      if (dflt != BooleanLiteral(false)) unsupported(fm, "Solver returned a co-finite set which is not supported")
      FiniteSet(cases.collect { case (k, BooleanLiteral(true)) => k }, base)

    case (QualifiedIdentifier(ExtendedIdentifier(SSymbol("as-array"), k: SSymbol), _), Some(tpe @ BagType(base))) =>
      val fm @ FiniteMap(cases, dflt, _, _) = fromSMT(t, Some(MapType(base, IntegerType()))): @unchecked
      if (dflt != IntegerLiteral(0)) unsupported(fm, "Solver returned a co-finite bag which is not supported")
      FiniteBag(cases.filter(_._2 != IntegerLiteral(BigInt(0))), base)

    case (SMTLambda(Seq(SortedVar(s, sort)), term), Some(tpe @ MapType(keyType, valueType))) =>
      val arg = ValDef.fresh(s.name, fromSMT(sort))
      val body = fromSMT(term, Some(valueType))(using context.withVariables(Seq(s -> arg.toVariable)))

      def extractCases(e: Expr): FiniteMap = e match {
        case Equals(argV, k) if valueType == BooleanType() && argV == arg.toVariable =>
          FiniteMap(Seq((k, BooleanLiteral(true))), BooleanLiteral(false), keyType, valueType)
        case IfExpr(Equals(argV, k), v, e) if argV == arg.toVariable =>
          val FiniteMap(elems, default, from, to) = extractCases(e)
          FiniteMap(elems :+ (k, v), default, from, to)
        case e => FiniteMap(Seq.empty, e, keyType, valueType)
      }
      extractCases(body)

    case (SMTLambda(Seq(arg), body), Some(tpe @ SetType(base))) =>
      val fm @ FiniteMap(cases, dflt, _, _) = fromSMT(t, Some(MapType(base, BooleanType()))): @unchecked
      if (dflt != BooleanLiteral(false)) unsupported(fm, "Solver returned a co-finite set which is not supported")
      FiniteSet(cases.collect { case (k, BooleanLiteral(true)) => k }, base)

    case (SMTLambda(Seq(arg), body), Some(tpe @ BagType(base))) =>
      val fm @ FiniteMap(cases, dflt, _, _) = fromSMT(t, Some(MapType(base, IntegerType()))): @unchecked
      if (dflt != IntegerLiteral(0)) unsupported(fm, "Solver returned a co-finite bag which is not supported")
      FiniteBag(cases.filter(_._2 != IntegerLiteral(BigInt(0))), base)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("const"), _), Some(ArraysEx.ArraySort(k, v))),
      Seq(defV)
    ), Some(MapType(from, to))) =>
      FiniteMap(Seq(), fromSMT(defV, Some(to)), from, to)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("store"), _), _),
      Seq(arr, key, elem)
    ), Some(mt @ MapType(from, to))) =>
      MapUpdated(fromSMT(arr, mt), fromSMT(key, from), fromSMT(elem, to))

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("const"), _), Some(ArraysEx.ArraySort(k, v))),
      Seq(defV)
    ), Some(tpe @ SetType(base))) =>
      val dflt = fromSMT(defV, Some(BooleanType()))
      if (dflt != BooleanLiteral(false)) unsupported(dflt, "Solver returned a co-finite set which is not supported")
      FiniteSet(Seq.empty, base)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("store"), _), _),
      Seq(arr, key, elem)
    ), Some(st @ SetType(base))) =>
      // `store` overrides the previous membership of `key`, so storing `false` removes it
      val set = fromSMT(arr, st)
      val k = fromSMT(key, base)
      fromSMT(elem, BooleanType()) match {
        case BooleanLiteral(true) => SetAdd(set, k)
        case BooleanLiteral(false) => SetDifference(set, FiniteSet(Seq(k), base))
        case cond => IfExpr(cond, SetAdd(set, k), SetDifference(set, FiniteSet(Seq(k), base)))
      }

    // Matches (_ map or) in both long form (_ map (or (Bool Bool) Bool))
    // and short form (_ map or).
    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("map"),
        List(SList(List(SSymbol("or"), SList(List(SSymbol("Bool"), SSymbol("Bool"))), SSymbol("Bool")))
          | SSymbol("or"))), None),
      Seq(s1, s2)
    ), _) =>
      fromSMTUnifyType(s1, s2, otpe)((e1, e2) => SetUnion(extractSet(e1), extractSet(e2)))

    // Matches (_ map and) in both long form (_ map (and (Bool Bool) Bool))
    // and short form (_ map and).
    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("map"),
        List(SList(List(SSymbol("and"), SList(List(SSymbol("Bool"), SSymbol("Bool"))), SSymbol("Bool")))
          | SSymbol("and"))), None),
      Seq(s1, s2)
    ), _) =>
      fromSMTUnifyType(s1, s2, otpe)((e1, e2) => SetIntersection(extractSet(e1), extractSet(e2)))

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("const"), _), Some(ArraysEx.ArraySort(k, v))),
      Seq(defV)
    ), Some(tpe @ BagType(base))) =>
      val dflt = fromSMT(defV, Some(IntegerType()))
      if (dflt != IntegerLiteral(BigInt(0))) unsupported(dflt, "Solver returned a co-finite bag which is not supported")
      FiniteBag(Seq.empty, base)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("store"), _), _),
      Seq(arr, key, elem)
    ), Some(bt @ BagType(base))) =>
      // `store` overrides the previous multiplicity of `key` (it does not add to it)
      val k = fromSMT(key, base)
      val v = fromSMT(elem, IntegerType())
      fromSMT(arr, bt) match {
        case FiniteBag(elems, _) => FiniteBag(elems.filter(_._1 != k) :+ (k -> v), base)
        case bag => BagUnion(
          BagDifference(bag, FiniteBag(Seq(k -> MultiplicityInBag(k, bag)), base)),
          FiniteBag(Seq(k -> v), base))
      }

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("const"), _), Some(ArraysEx.ArraySort(k, v))),
      Seq(defV)
    ), None) =>
      val keyType = fromSMT(k)
      val valType = fromSMT(v)
      FiniteMap(Seq(), fromSMT(defV, valType), keyType, valType)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("store"), _), _),
      Seq(arr, key, elem)
    ), None) =>
      MapUpdated(fromSMT(arr), fromSMT(key), fromSMT(elem))

    // Matches (_ map ite) in both long form (_ map (ite (Bool T T) T))
    // and short form (_ map ite).
    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("map"),
        List(SList(List(SSymbol("ite"), SList(List(SSymbol("Bool"), _, _)), _))
          | SSymbol("ite"))), None),
      Seq(mask, map1, map2)
    ), _) =>
      // the mask of a merge is a set, which Z3 gives as an array of booleans
      val maskSet = otpe match {
        case Some(MapType(from, _)) => fromSMT(mask, SetType(from))
        case _ => extractSet(fromSMT(mask))
      }
      MapMerge(maskSet, fromSMT(map1, otpe), fromSMT(map2, otpe))

    case _ => unhandled
  }

  override protected def toSMT(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {

    case IsConstructor(e, id) if version >= Version(4, 6) =>
      val tpe @ ADTType(_, tps) = e.getType: @unchecked
      declareSort(tpe)
      val SSymbol(name) = testers.toB(ADTCons(id, tps))
      FunctionApplication(
        QualifiedIdentifier(SMTIdentifier(SSymbol("is"), Seq(SSymbol(name.drop(3)))), None),
        Seq(toSMT(e))
      )

    /**
     * ===== Set operations =====
     */
    case fs @ FiniteSet(elems, base) =>
      declareSort(fs.getType)
      toSMT(FiniteMap(elems map ((_, BooleanLiteral(true))), BooleanLiteral(false), base, BooleanType()))

    case SubsetOf(ss, s) =>
      // a isSubset b   ==>   (a zip b).map(implies) == (* => true)
      val allTrue = ArrayConst(declareSort(s.getType), True())
      SMTEquals(ArrayMap(SSymbol("implies"), toSMT(ss), toSMT(s)), allTrue)

    case SetAdd(s, e) =>
      ArraysEx.Store(toSMT(s), toSMT(e), True())

    case ElementOfSet(e, s) =>
      ArraysEx.Select(toSMT(s), toSMT(e))

    case SetDifference(a, b) =>
      // a -- b
      // becomes:
      // a && not(b)

      ArrayMap(SSymbol("and"), toSMT(a), ArrayMap(SSymbol("not"), toSMT(b)))

    case SetUnion(l, r) =>
      ArrayMap(SSymbol("or"), toSMT(l), toSMT(r))

    case MapMerge(mask, map1, map2) =>
      val s = declareSort(map1.getType.asInstanceOf[MapType].to)
      ArrayMap(SortedSymbol("ite", List(BoolSort(), s, s), s), toSMT(mask), toSMT(map1), toSMT(map2))

    case SetIntersection(l, r) =>
      ArrayMap(SSymbol("and"), toSMT(l), toSMT(r))

    case fb @ FiniteBag(elems, base) =>
      // Elements with a multiplicity of zero or less are not in the bag.
      def positivePart(m: Expr): Expr = m match {
        case IntegerLiteral(i) => IntegerLiteral(i max 0)
        case _ => IfExpr(GreaterThan(m, IntegerLiteral(0)), m, IntegerLiteral(0))
      }
      val BagType(t) = fb.getType: @unchecked
      declareSort(BagType(t))
      toSMT(FiniteMap(elems.map { case (k, m) => k -> positivePart(m) }, IntegerLiteral(0), t, IntegerType()))

    case BagAdd(b, e) =>
      val bid = FreshIdentifier("b", true)
      val eid = FreshIdentifier("e", true)
      val (bSym, eSym) = (id2sym(bid), id2sym(eid))
      SMTLet(
        VarBinding(bSym, toSMT(b)), Seq(VarBinding(eSym, toSMT(e))),
        ArraysEx.Store(bSym, eSym, Ints.Add(ArraysEx.Select(bSym, eSym), Ints.NumeralLit(1)))
      )

    case MultiplicityInBag(e, b) =>
      ArraysEx.Select(toSMT(b), toSMT(e))

    case BagUnion(b1, b2) =>
      val plus = SortedSymbol("+", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))
      ArrayMap(plus, toSMT(b1), toSMT(b2))

    case BagIntersection(b1, b2) =>
      toSMT(BagDifference(b1, BagDifference(b1, b2)))

    case BagDifference(b1, b2) =>
      val abs   = SortedSymbol("abs", List(IntegerType()).map(declareSort), declareSort(IntegerType()))
      val plus  = SortedSymbol("+", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))
      val minus = SortedSymbol("-", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))
      val div   = SortedSymbol("div", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))

      val did = FreshIdentifier("d", true)
      val dSym = id2sym(did)

      val all2 = ArrayConst(declareSort(b1.getType), Ints.NumeralLit(2))

      SMTLet(
        VarBinding(dSym, ArrayMap(minus, toSMT(b1), toSMT(b2))), Seq(),
        ArrayMap(div, ArrayMap(plus, dSym, ArrayMap(abs, dSym)), all2)
      )

    case _ =>
      super.toSMT(e)
  }

  protected object SortedSymbol {
    // A sort as an S-expression, such as `Int`, `(_ BitVec 32)` or `(Array Int Bool)`
    private def sortExpr(s: Sort): SExpr = {
      val id = if (s.id.isIndexed) SList(SSymbol("_") :: s.id.symbol :: s.id.indices.toList) else s.id.symbol
      if (s.subSorts.isEmpty) id else SList(id :: s.subSorts.map(sortExpr).toList)
    }

    def apply(op: String, from: List[Sort], to: Sort) =
      SList(SSymbol(op), SList(from.map(sortExpr)*), sortExpr(to))
  }

  protected object ArrayMap {
    def apply(op: SExpr, arrs: Term*) = {
      ignoreSolver1()
      FunctionApplication(
        QualifiedIdentifier(SMTIdentifier(SSymbol("map"), List(op)), None),
        arrs
      )
    }
  }

  protected object ArrayConst {
    def apply(sort: Sort, default: Term) = {
      FunctionApplication(
        QualifiedIdentifier(SMTIdentifier(SSymbol("const")), Some(sort)),
        List(default))
    }
  }
}

object Z3Target {
  /** The option that makes Z3 always use its incremental solver (see `Z3Target.ignoreSolver1()`). */
  val ignoreSolver1: String = "combined_solver.ignore_solver1"

  class Z3Parser(lexer: Lexer) extends Parser(lexer) {
    // Z3 uses a non-standard version of get-unsat-assumptions-response that
    // returns prop literals instead of symbols directly
    override def parseGetUnsatAssumptionsResponse: GetUnsatAssumptionsResponse = {
      nextToken() match {
        case Tokens.SymbolLit("unsupported") => Unsupported
        case t =>
          check(t, Tokens.OParen)
          peekToken match {
            case Tokens.SymbolLit("error") =>
              eat(Tokens.SymbolLit("error"))
              val msg = parseString.value
              eat(Tokens.CParen)
              SMTError(msg)
            case _ =>
              val props = parseUntil(Tokens.CParen)(() => parsePropLit)
              GetUnsatAssumptionsResponseSuccess(props)
          }
      }
    }
  }
}
