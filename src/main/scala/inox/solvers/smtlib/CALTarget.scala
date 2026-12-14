/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package smtlib

import _root_.smtlib.trees.Terms.{Identifier => SMTIdentifier, Let => SMTLet, _}
import _root_.smtlib.theories.Core.{Equals => SMTEquals, _}
import _root_.smtlib.theories._

import utils.CaseSplit.*

/** The combinatory array logic (CAL) of de Moura and Bjørner's "Generalized, Efficient Array
  * Decision Procedures" (FMCAD 2009): arrays with constant arrays and `(_ map f)`, which Z3 and Vik
  * support. Sets, bags and map merges are encoded in it: a set is an array to `Bool`, a bag an
  * array to `Int` (its multiplicities), and the operations that combine them map an operator over
  * their arrays.
  */
trait CALTarget extends SMTLIBTarget {
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  /** The sort of the sets of elements of sort `base`. */
  protected def setSort(base: Sort): Sort = ArraysEx.ArraySort(base, BoolSort())

  /** Called before each `(_ map f)` array is sent. */
  protected def arrayMapped(): Unit = ()

  override protected def computeSort(t: Type): Sort = t match {
    case SetType(base) =>
      declareSort(BooleanType())
      setSort(declareSort(base))
    case BagType(base) => declareSort(MapType(base, IntegerType()))
    case _ => super.computeSort(t)
  }

  protected def extractSet(e: Expr): Expr = e match {
    case FiniteMap(els, dflt, base, _) =>
      if (dflt != BooleanLiteral(false)) unsupported(dflt, "Solver returned a co-finite set which is not supported")
      if (els.forall(p => isValue(p._2))) FiniteSet(els.collect { case (e, BooleanLiteral(true)) => e }, base)
      else els.foldRight(FiniteSet(Seq.empty, base): Expr) { case ((k, v), s) => IfExpr(v, SetAdd(s, k), s) }
    case s: FiniteSet => s
    case _ => unsupported(e, "Expecting set expression in this position")
  }


  override protected def fromSMT(t: Term, otpe: Option[Type] = None)(using context: Context): Expr =
    fromSMTArrayCollections(t, otpe) otherwise super.fromSMT(t, otpe)

  /** Constant arrays, stores and maps, which encode maps, sets and bags. */
  protected def fromSMTArrayCollections(t: Term, otpe: Option[Type])(using context: Context): Expr = (t, otpe) match {
    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("const"), _), Some(ArraysEx.ArraySort(k, v))),
      Seq(defV)
    ), Some(MapType(from, to))) =>
      FiniteMap(Seq(), fromSMT(defV, Some(to)), from, to)

    case (FunctionApplication(
      QualifiedIdentifier(SMTIdentifier(SSymbol("store"), _), _),
      Seq(arr, key, elem)
    ), Some(mt @ MapType(from, to))) =>
      // the stores over a constant array of a model are kept as a literal
      val k = fromSMT(key, from)
      val v = fromSMT(elem, to)
      fromSMT(arr, mt) match {
        case FiniteMap(elems, dflt, _, _) => FiniteMap(elems.filter(_._1 != k) :+ (k -> v), dflt, from, to)
        case map => MapUpdated(map, k, v)
      }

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
      (set, fromSMT(elem, BooleanType())) match {
        // the stores over a constant array of a model are kept as a literal
        case (FiniteSet(elems, _), BooleanLiteral(true)) => FiniteSet(elems.filter(_ != k) :+ k, base)
        case (FiniteSet(elems, _), BooleanLiteral(false)) => FiniteSet(elems.filter(_ != k), base)
        case (_, BooleanLiteral(true)) => SetAdd(set, k)
        case (_, BooleanLiteral(false)) => SetDifference(set, FiniteSet(Seq(k), base))
        case (_, cond) => IfExpr(cond, SetAdd(set, k), SetDifference(set, FiniteSet(Seq(k), base)))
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

  /** The bag of the multiplicities of `b1` minus those of `b2`, or zero where those of `b2` are
    * larger: `(d + |d|) / 2` at each index, where `d` is the difference. */
  protected def bagDifference(b1: Term, b2: Term, bagSort: Sort): Term = {
    val abs   = SortedSymbol("abs", List(IntegerType()).map(declareSort), declareSort(IntegerType()))
    val plus  = SortedSymbol("+", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))
    val minus = SortedSymbol("-", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))
    val div   = SortedSymbol("div", List(IntegerType(), IntegerType()).map(declareSort), declareSort(IntegerType()))

    val dSym = id2sym(FreshIdentifier("d", true))
    val all2 = ArrayConst(bagSort, Ints.NumeralLit(2))

    SMTLet(
      VarBinding(dSym, ArrayMap(minus, b1, b2)), Seq(),
      ArrayMap(div, ArrayMap(plus, dSym, ArrayMap(abs, dSym)), all2)
    )
  }

  override protected def toSMT(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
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
      bagDifference(toSMT(b1), toSMT(b2), declareSort(b1.getType))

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
      arrayMapped()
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
