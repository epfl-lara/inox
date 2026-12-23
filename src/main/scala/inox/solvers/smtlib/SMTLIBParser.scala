/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import utils._
import utils.CaseSplit.*
import inox.collections.*

import _root_.smtlib.lexer.{Tokens => LT, _}
import _root_.smtlib.trees.Commands.{FunDef => SMTFunDef, _}
import _root_.smtlib.trees.Terms.{Let => SMTLet, Forall => SMTForall, Identifier => SMTIdentifier, _}
import _root_.smtlib.theories._
import _root_.smtlib.extensions.tip.Terms.{Lambda => SMTLambda, Application => SMTApplication, _}
import _root_.smtlib.extensions.tip.Commands._

import scala.collection.immutable.BitSet

class MissformedSMTException(term: _root_.smtlib.trees.Tree, reason: String)
  extends Exception("Missformed SMT source in " + term + ":\n" + reason)

trait SMTLIBParser {
  val trees: ast.Trees
  val symbols: trees.Symbols
  import trees.{given, _}
  import symbols.{given, _}

  protected trait AbstractContext { self: Context =>
    val vars: Map[SSymbol, Expr]
    def withVariable(sym: SSymbol, expr: Expr): Context
    def withVariables(vars: Seq[(SSymbol, Expr)]): Context = vars.foldLeft(this)((ctx, p) => ctx `withVariable` (p._1, p._2))
  }

  protected type Context <: AbstractContext

  protected def fromSMT(sv: SortedVar)(using Context): ValDef = ValDef.fresh(sv.name.name, fromSMT(sv.sort))

  final protected def fromSMT(term: Term, tpe: Type)(using Context): Expr = fromSMT(term, Some(tpe))
  final protected def fromSMT(pair: (Term, Type))(using Context): Expr = fromSMT(pair._1, Some(pair._2))

  final protected def fromSMTUnifyType(t1: Term, t2: Term, otpe: Option[Type])
                                      (recons: (Expr, Expr) => Expr)
                                      (using Context): Expr = {
    val (e1, e2) = (fromSMT(t1, otpe), fromSMT(t2, otpe))
    if (otpe.isDefined || !(e1.isTyped ^ e2.isTyped)) {
      recons(e1, e2)
    } else {
      if (e1.isTyped) {
        recons(e1, fromSMT(t2, e1.getType))
      } else {
        recons(fromSMT(t1, e2.getType), e2)
      }
    }
  }

  /** Parses `term` as an expression, of type `otpe` when it is defined.
    *
    * The cases are split by theory into the `fromSMTCore`, `fromSMTArithmetic`, ... methods below,
    * which are tried in order (see [[utils.CaseSplit]]). Parsers can override `fromSMT` itself, or a
    * single family.
    */
  protected def fromSMT(term: Term, otpe: Option[Type] = None)(using context: Context): Expr =
    fromSMTNAry(term, otpe) otherwise fromSMTCore(term, otpe) otherwise fromSMTArithmetic(term, otpe) otherwise fromSMTBitVectors(term, otpe) otherwise
      fromSMTFloatingPoint(term, otpe) otherwise fromSMTArrays(term, otpe) otherwise
      (throw new MissformedSMTException(term, s"Unknown SMT term of class: ${term.getClass}:\n$term"))

  /** The SMT-LIB operators that are `:left-assoc`, so that `(op a b c)` is `(op (op a b) c)`. */
  private val leftAssoc: OrderedSet[String] =
    OrderedSet("+", "-", "*", "/", "div", "bvadd", "bvmul", "bvand", "bvor", "bvxor")

  /** The SMT-LIB operators that are `:chainable`, so that `(op a b c)` is `(and (op a b) (op b c))`. */
  private val chainable: OrderedSet[String] = OrderedSet("=", "<", "<=", ">", ">=")

  /** The SMT-LIB operators that are `:right-assoc`, so that `(op a b c)` is `(op a (op b c))`. */
  private val rightAssoc: OrderedSet[String] = OrderedSet("=>")

  /** Applications of the SMT-LIB operators that take more than two operands, which are parsed as the
    * binary applications they stand for, e.g. `(+ a b c)` as `(+ (+ a b) c)`. Inox's binary
    * operators are printed this way, e.g. nested `Plus`es as a single `+`.
    */
  protected def fromSMTNAry(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case FunctionApplication(qid @ QualifiedIdentifier(SimpleIdentifier(SSymbol(op)), None), args)
    if args.size > 2 && !context.vars.contains(SSymbol(op)) =>
      def app(l: Term, r: Term): Term = FunctionApplication(qid, Seq(l, r)).setPos(term)
      val binary =
        if (leftAssoc(op)) args.tail.foldLeft(args.head)(app)
        else if (rightAssoc(op)) args.init.foldRight(args.last)(app)
        else if (chainable(op)) Core.And((args zip args.tail).map(app)).setPos(term)
        else return unhandled
      fromSMT(binary, otpe)

    case _ => unhandled
  }

  /** Variables, binders, literals, booleans and annotations. */
  protected def fromSMTCore(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case QualifiedIdentifier(SimpleIdentifier(sym), None) if context.vars contains sym => context.vars(sym)

    case SMTLet(binding, bindings, term) =>
      val newContext = (binding +: bindings).foldLeft(context) {
        case (context, VarBinding(name, term)) => context.withVariable(name, fromSMT(term)(using context))
      }
      fromSMT(term, otpe)(using newContext)

    case SMTForall(sv, svs, term) =>
      val vds = (sv +: svs).map(fromSMT)
      val bindings = ((sv +: svs) zip vds).map(p => p._1.name -> p._2.toVariable)
      Forall(vds, fromSMT(term, BooleanType())(using context.withVariables(bindings)))

    case Exists(sv, svs, term) =>
      val vds = (sv +: svs).map(fromSMT)
      val bindings = ((sv +: svs) zip vds).map(p => p._1.name -> p._2.toVariable)
      val body = fromSMT(term, BooleanType())(using context.withVariables(bindings))
      Not(Forall(vds, Not(body).setPos(body)))

    case Core.ITE(cond, thenn, elze) =>
      IfExpr(fromSMT(cond, BooleanType()), fromSMT(thenn, otpe), fromSMT(elze, otpe))

    case SNumeral(n) => otpe match {
      case Some(RealType()) => FractionLiteral(n, 1)
      case _ => IntegerLiteral(n)
    }

    case FixedSizeBitVectors.BitVectorLit(bs) =>
      otpe match {
        case Some(BVType(signed, _)) =>
          BVLiteral(signed, BitSet.empty ++ bs.reverse.zipWithIndex.collect { case (true, i) => i + 1 }, bs.size)
        case Some(CharType()) =>
          val bv = BVLiteral(true, BitSet.empty ++ bs.reverse.zipWithIndex.collect { case (true, i) => i + 1 }, 16)
          CharLiteral(bv.toBigInt.toInt.toChar)
        case _ =>
          BVLiteral(true, BitSet.empty ++ bs.reverse.zipWithIndex.collect { case (true, i) => i + 1 }, bs.size)
      }

    case FixedSizeBitVectors.BitVectorConstant(n, size) => otpe match {
      case Some(BVType(signed, _)) => BVLiteral(signed, n, size.intValue)
      case Some(CharType()) => CharLiteral(n.toChar)
      case _ => BVLiteral(true, n, size.intValue)
    }

    case FloatingPoint.FPLit(sign, exponent, significand) =>
      (fromSMT(sign, Some(BVType(true, 1))),
      fromSMT(exponent, None),
      fromSMT(significand, None)) match {
        case (BVLiteral(true, bitset1, 1), BVLiteral(true, bitset2, eb), BVLiteral(true, bitset3, sbminus1)) =>
          FPLiteral(eb, sbminus1 + 1, bitset1.map(_ + eb + sbminus1) ++ bitset2.map(_ + sbminus1) ++ bitset3)
        case _ => throw new MissformedSMTException(term, "FP Lit has inconsistent components")
      }
    case FloatingPoint.PlusZero(exponent, significand) => FPLiteral.plusZero(exponent.toInt, significand.toInt)
    case FloatingPoint.MinusZero(exponent, significand) => FPLiteral.minusZero(exponent.toInt, significand.toInt)
    case FloatingPoint.NaN(exponent, significand) => FPLiteral.NaN(exponent.toInt, significand.toInt)
    case FloatingPoint.PlusInfinity(exponent, significand) => FPLiteral.plusInfinity(exponent.toInt, significand.toInt)
    case FloatingPoint.MinusInfinity(exponent, significand) => FPLiteral.minusInfinity(exponent.toInt, significand.toInt)


    case SDecimal(value) =>
      // a decimal such as `1E+20` has a negative scale
      val unscaled = BigInt(value.bigDecimal.unscaledValue)
      val scale = value.bigDecimal.scale
      exprOps.normalizeFraction(
        if (scale >= 0) FractionLiteral(unscaled, BigInt(10).pow(scale))
        else FractionLiteral(unscaled * BigInt(10).pow(-scale), 1))

    case SString(value) =>
      StringLiteral(utils.StringUtils.decode(value))

    case FunctionApplication(QualifiedIdentifier(SimpleIdentifier(SSymbol("distinct")), None), args) =>
      val es = args.map(fromSMT(_))
      val tpEs = (if (es.exists(_.getType == Untyped) && es.exists(_.getType != Untyped)) {
        val tpe = leastUpperBound(es.map(_.getType).filter(_ != Untyped))
        if (tpe == Untyped) throw new MissformedSMTException(term, "Inconsistent types")
        args.map(fromSMT(_, tpe))
      } else {
        es
      }).toArray

      val indexPairs = args.indices.flatMap(i1 => args.indices.map(i2 => (i1, i2))).filter(p => p._1 != p._2)
      andJoin(indexPairs.map { p =>
        val (e1, e2) = (tpEs(p._1), tpEs(p._2))
        Not(Equals(e1, e2).setPos(e1)).setPos(e1)
      })

    case Core.Equals(e1, e2) => fromSMTUnifyType(e1, e2, None)(Equals.apply)

    case Core.And(es @ _*) => And(es.map(fromSMT(_, BooleanType())))
    case Core.Or(es @ _*) => Or(es.map(fromSMT(_, BooleanType())))
    case Core.Implies(e1, e2) => Implies(fromSMT(e1, BooleanType()), fromSMT(e2, BooleanType()))
    case Core.Not(e) => Not(fromSMT(e, BooleanType()))

    case Core.True() => BooleanLiteral(true)
    case Core.False() => BooleanLiteral(false)

    /* Ints extractors cover the Reals operations as well */

    case AnnotatedTerm(term, attribute, attributes) =>
      // discard general annotations
      fromSMT(term, otpe)

    case _ => unhandled
  }

  /** Integer and real arithmetic. */
  protected def fromSMTArithmetic(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case Ints.Neg(e) => UMinus(fromSMT(e, otpe))
    case Ints.Add(e1, e2) => Plus(fromSMT(e1, otpe), fromSMT(e2, otpe))
    case Ints.Sub(e1, e2) => Minus(fromSMT(e1, otpe), fromSMT(e2, otpe))
    case Ints.Mul(e1, e2) => Times(fromSMT(e1, otpe), fromSMT(e2, otpe))

    case Ints.Div(e1, e2) => Division(fromSMT(e1, IntegerType()), fromSMT(e2, IntegerType()))
    case Ints.Mod(e1, e2) => Modulo(fromSMT(e1, IntegerType()), fromSMT(e2, IntegerType()))
    case Ints.Abs(e) =>
      val ie = fromSMT(e, IntegerType())
      IfExpr(
        LessThan(ie, IntegerLiteral(BigInt(0)).setPos(ie)).setPos(ie),
        UMinus(ie).setPos(ie),
        ie
      )

    case Ints.LessThan(e1, e2) => fromSMTUnifyType(e1, e2, None)(LessThan.apply)
    case Ints.LessEquals(e1, e2) => fromSMTUnifyType(e1, e2, None)(LessEquals.apply)
    case Ints.GreaterThan(e1, e2) => fromSMTUnifyType(e1, e2, None)(GreaterThan.apply)
    case Ints.GreaterEquals(e1, e2) => fromSMTUnifyType(e1, e2, None)(GreaterEquals.apply)

    case Reals.Div(SNumeral(n1), SNumeral(n2)) => FractionLiteral(n1, n2)
    case Reals.Div(e1, e2) => Division(fromSMT(e1, RealType()), fromSMT(e2, RealType()))

    case _ => unhandled
  }

  /** Applies an unsigned SMT-LIB operation, whose operands are parsed as signed bit-vectors unless
    * the expected type says otherwise, on their unsigned views.
    */
  private def unsignedOp(op: (Expr, Expr) => Expr)(e1: Expr, e2: Expr): Expr = e1.getType match {
    case BVType(true, _) => BVUnsignedToSigned(op(BVSignedToUnsigned(e1), BVSignedToUnsigned(e2)))
    case _ => op(e1, e2)
  }

  private def unsignedComparison(op: (Expr, Expr) => Expr)(e1: Expr, e2: Expr): Expr = e1.getType match {
    case BVType(true, _) => op(BVSignedToUnsigned(e1), BVSignedToUnsigned(e2))
    case _ => op(e1, e2)
  }

  protected def fromSMTBitVectors(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case FixedSizeBitVectors.Not(e) => BVNot(fromSMT(e, otpe))
    case FixedSizeBitVectors.Neg(e) => UMinus(fromSMT(e, otpe))
    case FixedSizeBitVectors.And(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVAnd.apply)
    case FixedSizeBitVectors.Or(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVOr.apply)
    case FixedSizeBitVectors.XOr(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVXor.apply)
    case FixedSizeBitVectors.Add(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Plus.apply)
    case FixedSizeBitVectors.Sub(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Minus.apply)
    case FixedSizeBitVectors.Mul(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Times.apply)
    case FixedSizeBitVectors.SDiv(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Division.apply)
    case FixedSizeBitVectors.UDiv(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(unsignedOp(Division.apply))
    case FixedSizeBitVectors.SRem(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Remainder.apply)
    case FixedSizeBitVectors.URem(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(unsignedOp(Remainder.apply))
    case FixedSizeBitVectors.SMod(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(Modulo.apply)

    case FixedSizeBitVectors.SLessThan(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(LessThan.apply)
    case FixedSizeBitVectors.SLessEquals(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(LessEquals.apply)
    case FixedSizeBitVectors.SGreaterThan(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(GreaterThan.apply)
    case FixedSizeBitVectors.SGreaterEquals(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(GreaterEquals.apply)

    case FixedSizeBitVectors.ULessThan(e1, e2) => fromSMTUnifyType(e1, e2, None)(unsignedComparison(LessThan.apply))
    case FixedSizeBitVectors.ULessEquals(e1, e2) => fromSMTUnifyType(e1, e2, None)(unsignedComparison(LessEquals.apply))
    case FixedSizeBitVectors.UGreaterThan(e1, e2) => fromSMTUnifyType(e1, e2, None)(unsignedComparison(GreaterThan.apply))
    case FixedSizeBitVectors.UGreaterEquals(e1, e2) => fromSMTUnifyType(e1, e2, None)(unsignedComparison(GreaterEquals.apply))

    case FixedSizeBitVectors.ShiftLeft(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVShiftLeft.apply)
    case FixedSizeBitVectors.AShiftRight(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVAShiftRight.apply)
    case FixedSizeBitVectors.LShiftRight(e1, e2) => fromSMTUnifyType(e1, e2, otpe)(BVLShiftRight.apply)
    case FixedSizeBitVectors.BV2Nat(e) =>
      // we unfortunately cannot predict the type of e without translating it;
      // it will be a bitvector, but its size and signedness cannot be
      // ascertained externally. `bv2nat` reads it as unsigned.
      val bv = fromSMT(e)
      bv.getType match {
        case BVType(true, _) => BVToInt(BVSignedToUnsigned(bv))
        case _ => BVToInt(bv)
      }
    case FixedSizeBitVectors.Int2BV(size, e) => IntToBV(
      size.bigInteger.intValueExact,
      otpe match {
        case Some(BVType(signed, _)) => signed
        case _ => true // signed by default, as bit-vector literals
      },
      fromSMT(e, IntegerType())
    )

    case FixedSizeBitVectors.SignExtend(extend, e) =>
      val ast = fromSMT(e)
      val BVType(signed, current) = ast.getType: @unchecked
      val newSize = (current + extend).bigInteger.intValueExact
      BVWideningCast(ast, BVType(signed, newSize))

    case FixedSizeBitVectors.ZeroExtend(extend, e) =>
      val ast = fromSMT(e)
      val BVType(signed, current) = ast.getType: @unchecked
      val newSize = (current + extend).bigInteger.intValueExact
      // Widening an unsigned bit-vector extends it with zeros
      if (signed) BVUnsignedToSigned(BVWideningCast(BVSignedToUnsigned(ast), BVType(false, newSize)))
      else BVWideningCast(ast, BVType(false, newSize))

    case FixedSizeBitVectors.Extract(i, j, e) =>
      // Assume this is a Narrowing Cast, hence j must be 0
      if (j != 0) throw new MissformedSMTException(term, "Unexpected 'extract' which is not a narrowing cast")
      BVNarrowingCast(fromSMT(e), BVType(otpe match {
        case Some(BVType(signed, _)) => signed
        case _ => true
      }, (i + 1).bigInteger.intValueExact))

    case _ => unhandled
  }

  protected def fromSMTFloatingPoint(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case FloatingPoint.Eq(t1, t2) => fromSMTUnifyType(t1, t2, None)(FPEquals.apply)
    case FloatingPoint.Add(rm, t1, t2) => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPAdd(fromSMT(rm, RoundingMode), e1, e2))
    case FloatingPoint.Sub(rm, t1, t2) => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPSub(fromSMT(rm, RoundingMode), e1, e2))
    case FloatingPoint.Mul(rm, t1, t2) => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPMul(fromSMT(rm, RoundingMode), e1, e2))
    case FloatingPoint.Div(rm, t1, t2) => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPDiv(fromSMT(rm, RoundingMode), e1, e2))
    case FloatingPoint.FMA(rm, t1, t2, t3) => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => fromSMTUnifyType(t2, t3, otpe)((e22, e3) => FPFMA(fromSMT(rm, RoundingMode), e1, e2, e3)))
    case FloatingPoint.Neg(t)          => FPUMinus(fromSMT(t, otpe))
    case FloatingPoint.Abs(t)          => FPAbs(fromSMT(t, otpe))
    case FloatingPoint.Min(t1, t2)     => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPMin(e1, e2))
    case FloatingPoint.Max(t1, t2)     => fromSMTUnifyType(t1, t2, otpe)((e1, e2) => FPMax(e1, e2))
    case FloatingPoint.RoundToIntegral(rm, t)    => FPRound(fromSMT(rm, RoundingMode), fromSMT(t, otpe))
    case FloatingPoint.Sqrt(rm, t)               => Sqrt(fromSMT(rm, RoundingMode), fromSMT(t, otpe))
    case FloatingPoint.GreaterThan(t1, t2)       => fromSMTUnifyType(t1, t2, Some(BooleanType()))(FPGreaterThan.apply)
    case FloatingPoint.LessThan(t1, t2)          => fromSMTUnifyType(t1, t2, Some(BooleanType()))(FPLessThan.apply)
    case FloatingPoint.GreaterEquals(t1, t2)     => fromSMTUnifyType(t1, t2, Some(BooleanType()))(FPGreaterEquals.apply)
    case FloatingPoint.LessEquals(t1, t2)        => fromSMTUnifyType(t1, t2, Some(BooleanType()))(FPLessEquals.apply)
    case FloatingPoint.ToFP(newExp, newSig, seq) =>
      seq match {
        case Seq(t1, t2) => FPCast(newExp.toInt, newSig.toInt, fromSMT(t1, Some(RoundingMode)), fromSMT(t2, None))
        case Seq(t) => FPFromBinary(newExp.toInt, newSig.toInt, fromSMT(t, None))
      }
    case FloatingPoint.ToReal(t) => FPToReal(fromSMT(t, None))
    case FloatingPoint.ToUnsignedBitVector(size, rm, expr) => FPToBV(size.toInt, false, fromSMT(rm, Some(RoundingMode)), fromSMT(expr, None))
    case FloatingPoint.ToSignedBitVector(size, rm, expr)   => FPToBV(size.toInt, true, fromSMT(rm, Some(RoundingMode)), fromSMT(expr, None))

    case FloatingPoint.IsNaN(t)       => FPIsNaN(fromSMT(t, None))
    case FloatingPoint.IsZero(t)      => FPIsZero(fromSMT(t, None))
    case FloatingPoint.IsPositive(t)  => FPIsPositive(fromSMT(t, None))
    case FloatingPoint.IsNegative(t)  => FPIsNegative(fromSMT(t, None))
    case FloatingPoint.IsInfinite(t)  => FPIsInfinite(fromSMT(t, None))
    case FloatingPoint.IsNormal(t)    => FPIsNormal(fromSMT(t, None))
    case FloatingPoint.IsSubnormal(t) => FPIsSubnormal(fromSMT(t, None))

    case FloatingPoint.RoundTowardZero() => RoundTowardZero
    case FloatingPoint.RoundTowardPositive() => RoundTowardPositive
    case FloatingPoint.RoundTowardNegative() => RoundTowardNegative
    case FloatingPoint.RoundNearestTiesToEven() => RoundNearestTiesToEven
    case FloatingPoint.RoundNearestTiesToAway() => RoundNearestTiesToAway

    case _ => unhandled
  }

  /** Arrays, which encode maps, sets and bags. */
  protected def fromSMTArrays(term: Term, otpe: Option[Type])(using context: Context): Expr = term match {
    case ArraysEx.Select(e1, e2) => otpe match {
      case Some(tpe) =>
        val ex2 = fromSMT(e2)
        MapApply(if (ex2.getType != Untyped) {
          fromSMT(e1, MapType(ex2.getType, tpe))
        } else {
          fromSMT(e1)
        }, ex2)
      case None =>
        MapApply(fromSMT(e1), fromSMT(e2))
    }

    case ArraysEx.Store(e1, e2, e3) => otpe match {
      case Some(MapType(from, to)) =>
        MapUpdated(fromSMT(e1, MapType(from, to)), fromSMT(e2, from), fromSMT(e3, to))
      case Some(_) =>
        throw new MissformedSMTException(term, "Unexpected non-map type for " + term)
      case None =>
        MapUpdated(fromSMT(e1), fromSMT(e2), fromSMT(e3))
    }

    case FunctionApplication(QualifiedIdentifier(SimpleIdentifier(SSymbol("const")), Some(sort)), Seq(dflt)) =>
      val d = fromSMT(dflt)
      val MapType(from, to) = fromSMT(sort): @unchecked
      FiniteMap(Seq.empty, d, from, to)

    case _ => unhandled
  }

  protected def fromSMT(sort: Sort)(using Context): Type = sort match {
    case Sort(SMTIdentifier(SSymbol("bitvector" | "BitVec"), Seq(SNumeral(n))), Seq()) => BVType(true, n.toInt)
    case Sort(SimpleIdentifier(SSymbol("Bool")), Seq()) => BooleanType()
    case Sort(SimpleIdentifier(SSymbol("Int")), Seq()) => IntegerType()
    case Sort(SimpleIdentifier(SSymbol("Real")), Seq()) => RealType()
    case Sort(SimpleIdentifier(SSymbol("String")), Seq()) => StringType()
    case Sort(SimpleIdentifier(SSymbol("Array")), Seq(from, to)) => MapType(fromSMT(from), fromSMT(to))
    case FloatingPoint.FloatingPointSort(eb, sb) => FPType(eb.toInt, sb.toInt)
    case FloatingPoint.RoundingModeSort() => RoundingMode
    case _ => throw new MissformedSMTException(sort, "unexpected sort: " + sort)
  }
}
