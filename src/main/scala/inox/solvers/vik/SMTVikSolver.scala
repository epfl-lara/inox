/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package vik

import _root_.smtlib.interpreters.ProcessInterpreter
import _root_.smtlib.theories.{Ints, Reals}
import _root_.smtlib.trees.Commands._
import _root_.smtlib.trees.CommandsResponses.Success
import _root_.smtlib.trees.Terms.{Identifier as SMTIdentifier, _}
import inox.collections.OrderedSet
import smtlib.{CALTarget, ProcessPool, SMTLIBSolver}

/** Vik, which takes sets, bags and map merges as arrays (see [[CALTarget]]). */
private[solvers] trait SMTVikSolver extends SMTLIBSolver with CALTarget {
  import program.trees._
  import program.symbols.given

  def targetName = "vik"
  protected def interpreterOpts = Seq.empty[String]

  private val processKey = Seq(targetName)
  override protected val interpreter: ProcessInterpreter = ProcessPool.take(processKey).getOrElse(VikInterpreter.start())

  override protected def initialize(): Unit = {
    emit(SetOption(ProduceModels(true)))
    smtlib.optVikRlimit.resourceUnits(context.options).filter(_ > 0).foreach { limit =>
      emit(SetOption(AttributeOption(Attribute(SKeyword("rlimit"), Some(SNumeral(BigInt(limit)))))), rawOut = false)
    }
  }
  initialize()

  // Vik wraps the reason in a singleton list.
  override protected def parseReasonUnknown(response: SExpr): Option[String] = response match {
    case SList(List(reason: SList)) => super.parseReasonUnknown(reason)
    case other => super.parseReasonUnknown(other)
  }

  override protected def recycle(): Boolean = {
    if (interpreter.eval(Reset()) == Success) {
      ProcessPool.give(processKey, interpreter)
      true
    } else false
  }

  override protected def unsatAssumptions(assumptions: Set[Expr]): Set[Expr] = OrderedSet.empty

  // Vik 0.1.0 does not quote every symbol in models. SymbolNames numbers the sanitized bases.
  override protected def symbolBase(id: Identifier): String =
    "v_" + id.name.replaceAll("[^a-zA-Z0-9_]", "_")

  // Vik prints rational model values such as (/ 1.0 2.0) using decimal operands.
  override protected def fromSMT(term: Term, tpe: Option[Type] = None)(using Context): Expr =
    (term, tpe) match {
      case (Reals.Div(n, d), Some(RealType())) =>
        (fromSMT(n, RealType()), fromSMT(d, RealType())) match {
          case (FractionLiteral(a, b), FractionLiteral(c, e)) if c != 0 =>
            exprOps.normalizeFraction(FractionLiteral(a * e, b * c))
          case _ => super.fromSMT(term, tpe)
        }
      case (Ints.Neg(value), Some(RealType())) =>
        fromSMT(value, RealType()) match {
          case FractionLiteral(n, d) => FractionLiteral(-n, d)
          case _ => super.fromSMT(term, tpe)
        }
      case _ => super.fromSMT(term, tpe)
    }

  // Vik has no `abs` or `div`: the difference is kept where it is positive, with `ite`.
  override protected def bagDifference(b1: Term, b2: Term, bagSort: Sort): Term = {
    val int = declareSort(IntegerType())
    val bool = declareSort(BooleanType())
    val greater = SortedSymbol(">", List(int, int), bool)
    val minus = SortedSymbol("-", List(int, int), int)
    val ite = SortedSymbol("ite", List(bool, int, int), int)
    ArrayMap(ite, ArrayMap(greater, b1, b2), ArrayMap(minus, b1, b2), ArrayConst(bagSort, Ints.NumeralLit(0)))
  }

  // Vik requires the standard indexed datatype tester.
  override protected def toSMTCore(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case IsConstructor(value, id) =>
      val tpe @ ADTType(_, tps) = value.getType: @unchecked
      declareSort(tpe)
      val symbol = constructors.toB(ADTCons(id, tps))
      val tester = QualifiedIdentifier(SMTIdentifier(SSymbol("is"), Seq(symbol)), None)
      FunctionApplication(tester, Seq(toSMT(value)))
    case _ => super.toSMTCore(e)
  }
}
