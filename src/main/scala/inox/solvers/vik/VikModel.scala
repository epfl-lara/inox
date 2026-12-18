/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package vik

import ch.epfl.lara.vik.{Formula, Model as RawModel, Term}
import inox.ast.SymbolOps.NormalizationLifting
import inox.collections.*

/** Reads a single Vik model. Function values with the same identity share their interpretation,
  * including when a function graph refers back to the function itself.
  */
private[vik] final class VikModel[P <: Program](val encoder: VikEncoder[P], model: RawModel)
                                              (using encoder.program.Semantics) {
  val program: encoder.program.type = encoder.program
  import program.trees.*
  import program.symbols.{given, *}
  given Context = encoder.context

  private var values = LookupMap.empty[(Term, Type), Expr]
  private var closures = LookupMap.empty[(BigInt, FunctionType), Lambda]
  private var interpretations = OrderedMap.empty[(Identifier, Seq[Type]), Expr]

  private case class Cofinite(term: Term) extends Unsupported(s"Vik returned a cofinite collection: $term")

  /** As with the SMT-LIB backend, a collection in an intermediate unrolling model can still be
    * cofinite. Leave its value open so the unroller can keep unfolding the constraints on its
    * size. Discard any closures partially decoded while reading the collection as well.
    */
  private def partial[A](decode: => A): Option[A] = {
    val saved = (values, closures, interpretations)
    try Some(decode)
    catch {
      case _: Cofinite | _: NoSimpleValue =>
        val (vs, fs, is) = saved
        values = vs
        closures = fs
        interpretations = is
        None
    }
  }

  def extract(): program.Model = {
    val vars = encoder.variables.iterator.flatMap { case (v, name) =>
      partial(read(model.value(Term.Const(name)), v.getType)).map(v.toVal -> _)
    }.toOrderedMap
    for ((key, (ft, name)) <- encoder.calls) {
      val lambda = if (ft.from.isEmpty) partial {
        Lambda(Seq.empty, read(model.value(Term.Const(name)), ft.to))
      } else model.functions.get(name).flatMap { graph =>
        partial(function(ft, graph.rows, graph.default))
      }
      lambda.foreach(l => interpretations += key -> l)
    }
    inox.Model(program)(vars, interpretations)
  }

  private def cannotRead(term: Term, tpe: Type): Nothing =
    throw new Unsupported(s"Cannot read Vik model value $term at type $tpe")

  private def read(term: Term, tpe: Type): Expr = values.getOrElse((term, tpe), {
    val value = (term, tpe) match {
      case (Term.Bool(Formula.True), BooleanType()) => BooleanLiteral(true)
      case (Term.Bool(Formula.False), BooleanType()) => BooleanLiteral(false)
      case (Term.Num(n), IntegerType()) => IntegerLiteral(n)
      case (Term.Num(n), RealType()) => FractionLiteral(n, 1)
      case (Term.App(Term.Const("/"), List(Term.Num(n), Term.Num(d))), RealType()) if d != 0 =>
        exprOps.normalizeFraction(FractionLiteral(n, d))
      case (Term.Num(n), BVType(signed, width)) if n >= 0 && n.bitLength <= width => BVLiteral(signed, n, width)
      case (Term.Num(n), CharType()) if n >= 0 && n.bitLength <= 16 => CharLiteral(n.toInt.toChar)
      case (Term.Num(n), ft: FunctionType) => closure(n, ft)
      case (_, MapType(from, to)) =>
        val (default, rows) = readArray(term, tpe, from, to)
        FiniteMap(rows, default, from, to)
      case (_, SetType(base)) =>
        val (default, rows) = readArray(term, tpe, base, BooleanType())
        if (default != BooleanLiteral(false)) throw Cofinite(term)
        FiniteSet(rows.collect { case (key, BooleanLiteral(true)) => key }, base)
      case (_, BagType(base)) =>
        val (default, rows) = readArray(term, tpe, base, IntegerType())
        if (default != IntegerLiteral(0)) throw Cofinite(term)
        FiniteBag(rows.filter(_._2 != default), base)
      case (Term.Const(name), _) => readConstructor(term, name, Nil, tpe)
      case (Term.App(Term.Const(name), args), _) => readConstructor(term, name, args, tpe)
      case _ => cannotRead(term, tpe)
    }
    values += (term, tpe) -> value
    value
  })

  private def readConstructor(term: Term, name: String, args: List[Term], tpe: Type): Expr =
    encoder.constructor(name).filter(_.getType == tpe) match {
      case Some(encoder.UnitCons) if args.isEmpty => UnitLiteral()
      case Some(encoder.TupleCons(tps)) if args.size == tps.size => Tuple((args zip tps).map(read))
      case Some(encoder.ADTCons(id, tps)) =>
        val fields = getConstructor(id, tps).fields
        if (args.size != fields.size) cannotRead(term, tpe)
        ADT(id, tps, (args zip fields).map((a, f) => read(a, f.getType)))
      case Some(encoder.TypeParameterCons(tp)) => args match {
        case List(Term.Num(n)) if n.isValidInt => GenericValue(tp, n.toInt)
        case _ => cannotRead(term, tpe)
      }
      case _ => cannotRead(term, tpe)
    }

  private def readArray(term: Term, tpe: Type, from: Type, to: Type): (Expr, Seq[(Expr, Expr)]) = {
    @annotation.tailrec
    def collect(t: Term, rows: List[(Term, Term)]): (Term, List[(Term, Term)]) = t match {
      case Term.App(Term.Const("store"), List(base, key, value)) => collect(base, (key -> value) :: rows)
      case Term.App(Term.Const(name), List(default)) if name.startsWith("(as const ") => (default, rows)
      case _ => cannotRead(term, tpe)
    }
    val (default, rows) = collect(term, Nil)
    val writes = rows.iterator.map((k, v) => read(k, from) -> read(v, to)).toOrderedMap
    (read(default, to), writes.toSeq)
  }

  private def function(tpe: FunctionType, rows: List[(List[Term], Term)], default: Term): Lambda = {
    val params = tpe.from.map(ValDef.fresh("x", _, true))
    val body = rows.foldRight(read(default, tpe.to)) { case ((keys, result), rest) =>
      if (keys.size != params.size) throw new Unsupported(s"Vik model function has the wrong arity for $tpe")
      val cond = andJoin((params zip keys).map((p, k) => Equals(p.toVariable, read(k, p.getType))))
      IfExpr(cond, read(result, tpe.to), rest)
    }
    Lambda(params, body)
  }

  private def closure(number: BigInt, tpe: FunctionType): Lambda = {
    val key = number -> tpe
    closures.getOrElse(key, {
      val id = FreshIdentifier("f", true)
      val params = tpe.from.map(ValDef.fresh("x", _, true))
      val call = UninterpretedCall(id, Seq.empty, params.map(_.toVariable), tpe)
      val ref = normalizeStructure(Lambda(params, call), NormalizationLifting.Pure)(using PurityOptions.unchecked)._1
      closures += key -> ref

      val graph = encoder.dispatcher(tpe).flatMap(model.functions.get)
      val lambda = graph match {
        case Some(g) =>
          val rows = g.rows.collect { case (Term.Num(n) :: rest, result) if n == number => (rest, result) }
          function(tpe, rows, g.default)
        case None =>
          Lambda(params, simplestValue(tpe.to, allowSolver = false))
      }
      interpretations += (id -> Seq.empty[Type]) -> lambda
      ref
    })
  }
}
