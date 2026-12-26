/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package ast

import inox.collections.*


import utils.Position

import scala.reflect._
import scala.collection.immutable.HashMap

trait TypeOps {
  protected val trees: Trees
  import trees._

  protected val symbols: Symbols
  import symbols.{given, _}

  class TypeErrorException(msg: String, val obj: Expr, val pos: Position) extends Exception(msg)

  object TypeErrorException {
    def apply(obj: Expr, tpes: Seq[Type]): TypeErrorException =
      new TypeErrorException(
        s"""Type error: $obj, expected ${tpes.mkString(" or ")},
           |found ${obj.getType}
           |
           |Typing explanation:
           |${symbols.explainTyping(obj)(using new PrinterOptions())}""".stripMargin,
        obj,
        obj.getPos
      )

    def apply(obj: Expr, tpe: Type): TypeErrorException = apply(obj, Seq(tpe))
  }

  def leastUpperBound(tp1: Type, tp2: Type): Type = bound(tp1, tp2, lower = false)

  def leastUpperBound(tps: Seq[Type]): Type =
    if (tps.isEmpty) Untyped else tps.reduceLeft(leastUpperBound)

  def greatestLowerBound(tp1: Type, tp2: Type): Type = bound(tp1, tp2, lower = true)

  def greatestLowerBound(tps: Seq[Type]): Type =
    if (tps.isEmpty) Untyped else tps.reduceLeft(greatestLowerBound)

  private def bound(tp1: Type, tp2: Type, lower: Boolean): Type =
    (tp1, tp2) match
      case (RefinementType(vd1, p1), RefinementType(vd2, p2)) =>
        val underlying = bound(vd1.getType, vd2.getType, lower)
        // express both predicates over the binder of the first refinement
        val p2v1 = exprOps.replaceFromSymbols(OrderedMap(vd2 -> vd1.toVariable), p2)
        val joinedProp = if (p1 == p2v1) p1 else if (lower) And(Seq(p1, p2v1)) else Or(Seq(p1, p2v1))
        if (underlying == Untyped) Untyped else RefinementType(vd1.copy(tpe = underlying), joinedProp)
      case (_, RefinementType(vd, prop)) if lower =>
        val underlying = bound(tp1, vd.getType, lower)
        if (underlying == Untyped) Untyped else RefinementType(vd.copy(tpe = underlying), prop)
      case (RefinementType(vd, prop), _) if lower =>
        val underlying = bound(vd.getType, tp2, lower)
        if (underlying == Untyped) Untyped else RefinementType(vd.copy(tpe = underlying), prop)
      case (_, RefinementType(vd, _)) => bound(tp1, vd.getType, lower)
      case (RefinementType(vd, _), _) => bound(vd.getType, tp2, lower)
      case (adt1: ADTType, adt2: ADTType) if adt1.id == adt2.id && adt1.tps.size == adt2.tps.size =>
        val underlying = (adt1.tps zip adt2.tps).map { case (tp1, tp2) => bound(tp1, tp2, lower) }
        if (underlying.exists(_ == Untyped)) Untyped else ADTType(adt1.id, underlying)
      case (TupleType(tps1), TupleType(tps2)) if tps1.size == tps2.size =>
        val underlying = (tps1 zip tps2).map { case (tp1, tp2) => bound(tp1, tp2, lower) }
        if (underlying.exists(_ == Untyped)) Untyped else TupleType(underlying)
      case (SetType(base1), SetType(base2)) => 
        val underlying = bound(base1, base2, lower)
        if (underlying == Untyped) Untyped else SetType(underlying)
      case (FunctionType(from1, to1), FunctionType(from2, to2)) if from1.size == from2.size =>
        val from = (from1 zip from2).map { case (tp1, tp2) => bound(tp2, tp1, !lower) }
        val to = bound(to1, to2, lower)
        if (from.exists(_ == Untyped) || to == Untyped) Untyped else FunctionType(from, to)
      case (MapType(from1, to1), MapType(from2, to2)) =>
        val from = bound(from1, from2, !lower)
        val to = bound(to1, to2, lower)
        if (from == Untyped || to == Untyped) Untyped else MapType(from, to)
      case (BagType(base1), BagType(base2)) => 
        val underlying = bound(base1, base2, lower)
        if (underlying == Untyped) Untyped else BagType(underlying)
      case (t1, t2) if t1 == t2 => t1
      // booleans are propositions
      case (BooleanType(), PropType()) | (PropType(), BooleanType()) =>
        if (lower) BooleanType() else PropType()
      case _ => Untyped

  /** Whether `t1` is a subtype of `t2`. An ill-typed type is neither a subtype nor a supertype
    * of any type, so that an expression with an ill-typed operand doesn't type. */
  def isSubtypeOf(t1: Type, t2: Type): Boolean =
    t1.getType != Untyped && t2.getType != Untyped && (
      t1.getType == t2.getType ||
      // booleans are propositions, also in the types that hold propositions
      (containsProposition(t2.getType) && leastUpperBound(t1.getType, t2.getType) == t2.getType))

  /** Whether the values of `tpe` are propositions, or functions that return such values (see
    * [[Types.PropType]]): a term can choose between two of these with a proposition. */
  def carriesProposition(tpe: Type): Boolean = tpe match {
    case PropType() => true
    case FunctionType(_, to) => carriesProposition(to)
    case PiType(_, to) => carriesProposition(to)
    case RefinementType(vd, _) => carriesProposition(vd.tpe)
    case _ => false
  }

  /** Whether the values of `tpe` hold a proposition (see [[Types.PropType]]): a proposition, a function
    * that returns one, or data with one in a field, a tuple or the values of a map. Their
    * equality would observe the proposition, so it is a proposition itself, and these values
    * can't be the elements of a set or a bag, the keys of a map, or instantiate a type parameter.
    */
  def containsProposition(tpe: Type): Boolean = {
    // the sorts already looked into: a recursive field adds nothing to the others
    val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
    def rec(tpe: Type): Boolean = tpe match {
      case PropType() => true
      // a function can't depend on the propositions it takes
      case FunctionType(_, to) => rec(to)
      case PiType(_, to) => rec(to)
      case MapType(_, to) => rec(to)
      case RefinementType(vd, _) => rec(vd.tpe)
      case SigmaType(params, to) => params.exists(vd => rec(vd.tpe)) || rec(to)
      case ADTType(id, tps) => tps.exists(rec) || (seen.add(id) && lookupSort(id).exists(
        _.constructors.exists(_.fields.exists(vd => rec(vd.tpe)))))
      case NAryType(tps, _) => tps.exists(rec)
    }
    rec(tpe)
  }

  /** Whether the equality of values of `tpe` can be a proposition, when they hold one (see
    * [[containsProposition]]). Two functions that return propositions are equal if they return
    * equivalent propositions for all their arguments. That quantifies over these arguments, which
    * can hold propositions, since these are only true or false, but not functions that return
    * them: quantifying over these would quantify over all the propositions they could return.
    */
  def hasPropositionalEquality(tpe: Type): Boolean = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
    def function(from: Seq[Type], to: Type): Boolean =
      !(containsProposition(to) && from.exists(holdsPropositionalFunction)) && rec(to)
    def rec(tpe: Type): Boolean = tpe match {
      case FunctionType(from, to) => function(from, to)
      case PiType(params, to) => function(params.map(_.tpe), to)
      case MapType(_, to) => rec(to)
      case RefinementType(vd, _) => rec(vd.tpe)
      case SigmaType(params, to) => params.forall(vd => rec(vd.tpe)) && rec(to)
      case ADTType(id, tps) => tps.forall(rec) && (!seen.add(id) || lookupSort(id).forall(
        _.constructors.forall(_.fields.forall(vd => rec(vd.tpe)))))
      case NAryType(tps, _) => tps.forall(rec)
    }
    rec(tpe)
  }

  /** Whether the values of `tpe` can hold values of a quotient sort (see [[Definitions.IsQuotient]]),
    * so that structurally distinct values of `tpe` can be equal. The solvers compare them with
    * their own equality. */
  def reachesQuotient(tpe: Type): Boolean = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[ADTType]
    def rec(tpe: Type): Boolean = tpe match {
      case (_: FunctionType) | (_: PiType) => false
      case RefinementType(vd, _) => rec(vd.tpe)
      case SigmaType(params, to) => params.exists(vd => rec(vd.tpe)) || rec(to)
      case adt @ ADTType(id, tps) => lookupSort(id, tps).exists { sort =>
        sort.definition.isQuotient || (seen.add(adt) && sort.constructors.exists(_.fields.exists(vd => rec(vd.tpe))))
      }
      case NAryType(tps, _) => tps.exists(rec)
    }
    rec(tpe)
  }

  /** Whether the values of `tpe` can hold a function that returns a proposition, as a field,
    * an argument, a result, and so on. */
  private def holdsPropositionalFunction(tpe: Type): Boolean = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
    def rec(tpe: Type): Boolean = tpe match {
      case FunctionType(from, to) => containsProposition(to) || from.exists(rec) || rec(to)
      case PiType(params, to) => containsProposition(to) || params.exists(vd => rec(vd.tpe)) || rec(to)
      case RefinementType(vd, _) => rec(vd.tpe)
      case SigmaType(params, to) => params.exists(vd => rec(vd.tpe)) || rec(to)
      case ADTType(id, tps) => tps.exists(rec) || (seen.add(id) && lookupSort(id).exists(
        _.constructors.exists(_.fields.exists(vd => rec(vd.tpe)))))
      case NAryType(tps, _) => tps.exists(rec)
    }
    rec(tpe)
  }

  private type Instantiation = Map[TypeParameter, Type]
  def instantiation(from: Type, to: Type): Option[Instantiation] = {
    class Failure extends RuntimeException

    def unify(m1: Instantiation, m2: Instantiation): Instantiation = {
      (m1.keys.toOrderedSet ++ m2.keySet).map(k => (k, m1.get(k), m2.get(k))).map {
        case (k, Some(v1), Some(v2)) if v1 == v2 => k -> v1
        case (k, Some(v1), None) => k -> v1
        case (k, None, Some(v2)) => k -> v2
        case _ => throw new Failure
      }.toOrderedMap
    }

    def rec(from: Type, to: Type): Instantiation = (from, to) match {
      case (_, Untyped) => throw new Failure
      case (Untyped, _) => throw new Failure
      case (adt: ADTType, _) if adt.lookupSort.isEmpty => throw new Failure
      case (_, adt: ADTType) if adt.lookupSort.isEmpty => throw new Failure
      case (tp: TypeParameter, _) => OrderedMap(tp -> to)
      case (adt1: ADTType, adt2: ADTType) =>
        if (adt1.id != adt2.id || adt1.tps.size != adt2.tps.size) throw new Failure
        (adt1.tps zip adt2.tps).foldLeft[Instantiation](OrderedMap.empty) {
          case (inst, (tp1, tp2)) => unify(inst, rec(tp1, tp2))
        }
      // `from` has no refinements (see below), so its components match the base types of `to`'s,
      // or their erasures when they depend on the bound variables
      case (_, RefinementType(vd, _)) => rec(from, vd.tpe)
      case (TupleType(tps), SigmaType(params, elem)) if tps.size == params.size + 1 =>
        recDependent(tps, params, params.map(_.tpe) :+ elem)
      case (FunctionType(args, res), PiType(params, piRes)) if args.size == params.size =>
        recDependent(args :+ res, params, params.map(_.tpe) :+ piRes)
      case typeOps.Same(NAryType(ts1, _), NAryType(ts2, _)) if ts1.size == ts2.size =>
        (ts1 zip ts2).foldLeft[Instantiation](OrderedMap.empty) {
          case (inst, (tp1, tp2)) => unify(inst, rec(tp1, tp2))
        }
      case _ => throw new Failure
    }

    def recDependent(froms: Seq[Type], params: Seq[ValDef], tos: Seq[Type]): Instantiation = {
      val vars = params.map(_.toVariable).toOrderedSet
      (froms zip tos).foldLeft[Instantiation](OrderedMap.empty) { case (inst, (tp1, tp2)) =>
        unify(inst, rec(tp1, if ((typeOps.variablesOf(tp2) & vars).nonEmpty) tp2.getType else tp2))
      }
    }

    try {
      // The refinements of `from` don't constrain the instantiation
      Some(rec(from.getType, to))
    } catch {
      case _: Failure => None
    }
  }

  def typeCheck(obj: Expr, exps: Type*) = {
    // ill-typed expressions are rejected, since `Untyped` is a subtype of no type
    val res = exps.exists(e => isSubtypeOf(obj.getType, e))

    if (!res) {
      throw TypeErrorException(obj, exps.toList)
    }
  }

  /** Whether the sort `id` is among the sorts of its fields, or among those of their fields, and
    * so on, at any type arguments. Unlike [[Definitions.ADTSort.isInductive]], which only looks
    * for the sort at its own type parameters, this also holds of `S[T]` with a field `S[Int]`. */
  private def reachesItself(id: Identifier): Boolean = {
    val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
    def rec(sort: Identifier): Boolean =
      lookupSort(sort).exists(_.constructors.exists(_.fields.exists(vd => typeOps.exists {
        case ADTType(other, _) => other == id || seen.add(other) && rec(other)
        case _ => false
      }(vd.getType))))
    rec(id)
  }

  /** The number of values of `tp`, or `limit` if it has more, where it is finite; `None` where
    * it isn't. When `ignoreRefinements` is true, refinement predicates and dependent sigma bounds
    * are erased (e.g. for SMT map key comparisons). When `countFunctions` is false, function types
    * are not counted as finite. */
  def boundedTypeCardinality(
    tp: Type,
    limit: BigInt,
    ignoreRefinements: Boolean = false,
    countFunctions: Boolean = true
  ): Option[BigInt] = {
    def capped(n: BigInt): BigInt = n min limit
    def power(base: BigInt, exponent: BigInt): BigInt =
      if (base <= 1) capped(if (exponent == 0) BigInt(1) else base)
      // `base` is at least two, so the power is above `limit` without being computed
      else if (exponent >= limit.bitLength) limit
      else capped(base.pow(exponent.toInt))
    def product(tps: Seq[Type]): Option[BigInt] =
      tps.foldLeft(Option(capped(1)))((acc, t) => for (a <- acc; n <- rec(t)) yield capped(a * n))

    def rec(tpe: Type): Option[BigInt] = tpe match {
      case Untyped => Some(BigInt(0))
      case BooleanType() => Some(capped(2))
      case UnitType() => Some(capped(1))
      case CharType() => Some(capped(65536))
      case BVType(_, size) => Some(power(2, size))
      case RoundingMode => Some(capped(5))
      // all the bit patterns of a NaN are one value
      case FPType(exponent, significand) =>
        if (exponent >= 1 && exponent + significand >= limit.bitLength + 1) Some(limit)
        else Some(capped(BigInt(2).pow(exponent + significand) - BigInt(2).pow(significand) + 3))
      case RefinementType(vd, _) if ignoreRefinements => rec(vd.tpe)
      case TupleType(tps) => product(tps)
      case SigmaType(params, to) if ignoreRefinements => product(params.map(_.tpe) :+ to)
      case SetType(base) => rec(base).map(power(2, _))
      case FunctionType(Seq(), to) if countFunctions => rec(to)
      case FunctionType(_, to) if countFunctions && rec(to).contains(BigInt(0)) => Some(BigInt(0))
      case MapType(from, to) =>
        for {
          t <- rec(to)
          f <- rec(from)
        } yield power(t, f)
      // a bag can hold each of its elements any number of times
      case BagType(base) => rec(base) match {
        case Some(n) if n == 0 => Some(capped(1))
        case _ => None
      }
      case adt: ADTType =>
        val sort = adt.getSort
        if (sort.definition.isQuotient || reachesItself(adt.id)) None
        else sort.constructors.foldLeft(Option(BigInt(0))) { (acc, cons) =>
          for (a <- acc; n <- product(cons.fields.map(_.getType))) yield capped(a + n)
        }
      case _ => None
    }

    rec(tp)
  }

  private val intCardinalityLimit: BigInt = BigInt(Int.MaxValue) + 1

  // cardinalities that don't fit in an Int are unknown
  private def checkedCardinality(c: BigInt): Option[Int] = if (c.isValidInt) Some(c.toInt) else None

  def constructorCardinality(cons: TypedADTConstructor): Option[Int] =
    cons.fields.foldLeft(Option(BigInt(1))) { (acc, vd) =>
      for (a <- acc; n <- boundedTypeCardinality(vd.getType, intCardinalityLimit)) yield (a * n) min intCardinalityLimit
    }.flatMap(checkedCardinality)

  def typeCardinality(tp: Type): Option[Int] =
    boundedTypeCardinality(tp, intCardinalityLimit).flatMap(checkedCardinality)

  def typeDependencies(tpe: Type): Map[Type, Set[Type]] = {
    var dependencies: Map[Type, Set[Type]] = OrderedMap.empty

    def rec(tpe: Type): Unit = if (!dependencies.isDefinedAt(tpe)) {
      val next = tpe match {
        case adt: ADTType =>
          val sort = adt.getSort
          sort.constructors.flatMap(_.fields).map(_.getType)
        case NAryType(tps, _) =>
          tps
      }

      dependencies += tpe -> next.toOrderedSet
      next.foreach(rec)
    }

    rec(tpe)
    dependencies
  }
}
