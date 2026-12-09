/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package theories

import scala.collection.immutable.{Set => ScalaSet}

class SetEncoder private(override val sourceProgram: Program)
                        (theory: SetTheory[sourceProgram.trees.type]) extends
  SimpleEncoder(
    sourceProgram,
    setEnc(sourceProgram)(theory),
    setDec(sourceProgram)(theory),
    theory.extraFunctions,
    theory.extraSorts
  ) {
  override def encoders: Seq[(String, Seq[Identifier])] = Seq("sets" -> Seq())
}

private class SetTheory[Trees <: ast.Trees](val trees: Trees) {
  import trees._
  import trees.dsl._

  val SetID = FreshIdentifier("Set")
  val SumID = FreshIdentifier("Sum")
  val ElemID = FreshIdentifier("Elem")
  val LeafID = FreshIdentifier("Leaf")

  val left = FreshIdentifier("left")
  val right = FreshIdentifier("right")
  val value = FreshIdentifier("value")

  val Set = T(SetID)
  val Sum  = C(SumID)
  val Elem = C(ElemID)
  val Leaf = C(LeafID)

  val ContainsID = FreshIdentifier("contains")
  val Contains = mkFunDef(ContainsID)("T") { case Seq(aT) => (
    Seq("set" :: Set(aT), "x" :: aT), BooleanType(), {
    case Seq(set, x) => !set.is(LeafID) && (if_ (set.is(SumID)) {
      E(ContainsID)(aT)(set.getField(left), x) ||
        E(ContainsID)(aT)(set.getField(right), x)
    } else_ {
      set.getField(value) === x
    })
  })
  }

  val RemoveID = FreshIdentifier("remove")
  val Remove = mkFunDef(RemoveID)("T") { case Seq(aT) => (
    Seq("set" :: Set(aT), "x" :: aT), Set(aT), {
    case Seq(set, x) => if_ (set.is(SumID)) {
      Sum(aT)(E(RemoveID)(aT)(set.getField(left), x),
        E(RemoveID)(aT)(set.getField(right), x))
    } else_ {
      if_ (set.is(ElemID) && set.getField(value) === x) {
        Leaf(aT)()
      } else_ {
        set
      }
    }
  })
  }

  val AddID = FreshIdentifier("add")
  val Add = mkFunDef(AddID)("T") { case Seq(aT) => (
    Seq("set" :: Set(aT), "x" :: aT), Set(aT), {
    case Seq(set, x) => Sum(aT)(set, Elem(aT)(x))
  })
  }

  val UnionID = FreshIdentifier("union")
  val Union = mkFunDef(UnionID)("T") { case Seq(aT) => (
    Seq("s1" :: Set(aT), "s2" :: Set(aT)), Set(aT), {
    case Seq(s1, s2) => Sum(aT)(s1, s2)
  })
  }

  val DifferenceID = FreshIdentifier("difference")
  val Difference = mkFunDef(DifferenceID)("T") { case Seq(aT) => (
    Seq("s1" :: Set(aT), "s2" :: Set(aT)), Set(aT), {
    case Seq(s1, s2) => if_ (s2.is(SumID)) {
      E(DifferenceID)(aT)(
        E(DifferenceID)(aT)(s1, s2.getField(left)),
        s2.getField(right)
      )
    } else_ {
      if_ (s2.is(ElemID)) {
        E(RemoveID)(aT)(s1, s2.getField(value))
      } else_ {
        s1
      }
    }
  })
  }

  val IntersectID = FreshIdentifier("intersect")
  val Intersect = mkFunDef(IntersectID)("T") { case Seq(aT) => (
    Seq("s1" :: Set(aT), "s2" :: Set(aT)), Set(aT), {
    case Seq(s1, s2) => if_ (s1.is(SumID)) {
      Sum(aT)(E(IntersectID)(aT)(s1.getField(left), s2),
        E(IntersectID)(aT)(s1.getField(right), s2))
    } else_ {
      if_ (s1.is(ElemID) && !E(ContainsID)(aT)(s2, s1.getField(value))) {
        Leaf(aT)()
      } else_ {
        s1
      }
    }
  })
  }

  // Whether each element of `elems` is in `s`.
  val IncludedID = FreshIdentifier("included")
  val Included = mkFunDef(IncludedID)("T") { case Seq(aT) => (
    Seq("elems" :: Set(aT), "s" :: Set(aT)), BooleanType(), {
    case Seq(elems, s) => if_ (elems.is(SumID)) {
      E(IncludedID)(aT)(elems.getField(left), s) && E(IncludedID)(aT)(elems.getField(right), s)
    } else_ {
      if_ (elems.is(ElemID)) {
        E(ContainsID)(aT)(s, elems.getField(value))
      } else_ {
        E(true)
      }
    }
  })
  }

  // Two sets are equal when they have the same elements, and one is a subset of another when
  // its elements are in it. The bodies go through the elements, without a quantifier, so that
  // they evaluate, and the quantifiers are in the types of the results, which is what the
  // solver reasons with.
  val EqualsID = FreshIdentifier("equals")
  val SetEquals = mkFunDef(EqualsID)("T") { case Seq(aT) =>
    val s1 = "s1" :: Set(aT)
    val s2 = "s2" :: Set(aT)
    val res = "res" :: BooleanType()
    (Seq(s1, s2),
      RefinementType(res, res.toVariable === forall("y" :: aT) { y =>
        E(ContainsID)(aT)(s1.toVariable, y) === E(ContainsID)(aT)(s2.toVariable, y)
      }), {
      case Seq(s1, s2) => E(IncludedID)(aT)(s1, s2) && E(IncludedID)(aT)(s2, s1)
    })
  }

  val SubsetID = FreshIdentifier("subset")
  val Subset = mkFunDef(SubsetID)("T") { case Seq(aT) =>
    val s1 = "s1" :: Set(aT)
    val s2 = "s2" :: Set(aT)
    val res = "res" :: BooleanType()
    (Seq(s1, s2),
      RefinementType(res, res.toVariable === forall("y" :: aT) { y =>
        E(ContainsID)(aT)(s1.toVariable, y) ==> E(ContainsID)(aT)(s2.toVariable, y)
      }), {
      case Seq(s1, s2) => E(IncludedID)(aT)(s1, s2)
    })
  }

  val setSort = mkSort(SetID, HasADTEquality(EqualsID))("T") {
    case Seq(aT) => Seq(
      (SumID, Seq(ValDef(left, Set(aT)), ValDef(right, Set(aT)))),
      (ElemID, Seq(ValDef(value, aT))),
      (LeafID, Seq.empty)
    )
  }

  val extraFunctions = Seq(Contains, Remove, Add, Union, Difference, Intersect, Included, SetEquals, Subset)
  val extraSorts = Seq(setSort)
}

def setEnc(sourceProgram: Program)
          (theory: SetTheory[sourceProgram.trees.type]): transformers.TreeTransformer { val s: sourceProgram.trees.type; val t: sourceProgram.trees.type } = {
  class SetEnc extends theory.trees.ConcreteSelfTreeTransformer {

    import theory._
    import theory.trees._
    import theory.trees.dsl._
    import sourceProgram.symbols.{given, _}

    override def transform(e: Expr): Expr = e match {
      case FiniteSet(elems, tpe) =>
        val newTpe = transform(tpe)
        val newElems = elems.map(transform)
        newElems.foldLeft(Leaf(newTpe).copiedFrom(e)().copiedFrom(e)) {
          (acc, x) => Sum(newTpe).copiedFrom(e)(acc, Elem(newTpe).copiedFrom(e)(x).copiedFrom(e)).copiedFrom(e)
        }

      case SetAdd(set, elem) =>
        val SetType(base) = set.getType: @unchecked
        Add(transform(base))(transform(set), transform(elem)).copiedFrom(e)

      case ElementOfSet(elem, set) =>
        val SetType(base) = set.getType: @unchecked
        Contains(transform(base))(transform(set), transform(elem)).copiedFrom(e)

      case SubsetOf(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        Subset(transform(base))(transform(s1), transform(s2)).copiedFrom(e)

      case SetIntersection(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        Intersect(transform(base))(transform(s1), transform(s2)).copiedFrom(e)

      case SetUnion(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        Union(transform(base))(transform(s1), transform(s2)).copiedFrom(e)

      case SetDifference(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        Difference(transform(base))(transform(s1), transform(s2)).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(tpe: Type): Type = tpe match {
      case SetType(base) => Set(transform(base)).copiedFrom(tpe)
      case _ => super.transform(tpe)
    }
  }
  new SetEnc
}

def setDec(sourceProgram: Program)
          (theory: SetTheory[sourceProgram.trees.type]): transformers.TreeTransformer { val s: sourceProgram.trees.type; val t: sourceProgram.trees.type } = {
  class SetDec extends theory.trees.ConcreteSelfTreeTransformer {

    import theory._
    import theory.trees._
    import theory.trees.dsl._

    override def transform(e: Expr): Expr = e match {
      case ADT(SumID, Seq(tpe), Seq(e1, e2)) =>
        val FiniteSet(els1, _) = transform(e1): @unchecked
        val FiniteSet(els2, _) = transform(e2): @unchecked
        FiniteSet(els1 ++ els2, transform(tpe)).copiedFrom(e)

      case ADT(ElemID, Seq(tpe), Seq(e)) =>
        FiniteSet(Seq(transform(e)), transform(tpe)).copiedFrom(e)

      case ADT(LeafID, Seq(tpe), Seq()) =>
        FiniteSet(Seq.empty, transform(tpe)).copiedFrom(e)

      case FunctionInvocation(AddID, _, Seq(set, elem)) =>
        SetAdd(transform(set), transform(elem)).copiedFrom(e)

      case FunctionInvocation(ContainsID, _, Seq(set, elem)) =>
        ElementOfSet(transform(elem), transform(set)).copiedFrom(e)

      case FunctionInvocation(SubsetID, _, Seq(s1, s2)) =>
        SubsetOf(transform(s1), transform(s2)).copiedFrom(e)

      case FunctionInvocation(IntersectID, _, Seq(s1, s2)) =>
        SetIntersection(transform(s1), transform(s2)).copiedFrom(e)

      case FunctionInvocation(UnionID, _, Seq(s1, s2)) =>
        SetUnion(transform(s1), transform(s2)).copiedFrom(e)

      case FunctionInvocation(DifferenceID, _, Seq(s1, s2)) =>
        SetDifference(transform(s1), transform(s2)).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(tpe: Type): Type = tpe match {
      case ADTType(SetID, Seq(base)) => SetType(transform(base)).copiedFrom(tpe)
      case _ => super.transform(tpe)
    }
  }
  new SetDec
}

object SetEncoder {
  def apply(p: Program): SetEncoder { val sourceProgram: p.type } =
    new SetEncoder(p)(new SetTheory[p.trees.type](p.trees)).asInstanceOf
}
