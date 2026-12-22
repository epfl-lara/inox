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

  // A set is the class of a tree of its elements, under the equivalence of the trees that have
  // the same elements. The tree is a sort of its own, so that the operations of sets build a tree
  // from the trees of their operands, and only the sets that the program holds are values of the
  // quotient.
  val SetID = FreshIdentifier("Set")
  val TreeID = FreshIdentifier("SetTree")
  val SumID = FreshIdentifier("Sum")
  val ElemID = FreshIdentifier("Elem")
  val LeafID = FreshIdentifier("Leaf")

  val tree = FreshIdentifier("tree")
  val left = FreshIdentifier("left")
  val right = FreshIdentifier("right")
  val value = FreshIdentifier("value")

  val Set = T(SetID)
  val Tree = T(TreeID)
  val Wrap = C(SetID)
  val Sum  = C(SumID)
  val Elem = C(ElemID)
  val Leaf = C(LeafID)

  /** The tree that the set `s` is an operand as: the tree it is built of, and its field `tree`
    * otherwise, so that the operations of sets unfold as early as on trees. */
  def operand(s: Expr): Expr = s match {
    case ADT(SetID, _, Seq(t)) => t
    case IfExpr(c, thenn, elze) => IfExpr(c, operand(thenn), operand(elze))
    case _ => s.getField(tree)
  }

  val TreeContainsID = FreshIdentifier("treeContains")
  val TreeContains = mkFunDef(TreeContainsID)("T") { case Seq(aT) => (
    Seq("set" :: Tree(aT), "x" :: aT), BooleanType(), {
    case Seq(set, x) => !set.is(LeafID) && (if_ (set.is(SumID)) {
      E(TreeContainsID)(aT)(set.getField(left), x) ||
        E(TreeContainsID)(aT)(set.getField(right), x)
    } else_ {
      set.getField(value) === x
    })
  })
  }

  val ContainsID = FreshIdentifier("contains")
  val Contains = mkFunDef(ContainsID)("T") { case Seq(aT) => (
    Seq("set" :: Set(aT), "x" :: aT), BooleanType(), {
    case Seq(set, x) => E(TreeContainsID)(aT)(set.getField(tree), x)
  })
  }

  val RemoveID = FreshIdentifier("remove")
  val Remove = mkFunDef(RemoveID)("T") { case Seq(aT) => (
    Seq("set" :: Tree(aT), "x" :: aT), Tree(aT), {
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

  val TreeDifferenceID = FreshIdentifier("treeDifference")
  val TreeDifference = mkFunDef(TreeDifferenceID)("T") { case Seq(aT) => (
    Seq("s1" :: Tree(aT), "s2" :: Tree(aT)), Tree(aT), {
    case Seq(s1, s2) => if_ (s2.is(SumID)) {
      E(TreeDifferenceID)(aT)(
        E(TreeDifferenceID)(aT)(s1, s2.getField(left)),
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

  val TreeIntersectID = FreshIdentifier("treeIntersect")
  val TreeIntersect = mkFunDef(TreeIntersectID)("T") { case Seq(aT) => (
    Seq("s1" :: Tree(aT), "s2" :: Tree(aT)), Tree(aT), {
    case Seq(s1, s2) => if_ (s1.is(SumID)) {
      Sum(aT)(E(TreeIntersectID)(aT)(s1.getField(left), s2),
        E(TreeIntersectID)(aT)(s1.getField(right), s2))
    } else_ {
      if_ (s1.is(ElemID) && !E(TreeContainsID)(aT)(s2, s1.getField(value))) {
        Leaf(aT)()
      } else_ {
        s1
      }
    }
  })
  }

  // Whether each element of the tree `elems` is in the tree `s`.
  val IncludedID = FreshIdentifier("included")
  val Included = mkFunDef(IncludedID)("T") { case Seq(aT) => (
    Seq("elems" :: Tree(aT), "s" :: Tree(aT)), BooleanType(), {
    case Seq(elems, s) => if_ (elems.is(SumID)) {
      E(IncludedID)(aT)(elems.getField(left), s) && E(IncludedID)(aT)(elems.getField(right), s)
    } else_ {
      if_ (elems.is(ElemID)) {
        E(TreeContainsID)(aT)(s, elems.getField(value))
      } else_ {
        E(true)
      }
    }
  })
  }

  // Two trees are equivalent when they have the same elements, and one set is a subset of
  // another when its elements are in it. The bodies go through the elements, without a
  // quantifier, so that they evaluate, and the quantifiers are in the types of the results,
  // which is what the solver reasons with.
  val EqualsID = FreshIdentifier("equals")
  val SetEquals = mkFunDef(EqualsID)("T") { case Seq(aT) =>
    val s1 = "s1" :: Tree(aT)
    val s2 = "s2" :: Tree(aT)
    val res = "res" :: BooleanType()
    (Seq(s1, s2),
      RefinementType(res, res.toVariable === forall("y" :: aT) { y =>
        E(TreeContainsID)(aT)(s1.toVariable, y) === E(TreeContainsID)(aT)(s2.toVariable, y)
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
      case Seq(s1, s2) => E(IncludedID)(aT)(s1.getField(tree), s2.getField(tree))
    })
  }

  val setSort = mkSort(SetID, IsQuotient(EqualsID))("T") {
    case Seq(aT) => Seq((SetID, Seq(ValDef(tree, Tree(aT)))))
  }

  val treeSort = mkSort(TreeID)("T") {
    case Seq(aT) => Seq(
      (SumID, Seq(ValDef(left, Tree(aT)), ValDef(right, Tree(aT)))),
      (ElemID, Seq(ValDef(value, aT))),
      (LeafID, Seq.empty)
    )
  }

  val extraFunctions = Seq(TreeContains, Contains, Remove, TreeDifference, TreeIntersect, Included, SetEquals, Subset)
  val extraSorts = Seq(setSort, treeSort)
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
        Wrap(newTpe).copiedFrom(e)(newElems.foldLeft(Leaf(newTpe).copiedFrom(e)().copiedFrom(e)) {
          (acc, x) => Sum(newTpe).copiedFrom(e)(acc, Elem(newTpe).copiedFrom(e)(x).copiedFrom(e)).copiedFrom(e)
        }).copiedFrom(e)

      // the operations of sets are their trees, built from the trees of their operands, so that
      // the solver unfolds them as early as it would on trees
      case SetAdd(set, elem) =>
        val SetType(base) = set.getType: @unchecked
        val newBase = transform(base)
        Wrap(newBase)(Sum(newBase)(operand(transform(set)), Elem(newBase)(transform(elem)))).copiedFrom(e)

      case ElementOfSet(elem, set) =>
        val SetType(base) = set.getType: @unchecked
        E(TreeContainsID)(transform(base))(operand(transform(set)), transform(elem)).copiedFrom(e)

      case SubsetOf(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        Subset(transform(base))(transform(s1), transform(s2)).copiedFrom(e)

      case SetIntersection(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        val newBase = transform(base)
        Wrap(newBase)(E(TreeIntersectID)(newBase)(operand(transform(s1)), operand(transform(s2)))).copiedFrom(e)

      case SetUnion(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        val newBase = transform(base)
        Wrap(newBase)(Sum(newBase)(operand(transform(s1)), operand(transform(s2)))).copiedFrom(e)

      case SetDifference(s1, s2) =>
        val SetType(base) = s1.getType: @unchecked
        val newBase = transform(base)
        Wrap(newBase)(E(TreeDifferenceID)(newBase)(operand(transform(s1)), operand(transform(s2)))).copiedFrom(e)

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
      case ADT(SetID, Seq(_), Seq(tree)) =>
        transform(tree)

      case ADTSelector(set, `tree`) =>
        transform(set)

      case FunctionInvocation(TreeContainsID, _, Seq(set, elem)) =>
        ElementOfSet(transform(elem), transform(set)).copiedFrom(e)

      case FunctionInvocation(TreeIntersectID, _, Seq(s1, s2)) =>
        SetIntersection(transform(s1), transform(s2)).copiedFrom(e)

      case FunctionInvocation(TreeDifferenceID, _, Seq(s1, s2)) =>
        SetDifference(transform(s1), transform(s2)).copiedFrom(e)

      case ADT(SumID, Seq(tpe), Seq(e1, e2)) => (transform(e1), transform(e2)) match {
        case (FiniteSet(els1, _), FiniteSet(els2, _)) => FiniteSet(els1 ++ els2, transform(tpe)).copiedFrom(e)
        case (s1, FiniteSet(Seq(x), _)) => SetAdd(s1, x).copiedFrom(e)
        case (s1, s2) => SetUnion(s1, s2).copiedFrom(e)
      }

      case ADT(ElemID, Seq(tpe), Seq(e)) =>
        FiniteSet(Seq(transform(e)), transform(tpe)).copiedFrom(e)

      case ADT(LeafID, Seq(tpe), Seq()) =>
        FiniteSet(Seq.empty, transform(tpe)).copiedFrom(e)

      case FunctionInvocation(ContainsID, _, Seq(set, elem)) =>
        ElementOfSet(transform(elem), transform(set)).copiedFrom(e)

      case FunctionInvocation(SubsetID, _, Seq(s1, s2)) =>
        SubsetOf(transform(s1), transform(s2)).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(tpe: Type): Type = tpe match {
      case ADTType(SetID | TreeID, Seq(base)) => SetType(transform(base)).copiedFrom(tpe)
      case _ => super.transform(tpe)
    }
  }
  new SetDec
}

object SetEncoder {
  def apply(p: Program): SetEncoder { val sourceProgram: p.type } =
    new SetEncoder(p)(new SetTheory[p.trees.type](p.trees)).asInstanceOf
}
