/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package theories

import inox.collections.*

import evaluators._

class BagEncoder private
  (val enc: transformers.ProgramTransformer)
  (override val sourceProgram: enc.targetProgram.type)
  (evaluator: DeterministicEvaluator {
    val program: sourceProgram.type
  })
  (theory: BagTheory[sourceProgram.trees.type])
  extends SimpleEncoder(
    sourceProgram,
    bagEnc(sourceProgram)(theory)(evaluator).asInstanceOf,
    bagDec(sourceProgram)(theory)(evaluator).asInstanceOf,
    theory.extraFunctions,
    theory.extraSorts) {
  override def encoders: Seq[(String, Seq[Identifier])] =
    Seq("bags" -> Seq(theory.BagID, theory.TreeID, theory.NodeID, theory.ElemID, theory.LeafID,
      theory.GetID, theory.TreeGetID, theory.EqualsID, theory.InvID, theory.SameID))
}

private class BagTheory[Trees <: ast.Trees](val trees: Trees) {
  import trees._
  import trees.dsl._

  // A bag is the class of a tree of bag operations, under the equivalence of the trees that have
  // the same multiplicities. The tree is a sort of its own, so that the operands of an operation
  // are part of the representation of its result, and only the bags that the program holds are
  // values of the quotient. A bag that isn't a construction is an operand as the tree it is read as.
  val BagID  = FreshIdentifier("Bag")
  val TreeID = FreshIdentifier("BagTree")
  val tree = FreshIdentifier("tree")
  val NodeID = FreshIdentifier("Node")
  val ElemID = FreshIdentifier("Elem")
  val LeafID = FreshIdentifier("Leaf")

  val op    = FreshIdentifier("op")
  val left  = FreshIdentifier("left")
  val right = FreshIdentifier("right")
  val key   = FreshIdentifier("key")
  val value = FreshIdentifier("value")

  val Bag  = T(BagID)
  val Tree = T(TreeID)
  val Node = C(NodeID)
  val Elem = C(ElemID)
  val Leaf = C(LeafID)

  /** The bag of a tree. */
  def wrap(aT: Type)(t: Expr): Expr = C(BagID)(aT)(t)

  /** The tree that the bag `b` is an operand as. */
  def operand(aT: Type)(b: Expr): Expr = b match {
    case ADT(BagID, _, Seq(t)) => t
    case IfExpr(c, thenn, elze) => IfExpr(c, operand(aT)(thenn), operand(aT)(elze))
    case _ => b.getField(tree)
  }

  // Union, difference and intersection are all represented by `Node`s, and `get`
  // computes their multiplicities from those of their operands. Using a single
  // constructor keeps `get` down to two recursive calls on the selectors of its
  // argument. Computing differences and intersections by traversing their operands
  // instead takes many recursive calls, each of which adds congruence clauses for the
  // custom bag equality, which Princess can't cope with.
  val UnionOp = BigInt(0)
  val DifferenceOp = BigInt(1)
  val IntersectionOp = BigInt(2) // any other value is also treated as an intersection

  // `get` takes the element before the bag, in the order in which `MultiplicityInBag`
  // evaluates them, so that an encoded multiplicity gets stuck where the input does.
  val GetID = FreshIdentifier("get")
  val TreeGetID = FreshIdentifier("treeGet")
  val Get = mkFunDef(GetID)("T") { case Seq(aT) => (
    Seq("x" :: aT, "bag" :: Bag(aT)), IntegerType(), {
    case Seq(x, bag) => E(TreeGetID)(aT)(x, bag.getField(tree))
  })
  }

  val TreeGet = mkFunDef(TreeGetID)("T") { case Seq(aT) => (
    Seq("x" :: aT, "t" :: Tree(aT)), IntegerType(), {
    case Seq(x, bag) => if_ (bag `is` NodeID) {
      let("v1" :: IntegerType(), E(TreeGetID)(aT)(x, bag.getField(left))) { v1 =>
        let("v2" :: IntegerType(), E(TreeGetID)(aT)(x, bag.getField(right))) { v2 =>
          if_ (bag.getField(op) === E(UnionOp)) {
            v1 + v2
          } else_ {
            if_ (bag.getField(op) === E(DifferenceOp)) {
              if_ (v1 <= v2) { E(BigInt(0)) } else_ { v1 - v2 }
            } else_ {
              if_ (v1 <= v2) { v1 } else_ { v2 }
            }
          }
        }
      }
    } else_ {
      if_ (bag.is(ElemID) && bag.getField(key) === x) {
        bag.getField(value)
      } else_ {
        E(BigInt(0))
      }
    }
  })
  }

  // The bag operations are encoded as `Node`s directly (rather than through function
  // calls), so that bags built from them are plain constructor terms.
  def TreeSum(aT: Type)(t1: Expr, t2: Expr): Expr = Node(aT)(E(UnionOp), t1, t2)
  def Sum(aT: Type)(b1: Expr, b2: Expr): Expr = wrap(aT)(Node(aT)(E(UnionOp), operand(aT)(b1), operand(aT)(b2)))
  def Difference(aT: Type)(b1: Expr, b2: Expr): Expr = wrap(aT)(Node(aT)(E(DifferenceOp), operand(aT)(b1), operand(aT)(b2)))
  def Intersect(aT: Type)(b1: Expr, b2: Expr): Expr = wrap(aT)(Node(aT)(E(IntersectionOp), operand(aT)(b1), operand(aT)(b2)))

  // Whether the trees `b1` and `b2` have the same multiplicity at each key of `keys`.
  val SameID = FreshIdentifier("sameOn")
  val Same = mkFunDef(SameID)("T") { case Seq(aT) => (
    Seq("keys" :: Tree(aT), "b1" :: Tree(aT), "b2" :: Tree(aT)), BooleanType(), {
    case Seq(keys, b1, b2) => if_ (keys `is` NodeID) {
      E(SameID)(aT)(keys.getField(left), b1, b2) && E(SameID)(aT)(keys.getField(right), b1, b2)
    } else_ {
      if_ (keys `is` ElemID) {
        E(TreeGetID)(aT)(keys.getField(key), b1) === E(TreeGetID)(aT)(keys.getField(key), b2)
      } else_ {
        E(true)
      }
    }
  })
  }

  // Two trees are equivalent when they have the same multiplicity at every key. The body compares
  // them at the keys of both, without a quantifier, so that it evaluates, and the quantifier
  // is in the type of the result, which is what the solver reasons with.
  val EqualsID = FreshIdentifier("equals")
  val BagEquals = mkFunDef(EqualsID)("T") { case Seq(aT) =>
    val b1 = "b1" :: Tree(aT)
    val b2 = "b2" :: Tree(aT)
    val res = "res" :: BooleanType()
    (Seq(b1, b2),
      RefinementType(res, res.toVariable === forall("x" :: aT)(x =>
        E(TreeGetID)(aT)(x, b1.toVariable) === E(TreeGetID)(aT)(x, b2.toVariable))), {
      case Seq(b1, b2) => E(SameID)(aT)(b1, b1, b2) && E(SameID)(aT)(b2, b1, b2)
    })
  }

  val InvID = FreshIdentifier("inv")
  val BagInvariant = mkFunDef(InvID)("T") { case Seq(aT) => (
    Seq("bag" :: Tree(aT)), BooleanType(), {
    // as Inox's simplifier writes it, so that the definition is the one the solver gets
    case Seq(bag) => Or(Not(bag `is` ElemID), bag.getField(value) >= E(BigInt(0)))
  })
  }

  val bagSort = mkSort(BagID, IsQuotient(EqualsID))("T") {
    case Seq(aT) => Seq((BagID, Seq(ValDef(tree, Tree(aT)))))
  }

  val treeSort = mkSort(TreeID, HasADTInvariant(InvID))("T") {
    case Seq(aT) => Seq(
      (NodeID, Seq(ValDef(op, IntegerType()), ValDef(left, Tree(aT)), ValDef(right, Tree(aT)))),
      (ElemID, Seq(ValDef(key, aT), ValDef(value, IntegerType()))),
      (LeafID, Seq())
    )
  }

  val extraFunctions =
    Seq(Get, TreeGet, Same, BagEquals, BagInvariant)

  val extraSorts = Seq(bagSort, treeSort)
}

def bagEnc(sourceProgram: Program)
          (theory: BagTheory[sourceProgram.trees.type])
          (evaluator: DeterministicEvaluator { val program: sourceProgram.type }): transformers.TreeTransformer { val s: sourceProgram.trees.type; val t: sourceProgram.trees.type } = {
  class BagEnc extends sourceProgram.trees.ConcreteSelfTreeTransformer {
    import theory._
    import theory.trees._
    import theory.trees.dsl._
    import sourceProgram._
    import sourceProgram.symbols.{given, _}
    import evaluator.context._

    override def transform(e: Expr): Expr = e match {
      // A bag of several elements is the union of the bags of each of its elements that no
      // later element overrides, as certificates print it (`bagUnions`), so that its encoding is
      // the encoding of its print.
      case fb @ FiniteBag(elems, _) if elems.size > 1 =>
        transform(bagUnions(fb))

      case FiniteBag(elems, tpe) =>
        val newTpe = transform(tpe)
        val newElems = elems.map(p => transform(p._1) -> transform(p._2))
        // Later occurrences of a key override earlier ones and entries with
        // non-positive multiplicities do not belong to the bag (as in the evaluator): they
        // get the multiplicity 0. The key is kept, and evaluated before the multiplicity as
        // in the evaluator, so that the encoding gets stuck where the bag does.
        def elem(key: Expr, value: Expr): Expr = value match {
          case IntegerLiteral(i) if i > 0 => Elem(newTpe)(key, value)
          case IntegerLiteral(_) => Elem(newTpe)(key, IntegerLiteral(0))
          case _ => Elem(newTpe)(key, IfExpr(GreaterThan(value, IntegerLiteral(0)), value, IntegerLiteral(0)))
        }

        wrap(newTpe)(newElems.foldRight((Leaf(newTpe)(): Expr, Seq[Expr]())) {
          case ((key, value), (acc, elems)) => (IfExpr(
            orJoin(elems.map(e => Equals(e, key))),
            acc,
            TreeSum(newTpe)(acc, elem(key, value))
          ), key +: elems)
        }._1)

      case BagAdd(bag, elem) =>
        val BagType(base) = bag.getType: @unchecked
        Sum(transform(base))(transform(bag), wrap(transform(base))(Elem(transform(base))(transform(elem), E(BigInt(1))))).copiedFrom(e)

      case MultiplicityInBag(elem, bag) =>
        val BagType(base) = bag.getType: @unchecked
        // the tree of the bag is read directly, so that the multiplicity unfolds as early as it
        // would on a tree
        val newBase = transform(base)
        E(TreeGetID)(newBase)(transform(elem), operand(newBase)(transform(bag))).copiedFrom(e)

      case BagIntersection(b1, b2) =>
        val BagType(base) = b1.getType: @unchecked
        Intersect(transform(base))(transform(b1), transform(b2)).copiedFrom(e)

      case BagUnion(b1, b2) =>
        val BagType(base) = b1.getType: @unchecked
        Sum(transform(base))(transform(b1), transform(b2)).copiedFrom(e)

      case BagDifference(b1, b2) =>
        val BagType(base) = b1.getType: @unchecked
        Difference(transform(base))(transform(b1), transform(b2)).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(tpe: Type): Type = tpe match {
      case BagType(base) => Bag(transform(base)).copiedFrom(tpe)
      case _ => super.transform(tpe)
    }
  }
  new BagEnc
}

def bagDec(sourceProgram: Program)
          (theory: BagTheory[sourceProgram.trees.type])
          (evaluator: DeterministicEvaluator { val program: sourceProgram.type }): transformers.TreeTransformer { val s: sourceProgram.trees.type; val t: sourceProgram.trees.type } = {
  class BagDec extends sourceProgram.trees.ConcreteSelfTreeTransformer {
    import theory._
    import theory.trees._
    import theory.trees.dsl._
    import evaluator.context.{given, _}

    private def groundMap(e: Expr, els: Seq[(Expr, Expr)]): Map[Expr, BigInt] = els.map { case (key, value) =>
      def eval(e2: Expr): Expr = evaluator.eval(e2).result.getOrElse(throw new UnsupportedTree(e, "Failed to evaluate bag contents"))
      val IntegerLiteral(i) = eval(value): @unchecked
      eval(key) -> i
    }.toOrderedMap

    // Combines the multiplicities of two decoded bags, or falls back to the
    // corresponding bag operation if they aren't ground.
    private def combine(e: Expr, b1: Expr, b2: Expr, tpe: Type)
                       (op: (BigInt, BigInt) => BigInt)
                       (mk: (Expr, Expr) => Expr): Expr = (b1, b2) match {
      case (FiniteBag(els1, _), FiniteBag(els2, _)) if exprOps.variablesOf(b1).isEmpty && exprOps.variablesOf(b2).isEmpty =>
        val map1 = groundMap(e, els1)
        val map2 = groundMap(e, els2)

        FiniteBag((map1.keySet ++ map2.keySet).toSeq.flatMap { key =>
          val i = op(map1.getOrElse(key, BigInt(0)), map2.getOrElse(key, BigInt(0)))
          if (i > 0) Some(key -> IntegerLiteral(i)) else None
        }, tpe).copiedFrom(e)

      case _ =>
        mk(b1, b2).copiedFrom(e)
    }

    override def transform(e: Expr): Expr = e match {
      case ADT(NodeID, Seq(tpe), Seq(IntegerLiteral(op), e1, e2)) =>
        val (b1, b2) = (transform(e1), transform(e2))
        if (op == UnionOp) combine(e, b1, b2, transform(tpe))(_ + _)(BagUnion(_, _))
        else if (op == DifferenceOp) combine(e, b1, b2, transform(tpe))(_ - _)(BagDifference(_, _))
        else combine(e, b1, b2, transform(tpe))(_ min _)(BagIntersection(_, _))

      case ADT(BagID, Seq(_), Seq(t)) =>
        transform(t)

      case ADTSelector(b, `tree`) =>
        transform(b)

      case ADT(ElemID, Seq(tpe), Seq(key, value)) =>
        FiniteBag(Seq(transform(key) -> transform(value)), transform(tpe)).copiedFrom(e)

      case ADT(LeafID, Seq(tpe), Seq()) =>
        FiniteBag(Seq.empty, transform(tpe)).copiedFrom(e)

      case FunctionInvocation(GetID | TreeGetID, _, Seq(elem, bag)) =>
        MultiplicityInBag(transform(elem), transform(bag)).copiedFrom(e)

      case _ => super.transform(e)
    }

    override def transform(tpe: Type): Type = tpe match {
      case ADTType(BagID | TreeID | NodeID | ElemID | LeafID, Seq(base)) => BagType(transform(base)).copiedFrom(tpe)
      case _ => super.transform(tpe)
    }
  }
  new BagDec
}

object BagEncoder {
  def apply(encc: transformers.ProgramTransformer)
           (ev: DeterministicEvaluator { val program: encc.sourceProgram.type }):
           BagEncoder { val sourceProgram: encc.targetProgram.type } =
    new BagEncoder(encc)(encc.targetProgram)(ReverseEvaluator(encc)(ev))(new BagTheory[encc.targetProgram.trees.type](encc.targetProgram.trees))
      .asInstanceOf
}
