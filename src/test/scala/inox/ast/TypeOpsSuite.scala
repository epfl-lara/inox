/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package ast

import org.scalatest.funsuite.AnyFunSuite

class TypeOpsSuite extends AnyFunSuite {
  import inox.trees.{given, _}
  import dsl._

  val boxID = FreshIdentifier("Box")
  val boxConsID = FreshIdentifier("BoxCons")
  val box = mkSort(boxID)("A") { case Seq(a) => Seq((boxConsID, Seq(ValDef(FreshIdentifier("v"), a)))) }

  val symbols = NoSymbols.withSorts(Seq(box))
  given Symbols = symbols
  import symbols._

  val T = TypeParameter.fresh("T")
  val U = TypeParameter.fresh("U")
  def Box(t: Type) = ADTType(boxID, Seq(t))

  def positive(name: String) = {
    val vd = ValDef.fresh(name, IntegerType())
    RefinementType(vd, vd.toVariable > E(BigInt(0)))
  }
  def even(name: String) = {
    val vd = ValDef.fresh(name, IntegerType())
    RefinementType(vd, Equals(Modulo(vd.toVariable, E(BigInt(2))), E(BigInt(0))))
  }

  test("Dependent types are equal up to the names of their binders only") {
    def refined(pred: Variable => Expr) = { val r = ValDef.fresh("r", IntegerType()); RefinementType(r, pred(r.toVariable)) }
    def pi(to: Variable => Type) = { val a = ValDef.fresh("a", IntegerType()); PiType(Seq(a), to(a.toVariable)) }
    assert(refined(r => Equals(r, IntegerLiteral(0))) == refined(r => Equals(r, IntegerLiteral(0))))
    assert(pi(a => refined(r => Equals(r, a))) == pi(a => refined(r => Equals(r, a))))
    // the binders are renamed apart from every free variable, including those whose identifiers
    // were the first ones created
    for (globalId <- 0 to 3) {
      val y = Variable(FreshIdentifier.restore("y", globalId, globalId), IntegerType(), Seq())
      assert(refined(r => Equals(r, y)) != refined(r => Equals(r, r)))
      assert(pi(_ => refined(r => Equals(r, y))) != pi(a => refined(r => Equals(r, a))))
    }
    // free variables named by `SymbolOps.getId`, as in the bodies of normalized lambdas, aren't
    // captured either
    for (index <- 0 to 3) {
      val x = Variable(SymbolOps.getId(index), IntegerType(), Seq())
      assert(refined(r => Equals(r, x)) != refined(r => Equals(r, r)))
      assert(refined(r => Equals(r, x)) == refined(r => Equals(r, x)))
      assert(pi(_ => refined(r => Equals(r, x))) != pi(a => refined(r => Equals(r, a))))
    }
  }

  test("Bounds of unrelated and equal types") {
    assert(leastUpperBound(IntegerType(), IntegerType()) == IntegerType())
    assert(leastUpperBound(IntegerType(), BooleanType()) == Untyped)
    assert(leastUpperBound(Seq()) == Untyped)
    assert(greatestLowerBound(Seq(IntegerType(), IntegerType(), IntegerType())) == IntegerType())
    assert(leastUpperBound(Box(IntegerType()), Box(BooleanType())) == Untyped)
    assert(leastUpperBound(SetType(IntegerType()), SetType(IntegerType())) == SetType(IntegerType()))
    assert(leastUpperBound(BagType(IntegerType()), BagType(BooleanType())) == Untyped)
  }

  test("Bounds of refinement types") {
    val p = positive("p")
    assert(leastUpperBound(p, IntegerType()) == IntegerType())
    assert(leastUpperBound(IntegerType(), p) == IntegerType())
    assert(greatestLowerBound(p, IntegerType()) == p)
    assert(greatestLowerBound(IntegerType(), p) == p)

    // the predicate of the second refinement must be expressed over the binder of the first
    val e = even("e")
    for ((lower, join) <- Seq(true -> ((a: Expr, b: Expr) => And(a, b)), false -> ((a: Expr, b: Expr) => Or(a, b)))) {
      val bound = if (lower) greatestLowerBound(p, e) else leastUpperBound(p, e)
      val RefinementType(vd, pred) = bound: @unchecked
      assert(vd.getType == IntegerType())
      assert(exprOps.variablesOf(pred) == Set(vd.toVariable), s"free variables in $bound")
      assert(pred == join(p.prop, exprOps.replaceFromSymbols(Map(e.vd -> vd.toVariable), e.prop)))
    }
  }

  test("Bounds are contravariant in function and map domains") {
    val p = positive("p")
    assert(leastUpperBound(FunctionType(Seq(p), IntegerType()), FunctionType(Seq(IntegerType()), p)) ==
      FunctionType(Seq(p), IntegerType()))
    assert(greatestLowerBound(MapType(p, IntegerType()), MapType(IntegerType(), p)) ==
      MapType(IntegerType(), p))
    assert(leastUpperBound(FunctionType(Seq(IntegerType()), IntegerType()), FunctionType(Seq(), IntegerType())) == Untyped)
  }

  test("isSubtypeOf ignores refinements") {
    assert(isSubtypeOf(positive("p"), IntegerType()))
    assert(isSubtypeOf(IntegerType(), positive("p")))
    // an ill-typed type is neither a subtype nor a supertype
    assert(!isSubtypeOf(Untyped, BooleanType()))
    assert(!isSubtypeOf(BooleanType(), Untyped))
    assert(!isSubtypeOf(Untyped, Untyped))
    assert(!isSubtypeOf(IntegerType(), BooleanType()))
    typeCheck(E(BigInt(1)), BooleanType(), IntegerType())
    intercept[TypeErrorException](typeCheck(E(BigInt(1)), BooleanType()))
    // an ill-typed operand makes the expression ill-typed
    val illTyped = Plus(E(BigInt(1)), E(true))
    assert(illTyped.getType == Untyped)
    assert(Let("x" :: IntegerType(), illTyped, E(BigInt(0))).getType == Untyped)
    intercept[TypeErrorException](typeCheck(illTyped, IntegerType()))
  }

  test("instantiation") {
    assert(instantiation(T, IntegerType()) == Some(Map(T -> IntegerType())))
    assert(instantiation(Box(T), Box(IntegerType())) == Some(Map(T -> IntegerType())))
    assert(instantiation(TupleType(Seq(T, U, T)), TupleType(Seq(IntegerType(), BooleanType(), IntegerType()))) ==
      Some(Map(T -> IntegerType(), U -> BooleanType())))
    assert(instantiation(TupleType(Seq(T, T)), TupleType(Seq(IntegerType(), BooleanType()))) == None)
    assert(instantiation(MapType(T, U), MapType(IntegerType(), Box(BooleanType()))) ==
      Some(Map(T -> IntegerType(), U -> Box(BooleanType()))))
    assert(instantiation(Box(T), IntegerType()) == None)
    assert(instantiation(T, Untyped) == None)
    assert(instantiation(ADTType(FreshIdentifier("Unknown"), Seq()), IntegerType()) == None)
  }

  test("instantiation into dependent types") {
    // Refinements of the target are matched through their base type
    assert(instantiation(Box(T), {
      val vd = ValDef.fresh("b", Box(IntegerType()))
      RefinementType(vd, Equals(vd.toVariable, vd.toVariable))
    }) == Some(Map(T -> IntegerType())))
    assert(instantiation(Box(T), positive("x")) == None)

    // A type parameter is still instantiated with the refinement type itself
    assert(instantiation(T, positive("x")) == Some(Map(T -> positive("x"))))

    // Refinements of the source don't constrain the instantiation
    val tvd = ValDef.fresh("t", T)
    assert(instantiation(RefinementType(tvd, Equals(tvd.toVariable, tvd.toVariable)), IntegerType()) ==
      Some(Map(T -> IntegerType())))

    // The components of sigma and pi types that depend on their variables are erased
    val x = ValDef.fresh("x", IntegerType())
    val y = ValDef.fresh("y", IntegerType())
    val above = RefinementType(y, GreaterThan(y.toVariable, x.toVariable))
    assert(instantiation(TupleType(Seq(T, U)), SigmaType(Seq(x), above)) ==
      Some(Map(T -> IntegerType(), U -> IntegerType())))
    assert(instantiation(FunctionType(Seq(T), U), PiType(Seq(x), above)) ==
      Some(Map(T -> IntegerType(), U -> IntegerType())))
    assert(instantiation(TupleType(Seq(T, U)), SigmaType(Seq(x), positive("z"))) ==
      Some(Map(T -> IntegerType(), U -> positive("z"))))
    assert(instantiation(FunctionType(Seq(T, U), U), PiType(Seq(x), above)) == None)
  }

  test("typeCardinality") {
    assert(typeCardinality(UnitType()) == Some(1))
    assert(typeCardinality(Box(BooleanType())) == Some(2))
    assert(typeCardinality(Box(IntegerType())) == None)
    assert(typeCardinality(FunctionType(Seq(BooleanType()), Untyped)) == Some(0))
    assert(typeCardinality(BagType(Untyped)) == Some(1))
    assert(typeCardinality(BVType(false, 1)) == Some(2))
    assert(typeCardinality(Int8Type()) == Some(256))
    assert(typeCardinality(Int32Type()) == None)
    assert(boundedTypeCardinality(Int32Type(), 10) == Some(BigInt(10)))
    assert(typeCardinality(CharType()) == Some(65536))
    assert(typeCardinality(RoundingMode) == Some(5))
    assert(typeCardinality(FPType(5, 11)) == Some(63491))
    assert(typeCardinality(FPType(8, 24)) == None)
    assert(boundedTypeCardinality(FPType(8, 24), 10) == Some(BigInt(10)))
    // cardinalities that don't fit in an Int are unknown
    val big = TupleType(Seq.fill(40)(BooleanType()))
    assert(typeCardinality(big) == None)
    assert(typeCardinality(SetType(TupleType(Seq.fill(5)(BooleanType())))) == None)
    assert(typeCardinality(MapType(TupleType(Seq.fill(6)(BooleanType())), BooleanType())) == None)
    // flags controlling refinements and function types
    val b = ValDef.fresh("b", BooleanType())
    val refBool = RefinementType(b, b.toVariable)
    assert(boundedTypeCardinality(refBool, 10) == None)
    assert(boundedTypeCardinality(refBool, 10, ignoreRefinements = true) == Some(BigInt(2)))
    val sig = SigmaType(Seq(b), BooleanType())
    assert(boundedTypeCardinality(sig, 10) == None)
    assert(boundedTypeCardinality(sig, 10, ignoreRefinements = true) == Some(BigInt(4)))
    assert(boundedTypeCardinality(FunctionType(Seq(), BooleanType()), 10) == Some(BigInt(2)))
    assert(boundedTypeCardinality(FunctionType(Seq(), BooleanType()), 10, countFunctions = false) == None)
    // quotient sorts and non-uniformly recursive ADTs are not counted
    val quotID = FreshIdentifier("Quot")
    val quotConsID = FreshIdentifier("QuotCons")
    val quotSort = mkSort(quotID, IsQuotient(FreshIdentifier("eq")))() { _ =>
      Seq((quotConsID, Seq(ValDef.fresh("v", BooleanType()))))
    }
    val sID = FreshIdentifier("S")
    val (nilS, consS) = (FreshIdentifier("NilS"), FreshIdentifier("ConsS"))
    val sSort = mkSort(sID)("T") { _ =>
      Seq((nilS, Seq()), (consS, Seq(ValDef.fresh("x", ADTType(sID, Seq(Int32Type()))))))
    }
    val extraSymbols = symbols.withSorts(Seq(quotSort, sSort))
    assert(extraSymbols.typeCardinality(ADTType(quotID, Seq())) == None)
    assert(extraSymbols.typeCardinality(ADTType(sID, Seq(BooleanType()))) == None)
  }

  test("typeDependencies") {
    val deps = typeDependencies(TupleType(Seq(Box(IntegerType()), SetType(BooleanType()))))
    assert(deps(TupleType(Seq(Box(IntegerType()), SetType(BooleanType())))) == Set(Box(IntegerType()), SetType(BooleanType())))
    assert(deps(Box(IntegerType())) == Set(IntegerType()))
    assert(deps(SetType(BooleanType())) == Set(BooleanType()))
    assert(deps(IntegerType()) == Set())
  }
}
