/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import Feature._
import SolverResponses._
import unrolling.optUnrollEvaluation

/** Checks `optUnrollEvaluation` defaults, behavior when enabled, and lazy model safety across push/pop. */
class UnrollEvaluationSuite extends SolverTestSuite {
  import inox.trees.{given, _}
  import inox.trees.dsl.{given, _}

  val countdownID = FreshIdentifier("countdown")
  val countdown = mkFunDef(countdownID)() { _ => (
    Seq("n" :: IntegerType()), IntegerType(), { case Seq(n) =>
      if_ (n <= E(BigInt(0))) { E(BigInt(0)) } else_ { E(countdownID)(n - E(BigInt(1))) }
    })
  }

  // An ADT whose invariant requires a solver to synthesize a simplest value.
  val boxID = FreshIdentifier("Box")
  val boxConsID = FreshIdentifier("Box")
  val boxX = FreshIdentifier("x")
  val boxInvID = FreshIdentifier("boxInv")
  val boxInv = mkFunDef(boxInvID)() { _ => (
    Seq("b" :: T(boxID)()), BooleanType(), { case Seq(b) => b.getField(boxX) > E(BigInt(0)) })
  }
  val boxSort = mkSort(boxID, HasADTInvariant(boxInvID))() { _ =>
    Seq((boxConsID, Seq(ValDef(boxX, IntegerType()))))
  }

  // A plain ADT introduced inside a pushed scope to test lazy model materialization before pop().
  val pairID = FreshIdentifier("Pair")
  val pairConsID = FreshIdentifier("Pair")
  val pairA = FreshIdentifier("a")
  val pairB = FreshIdentifier("b")
  val pairSort = mkSort(pairID)() { _ =>
    Seq((pairConsID, Seq(ValDef(pairA, IntegerType()), ValDef(pairB, IntegerType()))))
  }

  override protected def symbols: Symbols = NoSymbols
    .withFunctions(Seq(countdown, boxInv))
    .withSorts(Seq(boxSort, pairSort))

  override protected def options: Seq[OptionValue[?]] = Seq(optUnrollEvaluation(true))

  test("optUnrollEvaluation defaults to true") { _ =>
    assert(optUnrollEvaluation.default)
  }

  test("SAT query with recursive function works with unroll-evaluation", Integers) { ctx =>
    val n = Variable.fresh("n", IntegerType())
    val query = and(n >= E(BigInt(5)), E(countdownID)(n) === E(BigInt(0)))
    assert(solver(ctx).solveSAT(query).isSAT)
  }

  test("ADT with invariant does not crash or hang under unroll-evaluation", Integers) { ctx =>
    val b = Variable.fresh("b", T(boxID)())
    val query = b.getField(boxX) >= E(BigInt(2))
    assert(solver(ctx).solveSAT(query).isSAT)
  }

  test("Lazy model extracted before pop stays readable after pop", Integers, ADTs) { ctx =>
    val factory = program.getSolver(ctx)
    val s = factory.getNewSolver()
    try {
      val p = Variable.fresh("p", T(pairID)())
      val y = Variable.fresh("y", IntegerType())
      s.assertCnstr(y === E(BigInt(7)))
      s.push()
      s.assertCnstr(p === ADT(pairConsID, Seq(), Seq(E(BigInt(3)), y)))
      val model = s.check(Model) match {
        case SatWithModel(m) => m
        case other => fail(s"Expected SatWithModel, got $other")
      }
      // Pop the scope where Pair was declared before reading `p` from the model.
      s.pop()
      assert(model.vars.get(p.toVal) == Some(ADT(pairConsID, Seq(), Seq(IntegerLiteral(3), IntegerLiteral(7)))))
      assert(model.vars.get(y.toVal) == Some(IntegerLiteral(7)))
    } finally factory.reclaim(s)
  }
}
