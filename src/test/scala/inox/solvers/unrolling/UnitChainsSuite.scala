/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import org.scalatest.funsuite.AnyFunSuite

/** The unit propagation that [[RuleChecker]] checks the facts of the rules with (`Chained`): it
  * finds the chains of the clauses, and no chain where one is broken. */
class UnitChainsSuite extends AnyFunSuite {
  import inox.trees._

  private def shape(e: Expr): Shape[Expr] = e match {
    case Not(x) => Shape.Not(x)
    case And(es) => Shape.And(es)
    case Or(es) => Shape.Or(es)
    case Implies(a, b) => Shape.Implies(a, b)
    case Equals(a, b) => Shape.Equals(a, b)
    case IfExpr(c, a, b) => Shape.Ite(c, a, b)
    case BooleanLiteral(b) => Shape.Literal(b)
    case _ => Shape.Atom
  }

  private def bool(name: String): Variable = Variable.fresh(name, BooleanType())
  private val Seq(b, g, c, d, rest, fails, x) = Seq("b", "g", "c", "d", "rest", "fails", "x").map(bool)
  private val i = Variable.fresh("i", IntegerType())

  /** Whether the fact `(=> premise conclusion)` is chained. */
  private def chained(ch: UnitChains[Expr], premise: Expr, conclusion: Expr): Boolean =
    ch.clashes(Seq(premise -> true, conclusion -> false))

  test("A later Enables rule along a chain of steps") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Implies(b, g))         // Enables b g
    ch.add(Equals(c, And(g, d)))  // Define c (and g d)
    ch.add(d)                     // Root d
    assert(chained(ch, b, c))
    assert(!chained(ch, g, b))
  }

  test("A broken chain is not chained") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Implies(b, g))
    ch.add(Equals(c, And(g, d)))  // `d` is never true
    assert(!chained(ch, b, c))
  }

  test("Typed, Holds and Congruence of quantifiers that hold") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Implies(b, c))
    assert(chained(ch, b, Equals(c, BooleanLiteral(true))))
    assert(!chained(ch, g, Equals(c, BooleanLiteral(true))))
    assert(chained(ch, g, BooleanLiteral(true)))
    assert(chained(ch, And(b, g), Equals(BooleanLiteral(true), BooleanLiteral(true))))
    // two symbols are equal only where unit propagation gives them the same value
    assert(!chained(ch, b, Equals(c, d)))
    ch.add(Implies(b, d))
    assert(chained(ch, b, Equals(c, d)))
  }

  test("Unreachable along a path of a failure, and Dispatched") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Not(Or(x, And(g, c))))          // the query doesn't fail
    ch.add(Equals(fails, c))               // Define fails c
    ch.add(Implies(b, g))
    assert(chained(ch, b, Not(fails)))
    assert(!chained(ch, d, Not(fails)))
    ch.add(Implies(d, rest))               // Enables d rest
    assert(chained(ch, Not(rest), Not(d)))
    assert(!chained(ch, Not(rest), Not(b)))
  }

  test("Terms of other types are atoms") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Implies(b, Equals(i, IntegerLiteral(1))))
    assert(chained(ch, b, Equals(i, IntegerLiteral(1))))
    assert(!chained(ch, b, Equals(i, IntegerLiteral(2))))
  }

  test("What the clauses give is undone on pop") {
    val ch = new UnitChains[Expr](shape)
    ch.add(Implies(b, g))
    ch.push()
    ch.add(Implies(g, c))
    assert(chained(ch, b, c))
    ch.pop()
    assert(!chained(ch, b, c))
    assert(chained(ch, b, g))
    ch.push()
    ch.add(Not(g))
    ch.add(g)                              // the clauses clash: everything is chained
    assert(chained(ch, d, x))
    ch.pop()
    assert(!chained(ch, d, x))
  }
}
