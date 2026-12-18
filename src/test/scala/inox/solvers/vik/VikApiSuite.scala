/* Copyright 2009-2026 EPFL, Lausanne */

package inox.solvers.vik

import inox.{Model as _, *}
import inox.given
import inox.collections.*
import inox.solvers.*
import inox.solvers.SolverResponses.*
import org.scalatest.funsuite.AnyFunSuite

class VikApiSuite extends AnyFunSuite {
  import inox.trees.*

  private val p = InoxProgram(NoSymbols)
  private given Symbols = p.symbols
  private given p.Semantics = p.getSemantics
  private val ctx = TestContext(Options(Seq(smtlib.optVikRlimit(32))))

  private class Underlying(override val program: p.type) extends VikSolver(program, ctx)

  private def withSolver(body: Underlying => Unit): Unit = {
    assume(NativeImageFlags.WITH_VIK)
    val solver = new Underlying(p)
    try body(solver) finally solver.free()
  }

  test("Vik reuses translated subtrees and restores its cache on pop") {
    withSolver { s =>
      val x = Variable.fresh("x", Int32Type())
      val wrap = Plus(x, Int32Literal(1))
      s.assertCnstr(Equals(wrap, Int32Literal(0)))
      assert(s.check(Simple) == Sat)
      val before = s.cachedTerms
      assert(s.check(Simple) == Sat)
      assert(s.cachedTerms == before)

      s.push()
      s.assertCnstr(Equals(wrap, Int32Literal(2)))
      assert(s.cachedTerms == before + 2)
      assert(s.check(Simple) == Unsat)
      s.pop()
      assert(s.cachedTerms == before)
      assert(s.check(Simple) == Sat)

      s.reset()
      assert(s.cachedTerms == 0)
      s.assertCnstr(Equals(wrap, Int32Literal(2)))
      assert(s.check(Simple) == Sat)
    }
  }

  test("Vik rolls back declarations and lowering definitions with their scopes") {
    withSolver { s =>
      val r = Variable.fresh("r", RealType())
      val x = Variable.fresh("x", Int8Type())
      val bv = Equals(Plus(x, Int8Literal(1.toByte)), Int8Literal(0.toByte))
      val rational = Equals(r, FractionLiteral(1, 3))
      for (_ <- 1 to 2) {
        s.push()
        s.assertCnstr(And(bv, rational))
        s.check(Model) match {
          case SatWithModel(m) =>
            assert(m.vars(x.toVal) == Int8Literal((-1).toByte))
            assert(m.vars(r.toVal) == FractionLiteral(1, 3))
          case result => fail(s"Expected a model, got $result")
        }
        s.push()
        s.assertCnstr(Not(rational))
        assert(s.check(Simple) == Unsat)
        s.pop()
        s.pop()

        s.push()
        s.assertCnstr(And(Not(bv), Not(rational)))
        assert(s.check(Simple) == Sat)
        s.pop()
      }
    }
  }

  test("Vik caches shared expressions separately under different let bindings") {
    withSolver { s =>
      val x = ValDef.fresh("x", IntegerType())
      val shared = Plus(x.toVariable, IntegerLiteral(1))
      val shadowed = Let(x, IntegerLiteral(1), Let(x, shared, shared))
      val other = Let(x, IntegerLiteral(3), shared)
      s.assertCnstr(Equals(shadowed, IntegerLiteral(3)))
      s.assertCnstr(Equals(other, IntegerLiteral(4)))
      assert(s.check(Simple) == Sat)
      s.assertCnstr(Not(Equals(x.toVariable, IntegerLiteral(3))))
      assert(s.check(Simple) == Sat)
    }
  }

  test("Vik returns a core of signed assumptions and removes their assertions") {
    withSolver { s =>
      val p = Variable.fresh("p", BooleanType())
      val q = Variable.fresh("q", BooleanType())
      s.assertCnstr(Implies(p, q))
      val conflict = OrderedSet[Expr](p, Not(q))
      assert(s.checkAssumptions(UnsatAssumptions)(conflict) == UnsatWithAssumptions(conflict))
      s.checkAssumptions(Model)(OrderedSet(p)) match {
        case SatWithModel(m) => assert(m.vars(q.toVal) == BooleanLiteral(true))
        case result => fail(s"Expected a model, got $result")
      }
      assert(s.checkAssumptions(Simple)(OrderedSet(Not(q))) == Sat)
      assert(s.check(Simple) == Sat)
    }
  }

  test("Vik remembers an interrupt and can solve after reset") {
    withSolver { s =>
      val x = Variable.fresh("x", IntegerType())
      val constraint = Equals(x, IntegerLiteral(2))
      s.assertCnstr(constraint)
      s.interrupt()
      assert(s.check(Simple) == Unknown)
      assert(s.resourceUsage.perCheck.isEmpty)
      assert(!s.resourceLimitReached)
      s.reset()
      s.assertCnstr(constraint)
      assert(s.check(Simple) == Sat)
    }
  }

  test("Vik recovers after popping a scope rejected partway through lowering") {
    withSolver { s =>
      val r = Variable.fresh("r", RealType())
      val x = Variable.fresh("x", IntegerType())
      val rational = Equals(r, FractionLiteral(1, 3))

      s.assertCnstr(Equals(x, IntegerLiteral(2)))
      assert(s.check(Simple) == Sat)
      s.push()
      // Lowering the rational can create a definition before rejecting the nonlinear product.
      s.assertCnstr(And(rational, Equals(Times(x, x), IntegerLiteral(4))))
      intercept[Unsupported](s.check(Simple))
      s.pop()

      s.assertCnstr(rational)
      s.check(Model) match {
        case SatWithModel(m) =>
          assert(m.vars(r.toVal) == FractionLiteral(1, 3))
          assert(m.vars(x.toVal) == IntegerLiteral(2))
        case result => fail(s"Expected a model, got $result")
      }
    }
  }
}
