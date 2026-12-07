/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import Feature._

/** Bitwise operations on the bit-vectors that functions return.
  *
  * Princess functions are declared without sorts, so the results of their applications must be cast to bit-vectors
  * before bitwise operations, whether the bit-vectors are signed or unsigned.
  */
class BitVectorCallSuite extends SolverTestSuite {
  import inox.trees.{given, _}
  import inox.trees.dsl.{given, _}
  import SolverResponses.{given, _}

  private val u32 = BVType(false, 32)
  private val i32 = BVType(true, 32)

  // def idU(x: UInt): UInt = x
  private val idUID = FreshIdentifier("idU")
  private val idU = mkFunDef(idUID)() { _ => (Seq("x" :: u32), u32, { case Seq(x) => x }) }

  // def idI(x: Int): Int = x
  private val idIID = FreshIdentifier("idI")
  private val idI = mkFunDef(idIID)() { _ => (Seq("x" :: i32), i32, { case Seq(x) => x }) }

  override protected def symbols: Symbols = NoSymbols.withFunctions(Seq(idU, idI))
  given Symbols = symbols

  test("bitwise and of an unsigned bit-vector that a function returns", BitVectors) { ctx =>
    val s = solver(ctx)
    val x = Variable.fresh("x", u32)
    val one = BVLiteral(false, 1, 32)
    val res = s.solveSAT(Not(BVAnd(FunctionInvocation(idUID, Seq(), Seq(x)), one) === BVAnd(x, one)))
    assert(res.isUNSAT, s"expected UNSAT, got $res")
  }

  test("bitwise and of a signed bit-vector that a function returns", BitVectors) { ctx =>
    val s = solver(ctx)
    val x = Variable.fresh("x", i32)
    val one = BVLiteral(true, 1, 32)
    val res = s.solveSAT(Not(BVAnd(FunctionInvocation(idIID, Seq(), Seq(x)), one) === BVAnd(x, one)))
    assert(res.isUNSAT, s"expected UNSAT, got $res")
  }

  test("shift of an unsigned bit-vector that a function returns", BitVectors) { ctx =>
    val s = solver(ctx)
    val x = Variable.fresh("x", u32)
    val k = BVLiteral(false, 3, 32)
    val res = s.solveSAT(Not(BVLShiftRight(FunctionInvocation(idUID, Seq(), Seq(x)), k) === BVLShiftRight(x, k)))
    assert(res.isUNSAT, s"expected UNSAT, got $res")
  }
}
