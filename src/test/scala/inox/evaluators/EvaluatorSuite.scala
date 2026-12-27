/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package evaluators

import org.scalatest.funsuite.AnyFunSuite

class EvaluatorSuite extends AnyFunSuite {
  import inox.trees.{*, given}
  import inox.trees.dsl.mkSort

  val ctx = TestContext.empty
  val program = InoxProgram(NoSymbols)
  def evaluator(ctx: Context): DeterministicEvaluator { val program: InoxProgram } = {
    RecursiveEvaluator(program, ctx)
  }

  test("Literals") {
    val e = evaluator(ctx)

    eval(e, BooleanLiteral(true))   === BooleanLiteral(true)
    eval(e, BooleanLiteral(false))  === BooleanLiteral(false)
    eval(e, Int8Literal(-1))        === Int8Literal(-1)
    eval(e, Int8Literal(-128))      === Int8Literal(-128)
    eval(e, Int8Literal(0))         === Int8Literal(0)
    eval(e, Int8Literal(58))        === Int8Literal(58)
    eval(e, Int16Literal(58))       === Int16Literal(58)
    eval(e, Int16Literal(-1))       === Int16Literal(-1)
    eval(e, Int16Literal(0))        === Int16Literal(0)
    eval(e, Int32Literal(-1))       === Int32Literal(-1)
    eval(e, Int32Literal(0))        === Int32Literal(0)
    eval(e, Int32Literal(42))       === Int32Literal(42)
    eval(e, Int64Literal(58))       === Int64Literal(58)
    eval(e, Int64Literal(-1))       === Int64Literal(-1)
    eval(e, Int64Literal(4294967296L)) === Int64Literal(4294967296L)
    eval(e, BVLiteral(true, 0, 13))       === BVLiteral(true, 0, 13)
    eval(e, BVLiteral(true, 261, 13))     === BVLiteral(true, 261, 13)
    eval(e, BVLiteral(true, -1, 33))      === BVLiteral(true, -1, 33)
    eval(e, BVLiteral(true, 4294967296L, 33)) === BVLiteral(true, 4294967296L, 33) // 2^32 fits in 33 bits!
    eval(e, BVLiteral(false, 0, 13))       === BVLiteral(false, 0, 13)
    eval(e, BVLiteral(false, 261, 13))     === BVLiteral(false, 261, 13)
    eval(e, BVLiteral(false, 4294967296L, 33)) === BVLiteral(false, 4294967296L, 33) // 2^32 fits in 33 bits!
    eval(e, UnitLiteral())          === UnitLiteral()
    eval(e, IntegerLiteral(0))      === IntegerLiteral(0)
    eval(e, IntegerLiteral(42))     === IntegerLiteral(42)
    eval(e, IntegerLiteral(1099511627776L)) === IntegerLiteral(1099511627776L) // 2^40
    eval(e, FractionLiteral(0, 1))  === FractionLiteral(0, 1)
    eval(e, FractionLiteral(42 ,1)) === FractionLiteral(42, 1)
    eval(e, FractionLiteral(26, 3)) === FractionLiteral(26, 3)
  }

  test("BitVector Arithmetic") {
    val e = evaluator(ctx)

    eval(e, Plus(Int8Literal(3), Int8Literal(5)))             === Int8Literal(8)
    eval(e, Plus(Int8Literal(-127), Int8Literal(-1)))         === Int8Literal(-128)
    eval(e, Plus(Int8Literal(Byte.MaxValue), Int8Literal(1))) === Int8Literal(Byte.MinValue)
    eval(e, Times(Int8Literal(3), Int8Literal(3)))            === Int8Literal(9)

    eval(e, Plus(Int32Literal(3), Int32Literal(5)))             === Int32Literal(8)
    eval(e, Plus(Int32Literal(0), Int32Literal(5)))             === Int32Literal(5)
    eval(e, Plus(Int32Literal(1), Int32Literal(-2)))            === Int32Literal(-1)
    eval(e, Plus(Int32Literal(Int.MaxValue), Int32Literal(1)))  === Int32Literal(Int.MinValue)
    eval(e, Times(Int32Literal(3), Int32Literal(3)))            === Int32Literal(9)

    eval(e, Plus(BVLiteral(true, 3, 13), BVLiteral(true, 5, 13)))               === BVLiteral(true, 8, 13)
    eval(e, Plus(BVLiteral(true, 3, 16), BVLiteral(true, 5, 16)))               === BVLiteral(true, 8, 16)
    eval(e, Plus(BVLiteral(true, Short.MaxValue, 16), BVLiteral(true, 1, 16)))  === BVLiteral(true, Short.MinValue, 16)

    eval(e, Plus(BVLiteral(false, 3, 13), BVLiteral(false, 5, 13)))               === BVLiteral(false, 8, 13)
    eval(e, Plus(BVLiteral(false, 3, 16), BVLiteral(false, 5, 16)))               === BVLiteral(false, 8, 16)
    eval(e, Plus(BVLiteral(false, Short.MaxValue, 16), BVLiteral(false, 1, 16)))  === BVLiteral(false, BigInt(Short.MaxValue) + 1, 16)

    eval(e, BVWideningCast(Int8Literal(0), Int32Type()))            === Int32Literal(0)
    eval(e, BVWideningCast(Int8Literal(1), Int32Type()))            === Int32Literal(1)
    eval(e, BVWideningCast(BVLiteral(true, 2, 3), BVType(true,4)))  === BVLiteral(true, 2, 4)
    eval(e, BVWideningCast(Int8Literal(1), BVType(true, 9)))        === BVLiteral(true, 1, 9)
    eval(e, BVWideningCast(BVLiteral(true, 1, 2), Int32Type()))     === Int32Literal(1)
    eval(e, BVWideningCast(BVLiteral(true, 1, 1), Int32Type()))     === Int32Literal(-1) // 2's complement on 1 bit
    eval(e, BVWideningCast(Int8Literal(-1), Int32Type()))           === Int32Literal(-1)
    eval(e, BVWideningCast(Int8Literal(-128), Int32Type()))         === Int32Literal(-128)

    eval(e, Plus(Int32Literal(1), BVWideningCast(Int8Literal(1), Int32Type()))) === Int32Literal(2)

    val b: Byte = 1
    eval(e, Plus(
              BVWideningCast(Int32Literal(Int.MaxValue), Int64Type()),
              BVWideningCast(Int8Literal(1), Int64Type())
            )) === Int64Literal(Int.MaxValue + b.toLong)
    eval(e, Plus(
              BVWideningCast(Int32Literal(Int.MaxValue), Int64Type()),
              BVWideningCast(Int8Literal(1), Int64Type())
            )) !== Int64Literal(Int.MaxValue + b.toInt) // mind the `toInt` instead of `toLong`

    eval(e, BVNarrowingCast(Int8Literal(1), BVType(true, 7)))       === BVLiteral(true, 1, 7)
    eval(e, BVNarrowingCast(Int32Literal(1), Int8Type()))           === Int8Literal(1)
    eval(e, BVNarrowingCast(BVLiteral(true,1, 33), Int32Type()))    === Int32Literal(1)
    eval(e, BVNarrowingCast(Int32Literal(-1), Int8Type()))          === Int8Literal(-1)
    eval(e, BVNarrowingCast(Int32Literal(-128), Int8Type()))        === Int8Literal(-128)
    eval(e, BVNarrowingCast(Int32Literal(-129), Int8Type()))        === Int8Literal(127)
    eval(e, BVNarrowingCast(Int32Literal(128), Int8Type()))         === Int8Literal(-128)
  }

  test("BitVector/Integer Conversions") {
    val e = evaluator(ctx)

    eval(e, BVToInt(BVLiteral(false, 42, 8))) === IntegerLiteral(42)
    eval(e, BVToInt(BVLiteral(false, 255, 8))) === IntegerLiteral(255)
    eval(e, BVToInt(Int8Literal(-1)))          === IntegerLiteral(-1)
    eval(e, BVToInt(Int8Literal(Byte.MinValue))) === IntegerLiteral(Byte.MinValue)
    eval(e, BVToInt(BVUnsignedToSigned(BVLiteral(false, 255, 8)))) === IntegerLiteral(-1)
    eval(e, BVToInt(BVSignedToUnsigned(Int8Literal(-1)))) === IntegerLiteral(255)

    eval(e, IntToBV(8, true, IntegerLiteral(42)))   === Int8Literal(42)
    eval(e, IntToBV(8, true, IntegerLiteral(-1)))   === Int8Literal(-1)
    eval(e, IntToBV(8, true, IntegerLiteral(255)))  === Int8Literal(-1)
    eval(e, IntToBV(8, true, IntegerLiteral(-214))) === Int8Literal(42)
    eval(e, IntToBV(8, false, IntegerLiteral(-1)))  === BVLiteral(false, 255, 8)
    eval(e, IntToBV(8, false, IntegerLiteral(810))) === BVLiteral(false, 42, 8)
  }

  test("eval bitwise operations") {
    val e = evaluator(ctx)

    eval(e, BVAnd(Int8Literal(3), Int8Literal(1)))          === Int8Literal(1)
    eval(e, BVOr(Int8Literal(5), Int8Literal(3)))           === Int8Literal(7)
    eval(e, BVXor(Int8Literal(3), Int8Literal(1)))          === Int8Literal(2)
    eval(e, BVNot(Int8Literal(1)))                          === Int8Literal(-2)
    eval(e, BVShiftLeft(Int8Literal(3), Int8Literal(1)))    === Int8Literal(6)
    eval(e, BVAShiftRight(Int8Literal(8), Int8Literal(1)))  === Int8Literal(4)

    eval(e, BVAnd(Int32Literal(3), Int32Literal(1))) === Int32Literal(1)
    eval(e, BVAnd(Int32Literal(3), Int32Literal(3))) === Int32Literal(3)
    eval(e, BVAnd(Int32Literal(5), Int32Literal(3))) === Int32Literal(1)
    eval(e, BVAnd(Int32Literal(5), Int32Literal(4))) === Int32Literal(4)
    eval(e, BVAnd(Int32Literal(5), Int32Literal(2))) === Int32Literal(0)

    eval(e, BVOr(Int32Literal(3), Int32Literal(1))) === Int32Literal(3)
    eval(e, BVOr(Int32Literal(3), Int32Literal(3))) === Int32Literal(3)
    eval(e, BVOr(Int32Literal(5), Int32Literal(3))) === Int32Literal(7)
    eval(e, BVOr(Int32Literal(5), Int32Literal(4))) === Int32Literal(5)
    eval(e, BVOr(Int32Literal(5), Int32Literal(2))) === Int32Literal(7)

    eval(e, BVXor(Int32Literal(3), Int32Literal(1))) === Int32Literal(2)
    eval(e, BVXor(Int32Literal(3), Int32Literal(3))) === Int32Literal(0)

    eval(e, BVNot(Int32Literal(1))) === Int32Literal(-2)

    eval(e, BVShiftLeft(Int32Literal(3), Int32Literal(1))) === Int32Literal(6)
    eval(e, BVShiftLeft(Int32Literal(4), Int32Literal(2))) === Int32Literal(16)

    eval(e, BVLShiftRight(Int32Literal(8), Int32Literal(1))) === Int32Literal(4)
    eval(e, BVAShiftRight(Int32Literal(8), Int32Literal(1))) === Int32Literal(4)

    eval(e, BVNarrowingCast(
              BVAnd(BVWideningCast(Int8Literal(1), Int32Type()),
                    BVWideningCast(Int8Literal(2), Int32Type())),
              Int8Type())
    ) === Int8Literal(0)

    def bvl(x: BigInt) = BVLiteral(true, x, 11)
    eval(e, BVAnd(bvl(3), bvl(1)))          === bvl(1)
    eval(e, BVOr(bvl(5), bvl(3)))           === bvl(7)
    eval(e, BVXor(bvl(3), bvl(1)))          === bvl(2)
    eval(e, BVNot(bvl(1)))                  === bvl(-2)
    eval(e, BVShiftLeft(bvl(3), bvl(1)))    === bvl(6)
    eval(e, BVAShiftRight(bvl(8), bvl(1)))  === bvl(4)

    def ubvl(x: BigInt) = BVLiteral(false, x, 11)
    eval(e, BVAnd(ubvl(3), ubvl(1)))          === ubvl(1)
    eval(e, BVOr(ubvl(5), ubvl(3)))           === ubvl(7)
    eval(e, BVXor(ubvl(3), ubvl(1)))          === ubvl(2)
    eval(e, BVNot(ubvl(1)))                   === ubvl(2046)
    eval(e, BVShiftLeft(ubvl(3), ubvl(1)))    === ubvl(6)
    eval(e, BVAShiftRight(ubvl(8), ubvl(1)))  === ubvl(4)
  }

  test("BitVector shifts") {
    val e = evaluator(ctx)

    // In-range amounts
    eval(e, BVShiftLeft(Int32Literal(1), Int32Literal(31)))               === Int32Literal(Int.MinValue)
    eval(e, BVAShiftRight(Int32Literal(Int.MinValue), Int32Literal(1)))   === Int32Literal(-1073741824)
    eval(e, BVLShiftRight(Int32Literal(Int.MinValue), Int32Literal(1)))   === Int32Literal(1073741824)
    eval(e, BVAShiftRight(Int32Literal(Int.MinValue), Int32Literal(31)))  === Int32Literal(-1)
    eval(e, BVLShiftRight(Int32Literal(Int.MinValue), Int32Literal(31)))  === Int32Literal(1)
    eval(e, BVShiftLeft(Int64Literal(1), Int64Literal(63)))               === Int64Literal(Long.MinValue)
    eval(e, BVAShiftRight(Int64Literal(Long.MinValue), Int64Literal(63))) === Int64Literal(-1)
    eval(e, BVLShiftRight(Int64Literal(Long.MinValue), Int64Literal(63))) === Int64Literal(1)

    // The amount is read as an unsigned value: shifting by the width or more, or by a negative amount, vacates
    // all the bits, which `>>` fills with the most significant bit. The widths below are those on which all the
    // evaluators tested through this suite agree; see RecursiveEvaluatorSuite for `Int32` and `Int64`, whose
    // amount is taken modulo the width by the evaluators that follow the JVM.
    eval(e, BVShiftLeft(Int8Literal(1), Int8Literal(7)))                  === Int8Literal(Byte.MinValue)
    eval(e, BVShiftLeft(Int8Literal(1), Int8Literal(8)))                  === Int8Literal(0)
    eval(e, BVShiftLeft(Int8Literal(1), Int8Literal(9)))                  === Int8Literal(0)
    eval(e, BVShiftLeft(Int8Literal(1), Int8Literal(-1)))                 === Int8Literal(0)
    eval(e, BVShiftLeft(Int8Literal(Byte.MinValue), Int8Literal(-1)))     === Int8Literal(0)
    eval(e, BVLShiftRight(Int8Literal(Byte.MinValue), Int8Literal(8)))    === Int8Literal(0)
    eval(e, BVLShiftRight(Int8Literal(Byte.MinValue), Int8Literal(9)))    === Int8Literal(0)
    eval(e, BVLShiftRight(Int8Literal(-1), Int8Literal(-1)))              === Int8Literal(0)
    eval(e, BVAShiftRight(Int8Literal(Byte.MinValue), Int8Literal(7)))    === Int8Literal(-1)
    eval(e, BVAShiftRight(Int8Literal(Byte.MinValue), Int8Literal(8)))    === Int8Literal(-1)
    eval(e, BVAShiftRight(Int8Literal(Byte.MinValue), Int8Literal(9)))    === Int8Literal(-1)
    eval(e, BVAShiftRight(Int8Literal(Byte.MinValue), Int8Literal(-1)))   === Int8Literal(-1)
    eval(e, BVAShiftRight(Int8Literal(Byte.MaxValue), Int8Literal(8)))    === Int8Literal(0)
    eval(e, BVAShiftRight(Int8Literal(Byte.MaxValue), Int8Literal(-1)))   === Int8Literal(0)

    // Amounts beyond the Int range
    def bvl34(x: BigInt) = BVLiteral(true, x, 34)
    eval(e, BVShiftLeft(bvl34(1), bvl34(BigInt(1) << 32)))                === bvl34(0)
    eval(e, BVLShiftRight(bvl34(-1), bvl34(BigInt(1) << 32)))             === bvl34(0)
    eval(e, BVAShiftRight(bvl34(-1), bvl34(BigInt(1) << 32)))             === bvl34(-1)
    eval(e, BVAShiftRight(bvl34(1), bvl34(BigInt(1) << 32)))              === bvl34(0)

    def ubvl(x: BigInt) = BVLiteral(false, x, 11)
    eval(e, BVShiftLeft(ubvl(1), ubvl(10)))                               === ubvl(1024)
    eval(e, BVShiftLeft(ubvl(1), ubvl(11)))                               === ubvl(0)
    eval(e, BVShiftLeft(ubvl(1), ubvl(2047)))                             === ubvl(0)
    eval(e, BVLShiftRight(ubvl(2047), ubvl(10)))                          === ubvl(1)
    eval(e, BVLShiftRight(ubvl(2047), ubvl(11)))                          === ubvl(0)
    eval(e, BVLShiftRight(ubvl(2047), ubvl(2047)))                        === ubvl(0)
  }

  test("BigInt Arithmetic") {
    val e = evaluator(ctx)

    eval(e, Plus(IntegerLiteral(3), IntegerLiteral(5)))  === IntegerLiteral(8)
    eval(e, Minus(IntegerLiteral(7), IntegerLiteral(2))) === IntegerLiteral(5)
    eval(e, UMinus(IntegerLiteral(7)))                   === IntegerLiteral(-7)
    eval(e, Times(IntegerLiteral(2), IntegerLiteral(3))) === IntegerLiteral(6)
  }

  test("BigInt Division and Modulo") {
    val e = evaluator(ctx)

    // SMT-LIB's euclidean `div` and `mod`, and the remainder of the euclidean division, on the operands
    // where they agree with the JVM's semantics (see RecursiveEvaluatorSuite for the others)
    for ((x, y, q, r) <- Seq((10, 3, 3, 1), (1, -3, 0, 1), (6, -3, -2, 0))) {
      eval(e, Division(IntegerLiteral(x), IntegerLiteral(y)))  === IntegerLiteral(q)
      eval(e, Remainder(IntegerLiteral(x), IntegerLiteral(y))) === IntegerLiteral(r)
      eval(e, Modulo(IntegerLiteral(x), IntegerLiteral(y)))    === IntegerLiteral(r)
    }
  }

  test("BigInt Comparisons") {
    val e = evaluator(ctx)

    eval(e, GreaterEquals(IntegerLiteral(7), IntegerLiteral(4)))  === BooleanLiteral(true)
    eval(e, GreaterEquals(IntegerLiteral(7), IntegerLiteral(7)))  === BooleanLiteral(true)
    eval(e, GreaterEquals(IntegerLiteral(4), IntegerLiteral(7)))  === BooleanLiteral(false)

    eval(e, GreaterThan(IntegerLiteral(7), IntegerLiteral(4)))    === BooleanLiteral(true)
    eval(e, GreaterThan(IntegerLiteral(7), IntegerLiteral(7)))    === BooleanLiteral(false)
    eval(e, GreaterThan(IntegerLiteral(4), IntegerLiteral(7)))    === BooleanLiteral(false)

    eval(e, LessEquals(IntegerLiteral(7), IntegerLiteral(4)))     === BooleanLiteral(false)
    eval(e, LessEquals(IntegerLiteral(7), IntegerLiteral(7)))     === BooleanLiteral(true)
    eval(e, LessEquals(IntegerLiteral(4), IntegerLiteral(7)))     === BooleanLiteral(true)

    eval(e, LessThan(IntegerLiteral(7), IntegerLiteral(4)))       === BooleanLiteral(false)
    eval(e, LessThan(IntegerLiteral(7), IntegerLiteral(7)))       === BooleanLiteral(false)
    eval(e, LessThan(IntegerLiteral(4), IntegerLiteral(7)))       === BooleanLiteral(true)
  }

  test("BitVector Comparisons") {
    val e = evaluator(ctx)

    eval(e, GreaterEquals(Int8Literal(7), Int8Literal(4)))  === BooleanLiteral(true)
    eval(e, GreaterThan(Int8Literal(7), Int8Literal(7)))    === BooleanLiteral(false)
    eval(e, LessEquals(Int8Literal(7), Int8Literal(7)))     === BooleanLiteral(true)
    eval(e, LessThan(Int8Literal(4), Int8Literal(7)))       === BooleanLiteral(true)

    eval(e, GreaterEquals(Int16Literal(7), Int16Literal(4)))  === BooleanLiteral(true)
    eval(e, GreaterThan(Int16Literal(7), Int16Literal(7)))    === BooleanLiteral(false)
    eval(e, LessEquals(Int16Literal(7), Int16Literal(7)))     === BooleanLiteral(true)
    eval(e, LessThan(Int16Literal(4), Int16Literal(7)))       === BooleanLiteral(true)

    eval(e, GreaterEquals(Int64Literal(7), Int64Literal(4)))  === BooleanLiteral(true)
    eval(e, GreaterThan(Int64Literal(7), Int64Literal(7)))    === BooleanLiteral(false)
    eval(e, LessEquals(Int64Literal(7), Int64Literal(7)))     === BooleanLiteral(true)
    eval(e, LessThan(Int64Literal(4), Int64Literal(7)))       === BooleanLiteral(true)

    eval(e, GreaterEquals(Int32Literal(7), Int32Literal(4)))  === BooleanLiteral(true)
    eval(e, GreaterEquals(Int32Literal(7), Int32Literal(7)))  === BooleanLiteral(true)
    eval(e, GreaterEquals(Int32Literal(4), Int32Literal(7)))  === BooleanLiteral(false)

    eval(e, GreaterThan(Int32Literal(7), Int32Literal(4)))    === BooleanLiteral(true)
    eval(e, GreaterThan(Int32Literal(7), Int32Literal(7)))    === BooleanLiteral(false)
    eval(e, GreaterThan(Int32Literal(4), Int32Literal(7)))    === BooleanLiteral(false)

    eval(e, LessEquals(Int32Literal(7), Int32Literal(4)))     === BooleanLiteral(false)
    eval(e, LessEquals(Int32Literal(7), Int32Literal(7)))     === BooleanLiteral(true)
    eval(e, LessEquals(Int32Literal(4), Int32Literal(7)))     === BooleanLiteral(true)

    eval(e, LessThan(Int32Literal(7), Int32Literal(4)))       === BooleanLiteral(false)
    eval(e, LessThan(Int32Literal(7), Int32Literal(7)))       === BooleanLiteral(false)
    eval(e, LessThan(Int32Literal(4), Int32Literal(7)))       === BooleanLiteral(true)

    def bvl(x: BigInt) = BVLiteral(true, x, 13)
    eval(e, GreaterEquals(bvl(7), bvl(4)))  === BooleanLiteral(true)
    eval(e, GreaterThan(bvl(7), bvl(7)))    === BooleanLiteral(false)
    eval(e, LessEquals(bvl(7), bvl(7)))     === BooleanLiteral(true)
    eval(e, LessThan(bvl(4), bvl(7)))       === BooleanLiteral(true)

    def ubvl(x: BigInt) = BVLiteral(false, x, 13)
    eval(e, GreaterEquals(ubvl(7), ubvl(4)))  === BooleanLiteral(true)
    eval(e, GreaterThan(ubvl(7), ubvl(7)))    === BooleanLiteral(false)
    eval(e, LessEquals(ubvl(7), ubvl(7)))     === BooleanLiteral(true)
    eval(e, LessThan(ubvl(4), ubvl(7)))       === BooleanLiteral(true)
  }

  test("BitVector Division, Remainder and Modulo") {
    val e = evaluator(ctx)

    eval(e, Division(Int32Literal(10), Int32Literal(3)))    === Int32Literal(3)
    eval(e, Remainder(Int32Literal(10), Int32Literal(3)))   === Int32Literal(1)
    eval(e, Modulo(Int32Literal(10), Int32Literal(3)))      === Int32Literal(1)

    eval(e, Division(Int32Literal(-1), Int32Literal(3)))    === Int32Literal(0)
    eval(e, Remainder(Int32Literal(-1), Int32Literal(3)))   === Int32Literal(-1)
    eval(e, Modulo(Int32Literal(-1), Int32Literal(3)))      === Int32Literal(2)

    eval(e, Division(Int32Literal(-1), Int32Literal(-3)))   === Int32Literal(0)
    eval(e, Remainder(Int32Literal(-1), Int32Literal(-3)))  === Int32Literal(-1)

    eval(e, Division(Int32Literal(1), Int32Literal(-3)))    === Int32Literal(0)
    eval(e, Remainder(Int32Literal(1), Int32Literal(-3)))   === Int32Literal(1)

    eval(e, Division(Int8Literal(1), Int8Literal(-3)))      === Int8Literal(0)
    eval(e, Remainder(Int8Literal(1), Int8Literal(-3)))     === Int8Literal(1)
    eval(e, Remainder(Int8Literal(-1), Int8Literal(3)))     === Int8Literal(-1)
    eval(e, Modulo(Int8Literal(-1), Int8Literal(3)))        === Int8Literal(2)
    eval(e, Division(Int16Literal(1), Int16Literal(-3)))    === Int16Literal(0)
    eval(e, Remainder(Int16Literal(1), Int16Literal(-3)))   === Int16Literal(1)
    eval(e, Remainder(Int16Literal(-1), Int16Literal(3)))   === Int16Literal(-1)
    eval(e, Modulo(Int16Literal(-1), Int16Literal(3)))      === Int16Literal(2)
    eval(e, Division(Int64Literal(1), Int64Literal(-3)))    === Int64Literal(0)
    eval(e, Remainder(Int64Literal(1), Int64Literal(-3)))   === Int64Literal(1)
    eval(e, Remainder(Int64Literal(-1), Int64Literal(3)))   === Int64Literal(-1)
    eval(e, Modulo(Int64Literal(-1), Int64Literal(3)))      === Int64Literal(2)

    def bvl(x: BigInt) = BVLiteral(true, x, 13)
    eval(e, Division(bvl(1), bvl(-3)))    === bvl(0)
    eval(e, Remainder(bvl(1), bvl(-3)))   === bvl(1)
    eval(e, Remainder(bvl(-1), bvl(3)))   === bvl(-1)
    eval(e, Modulo(bvl(-1), bvl(3)))      === bvl(2)

    def ubvl(x: BigInt) = BVLiteral(false, x, 13)
    eval(e, Division(ubvl(1), ubvl(3)))    === ubvl(0)
    eval(e, Remainder(ubvl(1), ubvl(3)))   === ubvl(1)
    eval(e, Modulo(ubvl(8191), ubvl(3)))   === ubvl(1)
  }

  test("Boolean Operations") {
    val e = evaluator(ctx)

    eval(e, And(BooleanLiteral(true), BooleanLiteral(true)))      === BooleanLiteral(true)
    eval(e, And(BooleanLiteral(true), BooleanLiteral(false)))     === BooleanLiteral(false)
    eval(e, And(BooleanLiteral(false), BooleanLiteral(false)))    === BooleanLiteral(false)
    eval(e, And(BooleanLiteral(false), BooleanLiteral(true)))     === BooleanLiteral(false)
    eval(e, Or(BooleanLiteral(true), BooleanLiteral(true)))       === BooleanLiteral(true)
    eval(e, Or(BooleanLiteral(true), BooleanLiteral(false)))      === BooleanLiteral(true)
    eval(e, Or(BooleanLiteral(false), BooleanLiteral(false)))     === BooleanLiteral(false)
    eval(e, Or(BooleanLiteral(false), BooleanLiteral(true)))      === BooleanLiteral(true)
    eval(e, Not(BooleanLiteral(false)))                           === BooleanLiteral(true)
    eval(e, Not(BooleanLiteral(true)))                            === BooleanLiteral(false)
  }

  test("Real Arithmetic") {
    val e = evaluator(ctx)

    eval(e, Plus(FractionLiteral(2, 3), FractionLiteral(1, 3))) === FractionLiteral(1, 1)
    eval(e, Minus(FractionLiteral(1, 1), FractionLiteral(1, 4))) === FractionLiteral(3, 4)
    eval(e, UMinus(FractionLiteral(7, 1))) === FractionLiteral(-7, 1)
    eval(e, Times(FractionLiteral(2, 3), FractionLiteral(1, 3))) === FractionLiteral(2, 9)
  }

  test("Real Comparisons") {
    val e = evaluator(ctx)

    eval(e, GreaterEquals(FractionLiteral(7, 1), FractionLiteral(4, 2))) === BooleanLiteral(true)
    eval(e, GreaterEquals(FractionLiteral(7, 2), FractionLiteral(49, 13))) === BooleanLiteral(false)

    eval(e, GreaterThan(FractionLiteral(49, 13), FractionLiteral(7, 2))) === BooleanLiteral(true)
    eval(e, GreaterThan(FractionLiteral(49, 14), FractionLiteral(7, 2))) === BooleanLiteral(false)
    eval(e, GreaterThan(FractionLiteral(4, 2), FractionLiteral(7, 1))) === BooleanLiteral(false)

    eval(e, LessEquals(FractionLiteral(7, 1), FractionLiteral(4, 2))) === BooleanLiteral(false)
    eval(e, LessEquals(FractionLiteral(7, 2), FractionLiteral(49, 13))) === BooleanLiteral(true)

    eval(e, LessThan(FractionLiteral(49, 13), FractionLiteral(7, 2))) === BooleanLiteral(false)
    eval(e, LessThan(FractionLiteral(49, 14), FractionLiteral(7, 2))) === BooleanLiteral(false)
    eval(e, LessThan(FractionLiteral(4, 2), FractionLiteral(7, 1))) === BooleanLiteral(true)
  }

  test("Simple Variable") {
    val e = evaluator(ctx)

    val v = Variable.fresh("id", Int32Type())

    eval(e, v, Map(v.toVal -> Int32Literal(23))) === Int32Literal(23)
  }

  test("Undefined Variable") {
    val e = evaluator(ctx)

    val v1 = Variable.fresh("id", Int32Type())
    val v2 = Variable.fresh("foo", Int32Type())

    eval(e, v1, Map(v2.toVal -> Int32Literal(23))).failed
  }

  test("Let") {
    val e = evaluator(ctx)

    val v = Variable.fresh("id", Int32Type())
    eval(e, Let(v.toVal, Int32Literal(42), v)) === Int32Literal(42)
    eval(e, Let(v.toVal, Int32Literal(42), Plus(v, Int32Literal(1)))) === Int32Literal(43)
  }

  test("Map Operations") {
    val e = evaluator(ctx)

    eval(e, Equals(
      FiniteMap(Seq.empty, Int32Literal(12), Int32Type(), Int32Type()),
      FiniteMap(Seq.empty, Int32Literal(12), Int32Type(), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteMap(Seq.empty, Int32Literal(9), Int32Type(), Int32Type()),
      FiniteMap(Seq.empty, Int32Literal(12), Int32Type(), Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(3)), Int32Literal(9), Int32Type(), Int32Type()),
      FiniteMap(Seq(Int32Literal(2) -> Int32Literal(3), Int32Literal(1) -> Int32Literal(2)), Int32Literal(9), Int32Type(), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(1) -> Int32Literal(3)), Int32Literal(9), Int32Type(), Int32Type()),
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(3), Int32Literal(1) -> Int32Literal(2)), Int32Literal(9), Int32Type(), Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(1) -> Int32Literal(3)), Int32Literal(9), Int32Type(), Int32Type()),
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(3)), Int32Literal(9), Int32Type(), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, MapApply(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type()),
      Int32Literal(1))
    ) === Int32Literal(2)

    eval(e, MapApply(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type()),
      Int32Literal(3))
    ) === Int32Literal(6)

    eval(e, MapApply(
      MapUpdated(
        FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type()),
        Int32Literal(1), Int32Literal(3)),
      Int32Literal(1))
    ) === Int32Literal(3)
  }

  test("Equality of NaN and fraction literals") {
    val e = evaluator(ctx)
    val negativeNaN = FPLiteral(8, 24, FPLiteral.NaN(8, 24).value + 32)
    val otherNaN = FPLiteral(8, 24, scala.collection.immutable.BitSet((24 to 31) :+ 1*))

    eval(e, Equals(negativeNaN, otherNaN)) === BooleanLiteral(true)
    eval(e, Equals(FPLiteral.plusZero(8, 24), FPLiteral.minusZero(8, 24))) === BooleanLiteral(false)
    eval(e, Equals(FractionLiteral(2, 4), FractionLiteral(1, 2))) === BooleanLiteral(true)
    eval(e, ElementOfSet(otherNaN, FiniteSet(Seq(negativeNaN), FPType(8, 24)))) === BooleanLiteral(true)
    eval(e, MapApply(
      FiniteMap(Seq(FractionLiteral(2, 4) -> Int32Literal(1)), Int32Literal(0), RealType(), Int32Type()),
      FractionLiteral(1, 2))
    ) === Int32Literal(1)

    val fpVar = ValDef.fresh("f", FPType(8, 24))
    val realVar = ValDef.fresh("r", RealType())
    val env = Map(fpVar -> negativeNaN, realVar -> FractionLiteral(2, 4))
    eval(e, Equals(fpVar.toVariable, FPLiteral.NaN(8, 24)), env) === BooleanLiteral(true)
    eval(e, Equals(realVar.toVariable, FractionLiteral(1, 2)), env) === BooleanLiteral(true)
  }

  test("Equality of maps over finite key types") {
    val e = evaluator(ctx)

    def bools(default: Int, entries: (Boolean, Int)*) = FiniteMap(
      entries.map((k, v) => BooleanLiteral(k) -> Int32Literal(v)), Int32Literal(default), BooleanType(), Int32Type())

    // the keys are all the Booleans, so the defaults are the values at no key
    eval(e, Equals(bools(0, true -> 1, false -> 1), bools(1))) === BooleanLiteral(true)
    eval(e, Equals(bools(0, true -> 1), bools(1, false -> 0))) === BooleanLiteral(true)
    eval(e, Equals(bools(0, true -> 1), bools(2, false -> 0))) === BooleanLiteral(false)
    eval(e, Equals(bools(0, true -> 1), bools(2, false -> 0, true -> 1))) === BooleanLiteral(true)
    eval(e, Equals(bools(0, true -> 1), bools(1))) === BooleanLiteral(false)
    // also inside of other values
    eval(e, Equals(
      Tuple(Seq(bools(0, true -> 1, false -> 1), UnitLiteral())),
      Tuple(Seq(bools(1), UnitLiteral())))) === BooleanLiteral(true)
    val mapType = MapType(BooleanType(), Int32Type())
    eval(e, ElementOfSet(bools(0, true -> 1, false -> 1), FiniteSet(Seq(bools(1)), mapType))) === BooleanLiteral(true)

    def units(default: Int, entries: Int*) = FiniteMap(
      entries.map(v => UnitLiteral() -> Int32Literal(v)), Int32Literal(default), UnitType(), Int32Type())
    eval(e, Equals(units(0, 1), units(2, 1))) === BooleanLiteral(true)

    def bits(default: Int, entries: (Int, Int)*) = FiniteMap(
      entries.map((k, v) => BVLiteral(false, k, 1) -> Int32Literal(v)), Int32Literal(default), BVType(false, 1), Int32Type())
    eval(e, Equals(bits(0, 0 -> 3, 1 -> 3), bits(3))) === BooleanLiteral(true)
    eval(e, Equals(bits(0, 0 -> 3), bits(3))) === BooleanLiteral(false)

    // a map type with a single-valued codomain has cardinality 1 even over a wide key type
    val wideUnitMap = MapType(BVType(false, 128), UnitType())
    val unitMapKey = FiniteMap(Seq(), UnitLiteral(), BVType(false, 128), UnitType())
    def overUnitMap(default: Int, v: Int) = FiniteMap(
      Seq(unitMapKey -> Int32Literal(v)), Int32Literal(default), wideUnitMap, Int32Type())
    eval(e, Equals(overUnitMap(0, 7), overUnitMap(2, 7))) === BooleanLiteral(true)

    // too wide to be listed: the defaults are the values at some key
    def wide(default: Int) = FiniteMap(
      Seq(BVLiteral(false, 0, 128) -> Int32Literal(1)), Int32Literal(default), BVType(false, 128), Int32Type())
    eval(e, Equals(wide(0), wide(2))) === BooleanLiteral(false)
    eval(e, Equals(wide(0), wide(0))) === BooleanLiteral(true)
  }

  test("Equality of maps whose keys are of a sort that reaches itself at other type arguments") {
    val (sID, pID, wID) = (FreshIdentifier("S"), FreshIdentifier("P"), FreshIdentifier("W"))
    val (nilS, consS, nilP, consP, wrap) = (FreshIdentifier("NilS"), FreshIdentifier("ConsS"),
      FreshIdentifier("NilP"), FreshIdentifier("ConsP"), FreshIdentifier("Wrap"))
    def field(tpe: Type) = ValDef.fresh("x", tpe)

    // S[T] has a field S[Int], and P[T] a field P[Set[T]]; W[T] holds a map with keys T
    val sorts = Seq(
      mkSort(sID)("T") { _ => Seq((nilS, Seq()), (consS, Seq(field(ADTType(sID, Seq(Int32Type())))))) },
      mkSort(pID)("T") { case Seq(t) =>
        Seq((nilP, Seq()), (consP, Seq(field(ADTType(pID, Seq(SetType(t)))))))
      },
      mkSort(wID)("T") { case Seq(t) => Seq((wrap, Seq(field(MapType(t, Int32Type()))))) })
    val e = RecursiveEvaluator(InoxProgram(NoSymbols.withSorts(sorts)), ctx)

    for (id <- Seq(sID, pID)) {
      val key = ADTType(id, Seq(BooleanType()))
      def m(default: Int) = FiniteMap(Seq(), Int32Literal(default), key, Int32Type())
      eval(e, Equals(m(0), m(1))) === BooleanLiteral(false)
      eval(e, Equals(m(0), m(0))) === BooleanLiteral(true)
    }

    def wrapped(default: Int, entries: (Boolean, Int)*) = ADT(wrap, Seq(BooleanType()), Seq(FiniteMap(
      entries.map((k, v) => BooleanLiteral(k) -> Int32Literal(v)), Int32Literal(default), BooleanType(), Int32Type())))
    eval(e, Equals(wrapped(0, true -> 1, false -> 1), wrapped(2, true -> 1, false -> 1))) === BooleanLiteral(true)
  }

  test("Set Operations") {
    val e = evaluator(ctx)

    eval(e, Equals(
      FiniteSet(Seq.empty, Int32Type()),
      FiniteSet(Seq.empty, Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteSet(Seq(Int32Literal(9)), Int32Type()),
      FiniteSet(Seq.empty, Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      FiniteSet(Seq(Int8Literal(1), Int8Literal(2)), Int8Type()),
      FiniteSet(Seq(Int8Literal(2), Int8Literal(1)), Int8Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()),
      FiniteSet(Seq(Int32Literal(2), Int32Literal(1)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteSet(Seq(BVLiteral(true, 1, 3), BVLiteral(true, 2, 3)), BVType(true, 3)),
      FiniteSet(Seq(BVLiteral(true, 2, 3), BVLiteral(true, 1, 3)), BVType(true, 3)))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteSet(Seq(BVLiteral(false, 1, 3), BVLiteral(false, 2, 3)), BVType(false, 3)),
      FiniteSet(Seq(BVLiteral(false, 2, 3), BVLiteral(false, 1, 3)), BVType(false, 3)))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2), Int32Literal(1)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, ElementOfSet(
      Int32Literal(1),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, ElementOfSet(
      Int32Literal(2),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, ElementOfSet(
      Int32Literal(3),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, ElementOfSet(
      Int32Literal(3),
      SetAdd(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), Int32Literal(3)))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      SetUnion(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), FiniteSet(Seq(Int32Literal(1)), Int32Type())),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      SetUnion(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), FiniteSet(Seq(Int32Literal(3)), Int32Type())),
      FiniteSet(Seq(Int32Literal(1), Int32Literal(2), Int32Literal(3)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      SetDifference(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), FiniteSet(Seq(Int32Literal(1)), Int32Type())),
      FiniteSet(Seq(Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      SetDifference(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), FiniteSet(Seq.empty, Int32Type())),
      FiniteSet(Seq(Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      SetIntersection(FiniteSet(Seq(Int32Literal(1), Int32Literal(2)), Int32Type()), FiniteSet(Seq(Int32Literal(2)), Int32Type())),
      FiniteSet(Seq(Int32Literal(2)), Int32Type()))
    ) === BooleanLiteral(true)
  }

  test("Bag Operations") {
    val e = evaluator(ctx)

    eval(e, Equals(
      FiniteBag(Seq.empty, Int32Type()),
      FiniteBag(Seq.empty, Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteBag(Seq(Int32Literal(9) -> IntegerLiteral(1)), Int32Type()),
      FiniteBag(Seq.empty, Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(1), Int32Literal(2) -> IntegerLiteral(2)), Int32Type()),
      FiniteBag(Seq(Int32Literal(2) -> IntegerLiteral(2), Int32Literal(1) -> IntegerLiteral(1)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(1)), Int32Type()),
      FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(2), Int32Literal(1) -> IntegerLiteral(1)), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, MultiplicityInBag(
      Int32Literal(1),
      FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(2)), Int32Type()))
    ) === IntegerLiteral(2)

    eval(e, MultiplicityInBag(
      Int32Literal(2),
      FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(2)), Int32Type()))
    ) === IntegerLiteral(0)

    eval(e, MultiplicityInBag(
      Int32Literal(1),
      BagAdd(FiniteBag(Seq(Int32Literal(1) -> IntegerLiteral(1)), Int32Type()), Int32Literal(1)))
    ) === IntegerLiteral(2)

    eval(e, Equals(
      BagUnion(
        FiniteBag(Seq(
          Int32Literal(1) -> IntegerLiteral(1),
          Int32Literal(2) -> IntegerLiteral(2)
        ), Int32Type()),
        FiniteBag(Seq(
          Int32Literal(2) -> IntegerLiteral(1),
          Int32Literal(3) -> IntegerLiteral(1)
        ), Int32Type())
      ),
      FiniteBag(Seq(
        Int32Literal(1) -> IntegerLiteral(1),
        Int32Literal(2) -> IntegerLiteral(3),
        Int32Literal(3) -> IntegerLiteral(1)
      ), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      BagUnion(
        FiniteBag(Seq(
          Int32Literal(1) -> IntegerLiteral(1),
          Int32Literal(2) -> IntegerLiteral(2)
        ), Int32Type()),
        FiniteBag(Seq(
          Int32Literal(2) -> IntegerLiteral(2),
          Int32Literal(3) -> IntegerLiteral(1)
        ), Int32Type())
      ),
      FiniteBag(Seq(
        Int32Literal(1) -> IntegerLiteral(1),
        Int32Literal(2) -> IntegerLiteral(3),
        Int32Literal(3) -> IntegerLiteral(1)
      ), Int32Type()))
    ) === BooleanLiteral(false)

    eval(e, Equals(
      BagDifference(
        FiniteBag(Seq(
          Int32Literal(1) -> IntegerLiteral(1),
          Int32Literal(2) -> IntegerLiteral(2)
        ), Int32Type()),
        FiniteBag(Seq(
          Int32Literal(2) -> IntegerLiteral(3),
          Int32Literal(3) -> IntegerLiteral(1)
        ), Int32Type())
      ),
      FiniteBag(Seq(
        Int32Literal(1) -> IntegerLiteral(1)
      ), Int32Type()))
    ) === BooleanLiteral(true)

    eval(e, Equals(
      BagIntersection(
        FiniteBag(Seq(
          Int32Literal(1) -> IntegerLiteral(1),
          Int32Literal(2) -> IntegerLiteral(2)
        ), Int32Type()),
        FiniteBag(Seq(
          Int32Literal(2) -> IntegerLiteral(3),
          Int32Literal(3) -> IntegerLiteral(1)
        ), Int32Type())
      ),
      FiniteBag(Seq(
        Int32Literal(2) -> IntegerLiteral(2)
      ), Int32Type()))
    ) === BooleanLiteral(true)
  }

  test("Map with variables") {
    val e = evaluator(ctx)

    val v1 = Variable.fresh("v1", Int32Type())
    val v2 = Variable.fresh("v2", Int32Type())
    val v3 = Variable.fresh("v3", Int32Type())

    eval(e, Equals(
      FiniteMap(Seq(v1 -> Int32Literal(2), v2 -> Int32Literal(4)), v3, Int32Type(), Int32Type()),
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type())),
      Map(v1.toVal -> Int32Literal(1), v2.toVal -> Int32Literal(2), v3.toVal -> Int32Literal(6))
    ) === BooleanLiteral(true)

    eval(e, MapApply(
      FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type()),
      v1),
      Map(v1.toVal -> Int32Literal(3))
    ) === Int32Literal(6)

    eval(e, MapApply(
      MapUpdated(
        FiniteMap(Seq(Int32Literal(1) -> Int32Literal(2), Int32Literal(2) -> Int32Literal(4)), Int32Literal(6), Int32Type(), Int32Type()),
        v1, v2), v3),
      Map(v1.toVal -> Int32Literal(1), v2.toVal -> Int32Literal(3), v3.toVal -> Int32Literal(1))
    ) === Int32Literal(3)
  }

  test("Nested lambdas") {
    val e = evaluator(ctx)

    val ap = ValDef(FreshIdentifier("a"), StringType(), Seq())
    val bp = ValDef(FreshIdentifier("b"), StringType(), Seq())

    val body = Application(Application(
      Lambda(
        Seq(ap),
        Lambda(
          Seq(bp),
          StringConcat(StringConcat(ap.toVariable, StringLiteral(":")), bp.toVariable))
        ),
      Seq(StringLiteral("Winner"))
    ), Seq(StringLiteral("Mikael")))

    eval(e, Equals(body, StringLiteral("Winner:Mikael"))) === BooleanLiteral(true)
  }

  test("Function equality") {
    import solvers.unrolling.{optFunctionEquality, FunctionEquality}
    // uses the recursive evaluator directly, as subclasses of this suite test other evaluators
    // (eg. Stainless's code generator) that don't implement these semantics
    // without quantifier evaluation, the evaluator doesn't call solvers to compare functions
    def recursive(semantics: FunctionEquality, solving: Boolean = false) = RecursiveEvaluator(program,
      ctx.withOpts(optFunctionEquality(semantics), optEvalQuantifiers(solving)))

    def lambda(body: Expr => Expr): Lambda = {
      val x = ValDef.fresh("x", IntegerType())
      Lambda(Seq(x), body(x.toVariable))
    }
    def int(i: Int) = IntegerLiteral(i)

    val succ = lambda(x => Plus(x, int(1)))
    val succ2 = lambda(x => Plus(int(1), x))
    val pred = lambda(x => Minus(x, int(1)))
    val id = lambda(x => x)
    val alsoId = lambda(x => IfExpr(Equals(x, int(0)), int(0), x))
    // the shape of extracted models: the inputs that tell functions apart appear in their bodies
    val model1 = lambda(x => IfExpr(Equals(x, int(2)), int(5), int(0)))
    val model2 = lambda(x => IfExpr(Equals(x, int(2)), int(6), int(0)))

    val intensional = recursive(FunctionEquality.Intensional)
    eval(intensional, Equals(succ, succ))   === BooleanLiteral(true)
    eval(intensional, Equals(succ, succ2))  === BooleanLiteral(false)
    eval(intensional, Equals(id, alsoId))   === BooleanLiteral(false)
    eval(intensional, Equals(model1, model2)) === BooleanLiteral(false)

    val extensional = recursive(FunctionEquality.Extensional)
    eval(extensional, Equals(succ, succ))     === BooleanLiteral(true)
    eval(extensional, Equals(succ, pred))     === BooleanLiteral(false)
    eval(extensional, Equals(model1, model2)) === BooleanLiteral(false)
    eval(extensional, Equals(Tuple(Seq(succ, int(1))), Tuple(Seq(pred, int(1))))) === BooleanLiteral(false)
    eval(extensional, Equals(Tuple(Seq(succ, int(1))), Tuple(Seq(succ, int(2))))) === BooleanLiteral(false)
    eval(extensional, Equals(Tuple(Seq(succ, int(1))), Tuple(Seq(succ, int(1))))) === BooleanLiteral(true)
    // functions that agree on every candidate input can't be told apart
    eval(extensional, Equals(succ, succ2)).failed
    eval(extensional, Equals(id, alsoId)).failed
    val squareIs49 = lambda(x => IfExpr(Equals(Times(x, x), int(49)), int(1), int(0)))
    eval(extensional, Equals(squareIs49, lambda(x => int(0)))).failed
    // unless a solver proves them equal, or gives an input on which they differ
    val solving = recursive(FunctionEquality.Extensional, solving = true)
    eval(solving, Equals(succ, succ2)) === BooleanLiteral(true)
    eval(solving, Equals(id, alsoId))  === BooleanLiteral(true)
    eval(solving, Equals(squareIs49, lambda(x => int(0)))) === BooleanLiteral(false)
    eval(solving, ElementOfSet(id, FiniteSet(Seq(alsoId), FunctionType(Seq(IntegerType()), IntegerType())))) === BooleanLiteral(true)
    // a lambda that applies a function is equal to it
    val appliesSucc2 = lambda(x => Application(succ2, Seq(x)))
    eval(extensional, Equals(appliesSucc2, succ2)) === BooleanLiteral(true)
    eval(extensional, Equals(appliesSucc2, succ)).failed
    eval(solving, Equals(appliesSucc2, succ)) === BooleanLiteral(true)
    // but a nullary lambda that applies a function to a value isn't that function
    eval(extensional, Equals(Lambda(Seq.empty, Application(succ, Seq(int(1)))), Lambda(Seq.empty, int(2)))) === BooleanLiteral(true)
    // nullary functions are equal when their only results are
    eval(extensional, Equals(Lambda(Seq.empty, Plus(int(1), int(1))), Lambda(Seq.empty, int(2)))) === BooleanLiteral(true)
    eval(extensional, Equals(Lambda(Seq.empty, int(1)), Lambda(Seq.empty, int(2)))) === BooleanLiteral(false)
    // functions are partial: they differ on the inputs on which only one of them fails
    eval(extensional, Equals(lambda(x => UnitLiteral()), lambda(x => IfExpr(Equals(x, int(0)), Error(UnitType(), "fails"), UnitLiteral())))) === BooleanLiteral(false)
    eval(extensional, Equals(Lambda(Seq.empty, Division(int(1), int(0))), Lambda(Seq.empty, int(2)))) === BooleanLiteral(false)
    val failsOnZero = lambda(x => IfExpr(Equals(x, int(0)), Error(IntegerType(), "fails"), Plus(x, int(1))))
    eval(extensional, Equals(failsOnZero, lambda(x => Plus(x, int(2))))) === BooleanLiteral(false)
    eval(extensional, Equals(failsOnZero, succ)) === BooleanLiteral(false)
    // and agree on the inputs on which both fail
    eval(extensional, Equals(Lambda(Seq.empty, Division(int(1), int(0))), Lambda(Seq.empty, Error(IntegerType(), "fails")))) === BooleanLiteral(true)

    // sets, bags and maps compare their function elements and keys extensionally too
    val fnT = FunctionType(Seq(IntegerType()), IntegerType())
    def set(fs: Expr*) = FiniteSet(fs, fnT)
    eval(extensional, ElementOfSet(succ, set(pred))) === BooleanLiteral(false)
    eval(extensional, ElementOfSet(succ, set(pred, succ))) === BooleanLiteral(true)
    eval(extensional, ElementOfSet(id, set(alsoId))).failed
    eval(extensional, SubsetOf(set(succ), set(pred, succ))) === BooleanLiteral(true)
    eval(extensional, Equals(set(succ, pred), set(pred, succ))) === BooleanLiteral(true)
    eval(extensional, Equals(set(succ), set(pred))) === BooleanLiteral(false)
    eval(extensional, Equals(SetDifference(set(succ, pred), set(succ)), set(pred))) === BooleanLiteral(true)
    eval(extensional, MapApply(FiniteMap(Seq(succ -> int(1)), int(0), fnT, IntegerType()), pred)) === int(0)
    eval(extensional, MultiplicityInBag(succ, FiniteBag(Seq(succ -> int(2)), fnT))) === int(2)
    // maps with function values compare their values as functions
    def fnMap(f: Expr) = FiniteMap(Seq(int(1) -> f), pred, IntegerType(), fnT)
    eval(extensional, Equals(fnMap(succ), fnMap(pred))) === BooleanLiteral(false)
    eval(extensional, Equals(fnMap(succ), fnMap(succ))) === BooleanLiteral(true)
    eval(extensional, Equals(fnMap(id), fnMap(alsoId))).failed

    // without function equality, functions can't be compared at all
    val none = recursive(FunctionEquality.None)
    eval(none, Equals(succ, succ)).failed
    eval(none, Equals(succ, pred)).failed
    eval(none, Equals(Tuple(Seq(succ, int(1))), Tuple(Seq(succ, int(1))))).failed
    // but values that hold functions can differ elsewhere
    eval(none, Equals(Tuple(Seq(int(1), succ)), Tuple(Seq(int(2), succ)))) === BooleanLiteral(false)
    eval(none, Equals(Tuple(Seq(int(1), int(2))), Tuple(Seq(int(1), int(2))))) === BooleanLiteral(true)

    // sets, bags and maps compare their elements and keys, so they can't hold functions under `none`
    val fnSet = FiniteSet(Seq(succ), fnT)
    eval(none, fnSet).failed
    eval(none, ElementOfSet(id, FiniteSet(Seq(alsoId), fnT))).failed
    eval(none, Equals(FiniteSet(Seq(id), fnT), FiniteSet(Seq(alsoId), fnT))).failed
    eval(none, FiniteBag(Seq(succ -> int(1)), fnT)).failed
    eval(none, FiniteMap(Seq(succ -> int(1)), int(0), fnT, IntegerType())).failed
    eval(none, FiniteSet(Seq(Tuple(Seq(int(1), succ))), TupleType(Seq(IntegerType(), fnT)))).failed
    // functions are fine as the values of a map, and the other semantics accept function sets
    eval(none, Application(MapApply(FiniteMap(Seq(int(1) -> succ), pred, IntegerType(), fnT), int(2)), Seq(int(5)))) === int(4)
    eval(intensional, ElementOfSet(id, FiniteSet(Seq(id), fnT))) === BooleanLiteral(true)
  }

  abstract class EvalDSL {
    def res: Expr
    def ===(res: Expr): Unit
    def failed: Unit = {}
    def success: Expr = res
  }

  case class Success(expr: Expr, env: Map[ValDef, Expr], evaluator: DeterministicEvaluator, res: Expr) extends EvalDSL {
    override def failed = {
      fail(s"Evaluation of '$expr' with '$evaluator' (and env $env) should have failed")
    }

    def ===(exp: Expr) = {
      assert(res === exp)
    }
  }

  case class Failed(expr: Expr, env: Map[ValDef, Expr], evaluator: DeterministicEvaluator, err: String) extends EvalDSL {
    override def success = {
      fail(s"Evaluation of '$expr' with '$evaluator' (and env $env) should have succeeded but failed with $err")
    }

    def res = success

    def ===(res: Expr) = success
  }

  def eval(
    e: DeterministicEvaluator { val program: InoxProgram },
    toEval: Expr,
    env: Map[ValDef, Expr] = Map()
  ): EvalDSL = {
    e.eval(toEval, Model(e.program)(env, Map.empty)) match {
      case EvaluationResults.Successful(res)     => Success(toEval, env, e, res)
      case EvaluationResults.RuntimeError(err)   => Failed(toEval, env, e, err)
      case EvaluationResults.EvaluatorError(err) => Failed(toEval, env, e, err)
    }
  }
}
