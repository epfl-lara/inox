/* Copyright 2009-2026 EPFL, Lausanne */

package inox.solvers.vik

import _root_.smtlib.theories.{Core, Ints}
import _root_.smtlib.trees.Commands._
import _root_.smtlib.trees.CommandsResponses.{CheckSatStatus, Error as SMTError, SatStatus, Success}
import _root_.smtlib.trees.Terms.{Identifier, QualifiedIdentifier, SSymbol}
import inox.solvers.NativeImageFlags
import org.scalatest.funsuite.AnyFunSuite

class VikInterpreterSuite extends AnyFunSuite {
  test("smt-vik requires a reset after a batch fails") {
    assume(NativeImageFlags.WITH_VIK)
    val interpreter = VikInterpreter.start()
    try {
      val x = SSymbol("x")
      val y = SSymbol("y")
      assert(interpreter.eval(DeclareFun(x, Seq.empty, Ints.IntSort())) == Success)
      assert(interpreter.eval(DeclareFun(y, Seq.empty, Ints.IntSort())) == Success)
      val product = Ints.Mul(QualifiedIdentifier(Identifier(x)), QualifiedIdentifier(Identifier(y)))
      assert(interpreter.eval(Assert(Core.Equals(product, Ints.NumeralLit(2)))) == Success)
      assert(interpreter.eval(CheckSat()).isInstanceOf[SMTError])
      assert(interpreter.eval(CheckSat()).isInstanceOf[SMTError])
      assert(interpreter.eval(Reset()) == Success)
      assert(interpreter.eval(CheckSat()) == CheckSatStatus(SatStatus))
    } finally interpreter.free()
  }
}
