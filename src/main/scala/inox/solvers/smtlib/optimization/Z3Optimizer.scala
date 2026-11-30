/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib
package optimization

import scala.collection.immutable.VectorMap

import Commands._

trait Z3Optimizer extends Z3Solver with AbstractOptimizer {
  import program._
  import program.trees._
  import program.symbols.{given, _}

  def assertCnstr(expr: Expr, weight: Int): Unit = {
    val term = toSMT(expr)(using VectorMap())
    emit(AssertSoft(term, Some(weight), None))
  }

  def assertCnstr(expr: Expr, weight: Int, group: String): Unit = {
    val term = toSMT(expr)(using VectorMap())
    emit(AssertSoft(term, Some(weight), Some(group)))
  }

  def minimize(expr: Expr): Unit = {
    val term = toSMT(expr)(using VectorMap())
    emit(Minimize(term))
  }

  def maximize(expr: Expr): Unit = {
    val term = toSMT(expr)(using VectorMap())
    emit(Maximize(term))
  }
}
