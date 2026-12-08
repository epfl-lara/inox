/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import _root_.smtlib.trees.Terms.{Identifier => SMTIdentifier, _}
import _root_.smtlib.trees.Commands._
import _root_.smtlib.interpreters._
import _root_.smtlib.theories._
import _root_.smtlib.theories.cvc._

trait CVC5Target extends CVCTarget {
  import context.{*, given}
  import program.*
  import program.symbols.{*, given}
  import program.trees.*

  def targetName = "cvc5"

  // The processes are reused by solvers started with the same command line, as cvc5 keeps the
  // options of its command line when it is reset (see [[ProcessPool]])
  private def processKey: Seq[String] = targetName +: interpreterOpts

  override protected val interpreter: ProcessInterpreter = takeIdle().getOrElse {
    val opts = interpreterOpts
    reporter.debug("Invoking solver with "+opts.mkString(" "))
    new PipelinedCVC5Interpreter("cvc5", opts.toArray)
  }

  // an idle process whose reset succeeded, the others are freed
  @scala.annotation.tailrec
  private def takeIdle(): Option[PipelinedCVC5Interpreter] = ProcessPool.take(processKey) match {
    case Some(cvc5: PipelinedCVC5Interpreter) if cvc5.awaitReset() => Some(cvc5)
    case Some(process) => process.free(); takeIdle()
    case None => None
  }

  override protected def recycle(): Boolean = interpreter match {
    // the process resets while it is idle, and the next solver to take it waits for that
    case cvc5: PipelinedCVC5Interpreter =>
      cvc5.resetLater()
      ProcessPool.give(processKey, cvc5)
      true
    case _ => false
  }

  // CVC5 emits a warning when no (set-logic X) command is passed
  // So we emit (set-logic all) by default
  override protected def initialize(): Unit = emit(SetLogic(ALL()))
  initialize()

  override val cvcSets: Sets = CVC5Sets
}
