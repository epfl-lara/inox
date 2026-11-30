/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import inox.OptionParsers._

object optCVC4Options extends SetOptionDef[String] {
  val name = "solver:cvc4"
  val default = Set[String]()
  val elementParser = stringParser
  val usageRhs = "<cvc4-opt>"
}

// In millions of cvc4 resource units
// An Int, so that the limit in resource units can't overflow the Long it is computed in
object optCVC4Rlimit extends IntOptionDef("cvc4-rlimit", -1, "<N>")

trait CVC4Solver extends CVCSolver with CVC4Target {
  import context.{given, _}

  override def optCVCOptions: SetOptionDef[String] = optCVC4Options

  override def interpreterOpts =
    super.interpreterOpts ++ resourceLimit.map(rlimit => s"--rlimit-per=$rlimit")

  // a negative limit is no limit
  override protected def resourceLimit: Option[Long] =
    Some(options.findOptionOrDefault(optCVC4Rlimit).toLong * 1000000L).filter(_ >= 0)

  // like cvc5, cvc4 only starts spending on the assertions of a check once it runs it
  override protected def resourcesSinceLastCheck: Boolean = true

  override protected def resourceCount(): Option[Long] = interpreter match {
    case cvc4: PipelinedCVC4Interpreter => cvc4.resourceUnitsUsed()
    case _ => None
  }

  // Once a check of cvc4 (1.8) ran out of resources, all the later checks of the process answer
  // `unknown` at once, as "interrupted", until a reset: they are resource-outs too, as the limit is
  // why they have no answer.
  private var exhausted = false

  override protected def isResourceOutReason(reason: String): Boolean = {
    val out = super.isResourceOutReason(reason) || (exhausted && reason == "interrupted")
    if (out) exhausted = true
    out
  }

  override def reset(): Unit = {
    super.reset()
    exhausted = false
  }
}
