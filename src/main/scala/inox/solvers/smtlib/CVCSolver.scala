/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import inox.collections.*

import inox.OptionParsers.*

object cvcSimplesModelOpt extends FlagOptionDef(name = "cvc-simple-models", default = false)

trait CVCSolver extends SMTLIBSolver with CVCTarget {
  import context.{given, _}
  import program.trees._
  import SolverResponses._

  def optCVCOptions: SetOptionDef[String]

  /** Solver-specific options, which can be overridden by the user-provided ones. */
  protected def targetOpts: Seq[String] = Seq.empty

  def interpreterOpts = {
    Seq(
      "-q", // quiet
      "--produce-models", // support the get-value and get-model commands
      "--incremental",
      "--print-success",
      "--lang", "smt2.6"
    ) ++ (if options.findOptionOrDefault(cvcSimplesModelOpt) then Seq("--model-cores", "simple") else Seq())
      ++ targetOpts
      ++ options.findOptionOrDefault(optCVCOptions)
  }

  override def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[program.Model, Assumptions] = {
    push()
    for (cl <- assumptions) assertCnstr(cl)
    // the check keeps the proof that the configuration asks for
    val res: SolverResponse[Model, Assumptions] = check(ModelAndProof `min` config)
    pop()

    config.cast(res match {
      case Unsat if config.withUnsatAssumptions =>
        UnsatWithAssumptions(OrderedSet.empty)
      case _ => res
    })
  }
}

