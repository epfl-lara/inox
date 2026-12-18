/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import java.io.File

/** Exercises unrolling and model extraction through the in-process Vik backend. */
class VikApiIntegrationSuite extends ScriptTestSuite("type-unrolling") {
  override def configurations: Seq[Seq[OptionValue[?]]] = {
    if (System.getProperty("inox.unrolling.solver", "vik") != "vik" || !NativeImageFlags.WITH_VIK) Seq.empty
    else Seq(Seq(
      optSelectedSolvers(Set("vik")),
      optCheckModels(true),
      smtlib.optVikRlimit(32),
      optUnrollBound(32)
    ))
  }

  override protected def filter(ctx: Context, file: File): FilterStatus = file.getName match {
    case "curried-pi-with-a-dependent-inner-domain.smt3" |
         "negative-quantifier-over-a-function-type.smt3" |
         "refined-fields-of-free-variables.smt3" => Test
    case _ => Skip
  }

  override protected def runQuery(query: tip.Parser.Query)(using ctx: Context): Unit = {
    new utils.TimeoutFor(ctx.interruptManager).interruptAfter(60000L)(super.runQuery(query))
    assert(!ctx.interruptManager.isInterrupted, "Vik reached the 60-second timeout")
  }
}
