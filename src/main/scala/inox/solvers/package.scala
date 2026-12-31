/* Copyright 2009-2018 EPFL, Lausanne */

package inox

import scala.language.implicitConversions
import scala.concurrent.duration._

package object solvers {
  import combinators._

  object optAssumeChecked extends FlagOptionDef("assume-checked", false)

  /** @param assumeChecked whether the front-end has checked that nothing fails or diverges
    * @param partial whether purity is as in partial correctness: an expression whose evaluation
    *                may diverge but never gets stuck counts as pure, which recursive calls then
    *                are where their bodies don't get stuck otherwise (see
    *                [[ast.SymbolOps.isPartiallyPure]], which also checks the functions that the
    *                purity of each assumes)
    * @param partialCalls whether the calls of uninterpreted functions may get stuck, as they may
    *                     where functions are partial: their interpretation in a model may fail
    *                     (see `partial-execution.md`). The options of a context say so unless it
    *                     assumes that everything is checked. Without it, as in the purity checks
    *                     of closures and model values, a call is pure where its result type has
    *                     values. */
  case class PurityOptions(assumeChecked: Boolean, partial: Boolean = false, partialCalls: Boolean = false)

  object PurityOptions {
    def apply(ctx: Context) = {
      val assumeChecked = ctx.options.findOptionOrDefault(optAssumeChecked)
      new PurityOptions(assumeChecked, partialCalls = !assumeChecked)
    }

    def assumeChecked = new PurityOptions(true)
    def unchecked = new PurityOptions(false)
  }

  object optNoSimplifications extends FlagOptionDef("no-simplifications", false)

  /** Restricts the characters of strings to the BMP (0 to 0xFFFF), instead of SMT-LIB's 0 to 0x2FFFF, so
    * that each character fits in a UTF-16 code unit. Front-ends whose strings are UTF-16 code units, such
    * as Stainless for the JVM, can turn it on to get no models with other characters. String literals
    * with characters outside of the BMP are then unsupported.
    */
  object optStringsBMP extends FlagOptionDef("strings-bmp", false)

  /** The largest character of strings in the solvers, depending on [[optStringsBMP]]. */
  def maxStringChar(options: Options): Int =
    if (options.findOptionOrDefault(optStringsBMP)) 0xFFFF else trees.StringLiteral.MaxCodePoint

  /** Whether each selected solver has a resource limit (`--z3-rlimit` for the solvers that run on z3,
    * `--cvc4-rlimit`, `--cvc5-rlimit` or `--vik-rlimit`), so that its queries don't depend on the load of the machine. */
  def resourceLimited(options: Options): Boolean = {
    import smtlib.{optZ3Rlimit, optCVC4Rlimit, optCVC5Rlimit, optVikRlimit}
    def limited(opt: smtlib.RlimitOptionDef) = options.findOptionOrDefault(opt) > 0
    val solvers = options.findOptionOrDefault(optSelectedSolvers)
    solvers.nonEmpty && solvers.forall { name =>
      if (name == "smt-cvc4") limited(optCVC4Rlimit)
      else if (name == "smt-cvc5") limited(optCVC5Rlimit)
      else if (name == "vik" || name == "smt-vik") limited(optVikRlimit)
      else if (name.contains("z3")) limited(optZ3Rlimit)
      else false
    }
  }

  class SimplificationOptions(val simplify: Boolean)
  object SimplificationOptions {
    def apply(ctx: Context) =
      new SimplificationOptions(!ctx.options.findOptionOrDefault(optNoSimplifications))
  }

  /* XXX: We use an implicit conversion here instead of an implicit
   *      class in order for dependent types to work correctly. */
  implicit def factoryToTimeoutableFactory(sf: SolverFactory {
    type S <: TimeoutSolver
  }): TimeoutableFactory {
    val factory: sf.type
  } = new TimeoutableFactory {
    val factory: sf.type = sf
  }

  trait TimeoutableFactory { self =>
    val factory: SolverFactory { type S <: TimeoutSolver }

    def withTimeout(timeout: Long): TimeoutSolverFactory {
      val program: self.factory.program.type
      type S = self.factory.S { val program: self.factory.program.type }
    } = {
      val innerFactory = (factory match {
        case tsf: TimeoutSolverFactory => tsf.factory
        case _ => factory
      }).asInstanceOf[SolverFactory {
        val program: self.factory.program.type
        type S = self.factory.S { val program: self.factory.program.type }
      }]

      // The casts are sadly needed; the trick with local class overriding `program` does not seem to work due to needing to override other things
      new TimeoutSolverFactory(innerFactory.program, timeout, new { type S = innerFactory.S }, innerFactory.asInstanceOf)
        .asInstanceOf[TimeoutSolverFactory {
          val program: self.factory.program.type
          type S = self.factory.S { val program: self.factory.program.type }
        }]
    }

    def withTimeout(du: Duration): TimeoutSolverFactory {
      val program: self.factory.program.type
      type S = self.factory.S { val program: self.factory.program.type }
    } = withTimeout(du.toMillis)
  }
}
