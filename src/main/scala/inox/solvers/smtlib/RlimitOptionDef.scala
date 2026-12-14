/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

object optVikRlimit extends RlimitOptionDef("vik-rlimit")

/** The resource limit of each check of a solver, in millions of its resource units: 0 is no limit,
  * and a negative value leaves the limit unset. A fraction gives less than a million units, which
  * matters for cvc4 and cvc5, whose units take much longer than z3's.
  *
  * @param maxUnits the most resource units the solver takes, to which larger limits are capped
  */
abstract class RlimitOptionDef(val name: String, maxUnits: Long = Long.MaxValue) extends OptionDef[Double] {
  val default = -1.0
  val usageRhs = "<N>"
  // Infinite or NaN limits would not convert to resource units
  val parser: OptionParsers.OptionParser[Double] =
    s => OptionParsers.doubleParser(s).filter(d => !d.isNaN && !d.isInfinite)

  /** The limit in resource units, if one is set: 0 if the option is 0, and at least 1 if it is
    * positive, so that a tiny fraction doesn't become no limit. */
  def resourceUnits(options: Options): Option[Long] = {
    val millions = options.findOptionOrDefault(this)
    if (millions < 0) None
    else if (millions == 0) Some(0L)
    else Some(((millions * 1e6).round max 1L) min maxUnits)
  }
}
