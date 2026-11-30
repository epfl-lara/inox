/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers

import utils._

object optCheckModels  extends FlagOptionDef("check-models", false)
object optIgnoreModels extends FlagOptionDef("ignore-models", false)
object optSilentErrors extends FlagOptionDef("silent-errors", true)

case object DebugSectionSolver extends DebugSection("solver")

/** The resources that a solver spent in its checks, in the units of its resource limit
  * (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`), and the unrollings that it needed (`--unroll-bound`).
  *
  * @param perCheck   what each check of the underlying SMT solver spent, in the order of the checks
  * @param unrollingsPerCheck the unrollings that each check of an unrolling solver performed, in the
  *                           order of the checks; one such check can make many checks of the
  *                           underlying solver
  */
case class ResourceUsage(perCheck: Seq[Long], unrollingsPerCheck: Seq[Int] = Seq.empty) {
  /** What the solver spent, as counted by the limit that the user can set: the maximum over the
    * checks, as the limits of z3 (`rlimit`) and of cvc4 and cvc5 (`--rlimit-per`) bound each check. `None`
    * when no check was recorded.
    */
  def usage: Option[Long] = if (perCheck.isEmpty) None else Some(perCheck.max)

  /** The most unrollings that a check needed, which `--unroll-bound` bounds. `None` when no check
    * of an unrolling solver was recorded.
    */
  def unrollings: Option[Int] = if (unrollingsPerCheck.isEmpty) None else Some(unrollingsPerCheck.max)

  def ++(that: ResourceUsage): ResourceUsage =
    ResourceUsage(perCheck ++ that.perCheck, unrollingsPerCheck ++ that.unrollingsPerCheck)
}

object ResourceUsage {
  val empty: ResourceUsage = ResourceUsage(Seq.empty)
}

trait AbstractSolver extends Interruptible {
  def name: String
  val program: Program
  val context: Context

  import context.{given, _}
  import program._
  import program.trees._

  type Trees
  type Model
  type Assumptions = Set[Trees]

  import SolverResponses._

  // This is ugly, but helpful for smtlib solvers
  def dbg(msg: => Any): Unit = {}

  // Used to report SMT Lib files <-> VCs correspondence
  // Therefore it should be overriden in solvers that extends SMTLibDebugger traits
  def getSmtLibFileId: Option[Int] = None

  // Whether the last `check` returned Unknown because the solver exhausted its
  // resource limit (e.g. --z3-rlimit or --cvc5-rlimit)
  def resourceLimitReached: Boolean = false

  // The resources spent by each `check` of this solver so far, for the solvers that count them
  // (z3, cvc4 and cvc5). A check that was interrupted may be missing.
  def resourceUsage: ResourceUsage = ResourceUsage.empty

  // Whether the last `check` returned Unknown because unrolling reached its
  // bound (--unroll-bound)
  def unrollBoundReached: Boolean = false

  object SolverUnsupportedError {
    def msg(t: Tree, reason: Option[String]) = {
      s"(of ${t.getClass}) is unsupported by solver $name" + reason.map(":\n  " + _ ).getOrElse("")
    }
  }

  case class SolverUnsupportedError(t: Tree, reason: Option[String] = None)
    extends UnsupportedTree(t, SolverUnsupportedError.msg(t,reason))

  protected def unsupported(t: Tree): Nothing = {
    throw SolverUnsupportedError(t, None)
  }

  protected def unsupported(t: Tree, str: String): Nothing = {
    throw SolverUnsupportedError(t, Some(str))
  }

  def assertCnstr(expression: Trees): Unit
  def check(config: CheckConfiguration): config.Response[Model, Assumptions]
  def checkAssumptions(config: Configuration)(assumptions: Set[Trees]): config.Response[Model, Assumptions]

  def free(): Unit

  def reset(): Unit

  def push(): Unit
  def pop(): Unit

  val debugSection: DebugSection = DebugSectionSolver
  given givenSolverDebugSection: DebugSection = debugSection

  private[solvers] def debugS(msg: String) = {
    reporter.debug("["+name+"] "+msg)
  }

  override def toString: String = name
}

trait Solver extends AbstractSolver { self =>
  import program.trees._

  override type Trees = Expr
  override type Model = program.Model

  def declare(vd: ValDef): Unit

  def getResultSolver: Option[Solver] = Some(this)
}
