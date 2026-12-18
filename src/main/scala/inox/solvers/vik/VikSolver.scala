/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package vik

import ch.epfl.lara.vik.Session
import ch.epfl.lara.vik.smtlib.{Command, Script, Unsupported as VikUnsupported}
import inox.collections.*
import scala.collection.mutable.ArrayBuffer

private[solvers] class VikSolver(override val program: Program, override val context: Context)
                               (using semantics: program.Semantics)
  extends AbstractSolver {
  import program.trees.*
  import SolverResponses.*

  type Trees = Expr
  type Model = program.Model

  val name = "vik"

  private class Scope {
    val assertions = ArrayBuffer.empty[List[Command]]
    var failure = Option.empty[Unsupported]
  }

  private val pending = ArrayBuffer.empty[Command]
  private def newEncoder() = new VikEncoder[program.type](program, context)(pending += _)
  private var encoder = newEncoder()
  private var session = new Session()
  private var scopes = List(new Scope)
  private def failure: Option[Unsupported] = scopes.iterator.flatMap(_.failure).nextOption()

  @volatile private var interrupted = false
  private var resourceOut = false
  @volatile private var counts = Vector.empty[Long]
  private val limit = smtlib.optVikRlimit.resourceUnits(context.options).filter(_ > 0)

  override def resourceLimitReached: Boolean = resourceOut
  override def resourceUsage: ResourceUsage = ResourceUsage(counts)
  private[vik] def cachedTerms: Int = encoder.cachedTerms

  private def submit(commands: List[Command]): Unit = {
    val responses = session.run(Script(commands))
    if (responses.nonEmpty) throw new Unsupported(responses.mkString("\n"))
  }

  /** A lowering may fail after creating symbols or memoized definitions. Stop using that session
    * until the scope that failed goes away, then rebuild it from the surviving typed commands.
    */
  private def record(commands: => List[Command]): Unit = {
    try {
      val assertions = context.timers.solvers.vik.translation.run(commands)
      val batch = pending.toList ::: assertions
      submit(batch)
      scopes.head.assertions += batch
    } catch {
      case e: VikUnsupported => scopes.head.failure = Some(new Unsupported(e.getMessage))
      case e: Unsupported => scopes.head.failure = Some(e)
    } finally pending.clear()
  }

  def assertCnstr(expression: Expr): Unit =
    if (failure.isEmpty && !interrupted) record(List(Command.Assert(encoder.assertion(expression))))

  def push(): Unit = {
    if (failure.isEmpty) session.push()
    encoder.push()
    scopes = new Scope :: scopes
  }

  def pop(): Unit = {
    require(scopes.tail.nonEmpty, "pop without a matching push")
    val failed = failure.isDefined
    scopes = scopes.tail
    encoder.pop()
    if (!failed) session.pop()
    else if (failure.isEmpty) {
      session = new Session()
      for ((level, index) <- scopes.reverse.zipWithIndex) {
        if (index > 0) session.push()
        level.assertions.foreach(submit)
      }
    }
  }

  def reset(): Unit = {
    pending.clear()
    session = new Session()
    encoder = newEncoder()
    scopes = List(new Scope)
    interrupted = false
    resourceOut = false
  }

  def free(): Unit = reset()
  def interrupt(): Unit = interrupted = true

  def check(config: CheckConfiguration): config.Response[Model, Assumptions] =
    checkAssumptions(config)(OrderedSet.empty)

  def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[Model, Assumptions] = {
    resourceOut = false
    failure.foreach(e => throw e)
    if (interrupted) config.cast(Unknown)
    else if (assumptions.isEmpty) solve(config)(OrderedMap.empty)
    else {
      push()
      try {
        val named = assumptions.toSeq.zipWithIndex.map { case (e, i) => s"assumption_$i" -> e }.toOrderedMap
        record(named.toList.map { case (label, expr) =>
          val formula = encoder.assertion(expr)
          if (config.withUnsatAssumptions) Command.AssertNamed(label, formula) else Command.Assert(formula)
        })
        failure.foreach(e => throw e)
        solve(config)(named)
      } finally pop()
    }
  }

  private def solve(config: Configuration)(named: Map[String, Expr]): config.Response[Model, Assumptions] = {
    val solver = session.solver
    solver.produceModels = config.withModel

    val before = solver.spent
    var polls = 0
    var exhausted = false
    val answer = try context.timers.solvers.vik.check.run {
      solver.solve(() => {
        polls += 1
        if ((polls & 15) == 1) exhausted = limit.exists(solver.spent - before > _)
        !interrupted && !exhausted
      })
    } catch {
      case e: VikUnsupported =>
        val unsupported = new Unsupported(e.getMessage)
        scopes.head.failure = Some(unsupported)
        throw unsupported
    } finally counts :+= (solver.spent - before)

    val response = if (interrupted) Unknown else answer match {
      case solver.Result.Sat if config.withModel =>
        solver.model() match {
          case Some(model) => context.timers.solvers.vik.eval.run {
            SatWithModel(new VikModel(encoder, model)(using semantics).extract())
          }
          case None => Unknown
        }
      case solver.Result.Sat => Sat
      case solver.Result.Unsat if config.withUnsatAssumptions =>
        UnsatWithAssumptions(solver.unsatCore.flatMap(named.get).toOrderedSet)
      case solver.Result.Unsat => Unsat
      case solver.Result.Unknown(solver.Reason.Stopped) =>
        resourceOut = exhausted
        Unknown
      case solver.Result.Unknown(_) => Unknown
    }
    config.cast(response)
  }
}
