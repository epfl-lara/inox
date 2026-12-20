/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package combinators

import inox.solvers.SolverResponses._
import inox.collections.ConcurrentLookupMap

import scala.concurrent._
import scala.concurrent.duration._
import scala.concurrent.ExecutionContext.Implicits.global

trait PortfolioSolver extends Solver { self =>
  import context.{given, _}
  import program._
  import program.trees._

  final type SubSolver = Solver { val program: self.program.type }

  val solvers: Seq[SubSolver]
  val name = "Pfolio"

  // Used to report SMT Lib files <-> VCs correspondence
  override def getSmtLibFileId: Option[Int] = if solvers.isEmpty then None else solvers.head.getSmtLibFileId

  // Why the last check returned Unknown: only when no solver answered, as one of the solvers that
  // gave up (an answer makes the other solvers' reasons irrelevant)
  private var resourceOut: Boolean = false
  private var boundHit: Boolean = false

  override def resourceLimitReached: Boolean = resourceOut

  override def unrollBoundReached: Boolean = boundHit

  // The resources spent by the solver that answered the last check, if one did: those of the
  // other solvers depend on when they were interrupted, and are counted in other units
  private var winnerUsage: ResourceUsage = ResourceUsage.empty

  override def resourceUsage: ResourceUsage = winnerUsage

  protected var resultSolver: Option[Solver] = None

  private var tasks: Future[Unit] = Future(())

  private[combinators] def perform(task: => Unit): Unit = tasks = tasks map { _ =>
    try task
    catch {
      case e: (VirtualMachineError | LinkageError) =>
        throw PortfolioSolver.FatalSubSolverError(e)
    }
  }

  private def interruptBestEffort(): Unit =
    solvers.foreach(s => try s.interrupt() catch { case _: (Exception | VirtualMachineError | LinkageError) => () })

  override def getResultSolver = resultSolver

  /** How long a solver gets to stop once another one has answered, see `genericCheck`. */
  protected val stopTimeout: FiniteDuration = 10.seconds

  def declare(vd: ValDef): Unit = {
    perform { solvers.foreach(_.declare(vd)) }
  }

  def assertCnstr(expression: Expr): Unit = {
    perform { solvers.foreach(_.assertCnstr(expression)) }
  }

  override def dbg(msg: => Any) = solvers foreach (_.dbg(msg))

  private def genericCheck(config: Configuration)
                          (f: SubSolver => config.Response[Model, Assumptions]):
                           config.Response[Model, Assumptions] = {
    try Await.result(tasks, Duration.Inf)
    catch {
      case PortfolioSolver.FatalSubSolverError(cause) =>
        interruptBestEffort()
        throw cause
    }
    reporter.debug("Running portfolio check")
    resourceOut = false
    boundHit = false

    // solving
    val solverThreads = ConcurrentLookupMap.empty[Solver, Thread]
    val fs: Seq[Future[(SubSolver, config.Response[Model, Assumptions])]] = solvers.map { s =>
      Future {
        solverThreads(s) = Thread.currentThread()
        try {
          val result = f(s)
          (s, result)
        } catch {
          case _: StackOverflowError =>
            reporter.warning("Stack Overflow while running solver.check()!")
            (s, config.cast(Unknown))
          case e: (VirtualMachineError | LinkageError) =>
            // Scala Futures never complete on fatal JVM Errors, which would leave findFirst and
            // Await.ready waiting forever. Box the error so the Future completes and the portfolio
            // can interrupt sibling solvers and rethrow it.
            throw PortfolioSolver.FatalSubSolverError(e)
        }
      }
    }

    // with proofs, an unsat answer without a proof lets the other solvers keep working
    def proved(r: config.Response[Model, Assumptions]): Boolean = !config.withProof || !r.isUNSAT || (r match {
      case UnsatWithProof(Right(_)) => true
      case _ => false
    })

    def answer(s: SubSolver, r: config.Response[Model, Assumptions]) = {
      resultSolver = s.getResultSolver
      winnerUsage = s.resourceUsage
      resultSolver.foreach { solv =>
        reporter.debug("Solved with "+solv)
      }
      r
    }

    val res =
      (try {
        inox.utils.FutureUtils.findFirst(fs)(
          a => a._2 != Unknown && proved(a._2),
          failFast = _.isInstanceOf[PortfolioSolver.FatalSubSolverError]
        )
      } catch {
        case PortfolioSolver.FatalSubSolverError(cause) =>
          interruptBestEffort()
          throw cause
      }) match {
        case Some((s, r)) =>
          solvers.foreach(_.interrupt())
          answer(s, r)
        case None =>
          // Every check has completed: either a solver answered without a proof, or none answered
          fs.flatMap(_.value).collectFirst { case scala.util.Success(a) if a._2 != Unknown => a } match {
            case Some((s, r)) =>
              answer(s, r)
            case None =>
              reporter.debug("No solver succeeded")
              // The solvers' reasons describe this check
              resourceOut = solvers.exists(_.resourceLimitReached)
              boundHit = solvers.exists(_.unrollBoundReached)
              winnerUsage = ResourceUsage.empty
              config.cast(Unknown)
          }
      }

    // Wait for all the solvers to stop: a solver that is still running when its next check or its
    // free starts could be left in an invalid state (a Princess check would get stuck). The
    // interrupt kills the external solver processes at once, and the solvers check it in their
    // own code, including in their evaluators, so a solver stops within about the time its
    // process takes to release its memory (a second for 16 GB).
    fs.zip(solvers).foreach { case (fut, solver) =>
      try Await.ready(fut, stopTimeout)
      catch {
        case _: TimeoutException =>
          val where = solverThreads.get(solver) match {
            case Some(thread) =>
              val state = thread.getState
              val trace = thread.getStackTrace.map("    at " + _).mkString("\n")
              // The check may have returned between the timeout and the snapshot, after which the
              // thread moves on to other work and the trace says nothing about the solver. A future
              // that is still incomplete after the snapshot was incomplete during it.
              if (fut.isCompleted) "It stopped just after the timeout."
              else s"Its thread ${thread.getName} is $state at:\n$trace"
            case None =>
              "Its check has not started."
          }
          reporter.fatalError(
            s"Solver ${solver.name} in portfolio did not stop within $stopTimeout after being interrupted." +
            " Continuing could leave the solver in an invalid state, so the verification stops." +
            s" Please report this at https://github.com/epfl-lara/inox/issues with the trace below.\n$where")
      }
    }

    fs.flatMap(_.value).collectFirst {
      case scala.util.Failure(PortfolioSolver.FatalSubSolverError(cause)) => cause
    }.foreach(throw _)

    res
  }


  def check(config: CheckConfiguration): config.Response[Model, Assumptions] = {
    genericCheck(config)(subSolver => subSolver.check(config))
  }

  def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[Model, Assumptions] = {
    genericCheck(config)(subSolver => subSolver.checkAssumptions(config)(assumptions))
  }

  def push(): Unit = {
    perform { solvers.foreach(_.push()) }
  }

  def pop(): Unit = {
    perform { solvers.foreach(_.pop()) }
  }

  def free() = {
    perform { solvers.foreach(_.free()) }
  }

  def interrupt(): Unit = {
    solvers.foreach(_.interrupt())
  }

  def reset() = {
    perform { solvers.foreach(_.reset()) }
  }
}

object PortfolioSolver {
  private[combinators] final case class FatalSubSolverError(cause: Throwable) extends Exception(cause)
}
