/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package princess

import java.io.File
import java.net.URLClassLoader

import _root_.smtlib.interpreters.ProcessInterpreter
import _root_.smtlib.theories.Core.BoolSort
import _root_.smtlib.trees.Commands._
import _root_.smtlib.trees.CommandsResponses.{CheckSatStatus, Success, UnsatStatus}
import _root_.smtlib.trees.Terms.{Attribute, SExpr, SKeyword, SSymbol, Sort}

import inox.collections.OrderedSet
import smtlib.{DebugSectionSMT, PipelinedInterpreter, ProcessPool, SMTLIBSolver}
import SolverResponses._

private object PrincessProcess {
  val executable: String = new File(System.getProperty("java.home"), "bin/java").getPath
  val options: Seq[String] = Seq("+quiet", "+stdin", "+incremental")

  // In embedded runs (including sbt), the project dependencies live in child class loaders.
  private lazy val classpath: String = {
    val loaderPaths = Iterator.iterate(getClass.getClassLoader)(_.getParent).takeWhile(_ != null)
      .collect { case loader: URLClassLoader => loader }
      .flatMap(_.getURLs.iterator)
      .filter(_.getProtocol == "file")
      .map(url => new File(url.toURI).getPath)
    val systemPaths = System.getProperty("java.class.path", "").split(File.pathSeparator)
    (loaderPaths ++ systemPaths).filter(_.nonEmpty).toSeq.distinct.mkString(File.pathSeparator)
  }

  val key: Seq[String] = "princess" +: options

  def start(): ProcessInterpreter =
    new ProcessInterpreter(executable,
      (Seq("-Xss8m", "-cp", classpath, "ap.CmdlMain") ++ options).toArray) with PipelinedInterpreter
}

/** Princess through its SMT-LIB interpreter, in a process of its own. The strings of the
  * interpreter have the 0x10000 characters of the BMP, which no option changes: they are those of
  * Inox under `--strings-bmp`, and lists of characters otherwise (see `theories.Princess`). */
private[solvers] trait SMTPrincessSolver extends SMTLIBSolver {
  import context.{given, _}
  import program.trees._

  def targetName = "princess"
  protected def interpreterOpts = PrincessProcess.options

  override protected val interpreter: ProcessInterpreter =
    ProcessPool.take(PrincessProcess.key).getOrElse {
      reporter.debug("Invoking Princess with " + interpreterOpts.mkString(" "))(using DebugSectionSMT)
      PrincessProcess.start()
    }

  override protected def initialize(): Unit = {
    emit(SetOption(PrintSuccess(true)))
    emit(SetOption(ProduceModels(true)))
  }
  initialize()

  override protected def recycle(): Boolean = {
    // Reset also clears :print-success, which initialize enables for the next solver.
    if (interpreter.eval(Reset()) == Success) {
      ProcessPool.give(PrincessProcess.key, interpreter)
      true
    } else false
  }

  // Princess has no resource limit counter.
  override protected def updateResourceOut(): Unit = ()
  override protected def smtCacheIdentity: Option[Seq[String]] = None

  private def isDatatype(sort: Sort): Boolean = sorts.getA(sort).exists {
    case _: ADTType | _: TupleType | _: TypeParameter | UnitType() => true
    case _ => false
  }

  private def encodeAsPredicates(enabled: Boolean) =
    super.emit(SetOption(AttributeOption(
      Attribute(SKeyword("boolean-functions-as-predicates"), Some(SSymbol(enabled.toString))))))

  override def emit(cmd: SExpr, rawOut: Boolean = false): SExpr = cmd match {
    case DeclareFun(_, args, BoolSort()) if args.exists(isDatatype) =>
      // Princess can fail to print a negative Boolean function application with datatype
      // arguments in get-model. Its predicate encoding prints these models correctly.
      encodeAsPredicates(true)
      try super.emit(cmd, rawOut)
      finally encodeAsPredicates(false)
    case _ => super.emit(cmd, rawOut)
  }

  // Princess supports scopes and check-sat. Read the model before popping the assumptions.
  override def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[Model, Assumptions] = {
    if (assumptions.nonEmpty) push()
    try {
      assumptions.foreach(assertCnstr)
      clearResourceOut()
      emitCheck(CheckSat()) match {
        case CheckSatStatus(UnsatStatus) if config.withUnsatAssumptions =>
          config.cast(UnsatWithAssumptions(OrderedSet.empty))
        case res => extractResponse(config, res, assumptions)
      }
    } finally {
      if (assumptions.nonEmpty) pop()
    }
  }
}
