/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package vik

import _root_.smtlib.interpreters.ProcessInterpreter
import _root_.smtlib.trees.Commands._
import _root_.smtlib.trees.CommandsResponses.{Error as SMTError, Success}
import _root_.smtlib.trees.Terms.SExpr

import java.io.{File, StringWriter}
import java.nio.file.{Files, Path}
import scala.util.Using
import scala.util.control.NonFatal

private object VikInterpreter {
  private val javaExecutable = new File(System.getProperty("java.home"), "bin/java").getPath

  private lazy val classpath: String = {
    val directory = Files.createTempDirectory("inox-vik-")
    directory.toFile.deleteOnExit()
    val jars = Using.resource(scala.io.Source.fromResource("inox/solvers/vik/classpath", getClass.getClassLoader)) {
      _.getLines().toVector
    }
    jars.map { jar =>
      val path = directory.resolve(jar)
      Using.resource(getClass.getResourceAsStream(s"/inox/solvers/vik/$jar"))(in => Files.copy(in, path))
      path.toFile.deleteOnExit()
      path.toString
    }.mkString(File.pathSeparator)
  }

  def start(): VikInterpreter = {
    val script = Files.createTempFile("inox-vik-", ".smt2")
    try new VikInterpreter(javaExecutable, Array("-Xss8m", "-cp", classpath, "inox.vik.Runner", script.toString), script)
    catch {
      case NonFatal(e) =>
        Files.deleteIfExists(script)
        throw e
    }
  }
}

/** Writes pending commands into a file, then asks the JVM running Vik to execute it. */
private final class VikInterpreter(javaExecutable: String, args: Array[String], script: Path)
  extends ProcessInterpreter(javaExecutable, args) {

  private val pending = new StringWriter
  private var failure: Option[SMTError] = None

  override def eval(cmd: SExpr): SExpr = {
    if (cmd == Reset()) {
      pending.getBuffer.setLength(0)
      failure = None
    }
    failure.getOrElse(evaluate(cmd))
  }

  private def evaluate(cmd: SExpr): SExpr = {
    printer.printSExpr(cmd, pending)
    pending.write("\n")

    cmd match {
      case _: DeclareFun | _: DeclareSort | _: DeclareDatatypes | _: Assert | _: Push | _: Pop => Success
      case _ =>
        try {
          Files.writeString(script, pending.toString)
          in.write("\n")
          in.flush()
          val answer = cmd match {
            case _: CheckSatAssuming => parser.parseCheckSatResponse
            case _ => parseResponseOf(cmd)
          }
          // A rejected batch may have applied some of its commands. Require reset before
          // taking any more commands so a later check cannot run with missing constraints.
          answer match {
            case error: SMTError => failure = Some(error)
            case _ => ()
          }
          answer
        } catch {
          case NonFatal(e) =>
            kill()
            val error = SMTError(s"Vik process failed: $e")
            failure = Some(error)
            error
        } finally pending.getBuffer.setLength(0)
    }
  }

  override def free(): Unit = {
    try super.free()
    finally Files.deleteIfExists(script)
  }
}
