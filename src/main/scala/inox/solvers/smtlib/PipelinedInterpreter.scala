/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package smtlib

import _root_.smtlib.interpreters.{BitwuzlaInterpreter, CVC4Interpreter, CVC5Interpreter, ProcessInterpreter, Z3Interpreter}
import _root_.smtlib.parser.Parser
import _root_.smtlib.trees.Terms.{SExpr, SList, SSymbol}
import _root_.smtlib.trees.Commands._
import _root_.smtlib.trees.CommandsResponses.{Error => SMTError, _}

import java.io.BufferedReader

/** A solver process that doesn't wait for the `success` of the commands that only answer that.
  *
  * Each command is otherwise a round trip to the process, and most commands are declarations and
  * assertions, which solvers handle in a few microseconds. [[send]] buffers such a command without
  * reading its answer, and the pending answers are read before the next command that is evaluated
  * (see [[eval]]). An error that one of them answered is then returned by [[pendingError]].
  *
  * The solver must answer `success` to these commands (`:print-success`).
  *
  * The commands that are sent are written to the process by another thread (see
  * [[PipelinedInterpreter.writers]]), while the answers are read by the thread of the solver: the
  * process blocks once the pipe of its output is full, and stops reading its input, so that a
  * thread that both writes the commands and reads their answers could wait on the process while
  * the process waits on it. This happens even with few commands when their answers are longer
  * than the commands themselves, such as errors, or when the pipes are small (16 KiB on macOS).
  */
trait PipelinedInterpreter extends ProcessInterpreter {

  private var pending = 0
  private var error: Option[String] = None

  // the commands that were sent and not yet handed to a writer
  private val buffer = new java.io.StringWriter

  // the commands that were handed to a writer, and whether one is writing them (both guarded by
  // `writes`), as well as the exception of the writes, if any
  private val writes = new java.util.ArrayDeque[String]
  private var writing = false
  @volatile private var writeError: Option[String] = None

  /** Whether `cmd` only answers `success` (or an error), so that it can be sent with [[send]]. */
  def pipelines(cmd: SExpr): Boolean = cmd match {
    case _: DeclareFun | _: DeclareConst | _: DeclareSort | _: DefineSort | _: DeclareDatatypes | _: Assert => true
    case _ => false
  }

  /** Buffers `cmd`, whose answer is read before the next command that is evaluated. */
  def send(cmd: SExpr): Unit = {
    buffered(cmd)
    pending += 1
    if (buffer.getBuffer.length >= PipelinedInterpreter.ChunkSize) handOff()
  }

  /** Buffers `cmd`, whose answer is then read by the caller (unlike with [[send]]). */
  protected def buffered(cmd: SExpr): Unit = {
    printer.printSExpr(cmd, buffer)
    buffer.write("\n")
  }

  /** Has a writer write the commands that were buffered to the process. */
  protected def handOff(): Unit = if (buffer.getBuffer.length > 0) {
    val chunk = buffer.toString
    buffer.getBuffer.setLength(0)
    writes.synchronized {
      writes.addLast(chunk)
      if (!writing) {
        writing = true
        PipelinedInterpreter.writers.execute(() => write())
      }
    }
  }

  // writes the commands handed to the writers, until there are none
  private def write(): Unit = {
    var done = false
    while (!done) {
      val chunk = writes.synchronized {
        val chunk = writes.pollFirst()
        if (chunk == null) {
          writing = false
          writes.notifyAll()
          done = true
        }
        chunk
      }
      if (chunk != null) try {
        in.write(chunk)
        in.flush()
      } catch {
        // as `eval` does, for instance once the process was killed by an interrupt
        case e: Exception =>
          if (writeError.isEmpty) writeError = Some("Solver encountered exception: " + e)
          writes.synchronized(writes.clear())
      }
    }
  }

  /** Reads the answers of the commands that were sent and not yet answered. */
  def flush(): Unit = if (pending > 0) {
    handOff()
    try {
      while (pending > 0) {
        pending -= 1
        parser.parseGenResponse match {
          case SMTError(msg) => recordError(msg)
          case _ =>
        }
      }
      // all the commands were answered, so that they were all written
      writes.synchronized(while (writing) writes.wait())
    } catch {
      case e: Exception =>
        pending = 0
        recordError("Solver encountered exception: " + e)
        // the answers can't be told apart anymore, and a writer could wait on the process forever
        kill()
    }
    writeError.foreach(recordError)
    writeError = None
  }

  protected def recordError(msg: String): Unit = if (error.isEmpty) error = Some(msg)

  /** The first error answered by a sent command since the last call, if any. */
  def pendingError(): Option[String] = {
    val res = error
    error = None
    res
  }

  /** Evaluates `command`, and returns its answer as the solver prints it, the next s-expression of
    * its output, such as for answers that the parser doesn't read (the proofs of cvc5). */
  def raw(command: String): String = {
    flush()
    in.write(command)
    in.write("\n")
    in.flush()

    val answer = new StringBuilder
    var depth = 0
    var done = false
    def next(): Char = {
      val c = out.read()
      if (c < 0) throw new java.io.IOException("The solver's output ended")
      answer += c.toChar
      c.toChar
    }
    // skips the whitespace before the answer
    var c = out.read()
    while (c >= 0 && c.toChar.isWhitespace) c = out.read()
    if (c < 0) throw new java.io.IOException("The solver's output ended")
    answer += c.toChar
    var ch = c.toChar
    while (!done) {
      ch match {
        case '(' => depth += 1
        case ')' => depth -= 1
        case '|' => while (next() != '|') {}
        case '"' => while (next() != '"') {}
        case ';' => while (next() != '\n') {}
        case _ =>
      }
      if (depth == 0 && (ch == ')' || ch.isWhitespace)) done = true
      else ch = next()
    }
    answer.toString.trim
  }

  override def eval(cmd: SExpr): SExpr = {
    flush()
    // a reset forgets the commands that were sent, and their errors with them: the process can
    // then be left in the pool (see [[ProcessPool]]) without an error for the next solver
    if (cmd == Reset()) error = None
    super.eval(cmd)
  }

  override def free(): Unit = {
    // a writer could be waiting on the process, which then doesn't read its `(exit)`
    if (writes.synchronized(writing)) kill()
    else super.free()
  }
}

object PipelinedInterpreter {
  /** The size of the chunks of commands that the writers write at once. */
  private val ChunkSize = 8192

  /** The threads that write the commands that are sent, which are created as needed. */
  private val writers = java.util.concurrent.Executors.newCachedThreadPool { (task: Runnable) =>
    // the thread only writes, so that a small stack is enough (the default can be large)
    val thread = new Thread(null, task, "smtlib-writer", 256 * 1024)
    thread.setDaemon(true)
    thread
  }
}

class PipelinedZ3Interpreter(executable: String, args: Array[String], parserCtor: BufferedReader => Parser)
  extends Z3Interpreter(executable, args, parserCtor = parserCtor) with PipelinedInterpreter {

  // whether the answer of the `(simplify true)` sent by [[resetLater]] is still to be read
  private var resetting = false

  override def flush(): Unit = {
    super.flush()
    if (resetting) {
      resetting = false
      try {
        parser.parseSExpr match {
          case SSymbol("true") =>
          case res => recordError("Unexpected answer to (simplify true): " + res)
        }
      } catch {
        case e: Exception => recordError("Solver encountered exception: " + e)
      }
    }
  }

  /** Resets the process without waiting for it, before it is left in the [[ProcessPool]].
    *
    * After a reset, Z3 only sets up its new context when it gets the next command, which takes
    * about a millisecond: `(simplify true)` has it do so while the process is idle, without
    * changing the state of its solver (a push and pop would, see `Z3_mk_solver`). The process is
    * then ready once [[awaitReset]] returns true.
    */
  def resetLater(): Unit = {
    // the last commands of a solver are usually evaluated, so that nothing is waited for here
    flush()
    pendingError()
    send(Reset())
    buffered(SList(SSymbol("simplify"), SSymbol("true")))
    handOff()
    resetting = true
  }

  /** Whether the reset sent by [[resetLater]] succeeded (otherwise, the process must be freed). */
  def awaitReset(): Boolean = {
    flush()
    pendingError().isEmpty
  }
}

class PipelinedCVC4Interpreter(executable: String, args: Array[String])
  extends CVC4Interpreter(executable, args) with PipelinedInterpreter {

  /** The resource units that the process spent so far (what `--rlimit-per` bounds), if it tells.
    *
    * cvc4 answers all its statistics (about a thousand), one per line, in an s-expression: the
    * lines are read as text until the s-expression is closed, rather than parsed.
    */
  def resourceUnitsUsed(): Option[Long] = {
    flush()
    try {
      in.write("(get-info :all-statistics)\n")
      in.flush()
      var depth = 0
      var started = false
      var units: Option[Long] = None
      while (!started || depth > 0) {
        val line = out.readLine()
        if (line == null) throw new java.io.EOFException
        if (units.isEmpty) {
          units = PipelinedCVC4Interpreter.resourceUnits.findFirstMatchIn(line).map(_.group(1).toLong)
        }
        var inString = false
        for (c <- line) c match {
          case '"' => inString = !inString
          case '(' if !inString => depth += 1; started = true
          case ')' if !inString => depth -= 1
          case _ =>
        }
      }
      units
    } catch {
      // for instance once the process was killed by an interrupt
      case _: Exception => None
    }
  }
}

object PipelinedCVC4Interpreter {
  private val resourceUnits = """"smt::SmtEngine::resourceUnitsUsed" (\d+)""".r
}

class PipelinedCVC5Interpreter(executable: String, args: Array[String])
  extends CVC5Interpreter(executable, args) with PipelinedInterpreter {

  /** Resets the process without waiting for it, before it is left in the [[ProcessPool]].
    *
    * A reset brings cvc5 back to its state at startup: the options of its command line are kept,
    * those set since are undone, and its statistics (including the resource units) start over.
    * The process is then ready once [[awaitReset]] returns true.
    */
  def resetLater(): Unit = {
    // the last commands of a solver are usually evaluated, so that nothing is waited for here
    flush()
    pendingError()
    send(Reset())
    handOff()
  }

  /** Whether the reset sent by [[resetLater]] succeeded (otherwise, the process must be freed). */
  def awaitReset(): Boolean = {
    flush()
    pendingError().isEmpty
  }

  /** The resource units that the process spent so far (what `--rlimit-per` bounds), if it tells.
    *
    * cvc5 only gives this counter among all its statistics, which it answers on one line and
    * which aren't valid SMT-LIB s-expressions (`{ }`, `0ms`): the line is read as text rather than
    * parsed.
    */
  def resourceUnitsUsed(): Option[Long] = {
    flush()
    try {
      in.write("(get-info :all-statistics)\n")
      in.flush()
      // the end of the line of the previous answer may not have been read yet
      val answer = Iterator.continually(out.readLine()).dropWhile(line => line != null && line.isBlank).next()
      Option(answer).flatMap(PipelinedCVC5Interpreter.resourceUnits.findFirstMatchIn).map(_.group(1).toLong)
    } catch {
      // for instance once the process was killed by an interrupt
      case _: Exception => None
    }
  }
}

object PipelinedCVC5Interpreter {
  private val resourceUnits = """"resource::resourceUnitsUsed" (\d+)""".r
}

class PipelinedBitwuzlaInterpreter(executable: String, args: Array[String])
  extends BitwuzlaInterpreter(executable, args) with PipelinedInterpreter
