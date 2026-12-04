/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package smtlib

import inox.collections.*

import java.io.{BufferedInputStream, BufferedOutputStream, DataInputStream, DataOutputStream, EOFException, File}
import java.io.{FileInputStream, FileOutputStream}
import java.nio.charset.StandardCharsets.UTF_8
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicLong

/** The answers that SMT-LIB solver processes gave, kept on disk, so that a later run that sends the
  * same commands gets them back without solving anything (`--smt-cache=DIR`).
  *
  * An answer is keyed by its solver session up to the command it answers: the solver, its version
  * and command line, and every command sent before it in the session. As the commands that Inox
  * sends next only depend on the answers that it got, a run that answers all the queries of a
  * session from the cache gets the same results as the run that filled it, as long as the solver
  * answers the same queries the same way. Only the answers that don't depend on the time it took
  * to get them are kept: `sat` and `unsat`, `unknown` when the solver has a resource limit
  * (`--z3-rlimit`, `--cvc5-rlimit`, which is part of the key) as its checks then stop after the same
  * work, and the answers to the queries that follow them, such as models. The answers of checks that
  * were interrupted, by a timeout for instance, and errors are not kept.
  *
  * A directory holds the files of several runs, which are all read when the cache is first used.
  * Each run (each JVM) writes a file of its own, with the answers that it got from the solvers and
  * the ones that it found in the cache, so that the files of a run hold all that the run used: the
  * older files can be removed to keep the cache from growing. Each run also adds what the cache did
  * (hits, misses and answers stored) to the file `stats.log` of the directory.
  *
  * The cache also keeps the time that the solver took to give each answer, so that the time that a
  * run saved, by getting answers from the cache, can be told (see [[SMTCache.track]]).
  */
final class SMTCache private (val directory: File) {
  import SMTCache._

  // the answers, with the nanoseconds that the solver took to give them
  private val answers = ConcurrentLookupMap.empty[String, (String, Long)]
  // the keys written to the file of this run
  private val written = ConcurrentHashMap.newKeySet[String]

  private val hitCount = new AtomicLong
  private val missCount = new AtomicLong
  private val storeCount = new AtomicLong

  /** The number of answers that were found in the cache, that were not, and that were added to it. */
  def hits: Long = hitCount.get
  def misses: Long = missCount.get
  def stored: Long = storeCount.get

  /** The number of answers known to the cache. */
  def size: Int = answers.size

  load()

  private def load(): Unit = {
    val files = Option(directory.listFiles()).toSeq.flatten.filter(_.getName.endsWith(Extension))
    for (file <- files) {
      // another run may remove a file between the listing and here
      val in = try new DataInputStream(new BufferedInputStream(new FileInputStream(file)))
        catch { case _: java.io.IOException => null }
      if (in != null) try {
        val magic = new Array[Byte](Magic.length)
        in.readFully(magic)
        if (java.util.Arrays.equals(magic, Magic)) while (true) {
          val key = new Array[Byte](KeySize)
          in.readFully(key)
          val nanos = in.readLong()
          val length = in.readInt()
          if (length < 0 || length > MaxAnswerSize) throw new java.io.IOException(s"corrupt answer in $file")
          val answer = new Array[Byte](length)
          in.readFully(answer)
          answers(hex(key)) = (new String(answer, UTF_8), nanos max 0L)
        }
      } catch {
        // the end of the file, or of the part of it that a run that was stopped wrote
        case _: EOFException =>
        // a file that can't be read only loses its answers, which are solved again
        case _: java.io.IOException =>
      } finally in.close()
    }
  }

  // the file of this run, created when the first answer is written
  private var out: DataOutputStream = null

  private def write(key: String, answer: String, nanos: Long): Unit = if (written.add(key)) synchronized {
    if (out == null) {
      directory.mkdirs()
      // java.time and java.util.UUID are missing on Scala Native
      val name = s"${System.currentTimeMillis()}-${scala.util.Random.alphanumeric.take(16).mkString}$Extension"
      out = new DataOutputStream(new BufferedOutputStream(new FileOutputStream(new File(directory, name))))
      out.write(Magic)
    }
    val bytes = answer.getBytes(UTF_8)
    out.write(java.util.HexFormat.of().parseHex(key))
    out.writeLong(nanos)
    out.writeInt(bytes.length)
    out.write(bytes)
    // a run can be stopped at any point, and the answers it wrote must be readable
    out.flush()
  }

  /** The answer to the query whose session has the key `key`, if it is known. */
  def lookup(key: String): Option[String] = lookupTimed(key).map(_._1)

  /** The answer to the query whose session has the key `key`, with the nanoseconds that the solver
    * took to give it, if it is known. */
  def lookupTimed(key: String): Option[(String, Long)] = answers.get(key) match {
    case some @ Some((answer, nanos)) =>
      hitCount.incrementAndGet()
      write(key, answer, nanos)
      some
    case None =>
      missCount.incrementAndGet()
      None
  }

  /** Adds the answer to the query whose session has the key `key`, which the solver gave in `nanos`
    * nanoseconds. */
  def store(key: String, answer: String, nanos: Long = 0L): Unit = {
    if (answers.putIfAbsent(key, (answer, nanos)).isEmpty) storeCount.incrementAndGet()
    write(key, answer, answers.get(key).fold(nanos)(_._2))
  }

  /** A session of a solver whose process is identified by `identity`, see [[SMTCache]]. */
  def session(identity: Seq[String]): Session = new Session(identity, None)

  /** A session as [[session]] makes, whose lookups also count in the counts of `ctx`, if they are
    * tracked, see [[SMTCache.track]]. */
  def session(identity: Seq[String], ctx: Context): Session = new Session(identity, tracked(ctx))

  final class Session private[SMTCache] (identity: Seq[String], counts: Option[Counts]) {
    private val digest = new inox.utils.Sha256
    (Version +: identity).foreach(add)

    /** Adds `command`, as it is printed, to the session. */
    def add(command: String): Unit = {
      digest.update(command.getBytes(UTF_8))
      digest.update(0.toByte)
    }

    /** Adds the command that `print` writes to the session, as [[add]] adds its
      * text, without building the text, and returns the start of it, which tells its [[Kind]]. */
    def addPrinted(print: java.io.Writer => Unit): String = {
      val writer = new DigestWriter(digest)
      print(writer)
      writer.flush()
      digest.update(0.toByte)
      writer.prefix.toString
    }

    /** The key of the session so far. */
    def key: String = hex(digest.digest())

    def cache: SMTCache = SMTCache.this

    /** Looks up the answer to the query whose session has the key `key`, as [[SMTCache.lookup]]
      * does, and counts it in the counts of the context of the session. */
    def lookup(key: String): Option[String] = {
      val res = cache.lookupTimed(key)
      for (c <- counts) res match {
        case Some((_, nanos)) => c.hits.incrementAndGet(); c.saved.addAndGet(nanos)
        case None => c.misses.incrementAndGet()
      }
      res.map(_._1)
    }

    /** Counts `nanos` in the time that the context of the session spent sending the commands that
      * the cache answered to the solver again (see [[SMTCache.Stats]]). */
    def replayed(nanos: Long): Unit = counts.foreach(_.replayed.addAndGet(nanos))
  }
}

/** Adds the UTF-8 encoding of what is written to `digest`, as `String.getBytes(UTF_8)` encodes it,
  * and keeps the first characters. */
private final class DigestWriter(digest: inox.utils.Sha256) extends java.io.Writer {
  val prefix = new java.lang.StringBuilder
  private var high: Char = 0

  private def byte(b: Int): Unit = digest.update(b.toByte)

  private def char(c: Char): Unit = {
    if (prefix.length < DigestWriter.PrefixLength) prefix.append(c)
    if (high != 0) {
      val h = high
      high = 0
      if (Character.isLowSurrogate(c)) {
        val cp = Character.toCodePoint(h, c)
        byte(0xf0 | (cp >> 18)); byte(0x80 | ((cp >> 12) & 0x3f)); byte(0x80 | ((cp >> 6) & 0x3f)); byte(0x80 | (cp & 0x3f))
        return
      } else byte('?')
    }
    if (Character.isHighSurrogate(c)) high = c
    else if (Character.isLowSurrogate(c)) byte('?')
    else if (c < 0x80) byte(c)
    else if (c < 0x800) { byte(0xc0 | (c >> 6)); byte(0x80 | (c & 0x3f)) }
    else { byte(0xe0 | (c >> 12)); byte(0x80 | ((c >> 6) & 0x3f)); byte(0x80 | (c & 0x3f)) }
  }

  override def write(c: Int): Unit = char(c.toChar)
  override def write(cbuf: Array[Char], off: Int, len: Int): Unit = {
    var i = off
    while (i < off + len) { char(cbuf(i)); i += 1 }
  }
  override def write(str: String, off: Int, len: Int): Unit = {
    var i = off
    while (i < off + len) { char(str.charAt(i)); i += 1 }
  }
  override def flush(): Unit = if (high != 0) { high = 0; byte('?') }
  override def close(): Unit = flush()
}

private object DigestWriter {
  val PrefixLength = 64
}

object SMTCache {
  // part of every key, to be changed when the answers that the cache keeps change
  private val Version = "inox-smt-cache-1"
  private val Magic = "INOXSMT2".getBytes(UTF_8)
  private val Extension = ".smtcache"
  private val KeySize = 32
  // larger than any answer that a run writes, to stop at a corrupt length
  private val MaxAnswerSize = 1 << 30

  private def hex(bytes: Array[Byte]): String = java.util.HexFormat.of().formatHex(bytes)

  private val caches = new ConcurrentHashMap[File, SMTCache]  // scalafix:ok NoHashCollections; one cache per directory and their stats lines are independent

  /** The cache of the directory `dir`, the same for all the solvers of the JVM. */
  def apply(dir: File): SMTCache = {
    val cache = caches.computeIfAbsent(dir.getAbsoluteFile, new SMTCache(_))
    shutdownHook
    cache
  }

  /** The system property that turns the cache on, for the runs that can't pass `--smt-cache`, such
    * as the tests of a project that uses Inox. */
  val property = "inox.smt-cache"

  /** The cache that the solvers of `ctx` use, if any: that of `--smt-cache`, or of the directory
    * given by the system property [[property]]. */
  def forContext(ctx: Context): Option[SMTCache] = {
    val dir = ctx.options.findOptionOrDefault(optSMTCache)
    if (dir.nonEmpty) Some(SMTCache(new File(dir)))
    else sys.props.get(property).filter(_.nonEmpty).map(d => SMTCache(new File(d)))
  }

  /** The hits and misses of the lookups of the solvers of a context, with the nanoseconds that the
    * solvers took to give the answers of the hits when they were stored (`saved`), and those that
    * the solvers of the context spent solving again the checks that the cache answered, when they
    * went beyond the answers of the cache (`replayed`): without the cache, the solvers of the
    * context would have taken about `saved - replayed` nanoseconds more. */
  final case class Stats(hits: Long, misses: Long, saved: Long = 0L, replayed: Long = 0L)

  private final class Counts {
    val hits = new AtomicLong
    val misses = new AtomicLong
    val saved = new AtomicLong
    val replayed = new AtomicLong
  }

  // The counts of the tracked contexts, by the interrupt manager that a context shares with the
  // copies made from it, such as those of `withOpts`: the solvers of a run use such copies.
  private val counts = new ConcurrentHashMap[AnyRef, Counts]  // scalafix:ok NoHashCollections; keyed by identity, no iteration

  private def tracked(ctx: Context): Option[Counts] = Option(counts.get(ctx.interruptManager))

  /** Counts the hits and misses of the solvers of `ctx`, and of the contexts copied from it, until
    * [[untrack]], such as for each test of a suite. */
  def track(ctx: Context): Unit = { counts.putIfAbsent(ctx.interruptManager, new Counts); () }

  /** Stops counting the hits and misses of `ctx`, and returns them, if they were counted. */
  def untrack(ctx: Context): Option[Stats] =
    Option(counts.remove(ctx.interruptManager)).map(c => Stats(c.hits.get, c.misses.get, c.saved.get, c.replayed.get))

  private val versions = ConcurrentLookupMap.empty[String, Option[String]]

  /** What `executable --version` prints, if it runs, so that a new version of a solver doesn't use
    * the answers of the previous one. */
  def solverVersion(executable: String): Option[String] = versions.computeIfAbsent(executable)(exe =>
    try {
      val process = new ProcessBuilder(exe, "--version").redirectErrorStream(true).start()
      process.getOutputStream.close()
      val output = new String(process.getInputStream.readAllBytes(), UTF_8).trim
      if (process.waitFor() == 0 && output.nonEmpty) Some(output) else None
    } catch { case _: Exception => None }
  )

  /** The kinds of commands of the cache: those that change the state of the solver and only answer
    * `success`, which the cache doesn't need to send to the solver until it misses a query, the
    * queries, whose answers it keeps, and the others, which are always sent to the solver. */
  private[smtlib] enum Kind {
    case State, Check, Query, Other
  }

  private val stateCommands = LookupSet(
    "declare-fun", "declare-const", "declare-sort", "define-sort", "declare-datatype", "declare-datatypes",
    "define-fun", "define-fun-rec", "define-funs-rec", "assert", "push", "pop", "reset", "reset-assertions",
    "set-option", "set-info", "set-logic")

  /** The kind of `command`, as printed. */
  private[smtlib] def kind(command: String): Kind = {
    val head = command.dropWhile(c => c == '(' || c.isWhitespace).takeWhile(c => !c.isWhitespace && c != '(' && c != ')')
    if (stateCommands(head)) Kind.State
    else if (head.startsWith("check-sat")) Kind.Check
    else if (head.startsWith("get-") || head == CountCommand) Kind.Query
    else Kind.Other
  }

  /** The head of the commands that stand for the counts that a solver gets from its process without
    * a command, such as the resources it spent, so that the cache can answer them too. */
  private[smtlib] val CountCommand = "inox-count"

  // what each cache did, written at the end of the run next to its file
  private lazy val shutdownHook: Unit = Runtime.getRuntime.addShutdownHook(new Thread(() =>
    caches.values.forEach { cache =>
      if (cache.hits + cache.misses > 0) try {
        cache.synchronized { if (cache.out != null) cache.out.close() }
        val stats = new File(cache.directory, "stats.log")
        val w = new java.io.FileWriter(stats, true)
        try w.write(s"hits=${cache.hits} misses=${cache.misses} stored=${cache.stored} known=${cache.size}\n")
        finally w.close()
      } catch { case _: Exception => }
    }
  ))
}

/** The directory of the SMT-LIB answer cache (see [[SMTCache]]), none if empty. */
object optSMTCache extends StringOptionDef("smt-cache", "", "DIR")
