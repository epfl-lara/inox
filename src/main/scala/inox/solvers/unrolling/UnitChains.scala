/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import utils._
import inox.collections.*

import scala.collection.mutable

/** The structure of a term, as far as unit propagation looks into it (see [[UnitChains]]). */
enum Shape[+T] {
  case Not(x: T)
  case And(xs: Seq[T])
  case Or(xs: Seq[T])
  case Implies(premise: T, conclusion: T)
  case Equals(left: T, right: T)
  case Ite(condition: T, thenn: T, elze: T)
  case Literal(value: Boolean)
  case Atom
}

/** Unit propagation over clauses that hold, as `UDerives` of
  * `proofs/lean/Inox/Rules/Coverage/UnitPaths.lean` states it: a clause is true, the operand of a
  * negation has the other value, the operands of a true conjunction (of a false disjunction) are
  * true (false), the last unknown operand of a false conjunction (of a true disjunction) is false
  * (true), the conclusion of a true implication whose premise is true is true and the premise of
  * one whose conclusion is false is false, a side of a true
  * equality has the value of the other side, and a side of a false equality the other value of the
  * other side, where the other side is known or a constant, and a conditional whose condition is known has the
  * value of the branch it takes. [[clashes]] asks whether some literals, with the clauses, make a
  * term both true and false, or make `true` false or `false` true (`Chained` in
  * `proofs/lean/Inox/Rules/Coverage/Chains.lean`).
  *
  * The clauses only grow between [[push]] and [[pop]], and what they give is kept, so each
  * question only propagates its own literals. */
final class UnitChains[T](shape: T => Shape[T]) extends IncrementalState {
  import Shape._

  /** The values that the clauses give. */
  private val base = MutableOrderedMap.empty[T, Boolean]
  /** The terms that `base` gives a value, in order, to undo them on [[pop]]. */
  private val trail = mutable.ArrayBuffer.empty[T]
  private var marks: List[(Int, Boolean)] = Nil
  /** Whether the clauses themselves clash. */
  private var inconsistent = false

  /** The terms of which each term is an operand. It only grows: a parent that has no value is
    * never looked at. */
  private val parents = MutableOrderedMap.empty[T, mutable.ArrayBuffer[T]]
  private val indexed = mutable.LinkedHashSet.empty[T]
  private val shapes = MutableOrderedMap.empty[T, Shape[T]]

  private def shapeOf(t: T): Shape[T] = shapes.getOrElseUpdate(t, shape(t))

  private def children(s: Shape[T]): Seq[T] = s match {
    case Not(x) => Seq(x)
    case And(xs) => xs
    case Or(xs) => xs
    case Implies(a, b) => Seq(a, b)
    case Equals(a, b) => Seq(a, b)
    case Ite(c, a, b) => Seq(c, a, b)
    case _ => Seq.empty
  }

  private def index(t: T): Unit = {
    val work = mutable.Stack(t)
    while (work.nonEmpty) {
      val u = work.pop()
      if (indexed.add(u)) for (c <- children(shapeOf(u))) {
        parents.getOrElseUpdate(c, mutable.ArrayBuffer.empty) += u
        work.push(c)
      }
    }
  }

  /** Propagates `start` over `values`, in which `set` records a value; returns whether some term
    * gets both values. */
  private def propagate(start: Seq[(T, Boolean)], get: T => Option[Boolean],
                        set: (T, Boolean) => Unit): Boolean = {
    val queue = mutable.Queue.empty[T]
    var clash = false

    def assign(t: T, v: Boolean): Unit = if (!clash) get(t) match {
      case Some(w) => if (w != v) clash = true
      case None =>
        set(t, v)
        queue += t
    }

    // looks at `t`, which has the value `v`, and at what it gives
    def examine(t: T, v: Boolean): Unit = shapeOf(t) match {
      case Literal(b) => if (b != v) clash = true
      case Not(x) => assign(x, !v)
      case And(xs) =>
        if (v) xs.foreach(assign(_, true))
        else xs.filter(x => !get(x).contains(true)) match {
          case Seq() => clash = true
          case Seq(x) => assign(x, false)
          case _ =>
        }
      case Or(xs) =>
        if (!v) xs.foreach(assign(_, false))
        else xs.filter(x => !get(x).contains(false)) match {
          case Seq() => clash = true
          case Seq(x) => assign(x, true)
          case _ =>
        }
      case Implies(a, b) =>
        // and the premise of a true implication whose conclusion is false is false (`impT_F`)
        if (v && get(a).contains(true)) assign(b, true)
        if (v && get(b).contains(false)) assign(a, false)
      case Equals(a, b) =>
        // a side that is a constant only counts here (`eqT_const`, `eqF_const` in `Chain`)
        def value(x: T): Option[Boolean] = shapeOf(x) match {
          case Literal(w) => Some(w)
          case _ => get(x)
        }
        value(a).foreach(w => assign(b, if (v) w else !w))
        value(b).foreach(w => assign(a, if (v) w else !w))
      case Ite(c, a, b) => get(c) match {
        case Some(true) => assign(a, v)
        case Some(false) => assign(b, v)
        case None =>
      }
      case Atom =>
    }

    for ((t, v) <- start) { index(t); assign(t, v) }
    while (queue.nonEmpty && !clash) {
      val t = queue.dequeue()
      val v = get(t).get
      examine(t, v)
      for (ps <- parents.get(t); p <- ps; pv <- get(p) if !clash) examine(p, pv)
    }
    clash
  }

  /** Adds a clause that holds. */
  def add(clause: T): Unit = if (!inconsistent) {
    if (propagate(Seq(clause -> true), base.get, (t, v) => { base(t) = v; trail += t })) inconsistent = true
  }

  /** Whether the literals `start`, with the clauses, make some term both true and false. */
  def clashes(start: Seq[(T, Boolean)]): Boolean = inconsistent || {
    val local = MutableOrderedMap.empty[T, Boolean]
    propagate(start, t => local.get(t).orElse(base.get(t)), (t, v) => local(t) = v)
  }

  def push(): Unit = marks ::= (trail.size -> inconsistent)
  def pop(): Unit = marks match {
    case (n, inc) :: rest =>
      for (t <- trail.view.drop(n)) base -= t
      trail.dropRightInPlace(trail.size - n)
      inconsistent = inc
      marks = rest
    case Nil => clear()
  }
  def clear(): Unit = { base.clear(); trail.clear(); marks = Nil; inconsistent = false }
  def reset(): Unit = clear()
}

/** Which kinds of facts [[RuleChecker]] checks to be chained (`Chained`), which of them fail the
  * check, and how many of each are chained, for a report.
  *
  * The system property `inox.chains.fail` lists the kinds that fail, separated by commas (`all`
  * for all of them), and `inox.chains.report` names a file to which the counts are written when the
  * JVM exits, and every ten seconds while it runs. */
object ChainCheck {
  val kinds: Set[String] = OrderedSet("Enables", "Typed", "Holds", "Congruence", "Unreachable", "Dispatched")

  /** The kinds of which every fact that the suites make is chained. */
  val chainedKinds: Set[String] = OrderedSet.empty

  lazy val failing: Set[String] = sys.props.get("inox.chains.fail") match {
    case Some("all") => kinds
    case Some(s) => s.split(",").map(_.trim).filter(_.nonEmpty).toOrderedSet
    case None => chainedKinds
  }

  private final class Counts {
    var bySteps = 0
    var byAll = 0
    var none = 0
    val samples = mutable.ArrayBuffer.empty[String]
    val allSamples = mutable.ArrayBuffer.empty[String]
  }

  private val counts = MutableOrderedMap.empty[String, Counts]

  private lazy val report: Option[String] = sys.props.get("inox.chains.report").map { file =>
    Runtime.getRuntime.addShutdownHook(new Thread(() => write(file)))
    file
  }
  private var written = 0L

  def record(kind: String, bySteps: Boolean, byAll: Boolean, clause: => String): Unit =
    if (report.isDefined) synchronized {
      val c = counts.getOrElseUpdate(kind, new Counts)
      if (bySteps) c.bySteps += 1
      else if (byAll) {
        c.byAll += 1
        if (c.allSamples.size < 20) c.allSamples += clause.take(400)
      } else {
        c.none += 1
        if (c.samples.size < 40) c.samples += clause.take(400)
      }
      val now = System.currentTimeMillis()
      if (now - written > 10000) { written = now; write(report.get) }
    }

  /** Whether the facts are checked again when the solver refutes. */
  def active: Boolean = report.isDefined || failing.nonEmpty

  /** The facts that were checked again when the solver refuted, and whether one of the checks
    * chained them, by their clause. */
  private val atRefutation = MutableOrderedMap.empty[AnyRef, (String, Boolean, String)]

  /** Whether the fact `clause` is yet to be chained when the solver refutes. */
  def unseen(clause: AnyRef): Boolean = synchronized { !atRefutation.get(clause).exists(_._2) }

  def recordAtRefutation(label: String, chained: Boolean, clause: AnyRef, shown: => String): Unit =
    if (report.isDefined) synchronized {
      atRefutation(clause) = (label, chained, if (chained) "" else shown.take(400))
    }

  private var orderChecks = 0
  private var orderSteps = 0L
  private var orderCycles = 0
  private var orderFailures = 0
  private val orderSamples = mutable.ArrayBuffer.empty[String]

  /** Records a check of the order of `steps` steps, with `cycles` cycles, of which `left` remain
    * without what the blockers of calls mention. */
  def recordOrder(steps: Int, cycles: Int, left: Int, sample: => Option[String]): Unit =
    if (report.isDefined) synchronized {
      orderChecks += 1
      orderSteps += steps
      if (cycles > 0) orderCycles += 1
      if (left > 0) orderFailures += 1
      if (left > 0 || cycles > 0 && orderSamples.size < 20) orderSamples ++= sample.map(s => (if (left > 0) "LEFT " else "") + s.take(1500))
    }

  private val cuts = mutable.LinkedHashMap.empty[String, (Int, mutable.ArrayBuffer[String])]

  /** Records a conjunct of kind `kind` that is left out of the blocker of a target that starts a
    * template, in a loop (see `cutLoops` in `proofs/lean/Inox/Rules/Arrange.lean`). */
  def recordCut(kind: String, sample: => String): Unit =
    if (report.isDefined) synchronized {
      val (n, samples) = cuts.getOrElse(kind, (0, mutable.ArrayBuffer.empty[String]))
      if (samples.size < 10) samples += sample.take(600)
      cuts(kind) = (n + 1, samples)
    }

  private var monoBlocks = 0
  private val monoKinds = mutable.LinkedHashMap.empty[String, (Int, mutable.ArrayBuffer[String])]

  /** Records a block of steps that depend on each other, with the kinds of its steps that aren't
    * monotone in its symbols (`blockMonoB` in `proofs/lean/Inox/Rules/Blocks.lean`). */
  def recordMono(breaks: Seq[String], sample: => String): Unit =
    if (report.isDefined) synchronized {
      monoBlocks += 1
      for (kind <- breaks.distinct) {
        val (n, samples) = monoKinds.getOrElse(kind, (0, mutable.ArrayBuffer.empty[String]))
        if (samples.size < 10) samples += sample.take(1500)
        monoKinds(kind) = (n + 1, samples)
      }
    }

  private def write(file: String): Unit = synchronized {
    val out = new java.io.PrintWriter(new java.io.FileWriter(file))
    try {
      for ((kind, c) <- counts) {
        out.println(s"KIND $kind bySteps=${c.bySteps} byAllClauses=${c.byAll} none=${c.none}")
        for (s <- c.allSamples) out.println(s"  ALL  $kind $s")
        for (s <- c.samples) out.println(s"  NONE $kind $s")
      }
      val byLabel = atRefutation.values.orderedGroupBy(_._1)
      for ((label, vs) <- byLabel.toSeq.sortBy(_._1)) {
        val (yes, no) = vs.partition(_._2)
        out.println(s"REFUTATION $label chained=${yes.size} none=${no.size}")
        for ((_, _, s) <- no.take(30)) out.println(s"  NONE $label $s")
      }
      out.println(s"ORDER checks=$orderChecks steps=$orderSteps withCycles=$orderCycles withoutOrder=$orderFailures")
      for (s <- orderSamples) out.println(s"  CYCLE $s")
      for ((kind, (n, samples)) <- cuts) {
        out.println(s"CUT $kind $n")
        for (s <- samples) out.println(s"  CUT $kind $s")
      }
      out.println(s"MONO blocks=$monoBlocks")
      for ((kind, (n, samples)) <- monoKinds) {
        out.println(s"MONO $kind $n")
        for (s <- samples) out.println(s"  MONO $kind $s")
      }
    } finally out.close()
  }
}
