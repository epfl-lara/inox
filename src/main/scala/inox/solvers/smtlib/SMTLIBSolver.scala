/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import inox.collections.*


import _root_.smtlib.trees.Commands.{FunDef => SMTFunDef, _}
import _root_.smtlib.trees.Terms.{Identifier => _, _}
import _root_.smtlib.trees.CommandsResponses.{Error => SMTError, _}

import scala.collection.mutable.{Map => MutableMap}

abstract class SMTLIBSolver private(override val program: Program,
                                    override val context: inox.Context)
                                   (override val trees: program.trees.type,
                                    override val symbols: program.symbols.type,
                                    override val semantics: program.Semantics)
  extends AbstractSolver with SMTLIBTarget with SMTLIBDebugger {
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}
  import SolverResponses._

  def this(program: Program, context: inox.Context)(using semantics: program.Semantics) =
    this(program, context)(program.trees, program.symbols, semantics)

  override type Trees = Expr
  override type Model = program.Model

  /* Solver name */
  def targetName: String
  override def name: String = "smt-"+targetName

  override def dbg(msg: => Any) = {
    debugOut foreach { o =>
      o.write(msg.toString)
      o.flush()
    }
  }

  override def getSmtLibFileId: Option[Int] = this.getSmtLibFileIdIfDebug

  private var resourceOut: Boolean = false

  override def resourceLimitReached: Boolean = resourceOut

  /** Forgets why the previous check returned Unknown. Called at the start of every check, so that
    * `resourceLimitReached` describes the last one, even when it fails before getting an answer.
    */
  protected def clearResourceOut(): Unit = resourceOut = false

  /** Whether the given `(get-info :reason-unknown)` answer denotes resource
    * exhaustion (z3 answers "max. resource limit exceeded", cvc4 and cvc5
    * answer "resourceout"). Can be refined per solver.
    */
  protected def isResourceOutReason(reason: String): Boolean =
    reason.toLowerCase.contains("resource")

  /** Queries the solver for the reason behind the last `unknown` response and
    * records whether it was caused by resource exhaustion.
    *
    * We emit a raw s-expression instead of `GetInfo(ReasonUnknownInfoFlag())`
    * because scala-smtlib only parses the reasons standardized in SMT-LIB
    * (timeout, memout, incomplete) and fails on solver-specific ones.
    */
  protected def updateResourceOut(): Unit = {
    val response = emit(SList(SSymbol("get-info"), SKeyword("reason-unknown")))
    resourceOut = parseReasonUnknown(response).exists(isResourceOutReason)
  }

  protected def parseReasonUnknown(response: SExpr): Option[String] = response match {
    case SList(List(SKeyword("reason-unknown"), SString(reason))) => Some(reason)
    case SList(List(SKeyword("reason-unknown"), SSymbol(reason))) => Some(reason)
    case _ => None
  }

  // What each check spent, see `resourceUsage`
  private val resourceCounts = new scala.collection.mutable.ArrayBuffer[Long]
  private var lastResourceCount = 0L

  override def resourceUsage: ResourceUsage = ResourceUsage(resourceCounts.toSeq)

  /** The resources that the solver process spent so far, for the solvers that count them. */
  protected def resourceCount(): Option[Long] = None

  /** Whether a check is charged all that the process spent since the previous check, which saves
    * the query of the counter before the check. */
  protected def resourcesSinceLastCheck: Boolean = false

  /** Emits a check command and records the resources that it spent, unless the solver was
    * interrupted (its process is then dead).
    */
  protected def emitCheck(cmd: SExpr): SExpr = {
    val before = if (resourcesSinceLastCheck) Some(lastResourceCount) else resourceCount()
    try emit(cmd)
    finally {
      for (b <- before; a <- (if (aborted) None else resourceCount())) {
        // the counter restarts when the solver is reset
        resourceCounts += (if (a >= b) a - b else a)
        lastResourceCount = a
      }
    }
  }

  /* Public solver interface */
  def assertCnstr(expr: Expr): Unit = {
    // `toSMT` declares the free variables of `expr` as it meets them
    val term = toSMT(expr)(using OrderedMap())
    emit(Assert(term))
  }

  /** Optional per-value normalization hook applied lazily when decoding a model entry. */
  protected def normalizeModelValue(value: Expr): Option[Expr] = Some(value)

  // Weak reference to the most recent lazy model so unreferenced models are never retained
  // across checks, while allowing safe materialization before a schema-changing pop or reset.
  private var lastLazyModel: java.lang.ref.WeakReference[SharedLazyModel] = null
  private val schemaSizesStack = scala.collection.mutable.Stack[(Int, Int, Int, Int, Int, Int)]()
  private def schemaSizes: (Int, Int, Int, Int, Int, Int) =
    (sorts.size, constructors.size, selectors.size, testers.size, lambdas.size, functions.size)

  private final class SharedLazyModel(val rawVars: Map[ValDef, (Seq[SortedVar], Term)], ctx: Context) {
    private val decodedCache = MutableOrderedMap.empty[ValDef, Option[Expr]]
    private var allDecoded = false

    def decode(vd: ValDef): Option[Expr] = {
      if (!rawVars.contains(vd)) return None
      decodedCache.getOrElseUpdate(vd, {
        val (args, e) = rawVars(vd)
        try {
          val vargs = args.map(fromSMT(_)(using ctx).toVariable)
          val raw = fromSMT(e, vd.getType)(using ctx.withVariables(args.map(_.name) zip vargs))
          normalizeModelValue(raw)
        } catch {
          case _: Unsupported => None
          case _: java.lang.StackOverflowError => None
        }
      })
    }

    def decodeAll(): Unit = {
      if (!allDecoded) {
        allDecoded = true
        rawVars.keysIterator.foreach(decode)
      }
    }

    def getInterpretation(key: (Identifier, Seq[Type])): Option[Expr] = {
      if (key._2.nonEmpty) return None
      ctx.getClosure(key._1).orElse(ctx.getInterpretation(key._1))
    }

    def allInterpretations: Map[(Identifier, Seq[Type]), Expr] = {
      decodeAll()
      val interpretations: MutableMap[(Identifier, Seq[Type]), Expr] = MutableOrderedMap.empty
      interpretations ++= ctx.getInterpretations.map(p => (p._1, Seq.empty[Type]) -> p._2)
      interpretations ++= ctx.getClosures.map(p => (p._1, Seq.empty[Type]) -> p._2)
      interpretations.toOrderedMap
    }
  }

  private final class LazyModelVars(
    shared: SharedLazyModel,
    overrides: Map[ValDef, Option[Expr]] = OrderedMap.empty
  ) extends scala.collection.immutable.AbstractMap[ValDef, Expr] {
    override def get(key: ValDef): Option[Expr] =
      overrides.get(key).getOrElse(shared.decode(key))

    override def iterator: Iterator[(ValDef, Expr)] =
      (shared.rawVars.keysIterator ++ overrides.keysIterator.filterNot(shared.rawVars.contains))
        .flatMap(k => get(k).map(k -> _))

    override def updated[V1 >: Expr](key: ValDef, value: V1): Map[ValDef, V1] = value match {
      case e: Expr => new LazyModelVars(shared, overrides + (key -> Some(e)))
      case _ => OrderedMap.from(iterator) + (key -> value)
    }

    override def removed(key: ValDef): Map[ValDef, Expr] =
      new LazyModelVars(shared, overrides + (key -> None))
  }

  private final class LazyInterpretations(
    shared: SharedLazyModel,
    overrides: Map[(Identifier, Seq[Type]), Option[Expr]] = OrderedMap.empty
  ) extends scala.collection.immutable.AbstractMap[(Identifier, Seq[Type]), Expr] {
    override def get(key: (Identifier, Seq[Type])): Option[Expr] =
      overrides.get(key).getOrElse(shared.getInterpretation(key))

    override def iterator: Iterator[((Identifier, Seq[Type]), Expr)] = {
      val base = shared.allInterpretations
      (base.keysIterator ++ overrides.keysIterator.filterNot(base.contains))
        .flatMap(k => get(k).map(k -> _))
    }

    override def updated[V1 >: Expr](key: (Identifier, Seq[Type]), value: V1): Map[(Identifier, Seq[Type]), V1] = value match {
      case e: Expr => new LazyInterpretations(shared, overrides + (key -> Some(e)))
      case _ => OrderedMap.from(iterator) + (key -> value)
    }

    override def removed(key: (Identifier, Seq[Type])): Map[(Identifier, Seq[Type]), Expr] =
      new LazyInterpretations(shared, overrides + (key -> None))
  }

  override def reset() = {
    if (lastLazyModel != null) {
      Option(lastLazyModel.get()).foreach(_.decodeAll())
      lastLazyModel = null
    }
    schemaSizesStack.clear()

    emit(Reset(), rawOut = true) match {
      case SMTError(msg) =>
        reporter.warning(s"Failed to reset $name: $msg")
        throw new CantResetException(this)
      case _ =>
        aborted = false
    }

    // The solver forgot every declaration, so they must be emitted again when used
    adtManager.reset()
    constructors.reset()
    selectors.reset()
    testers.reset()
    variables.reset()
    sorts.reset()
    lambdas.reset()
    functions.reset()
    predicates.reset()
    predicateCalls.reset()
    firstOrderFunctions.reset()

    initialize()
  }

  protected def unsatAssumptions(assumptions: Set[Expr]): Set[Expr] =
    emit(GetUnsatAssumptions()) match {
      case GetUnsatAssumptionsResponseSuccess(syms) =>
        syms.flatMap { lit =>
          variables.getA(lit.symbol).flatMap { v =>
            if (assumptions(v)) Some(v)
            else if (assumptions(Not(v))) Some(Not(v))
            else None
          }
        }.toOrderedSet
      case _ => OrderedSet.empty
    }

  protected def extractResponse(
    config: Configuration,
    res: SExpr,
    assumptions: Set[Expr]
  ): config.Response[Model, Assumptions] =
    config.cast(res match {
    case CheckSatStatus(SatStatus) =>
      if (config.withModel) {
        emit(GetModel()) match {
          case GetModelResponseSuccess(smodel) =>
            if (aborted) Unknown
            else {
              // first-pass to gather functions, and the definitions of the functions of the program,
              // which other definitions can call
              val modelFunDefs = smodel.collect {
                case me @ DefineFun(SMTFunDef(a, args, _, _)) if args.nonEmpty || (functions `containsB` a) =>
                  a -> me
              }.toOrderedMap

              val ctx = new Context(variables.bToA, OrderedMap(), modelFunDefs)

              val rawVars = smodel.flatMap {
                case DefineFun(SMTFunDef(s, args, _, e)) =>
                  variables.getA(s).orElse(predicates.getA(s)).map(v => v.toVal -> (args, e))
                case _ => None
              }.toOrderedMap

              val shared = new SharedLazyModel(rawVars, ctx)
              lastLazyModel = new java.lang.ref.WeakReference(shared)
              SatWithModel(inox.Model(program)(new LazyModelVars(shared), new LazyInterpretations(shared)))
            }

          case _ =>
            Unknown
        }
      } else {
        Sat
      }
    case CheckSatStatus(UnsatStatus) =>
      if (config.withUnsatAssumptions) {
        UnsatWithAssumptions(unsatAssumptions(assumptions))
      } else {
        Unsat
      }
    case CheckSatStatus(UnknownStatus) =>
      updateResourceOut()
      Unknown
    case e =>
      updateResourceOut()
      Unknown
  })

  def check(config: CheckConfiguration): config.Response[Model, Assumptions] = {
    clearResourceOut()
    extractResponse(config, emitCheck(CheckSat()), OrderedSet())
  }

  def checkAssumptions(config: Configuration)(assumptions: Set[Expr]): config.Response[Model, Assumptions] = {
    clearResourceOut()
    val props = assumptions.toSeq.map {
      case Not(v: Variable) => PropLiteral(declareVariable(v), false)
      case v: Variable => PropLiteral(declareVariable(v), true)
      case t => unsupported(t, "Assumptions must be either variables or their negation")
    }

    extractResponse(config, emitCheck(CheckSatAssuming(props)), assumptions)
  }

  def push(): Unit = {
    schemaSizesStack.push(schemaSizes)
    adtManager.push()
    constructors.push()
    selectors.push()
    testers.push()
    variables.push()
    sorts.push()
    lambdas.push()
    functions.push()
    predicates.push()
    predicateCalls.push()
    firstOrderFunctions.push()

    emit(Push(1))
  }

  def pop(): Unit = {
    val schemaChanged = schemaSizesStack.nonEmpty && schemaSizesStack.pop() != schemaSizes
    if (lastLazyModel != null && schemaChanged) {
      Option(lastLazyModel.get()).foreach(_.decodeAll())
      lastLazyModel = null
    }

    adtManager.pop()
    constructors.pop()
    selectors.pop()
    testers.pop()
    variables.pop()
    sorts.pop()
    lambdas.pop()
    functions.pop()
    predicates.pop()
    predicateCalls.pop()
    firstOrderFunctions.pop()

    emit(Pop(1))
  }
}
