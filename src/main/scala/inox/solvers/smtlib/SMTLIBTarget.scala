/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package smtlib

import inox.collections.*


import utils._
import utils.CaseSplit.*

import _root_.smtlib.common._
import _root_.smtlib.printer.{ RecursivePrinter => SMTPrinter }
import _root_.smtlib.trees.Commands.{
  Constructor => SMTConstructor,
  FunDef => SMTFunDef,
  _
}
import _root_.smtlib.trees.Terms.{
  Forall => SMTForall,
  Identifier => SMTIdentifier,
  Let => SMTLet,
  _
}
import _root_.smtlib.trees.CommandsResponses.{Error => SMTError, _}
import _root_.smtlib.theories.{Constructors => SmtLibConstructors, _}
import _root_.smtlib.Interpreter

import scala.collection.BitSet
import scala.collection.mutable.{Map => MutableMap}

trait SMTLIBTarget extends SMTLIBParser with Interruptible with ADTManagers {
  // The only values that can be assigned to `trees` and `symbols` are `program.trees` and `program.symbols` respectively,
  // but that has to be done in a concrete class explicitly overriding `trees` and `symbols`.
  // Otherwise, we can run into initialization issue.
  val trees: program.trees.type
  val symbols: program.symbols.type

  import context.{given, _}
  import program._
  import trees._
  import symbols.{given, _}

  def targetName: String

  protected def unsupported(t: Tree, str: String): Nothing

  protected val interpreter: Interpreter

  /** Emits the commands that set the solver up, again after each reset. */
  protected def initialize(): Unit = ()

  protected val semantics: program.Semantics
  given givenSemantics: semantics.type = semantics

  /* Interruptible interface */
  protected var aborted = false
  // unlike `aborted`, never cleared by `reset`: an interrupted process doesn't go back to the pool
  private var interrupted = false
  private var freed = false

  interruptManager.registerForInterrupts(this)

  def interrupt(): Unit = synchronized {
    aborted = true
    interrupted = true
    // once freed, the process may already be running the queries of another solver
    if (interpreter != null && !freed) interpreter.interrupt()
  }

  /** Leaves the solver process for another solver, once this one is freed without having been
    * interrupted, and returns whether it did. Otherwise, the process is freed. */
  protected def recycle(): Boolean = false

  def free(): Unit = {
    interruptManager.unregisterForInterrupts(this)
    // a second `free` must not give the process to the pool again, as two solvers would then share it
    val (wasFreed, wasInterrupted) = synchronized {
      val wasFreed = freed
      freed = true
      (wasFreed, interrupted)
    }
    if (!wasFreed && (wasInterrupted || !recycle())) interpreter.free()
  }

  /* Send a command to the solver */
  def emit(cmd: SExpr, rawOut: Boolean = false): SExpr = smtCache match {
    case Some(session) => emitCached(session, cmd, rawOut)
    case None => send(cmd, rawOut)
  }

  /** What identifies the solver process for the SMT-LIB answer cache (see [[SMTCache]]), such as
    * the solver's version and command line, or `None` if the solver doesn't use the cache. */
  protected def smtCacheIdentity: Option[Seq[String]] = None

  /** The resource limit of each check of the solver process, if it has one, from which the solver
    * builds its command line. The answers of the checks then don't depend on the time they took, so
    * that the answer cache keeps `unknown` too. */
  protected def resourceLimit: Option[Long] = None

  /** Parses an answer that the cache kept, as the interpreter parses the answer to `cmd`. */
  protected def answerParser(in: java.io.BufferedReader): _root_.smtlib.parser.Parser =
    new _root_.smtlib.parser.Parser(new _root_.smtlib.lexer.Lexer(in))

  // Lazy, as the targets emit commands as they are created
  private lazy val smtCache: Option[SMTCache#Session] =
    SMTCache.forContext(context).flatMap(cache => smtCacheIdentity.map(cache.session(_, context)))

  // The commands that change the state of the solver and the checks that the cache answered, which
  // were not sent to the process yet, with the answers of the checks: while the cache answers the
  // queries, the process gets none of the commands.
  private lazy val heldBack = new scala.collection.mutable.ArrayBuffer[(SExpr, Boolean, Option[String])]

  private def emitCached(session: SMTCache#Session, cmd: SExpr, rawOut: Boolean): SExpr = {
    // the start of the command, which tells its kind: the whole of it is only printed to the process
    val command = session.addPrinted(SMTPrinter.printSExpr(cmd, _))
    SMTCache.kind(command) match {
      case SMTCache.Kind.State =>
        heldBack += ((cmd, rawOut, None))
        answeredAboutCheck = false
        Success

      case SMTCache.Kind.Other =>
        catchUp()
        send(cmd, rawOut)

      case kind =>
        val key = session.key
        val res = session.lookup(key).flatMap(answer => parseAnswer(cmd, answer).map(answer -> _)) match {
          case Some((text, answer)) =>
            if (kind == SMTCache.Kind.Check) heldBack += ((cmd, rawOut, Some(text)))
            else if (aboutCheck(cmd)) answeredAboutCheck = true
            behind = true
            answer
          case None =>
            // The process would answer from its own solution of the check, which may differ from
            // the one that the cache gave the earlier queries about it: a model that the cache gave
            // and a value that the process gives could contradict each other.
            if (answeredAboutCheck && aboutCheck(cmd)) throw new InternalSolverError(targetName,
              s"the SMT-LIB cache answered the queries about the last check, but not $command...")
            catchUp()
            val start = System.nanoTime()
            val res = send(cmd, rawOut)
            val nanos = System.nanoTime() - start
            if (!aborted) cacheable(kind, cmd, res).foreach(session.cache.store(key, _, nanos))
            res
        }
        if (kind == SMTCache.Kind.Check) answeredAboutCheck = false
        res
    }
  }

  // whether the cache answered a query about the solution of the last check (see `aboutCheck`)
  private var answeredAboutCheck = false

  /** Whether `cmd` asks about the solution that the solver found in the last check, such as its
    * model, rather than about the solver itself. */
  private def aboutCheck(cmd: SExpr): Boolean = cmd match {
    case GetModel() | GetValue(_, _) | GetAssignment() | GetUnsatCore() | GetUnsatAssumptions() | GetProof() => true
    case _ => false
  }

  /** Sends the commands that were held back to the process.
    *
    * The checks that the cache answered are sent again too: what a solver learns in a check makes
    * the next ones easier, so that a process that only got the assertions could spend more than its
    * resource limit on a check that the run that filled the cache solved. Only the sessions that go
    * beyond the answers of the cache solve their checks again. */
  private def catchUp(): Unit = {
    val commands = heldBack.toList
    heldBack.clear()
    val start = System.nanoTime()
    for ((cmd, rawOut, expected) <- commands) {
      val res = send(cmd, rawOut)
      for (answer <- expected; text = SMTPrinter.toString(res).trim if text != answer && !aborted)
        throw new InternalSolverError(targetName,
          s"the solver answered $text to a check that the SMT-LIB cache answered with $answer")
    }
    // the time spent on what the cache answered, which a run without it spends once
    if (behind) smtCache.foreach(_.replayed(System.nanoTime() - start))
    // The counts of the process differ from those of the run that the cache answered from (they
    // count from when the process started, and solving again may spend more or less): they go on
    // from the last ones that the cache gave, so that their differences are what the process spends.
    if (behind) {
      behind = false
      for ((name, last) <- lastCounts; live <- liveCount(name)) countOffsets(name) = last - live
    }
  }

  /** The text that the cache keeps for the answer `res`, if it keeps it: it must be read back as
    * the same answer, and the answer to a check must not depend on the time it took. */
  private def cacheable(kind: SMTCache.Kind, cmd: SExpr, res: SExpr): Option[String] = res match {
    case _: SMTError => None
    case _ =>
      val text = SMTPrinter.toString(res).trim
      val keep =
        if (kind == SMTCache.Kind.Check) text == "sat" || text == "unsat" || (text == "unknown" && resourceLimit.isDefined)
        else text != "success"
      Option.when(keep && parseAnswer(cmd, text).contains(res))(text)
  }

  /** The answer `text` to `cmd`, parsed as the interpreter parses the answers to `cmd`. */
  private def parseAnswer(cmd: SExpr, text: String): Option[SExpr] = try {
    val parser = answerParser(new java.io.BufferedReader(new java.io.StringReader(text)))
    Some(cmd match {
      case CheckSat() => parser.parseCheckSatResponse
      case GetAssertions() => parser.parseGetAssertionsResponse
      case GetUnsatCore() => parser.parseGetUnsatCoreResponse
      case GetUnsatAssumptions() => parser.parseGetUnsatAssumptionsResponse
      case GetProof() => parser.parseGetProofResponse
      case GetValue(_, _) => parser.parseGetValueResponse
      case GetAssignment() => parser.parseGetAssignmentResponse
      case GetOption(_) => parser.parseGetOptionResponse
      case GetInfo(_) => parser.parseGetInfoResponse
      case GetModel() => parser.parseGetModelResponse
      case _: Command => parser.parseGenResponse
      case _ => parser.parseSExpr
    })
  } catch { case _: Exception => None }

  /** A count that the solver gets from its process without a command, such as the resources that
    * it spent, which the cache keeps as well. */
  protected def cachedCount(name: String)(count: => Option[Long]): Option[Long] = smtCache match {
    case None => count
    case Some(_) =>
      countReaders(name) = () => count
      pendingCount = name
      val res = try emit(SList(SSymbol(SMTCache.CountCommand), SSymbol(name)), rawOut = true) match {
        case SNumeral(n) => Some(n.toLong)
        case _ => None
      } finally pendingCount = null
      res.foreach(lastCounts(name) = _)
      res
  }

  /** Sends `cmd`, a command of a count of [[cachedCount]], to the process. */
  protected def emitCount(cmd: SExpr): SExpr =
    if (countingLive) send(cmd, rawOut = true) else emit(cmd, rawOut = true)

  // How to get each count of `cachedCount` from the process, the value that the session last gave
  // for it, and what is added to the process's value since the session caught up with the cache
  // (see `catchUp`)
  private lazy val countReaders = MutableOrderedMap.empty[String, () => Option[Long]]
  private lazy val lastCounts = MutableOrderedMap.empty[String, Long]
  private lazy val countOffsets = MutableOrderedMap.empty[String, Long]
  // whether the cache answered queries that the process didn't get since it last caught up
  private var behind = false
  // the count of `cachedCount` that is being computed, if the cache missed it
  private var pendingCount: String = null
  private var countingLive = false

  private def liveCount(name: String): Option[Long] = {
    countingLive = true
    try countReaders(name)() finally countingLive = false
  }

  private def countOf(cmd: SExpr): Option[SExpr] = cmd match {
    case SList(List(SSymbol(SMTCache.CountCommand), _)) if pendingCount != null =>
      val count = liveCount(pendingCount).map(_ + countOffsets.getOrElse(pendingCount, 0L))
      Some(count.map(n => SNumeral(BigInt(n))).getOrElse(SSymbol("none")))
    case _ => None
  }

  private def send(cmd: SExpr, rawOut: Boolean): SExpr = countOf(cmd).getOrElse(interpreter match {
    // the command's answer is read with that of the next command that isn't sent this way, and
    // an error is reported there
    case pipelined: PipelinedInterpreter if !rawOut && pipelined.pipelines(cmd) =>
      pipelined.send(cmd)
      Success

    case _ =>
      val res = interpreter.eval(cmd)
      val pendingError = interpreter match {
        case pipelined: PipelinedInterpreter => pipelined.pendingError()
        case _ => None
      }
      (pendingError, res) match {
        case (Some(msg), _) if !aborted && !rawOut =>
          throw new InternalSolverError(targetName, msg)
        case (_, SMTError(msg)) if !aborted && !rawOut =>
          throw new InternalSolverError(targetName, msg)
        case _ =>
          res
      }
  })

  /*
   * Translation from Inox Expressions to SMTLIB terms and reverse
   */

  /* Symbol handling */
  protected object SimpleSymbol {
    def apply(sym: SSymbol) = QualifiedIdentifier(SMTIdentifier(sym))
    def unapply(term: Term): Option[SSymbol] = term match {
      case QualifiedIdentifier(SMTIdentifier(sym, Seq()), None) => Some(sym)
      case _ => None
    }
  }

  import scala.language.implicitConversions
  protected implicit def symbolToQualifiedId(s: SSymbol): QualifiedIdentifier = SimpleSymbol(s)

  protected val adtManager = new ADTManager

  // The symbols are numbered by the target rather than with the identifiers' global ids
  private val ownSymbolNames = new SymbolNames

  /** The names of the symbols of identifiers, which a target may share with another so that a
    * name stands for the same identifier in both. */
  protected def symbolNames: SymbolNames = ownSymbolNames

  /** The part of the symbols of `id` before their number */
  protected def symbolBase(id: Identifier): String =
    id.name
      .replace("|", "$pipe")
      .replace(":", "$colon")
      .replace("\\", "$backslash")

  protected def id2sym(id: Identifier): SSymbol = SSymbol(symbolNames(id, symbolBase(id)))

  protected def freshSym(id: Identifier): SSymbol = freshSym(id.name)
  protected def freshSym(name: String): SSymbol = id2sym(FreshIdentifier(name))

  /* Metadata for CC, and variables */
  protected val constructors  = new IncrementalBijection[ConsType, SSymbol]
  protected val selectors     = new IncrementalBijection[(ConsType, Int), SSymbol]
  protected val testers       = new IncrementalBijection[ConsType, SSymbol]
  protected val variables     = new IncrementalBijection[Variable, SSymbol]
  protected val sorts         = new IncrementalBijection[Type, Sort]
  protected val functions     = new IncrementalBijection[TypedFunDef, SSymbol]
  protected val lambdas       = new IncrementalBijection[FunctionType, SSymbol]
  protected val predicates    = new IncrementalBijection[Variable, SSymbol]
  protected val predicateCalls= new IncrementalBijection[Expr, SSymbol]
  protected val firstOrderFunctions = new IncrementalBijection[Identifier, SSymbol]

  def registerPredicate(v: Variable): Unit = {
    val s = id2sym(v.id)
    predicates += v -> s
  }

  /* Helper functions */

  protected def quantifiedTerm(quantifier: (SortedVar, Seq[SortedVar], Term) => Term,
                               vars: Seq[ValDef],
                               body: Expr)
                              (using bindings: Map[Identifier, Term]): Term = {
    if (vars.isEmpty) toSMT(body)(using OrderedMap())
    else {
      val sortedVars = vars map { vd =>
        SortedVar(id2sym(vd.id), declareSort(vd.getType))
      }
      quantifier(
        sortedVars.head,
        sortedVars.tail,
        toSMT(body)(using bindings ++ vars.map { vd => vd.id -> (id2sym(vd.id): Term) }.toOrderedMap))
    }
  }

  // Returns a quantified term where all free variables in the body have been quantified
  protected def quantifiedTerm(quantifier: (SortedVar, Seq[SortedVar], Term) => Term, body: Expr)
                              (using bindings: Map[Identifier, Term]): Term =
    quantifiedTerm(quantifier, exprOps.variablesOf(body).toSeq.map(_.toVal), body)

  protected final def declareSort(tpe: Type): Sort =
    sorts.cachedB(tpe)(computeSort(tpe))

  protected def computeSort(t: Type): Sort = t match {
    case BooleanType() => Core.BoolSort()
    case IntegerType() => Ints.IntSort()
    case RealType()    => Reals.RealSort()
    case BVType(_,l)   => FixedSizeBitVectors.BitVectorSort(l)
    case FPType(e, s)  => FloatingPoint.FloatingPointSort(e, s)
    case RoundingMode  => FloatingPoint.RoundingModeSort()
    case CharType()    => FixedSizeBitVectors.BitVectorSort(16)
    case StringType()  => Strings.StringSort()

    case mt @ MapType(from, to) =>
      Sort(SMTIdentifier(SSymbol("Array")), Seq(declareSort(from), declareSort(to)))

    case FunctionType(_, _) =>
      declareSort(closureType)

    case tpe @ (_: ADTType | _: TupleType | _: TypeParameter | UnitType()) =>
      declareStructuralSort(tpe)

    case other =>
      unsupported(other, s"Could not transform $other into an SMT sort")
  }

  protected def declareDatatypes(datatypes: Seq[(Type, DataType)]): Unit = {
    // We pre-declare ADTs
    for ((tpe, DataType(sym, _)) <- datatypes) {
      sorts += tpe -> Sort(SMTIdentifier(id2sym(sym)))
    }

    def toDecl(c: Constructor): SMTConstructor = {
      val s = id2sym(c.sym)

      testers += c.tpe -> SSymbol("is-" + s.name)
      constructors += c.tpe -> s

      SMTConstructor(s, c.fields.zipWithIndex.map {
        case ((cs, t), i) =>
          selectors += (c.tpe, i) -> id2sym(cs)
          (id2sym(cs), declareSort(t))
      })
    }

    val adts = for ((tpe, DataType(sym, cases)) <- datatypes.toList) yield {
      (id2sym(sym), cases.map(toDecl))
    }

    if (adts.nonEmpty) {
      val cmd = DeclareDatatypes(adts)
      emit(cmd)
    }
  }

  protected def declareStructuralSort(t: Type): Sort = {
    adtManager.declareADTs(t, declareDatatypes)
    sorts.toB(t)
  }

  protected def declareVariable(v: Variable): SSymbol = {
    variables.cachedB(v) {
      val s = id2sym(v.id)
      if predicates.containsA(v) then
        () // handled by [[declarePredicate]] separately already
      else 
        val cmd = DeclareFun(s, List(), declareSort(v.getType))
        emit(cmd)
        
      s
    }
  }

  protected def declareFunction(tfd: TypedFunDef): SSymbol = {
    functions.cachedB(tfd) {
      val id = if (tfd.tps.isEmpty) {
        tfd.id
      } else {
        FreshIdentifier(tfd.id.name)
      }
      val s = id2sym(id)
      emit(DeclareFun(
        s,
        tfd.params.map((p: ValDef) => declareSort(p.getType)),
        declareSort(tfd.getType)))
      s
    }
  }

  /** The type whose values stand for the values of functions. A function value is an opaque number,
    * which the `dynLambda` of its type takes as first argument to dispatch on. */
  protected def closureType: Type = IntegerType()

  /** The number of a function value, given as a term of sort `closureType`: a value in a model, or
    * a literal that the body of a `dynLambda` compares its first argument with. */
  protected def closureNumber(t: Term): Option[BigInt] = t match {
    case Num(n) => Some(n)
    case _ => None
  }

  protected def declareLambda(tpe: FunctionType): SSymbol = {
    lambdas.cachedB(tpe) {
      val id = FreshIdentifier("dynLambda")
      val s = id2sym(id)
      emit(DeclareFun(
        s,
        (tpe +: tpe.from).map(declareSort),
        declareSort(tpe.to)
      ))
      s
    }
  }

  /** Uninterpreted calls without type parameters are first-order uninterpreted functions, which
    * the unrolling solver introduces (see [[unrolling.Templates.mkFunction]]). */
  protected def declareFirstOrder(id: Identifier, tpe: FunctionType): SSymbol = {
    firstOrderFunctions.cachedB(id) {
      val s = id2sym(id)
      emit(DeclareFun(s, tpe.from.map(declareSort), declareSort(tpe.to)))
      s
    }
  }

  /* Translate a Inox Expr to an SMTLIB term */

  private def intToTerm(i: BigInt): Term = i match {
    case i if i >= 0 => Ints.NumeralLit(i)
    case i => Ints.Neg(Ints.NumeralLit(-i))
  }

  private def realToTerm(r: BigInt): Term = r match {
    case r if r >= 0 => Reals.NumeralLit(r)
    case r => Reals.Neg(Reals.NumeralLit(-r))
  }

  private def flattenPlus(e: Expr): Seq[Expr] = e match {
    case Plus(lhs, rhs) => flattenPlus(lhs) ++ flattenPlus(rhs)
    case _ => Seq(e)
  }

  private def flattenTimes(e: Expr): Seq[Expr] = e match {
    case Times(lhs, rhs) => flattenTimes(lhs) ++ flattenTimes(rhs)
    case _ => Seq(e)
  }

  /** Encodes `e` as an SMT-LIB term.
    *
    * The cases are split by theory into the `toSMTCore`, `toSMTMaps`, ... methods below, which
    * are tried in order (see [[utils.CaseSplit]]). Targets can override `toSMT` itself, or a single
    * family.
    */
  protected def toSMT(e: Expr)(using bindings: Map[Identifier, Term]): Term =
    toSMTCore(e) otherwise toSMTMaps(e) otherwise toSMTArithmetic(e) otherwise toSMTBitVectors(e) otherwise
      toSMTFloatingPoint(e) otherwise toSMTStrings(e) otherwise unsupported(e, "")

  /** Variables, literals, booleans, functions, ADTs, tuples and quantifiers. */
  protected def toSMTCore(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case v @ Variable(id, tp, flags) =>
      declareSort(v.getType)
      // free variables are declared the first time they are met, which saves a traversal of
      // each asserted expression to collect them beforehand
      bindings.getOrElse(id, declareVariable(v))

    case UnitLiteral() =>
      declareSort(UnitType())
      constructors.toB(UnitCons)

    case IntegerLiteral(i)     => intToTerm(i)
    case BVLiteral(_, bits, size) => FixedSizeBitVectors.BitVectorLit(List.range(1, size + 1).map(i => bits(size + 1 - i)))
    case FractionLiteral(n, d) => Reals.Div(realToTerm(n), realToTerm(d))
    case CharLiteral(c)        => FixedSizeBitVectors.BitVectorLit(Hexadecimal.fromShort(c.toShort))
    case BooleanLiteral(v)     => Core.BoolConst(v)
    case Let(b, d, e) =>
      val id = id2sym(b.id)
      val value = toSMT(d)
      val newBody = toSMT(e)(using bindings + (b.id -> id))

      SMTLet(
        VarBinding(id, value),
        Seq(),
        newBody)

    case s @ ADTSelector(e, id) =>
      val tpe @ ADTType(_, tps) = e.getType: @unchecked
      declareSort(tpe)
      val selector = selectors.toB(ADTCons(s.constructor.id, tps) -> s.selectorIndex)
      FunctionApplication(selector, Seq(toSMT(e)))

    case i @ IsConstructor(e, id) =>
      val tpe @ ADTType(_, tps) = e.getType: @unchecked
      declareSort(tpe)
      val tester = testers.toB(ADTCons(id, tps))
      FunctionApplication(tester, Seq(toSMT(e)))

    case adt @ ADT(id, tps, es) =>
      declareSort(adt.getType)
      val constructor = constructors.toB(ADTCons(id, tps.map(_.getType)))
      if (es.isEmpty) {
        constructor
      } else {
        FunctionApplication(constructor, es.map(toSMT))
      }

    case t @ Tuple(es) =>
      val tpe @ TupleType(tps) = t.getType: @unchecked
      declareSort(tpe)
      val constructor = constructors.toB(TupleCons(tps))
      FunctionApplication(constructor, es.map(toSMT))

    case ts @ TupleSelect(t, i) =>
      val tpe @ TupleType(tps) = t.getType: @unchecked
      declareSort(tpe)
      val selector = selectors.toB((TupleCons(tps), i - 1))
      FunctionApplication(selector, Seq(toSMT(t)))

    case gv @ GenericValue(tpe, n) =>
      declareSort(tpe)
      val constructor = constructors.toB(TypeParameterCons(tpe))
      FunctionApplication(constructor, Seq(toSMT(IntegerLiteral(n))))

    case ap @ Application(caller, args) =>
      caller match
        case v: Variable if predicates.containsA(v) =>
          val pred = predicateCalls.cachedB(caller) {
            caller match
              case pred @ Variable(id, FunctionType(from, to), flags) =>
                val s = id2sym(id)
                emit(DeclareFun(
                  s,
                  from.map(declareSort),
                  declareSort(to)
                ))
                s
          }
          FunctionApplication(pred, args.map(toSMT))
        case _ => // normal lambda
          val dyn = declareLambda(caller.getType.asInstanceOf[FunctionType])
          FunctionApplication(dyn, (caller +: args).map(toSMT))

    case Not(u) => Core.Not(toSMT(u))

    case Equals(a, b)    => Core.Equals(toSMT(a), toSMT(b))
    case Implies(a, b)   => Core.Implies(toSMT(a), toSMT(b))
    case And(sub)                  => SmtLibConstructors.and(sub.map(toSMT))
    case Or(sub)                   => SmtLibConstructors.or(sub.map(toSMT))
    case IfExpr(cond, thenn, elze) => Core.ITE(toSMT(cond), toSMT(thenn), toSMT(elze))
    case fi @ FunctionInvocation(id, tps, sub) =>
      val fun = declareFunction(getFunction(id, tps.map(_.getType)))
      if (sub.isEmpty) fun
      else FunctionApplication(fun, sub.map(toSMT))
    case UninterpretedCall(id, Seq(), sub, ft: FunctionType) =>
      val fun = declareFirstOrder(id, ft)
      if (sub.isEmpty) fun
      else FunctionApplication(fun, sub.map(toSMT))
    case Forall(vs, bd) =>
      quantifiedTerm(SMTForall.apply, vs, bd)(using OrderedMap())

    case _ => unhandled
  }

  protected def toSMTMaps(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case al @ MapApply(a, i) =>
      ArraysEx.Select(toSMT(a), toSMT(i))

    case al @ MapUpdated(map, k, v) =>
      ArraysEx.Store(toSMT(map), toSMT(k), toSMT(v))

    case ra @ FiniteMap(elems, default, _, _) =>
      val s = declareSort(ra.getType)

      var res: Term = FunctionApplication(
        QualifiedIdentifier(SMTIdentifier(SSymbol("const")), Some(s)),
        List(toSMT(default)))
      for ((k, v) <- elems) {
        res = ArraysEx.Store(res, toSMT(k), toSMT(v))
      }

      res

    case _ => unhandled
  }

  /** Integer, real and bit-vector arithmetic and comparisons. */
  protected def toSMTArithmetic(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case UMinus(u) => u.getType match {
      case BVType(_,_)   => FixedSizeBitVectors.Neg(toSMT(u))
      case IntegerType() => Ints.Neg(toSMT(u))
      case RealType()    => Reals.Neg(toSMT(u))
    }

    case pl @ Plus(a, b)      =>
      val rec = flattenPlus(pl).map(toSMT)
      a.getType match {
        case BVType(_,_)   => FixedSizeBitVectors.Add(rec)
        case IntegerType() => Ints.Add(rec)
        case RealType()    => Reals.Add(rec)
      }
    case Minus(a, b)     => a.getType match {
      case BVType(_,_)   => FixedSizeBitVectors.Sub(toSMT(a), toSMT(b))
      case IntegerType() => Ints.Sub(toSMT(a), toSMT(b))
      case RealType()    => Reals.Sub(toSMT(a), toSMT(b))
    }
    case tms @ Times(a, b)     =>
      val rec = flattenTimes(tms).map(toSMT)
      a.getType match {
        case BVType(_,_)   => FixedSizeBitVectors.Mul(rec)
        case IntegerType() => Ints.Mul(rec)
        case RealType()    => Reals.Mul(rec)
      }

    case Division(a, b)  => a.getType match {
      case BVType(true, _) => FixedSizeBitVectors.SDiv(toSMT(a), toSMT(b))
      case BVType(false, _) => FixedSizeBitVectors.UDiv(toSMT(a), toSMT(b))
      case IntegerType() => Ints.Div(toSMT(a), toSMT(b))
      case RealType() => Reals.Div(toSMT(a), toSMT(b))
    }

    case Remainder(a, b) => a.getType match {
      case BVType(true, _) => FixedSizeBitVectors.SRem(toSMT(a), toSMT(b))
      case BVType(false, _) => FixedSizeBitVectors.URem(toSMT(a), toSMT(b))
      // the remainder of the euclidean division
      case IntegerType() => Ints.Mod(toSMT(a), toSMT(b))
    }

    case Modulo(a, b) => a.getType match {
      case BVType(false, _) => FixedSizeBitVectors.URem(toSMT(a), toSMT(b))
      case BVType(true, _) => FixedSizeBitVectors.SMod(toSMT(a), toSMT(b))

      case IntegerType() => Ints.Mod(toSMT(a), toSMT(b))
    }

    case LessThan(a, b) => a.getType match {
      case BVType(true, _)  => FixedSizeBitVectors.SLessThan(toSMT(a), toSMT(b))
      case BVType(false, _) => FixedSizeBitVectors.ULessThan(toSMT(a), toSMT(b))
      case IntegerType()    => Ints.LessThan(toSMT(a), toSMT(b))
      case RealType()       => Reals.LessThan(toSMT(a), toSMT(b))
      case CharType()       => FixedSizeBitVectors.ULessThan(toSMT(a), toSMT(b))
    }
    case LessEquals(a, b) => a.getType match {
      case BVType(true, _)  => FixedSizeBitVectors.SLessEquals(toSMT(a), toSMT(b))
      case BVType(false, _) => FixedSizeBitVectors.ULessEquals(toSMT(a), toSMT(b))
      case IntegerType()    => Ints.LessEquals(toSMT(a), toSMT(b))
      case RealType()       => Reals.LessEquals(toSMT(a), toSMT(b))
      case CharType()       => FixedSizeBitVectors.ULessEquals(toSMT(a), toSMT(b))
    }
    case GreaterThan(a, b) => a.getType match {
      case BVType(true, _)   => FixedSizeBitVectors.SGreaterThan(toSMT(a), toSMT(b))
      case BVType(false, _)  => FixedSizeBitVectors.UGreaterThan(toSMT(a), toSMT(b))
      case IntegerType()     => Ints.GreaterThan(toSMT(a), toSMT(b))
      case RealType()        => Reals.GreaterThan(toSMT(a), toSMT(b))
      case CharType()        => FixedSizeBitVectors.UGreaterThan(toSMT(a), toSMT(b))
    }
    case GreaterEquals(a, b) => a.getType match {
      case BVType(true, _)  => FixedSizeBitVectors.SGreaterEquals(toSMT(a), toSMT(b))
      case BVType(false, _) => FixedSizeBitVectors.UGreaterEquals(toSMT(a), toSMT(b))
      case IntegerType()    => Ints.GreaterEquals(toSMT(a), toSMT(b))
      case RealType()       => Reals.GreaterEquals(toSMT(a), toSMT(b))
      case CharType()       => FixedSizeBitVectors.UGreaterEquals(toSMT(a), toSMT(b))
    }

    case _ => unhandled
  }

  /** Bit-vector specific operations and conversions. */
  protected def toSMTBitVectors(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case BVNot(u)                  => FixedSizeBitVectors.Not(toSMT(u))
    case BVAnd(a, b)               => FixedSizeBitVectors.And(toSMT(a), toSMT(b))
    case BVOr(a, b)                => FixedSizeBitVectors.Or(toSMT(a), toSMT(b))
    case BVXor(a, b)               => FixedSizeBitVectors.XOr(toSMT(a), toSMT(b))
    case BVShiftLeft(a, b)         => FixedSizeBitVectors.ShiftLeft(toSMT(a), toSMT(b))
    case BVAShiftRight(a, b)       => FixedSizeBitVectors.AShiftRight(toSMT(a), toSMT(b))
    case BVLShiftRight(a, b)       => FixedSizeBitVectors.LShiftRight(toSMT(a), toSMT(b))

    case c @ BVWideningCast(e, _)  =>
      val Some((from, to)) = c.cast: @unchecked
      val BVType(signed, _) = e.getType: @unchecked
      if (signed) FixedSizeBitVectors.SignExtend(to - from, toSMT(e))
      else FixedSizeBitVectors.ZeroExtend(to - from, toSMT(e))

    case c @ BVNarrowingCast(e, _) =>
      val Some((from, to)) = c.cast: @unchecked
      FixedSizeBitVectors.Extract(to - 1, 0, toSMT(e))

    case BVUnsignedToSigned(e) => toSMT(e)
    case BVSignedToUnsigned(e) => toSMT(e)
    case BVToInt(e) => e.getType match {
      case BVType(signed = false, size = _) =>
        FixedSizeBitVectors.BV2Nat(toSMT(e))
      case BVType(signed = true, size = size) =>
        // scala-smtlib exposes bv2nat here; recover the signed two's-complement value.
        val term = toSMT(e)
        val nat = FixedSizeBitVectors.BV2Nat(term)
        Core.ITE(
          FixedSizeBitVectors.SLessThan(term, toSMT(BVLiteral(true, 0, size))),
          Ints.Sub(nat, Ints.NumeralLit(BigInt(2).pow(size))),
          nat
        )
    }
    case IntToBV(size, _, e) => FixedSizeBitVectors.Int2BV(size, toSMT(e))

    case _ => unhandled
  }

  protected def toSMTFloatingPoint(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case FPLiteral(e, s, bits) =>
      val size = e + s
      FloatingPoint.FPLit(
        FixedSizeBitVectors.BitVectorLit(List.range(1, 2).map(i => bits(size + 1 - i))),
        FixedSizeBitVectors.BitVectorLit(List.range(2, e + 2).map(i => bits(size + 1 - i))),
        FixedSizeBitVectors.BitVectorLit(List.range(e + 2, size + 1).map(i => bits(size + 1 - i)))
      )

    case FPEquals(a, b) => FloatingPoint.Eq(toSMT(a), toSMT(b))
    case FPAdd(rm, a, b) => FloatingPoint.Add(toSMT(rm), toSMT(a), toSMT(b))
    case FPSub(rm, a, b) => FloatingPoint.Sub(toSMT(rm), toSMT(a), toSMT(b))
    case FPMul(rm, a, b) => FloatingPoint.Mul(toSMT(rm), toSMT(a), toSMT(b))
    case FPDiv(rm, a, b) => FloatingPoint.Div(toSMT(rm), toSMT(a), toSMT(b))
    case FPUMinus(e)     => FloatingPoint.Neg(toSMT(e))
    case FPFMA(rm, e1, e2, e3) => FloatingPoint.FMA(toSMT(rm), toSMT(e1), toSMT(e2), toSMT(e3))
    case FPAbs(e)        => FloatingPoint.Abs(toSMT(e))
    case Sqrt(rm, e)     => FloatingPoint.Sqrt(toSMT(rm), toSMT(e))
    case FPMax(a, b) => FloatingPoint.Max(toSMT(a), toSMT(b))
    case FPMin(a, b) => FloatingPoint.Min(toSMT(a), toSMT(b))
    case FPRound(rm, e) => FloatingPoint.RoundToIntegral(toSMT(rm), toSMT(e))
    case FPCast(ne, ns, rm, e) => e.getType match {
      case BVType(false, _) => FloatingPoint.ToFPUnsigned(ne, ns, toSMT(rm), toSMT(e))
      case _ => FloatingPoint.ToFP(ne, ns, toSMT(rm), toSMT(e))
    }
    case FPFromBinary(ne, ns, e) => FloatingPoint.ToFP(ne, ns, toSMT(e))
    case FPToBV(s, signed, rm, e) =>
      // SMT-LIB leaves the conversion of NaN, infinities and out-of-range values unspecified, so
      // they are encoded as in the evaluator: NaN converts to 0, and out-of-range values saturate
      val FPType(ne, ns) = e.getType: @unchecked
      // the operand is repeated rather than bound by a `let`: a binder would be fresh at each
      // printing, which the certificate checker compares as text
      val x = toSMT(e)
      val (lo, hi) = if (signed) (-BigInt(2).pow(s - 1), BigInt(2).pow(s - 1)) else (BigInt(0), BigInt(2).pow(s))
      // the bounds are exact, or infinities when the format can't represent them
      val loFP = toSMT(FPCast(ne, ns, RoundTowardNegative, BVLiteral(true, lo, s + 2)))
      val hiFP = toSMT(FPCast(ne, ns, RoundTowardPositive, BVLiteral(true, hi, s + 2)))
      val rounded = FloatingPoint.RoundToIntegral(toSMT(rm), x)
      val converted =
        if (signed) FloatingPoint.ToSignedBitVector(s, toSMT(rm), x)
        else FloatingPoint.ToUnsignedBitVector(s, toSMT(rm), x)
      Core.ITE(FloatingPoint.IsNaN(x), toSMT(BVLiteral(signed, 0, s)),
        Core.ITE(FloatingPoint.GreaterEquals(rounded, hiFP), toSMT(BVLiteral(signed, hi - 1, s)),
          Core.ITE(FloatingPoint.LessThan(rounded, loFP), toSMT(BVLiteral(signed, lo, s)), converted)))
    case FPToReal(e) => FloatingPoint.ToReal(toSMT(e))
    case FPLessThan(a, b) => FloatingPoint.LessThan(toSMT(a), toSMT(b))
    case FPLessEquals(a, b) => FloatingPoint.LessEquals(toSMT(a), toSMT(b))
    case FPGreaterThan(a, b) => FloatingPoint.GreaterThan(toSMT(a), toSMT(b))
    case FPGreaterEquals(a, b) => FloatingPoint.GreaterEquals(toSMT(a), toSMT(b))
    case FPIsInfinite(e) => FloatingPoint.IsInfinite(toSMT(e))
    case FPIsZero(e)     => FloatingPoint.IsZero(toSMT(e))
    case FPIsNaN(e)      => FloatingPoint.IsNaN(toSMT(e))
    case FPIsPositive(e) => FloatingPoint.IsPositive(toSMT(e))
    case FPIsNegative(e) => FloatingPoint.IsNegative(toSMT(e))
    case FPIsNormal(e) => FloatingPoint.IsNormal(toSMT(e))
    case FPIsSubnormal(e) => FloatingPoint.IsSubnormal(toSMT(e))

    case RoundTowardZero => FloatingPoint.RoundTowardZero()
    case RoundTowardNegative => FloatingPoint.RoundTowardNegative()
    case RoundTowardPositive => FloatingPoint.RoundTowardPositive()
    case RoundNearestTiesToAway => FloatingPoint.RoundNearestTiesToAway()
    case RoundNearestTiesToEven => FloatingPoint.RoundNearestTiesToEven()

    case _ => unhandled
  }

  // FIXME: replace by Seq(BV(16)) once solvers can handle them
  /** The largest character of strings (see [[optStringsBMP]]). */
  protected lazy val maxStringChar: Int = solvers.maxStringChar(options)

  protected def toSMTStrings(e: Expr)(using bindings: Map[Identifier, Term]): Term = e match {
    case s: StringLiteral =>
      if (s.value.exists(_ > maxStringChar)) unsupported(e, "string with characters outside of the alphabet (see --strings-bmp)")
      declareSort(StringType())
      Strings.StringLit(utils.StringUtils.encode(s.value))

    case StringLength(a) => Strings.Length(toSMT(a))
    case StringConcat(a, b) => Strings.Concat(toSMT(a), toSMT(b))
    case SubString(a, start, Plus(start2, length)) if start == start2 =>
      Strings.Substring(toSMT(a), toSMT(start), toSMT(length))
    case SubString(a, start, end) =>
      Strings.Substring(toSMT(a), toSMT(start), toSMT(Minus(end, start)))

    case _ => unhandled
  }

  protected class Context(
    val vars: Map[SSymbol, Expr],
    val smtVars: Map[SSymbol, Term],
    val functions: Map[SSymbol, DefineFun],
    val seen: Set[(BigInt, Type)] = OrderedSet.empty,
    // the uninterpreted constants that stand for the functions that are being extracted
    private[SMTLIBTarget] val interpretations: MutableMap[(BigInt, Type), UninterpretedCall] = MutableOrderedMap.empty,
    private[SMTLIBTarget] val lambdas: MutableMap[(BigInt, Type), Lambda] = MutableOrderedMap.empty,
    private[SMTLIBTarget] val closures: MutableMap[Identifier, Lambda] = MutableOrderedMap.empty
  ) extends super.AbstractContext {
    def withSeen(n: (BigInt, Type)): Context = new Context(vars, smtVars, functions, seen + n, interpretations, lambdas, closures)
    def withVariable(sym: SSymbol, expr: Expr): Context = new Context(vars + (sym -> expr), smtVars, functions, seen, interpretations, lambdas, closures)
    def withSMTVariable(sym: SSymbol, term: Term): Context = new Context(vars, smtVars + (sym -> term), functions, seen, interpretations, lambdas, closures)
    def withSMTVariables(bindings: Seq[(SSymbol, Term)]): Context = bindings.foldLeft(this)((ctx, p) => ctx.withSMTVariable(p._1, p._2))

    /** The context in which the body of a model definition is read: its parameters are bound to
      * `args`, and the let-bindings of the caller are out of scope. */
    def withArguments(params: Seq[SSymbol], args: Seq[Expr]): Context =
      new Context(vars ++ (params zip args), OrderedMap(), functions, seen, interpretations, lambdas)

    def getFunction(sym: SSymbol, ft: FunctionType): Option[Lambda] = functions.get(sym).map {
      case df @ DefineFun(SMTFunDef(a, args, _, body)) =>
        val vds = (args zip ft.from).map(p => ValDef.fresh(p._1.name.name, p._2))
        val exBody = fromSMT(body, ft.to)(using withVariables(args.map(_.name) zip vds.map(_.toVariable)))
        Lambda(vds, exBody)
    }

    // If a stack overflow occurred during extraction, then we may end up in situations where
    // constants don't have a corresponding lambda. In such cases, we discard the constant as it is
    // irrelevant to the final model (since it won't contain that lambda).
    def getInterpretations: Map[Identifier, Expr] =
      interpretations.toOrderedMap.flatMap { case (n, c) => lambdas.get(n).map(l => c.id -> Lambda(Seq.empty, l)) }

    /** The uninterpreted functions that the extracted closures call, at no type arguments. */
    def getClosures: Map[Identifier, Lambda] = closures.toOrderedMap

    def getClosure(id: Identifier): Option[Lambda] = closures.get(id)

    def getInterpretation(id: Identifier): Option[Expr] =
      if (interpretations.isEmpty) None
      else interpretations.collectFirst { case (key, c) if c.id == id => lambdas.get(key).map(l => Lambda(Seq.empty, l)) }.flatten
  }

  // The uninterpreted functions of the closures of models, by function value (see `uniquateClosure`)
  private val closureIds: MutableMap[(BigInt, FunctionType), Identifier] = MutableOrderedMap.empty

  override protected def fromSMT(sort: Sort)(using Context): Type = sorts.getA(sort) match {
    case Some(tpe) => tpe
    case None => super.fromSMT(sort)
  }

  protected object Num {
    def unapply(t: Term): Option[BigInt] = t match {
      case SNumeral(n) => Some(n)
      case FunctionApplication(f, Seq(SNumeral(n))) if f.toString == "-" => Some(-n)
      case _ => None
    }
  }

  // The number of a literal that the body of a `dynLambda` compares its first argument with
  private def dispatchedNumber(e: Expr): Option[BigInt] = e match {
    case _: Literal[?] | UMinus(_: Literal[?]) => closureNumber(toSMT(e)(using OrderedMap()))
    case _ => None
  }

  private def fromModelFunction(s: SSymbol, args: Seq[Term], otpe: Option[Type])(using context: Context): Expr = {
    val tfd = functions.toA(s)
    val DefineFun(SMTFunDef(_, params, _, body)) = context.functions(s)
    if (params.size != args.size || tfd.params.size != args.size)
      throw new MissformedSMTException(body, s"Unexpected number of arguments for ${tfd.id}")
    val vargs = (args zip tfd.params.map(_.getType)).map(fromSMT)
    fromSMT(body, otpe orElse Some(tfd.getType))(using context.withArguments(params.map(_.name), vargs))
  }

  /* Translate an SMTLIB term back to a Inox Expr */
  override protected def fromSMT(t: Term, otpe: Option[Type] = None)(using context: Context): Expr = {

    // Use as much information as there is, if there is an expected type, great, but it might not always be there
    (t, otpe) match {
      case (_, Some(UnitType())) =>
        UnitLiteral()

      case (FixedSizeBitVectors.BitVectorConstant(n, b), Some(CharType())) if b == BigInt(16) =>
        CharLiteral(n.toInt.toChar)

      case (SHexadecimal(h), Some(CharType())) =>
        CharLiteral(h.toInt.toChar)

      case (Num(i), Some(IntegerType())) =>
        IntegerLiteral(i)

      case (Num(i), Some(RealType())) =>
        exprOps.normalizeFraction(FractionLiteral(i, 1))

      case (Reals.Div(SNumeral(n1), SNumeral(n2)), Some(RealType())) =>
        exprOps.normalizeFraction(FractionLiteral(n1, n2))

      case (Ints.Neg(Reals.Div(SNumeral(n1), SNumeral(n2))), Some(RealType())) =>
        exprOps.normalizeFraction(FractionLiteral(-n1, n2))

      // CVC4 and cvc5 print negative fractions as (/ (- n1) n2)
      case (Reals.Div(Ints.Neg(SNumeral(n1)), SNumeral(n2)), Some(RealType())) =>
        exprOps.normalizeFraction(FractionLiteral(-n1, n2))

      case (Ints.Neg(SDecimal(value)), Some(RealType())) =>
        exprOps.normalizeFraction(FractionLiteral(
          value.bigDecimal.movePointRight(value.scale).toBigInteger.negate,
          BigInt(10).pow(value.scale)))

      // Under `--strings-bmp`, characters outside of the BMP can only appear in models of solvers whose
      // alphabet can't be restricted to the BMP (CVC4).
      case (SString(v), _) =>
        val cps = utils.StringUtils.decode(v)
        if (cps.exists(_ > maxStringChar))
          throw new Unsupported(s"Can't decode string \"$v\" with characters outside of the alphabet (see --strings-bmp)")
        StringLiteral(cps)

      case (t, Some(ft: FunctionType)) if closureNumber(t).exists(n => context.seen(n -> ft)) =>
        val n = closureNumber(t).get
        context.interpretations.getOrElse(n -> ft, {
          val res = UninterpretedCall(FreshIdentifier("x", true), Seq.empty, Seq.empty, FunctionType(Seq.empty, ft))
          context.interpretations(n -> ft) = res
          res
        })

      case (t, Some(ft: FunctionType)) if closureNumber(t).isDefined =>
        val n = closureNumber(t).get
        context.lambdas.getOrElse(n -> ft, {
          val lambda = (lambdas.getB(ft)
            .flatMap { dynLambda =>
              context.withSeen(n -> ft).getFunction(dynLambda, FunctionType(closureType +: ft.from, ft.to))
            }.map {
              case Lambda(dispatcher +: args, body) =>
                val dv = dispatcher.toVariable

                val dispatchedBody = exprOps.postMap {
                  case Equals(`dv`, e) if dispatchedNumber(e).isDefined => Some(BooleanLiteral(dispatchedNumber(e).contains(n)))
                  case Equals(e, `dv`) if dispatchedNumber(e).isDefined => Some(BooleanLiteral(dispatchedNumber(e).contains(n)))
                  case _ => None
                } (body)

                val simpBody = simplifyByConstructors(dispatchedBody)
                assert(!(exprOps.variablesOf(simpBody) contains dispatcher.toVariable), "Dispatcher still in lambda body")
                Lambda(args, simpBody)
              case l@Lambda(_, _) =>
                unsupported(l, "woot? lambda without dispatcher")
            }.getOrElse(try {
              simplestValue(ft, allowSolver = false).asInstanceOf[Lambda]
            } catch {
              case _: NoSimpleValue =>
                val args = ft.from.map(tpe => ValDef.fresh("x", tpe, true))
                Lambda(args, exprOps.freshUninterpretedCall("default", args, ft.to))
            }))

          val id = closureIds.getOrElseUpdate(n -> ft, FreshIdentifier("f", true))
          val res = uniquateClosure(id, lambda)
          context.closures(id) = lambda
          context.lambdas(n -> ft) = res
          res
        })

      case (SimpleSymbol(s), _) if constructors.containsB(s) =>
        constructors.toA(s) match {
          case ADTCons(id, tps) =>
            ADT(id, tps, Nil)
          case t =>
            unsupported(t, "woot? for a single constructor for non-case-object")
        }

      case (FunctionApplication(SimpleSymbol(s), Seq(e)), _) if testers.containsB(s) =>
        testers.toA(s) match {
          case ac @ ADTCons(id, _) =>
            IsConstructor(fromSMT(e, ac.getType), id)
          case t =>
            unsupported(t, "woot? tester for non-adt type")
        }

      case (FunctionApplication(SimpleSymbol(s), Seq(e)), _) if selectors.containsB(s) =>
        selectors.toA(s) match {
          case (ac @ ADTCons(id, _), i) =>
            ADTSelector(fromSMT(e, ac.getType), getConstructor(id).fields(i).id)
          case (tc @ TupleCons(_), i) =>
            TupleSelect(fromSMT(e, tc.getType), i + 1)
          case (t, _) =>
            unsupported(t, "woot? selector for non-structural type")
        }

      case (FunctionApplication(SimpleSymbol(s), args), _) if constructors.containsB(s) =>
        constructors.toA(s) match {
          case ADTCons(id, tps) =>
            ADT(id, tps, (args zip getConstructor(id, tps).fields.map(_.getType)) map fromSMT)

          case TupleCons(tps) =>
            tupleWrap((args zip tps) map fromSMT)

          case TypeParameterCons(tp) =>
            val IntegerLiteral(n) = fromSMT(args(0), IntegerType()): @unchecked
            GenericValue(tp, n.toInt)

          case t =>
            unsupported(t, "Woot? structural type that is non-structural")
        }

      // A model definition can call the functions of the model, whose definitions we inline
      // (cvc5 does this, see epfl-lara/stainless#1549).
      case (SimpleSymbol(s), _) if functions.containsB(s) && context.functions.contains(s) =>
        fromModelFunction(s, Seq.empty, otpe)

      case (FunctionApplication(SimpleSymbol(s), args), _) if functions.containsB(s) && context.functions.contains(s) =>
        fromModelFunction(s, args, otpe)

      // @nv and @jad: hack to extract values with let-bindings from Z3 models
      case (QualifiedIdentifier(SimpleIdentifier(sym), None), _) if context.smtVars contains sym =>
        fromSMT(context.smtVars(sym), otpe)

      case (SMTLet(binding, bindings, term), _) =>
        fromSMT(term, otpe)(using context.withSMTVariables((binding +: bindings).map {
          case VarBinding(name, term) => name -> term
        }))

      // @nv: useful hack for dynLambda extraction
      case (Core.Equals(QualifiedIdentifier(SimpleIdentifier(sym), None), e), _)
      if (context.vars contains sym) && context.vars(sym).isTyped =>
        val v = context.vars(sym)
        Equals(v, fromSMT(e, v.getType))

      case (Core.Equals(e, QualifiedIdentifier(SimpleIdentifier(sym), None)), _)
      if (context.vars contains sym) && context.vars(sym).isTyped =>
        val v = context.vars(sym)
        Equals(fromSMT(e, v.getType), v)

      case _ => super.fromSMT(t, otpe)
    }
  }
}

abstract class ConcreteSMTLIBTarget(override val program: Program,
                                    override val context: inox.Context)
                                   (override val trees: program.trees.type,
                                    override val symbols: program.symbols.type,
                                    override val semantics: program.Semantics)
  extends SMTLIBTarget {
  def this(program: Program, context: inox.Context)(using semantics: program.Semantics) =
    this(program, context)(program.trees, program.symbols, semantics)
}
