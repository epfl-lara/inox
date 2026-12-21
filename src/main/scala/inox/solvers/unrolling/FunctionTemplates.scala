/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.*

import scala.collection.mutable.LinkedHashSet

import utils._
import certificates.ClauseTag

import scala.collection.mutable.{Set => MutableSet, Map => MutableMap}

trait FunctionTemplates { self: Templates =>
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  import functionsManager._

  /** The caches of the function templates, which push and pop leave as they are. Each one maps its
    * key to a value that only depends on the key and the program, such as a template, or to a fresh
    * symbol that stands for the same thing wherever it is used, such as the rank function of a
    * function. The clauses that mention such a symbol may be popped, and the clauses asserted
    * later then constrain it anew. */
  private object functionCaches {
    /** The template of each function. */
    val templates: MutableMap[(TypedFunDef, Option[Boolean]), FunctionTemplate] = MutableOrderedMap.empty
    /** The body of each function that certificates define it with (see [[definitionBody]]). */
    val bodies: MutableMap[Identifier, Expr] = MutableOrderedMap.empty
    /** The steps of the simplification of each of the [[bodies]] (see [[definitionSteps]]), in
      * the order of the definitions. */
    val steps: MutableOrderedMap[Identifier, Seq[(String, Expr)]] =
      MutableOrderedMap.empty
    /** The template of the interpretation of each uninterpreted function (see [[InterpretedTemplate]]). */
    val interpreted: MutableMap[Interpreted, FunctionTemplate] = MutableOrderedMap.empty
    /** The rank function of each function, and its encoding (see [[rankClauses]]). */
    val ranks: MutableMap[TypedFunDef, Variable] = MutableOrderedMap.empty
    val rankSymbols: MutableMap[Variable, Encoded] = MutableOrderedMap.empty
    /** Whether calls of each function can reach an uninterpreted function (see [[callsUninterpreted]]). */
    val uninterpreted: MutableMap[Identifier, Boolean] = MutableOrderedMap.empty
    /** The encoding of a call of each function, on fresh arguments (see [[mkCall]]). */
    val calls: MutableMap[TypedFunDef, (Seq[Encoded], Encoded)] = MutableOrderedMap.empty
    /** The negation of each blocker of calls (see [[functionsManager.satisfactionAssumptions]]). */
    val negations: MutableMap[Encoded, Encoded] = MutableOrderedMap.empty
    /** Whether `diverges` was created, after which the search for models assumes it doesn't hold. */
    var rankedCalls = false
  }

  protected def variableSeq(tpe: Type): Seq[Variable] = {
    val free = typeOps.variablesOf(tpe)
    val vars = new scala.collection.mutable.ListBuffer[Variable]

    new ConcreteSelfTreeTraverser {
      override def traverse(e: Expr): Unit = e match {
        case v: Variable if free(v) => vars += v
        case _ => super.traverse(e)
      }
    }.traverse(tpe)
    vars.toSeq.distinct
  }

  /** The body of the function `id` that certificates define it with, over its parameters and
    * type parameters: its simplified body, which its templates unfold at their type arguments
    * when the rules are logged, so that the body of every instance is an instance of it. */
  private[unrolling] def definitionBody(id: Identifier): Expr = functionCaches.bodies.getOrElseUpdate(id,
    timers.solvers.simplify.run {
      val (body, steps) = simplifyFormulaRecorded(getFunction(id).fullBody)
      functionCaches.steps(id) = steps
      body
    })

  /** The steps of the simplification of the body of the function `id` into its [[definition]], in
    * the solver's terms: the rule of each step and the body after it. */
  def definitionSteps(id: Identifier): Seq[(String, Encoded)] = {
    definitionBody(id)
    val encoder = mkEncoder(OrderedMap.empty)
    functionCaches.steps(id).map((rule, body) => rule -> encoder(body))
  }

  /** The functions that certificates define (see [[definitionBody]]), in the order of their
    * definitions. */
  private[unrolling] def definedFunctions: Seq[Identifier] = functionCaches.steps.keys.toSeq

  /** The definition of the function `id` in the solver's terms (see [[definitionBody]]). */
  def definition(id: Identifier): Encoded = mkEncoder(OrderedMap.empty)(definitionBody(id))

  object FunctionTemplate {
    /** The template of the body of `tfd`, whose quantifiers are encoded at the polarity
      * `polarity` of its calls, if it has one: the calls of the equivalence of a quotient that the
      * equalities of its values make where their polarity is known (see [[TemplateGenerator]]). */
    def apply(tfd: TypedFunDef, polarity: Option[Boolean] = None): FunctionTemplate = functionCaches.templates.getOrElse(tfd -> polarity, {
      // without logging, the body is simplified at the type arguments, as it always was
      val body: Expr =
        if (loggingRules) tfd.instantiate(definitionBody(tfd.id))
        else timers.solvers.simplify.run { simplifyFormula(tfd.fullBody) }

      val tpVars = tfd.tps.flatMap(variableSeq).distinct
      val fdArgs: Seq[Variable] = tfd.params.map(_.toVariable)
      val call: Expr = tfd.applied(fdArgs)

      val start = Variable.fresh("start", BooleanType(), true)
      val pathVar = start -> encodeSymbol(start)
      val arguments = (fdArgs ++ tpVars).map(v => v -> encodeSymbol(v))
      val substMap = arguments.toOrderedMap + pathVar

      val (p, bodyClauses) = mkExprClauses(start, body, substMap, polarity)

      // The calls that evaluating the body reaches, with the blockers of their paths (see `rankClauses`)
      val bodySites: Seq[(Variable, FunctionInvocation)] = {
        def invocations(e: Expr): Seq[FunctionInvocation] = exprOps.collectPreorder[FunctionInvocation] {
          case fi: FunctionInvocation => Seq(fi)
          case _ => Seq.empty
        } (e)
        ((bodyClauses.guardedExprs `merge` bodyClauses.definitions).toSeq.flatMap { case (b, es) => es.flatMap(invocations).map(b -> _) } ++
          invocations(p).map(start -> _)).distinct
      }

      // A path of the body that calls the function on its own arguments doesn't terminate (the call is
      // the template's own, which isn't unfolded again): the call has no value where it is taken, but
      // doesn't fail either, as comparing it with a call that fails diverges
      val diverging: Seq[Variable] = if (!modes.partialFunctions) Seq.empty else
        bodySites.collect { case (b, fi) if fi == call => b }.distinct

      // Where bodies may fail, the equation of the result only holds where the body neither fails nor
      // diverges: such a call has no value, and the body with its assumptions left out needn't have
      // one either, as when it calls the function on the same arguments
      // A function that never fails needs no failure literal (see [[PartialFunctions.neverFails]])
      val failing = modes.partialFunctions && !neverFails(Defined(tfd))
      val self: Option[(Variable, Encoded)] =
        if (failing) Some { val v = Variable.fresh("fails", BooleanType(), true); v -> encodeSymbol(v) }
        else None

      // A call that returns a value of a quotient that the body builds is a term of that value,
      // whose representative is read as the representation it is built from (see [[QuotientTemplates]])
      val builtResult: Types = p match {
        case v: Variable if bodyClauses.exprVars.contains(v) =>
          val encodedResult = bodyClauses.exprVars(v)
          lazy val encodedCall = mkEncoder(substMap ++ bodyClauses.condVars ++ bodyClauses.exprVars)(call)
          bodyClauses.types.flatMap { case (b, typings) =>
            val results: Set[Typing] = scala.collection.immutable.ListSet.from(typings.collect {
              case Typing(tpe, rep, QuotientValue(abs, true)) if abs == encodedResult =>
                Typing(tpe, rep, QuotientResult(encodedCall))
              case Typing(tpe, rep, QuotientBranch(abs, total)) if abs == encodedResult =>
                Typing(tpe, rep, QuotientBranch(encodedCall, total))
            })
            if (results.isEmpty) None else Some(b -> results)
          }
        case _ => OrderedMap.empty
      }

      // The representation that the call is read as, where it is read as it is built, is a
      // function of its arguments (see [[quotientCallRepresentation]])
      val callRepresentation: Types = quotientCallRepresentation(tfd, fdArgs) match {
        case Some(rep) =>
          val encoder = mkEncoder(substMap ++ bodyClauses.condVars ++ bodyClauses.exprVars)
          OrderedMap(pathVar._2 -> scala.collection.immutable.ListSet[Typing](
            Typing(tfd.getType, encoder(call), QuotientTerm(encoder(rep)))))
        case None => OrderedMap.empty
      }

      // Where the call may fail, it is only the value that its body builds where it doesn't fail,
      // so it is only read as that value there: under a path that its own path defines as that of
      // the branch that builds the value and the call's success
      val condVarOf: Map[Encoded, Variable] = bodyClauses.condVars.map(_.swap) + (pathVar._2 -> start)
      val succeeding: Seq[(Variable, Encoded, Variable, Expr)] = self.toSeq.flatMap { (fails, _) =>
        builtResult.keys.toSeq.map { b =>
          val ok = Variable.fresh("b", BooleanType(), true)
          (ok, encodeSymbol(ok), condVarOf(b), Not(fails))
        }
      }
      val guardedBuilt: Types = if (self.isEmpty) builtResult else
        OrderedMap.from((builtResult.toSeq zip succeeding).map { case ((_, ts), (_, okT, _, _)) => okT -> ts })

      val tmplClauses: TemplateClauses = {
        val unless = self.map(_._1).toSeq ++ diverging
        val result = if (unless.isEmpty) Equals(call, p) else Implies(Not(orJoin(unless)), Equals(call, p))
        val clauses0 = (bodyClauses + (start -> result, ClauseTag("function", "body"))).copy(types = bodyClauses.types `merge` guardedBuilt `merge` callRepresentation)
        val clauses1 = succeeding.foldLeft(clauses0) { case (cls, (ok, okT, bVar, succeeds)) =>
          val value = And(bVar, succeeds)
          val definition = Equals(ok, value)
          cls.copy(
            condVars = cls.condVars + (ok -> okT),
            condTree = cls.condTree `merge` OrderedMap(bVar -> OrderedSet(ok)),
            definitions = cls.definitions `merge` OrderedMap(bVar -> Seq(definition)),
            meanings = if (loggingRules) cls.meanings :+ (ok -> value) else cls.meanings,
            tags = if (loggingRules) cls.tags + (definition -> ClauseTag("function", "path")) else cls.tags)
        }
        val clauses = self.fold(clauses1)(s => clauses1.copy(exprVars = clauses1.exprVars + s))

        // Register the function's return as a contract typing to enable
        // induction with refinement types
        if (ContractUnrolling `unroll` tfd.returnType) {
          // The return type only holds for arguments that lie in the parameter types, so
          // it is assumed only once the arguments' membership in these types is shown.
          // Under `optAssumeChecked`, the front-end has checked the arguments of every call, so
          // the return type is assumed directly.
          val (domains, domClauses) = if (modes.assumeChecked) (Seq.empty[Expr], TemplateClauses()) else
            tfd.params.foldLeft((Seq.empty[Expr], TemplateClauses())) { case ((domains, domClauses), vd) =>
              mkTypeClauses(start, vd.tpe, vd.toVariable, substMap, inDomain = true)(using MembershipGenerator) match {
                case (BooleanLiteral(true), _) => (domains, domClauses)
                case (p, pClauses) => (domains :+ p, domClauses ++ pClauses)
              }
            }

          val allClauses = clauses ++ domClauses
          val closures = typeOps.variablesOf(tfd.returnType).toSeq.sortBy(_.id).map(v => Left(substMap(v)))
          val call = mkCall(tfd, arguments.map(_._2))
          if (domains.isEmpty) {
            val typing = Typing(tfd.returnType, call, Constraint(trueT, closures, false))
            allClauses.copy(types = allClauses.types `merge` OrderedMap(pathVar._2 -> OrderedSet(typing)))
          } else {
            val result = Variable.fresh("result", BooleanType(), true)
            val resultT = encodeSymbol(result)
            val typing = Typing(tfd.returnType, call, Constraint(resultT, closures, false))
            allClauses.copy(
              exprVars = allClauses.exprVars + (result -> resultT),
              guardedExprs = allClauses.guardedExprs `merge` (start -> Implies(andJoin(domains), result)),
              tags = allClauses.tags + (Implies(start, Implies(andJoin(domains), result)) -> ClauseTag("function", "result-typing")),
              types = allClauses.types `merge` OrderedMap(pathVar._2 -> OrderedSet(typing)))
          }
        } else {
          clauses
        }
      }

      val (contents0, str) = Template.contents(
        pathVar, arguments, tmplClauses, optCall = Some(Defined(tfd)), partial = failing, source = Some((Some(call), body)),
        definition = true, self = self.map(_._2))
      val ranked = rankClauses(tfd, contents0, bodySites)
      val contents = contents0.copy(clauses = contents0.clauses ++ ranked,
        tags = if (loggingRules) contents0.tags ++ ranked.map(_ -> ClauseTag("function", "rank")) else contents0.tags)

      val funString : () => String = () => {
        "Template for def " + tfd.signature +
        "(" + tfd.params.map(a => a.id.toString + " : " + a.getType).mkString(", ") + ") : " +
        tfd.getType + " is :\n" + str()
      }

      val res = new FunctionTemplate(contents, funString)
      functionCaches.templates(tfd -> polarity) = res
      res
    })
  }

  /** Whether some call may reach itself on the same arguments (see `rankClauses`). The search for
    * models assumes that it doesn't, and proofs don't, so neither relies on a call diverging. */
  private lazy val diverges: Encoded = {
    functionCaches.rankedCalls = true
    encodeSymbol(Variable.fresh("diverges", BooleanType(), true))
  }

  /** The rank of the call `tfd(args)`: an uninterpreted integer function of the arguments. */
  private def rank(tfd: TypedFunDef, args: Seq[Expr]): Expr = {
    val r = functionCaches.ranks.getOrElseUpdate(tfd, {
      val r = Variable.fresh("rank_" + tfd.id.name,
        if (tfd.params.isEmpty) IntegerType() else FunctionType(tfd.params.map(_.getType), IntegerType()), true)
      functionCaches.rankSymbols(r) = encodeSymbol(r)
      r
    })
    if (tfd.params.isEmpty) r else Application(r, args)
  }

  /** Clauses stating that a call ranks higher than the calls that evaluating its body reaches, on the
    * paths that reach them.
    *
    * A call that returns a value has a finite evaluation, so ranking each call by the depth of its
    * evaluation satisfies these clauses. A call that reaches itself, possibly through other calls,
    * on the same arguments never returns, as evaluation is deterministic: the ranks along the cycle
    * can't decrease. Without these clauses, the equations of the calls on such a cycle, e.g.
    * `f(x) = g(x)` and `g(x) = f(x)`, would be satisfied by any value once every call on it is
    * unfolded, and models could rely on these values. This includes `f(x) = f(x)` for
    * `def f(x) = f(x)`, whose body call is dropped from the template (see `Template.extractCalls`).
    *
    * The clauses only hold unless `diverges` does, which the search for models assumes not to hold,
    * so that models never take the paths that close a cycle, but proofs don't: a query whose answer
    * depends on a call diverging is neither satisfiable nor refuted, as the evaluator can't tell
    * either, and the solver answers `Unknown`.
    *
    * Under `optAssumeChecked`, the front-end has checked that functions are total, so every call
    * returns and no call reaches itself: the clauses are satisfied by the depths of the evaluations,
    * whatever the values of the other symbols, and are left out.
    *
    * Only the calls of the body are ranked: the evaluator doesn't evaluate the calls in type checks,
    * and those in lambdas and quantifiers belong to their own templates.
    *
    * Among these, only the calls to the functions that call `tfd` back are ranked. A cycle of calls
    * stays among functions that call each other, so the clauses of the other calls don't rule out
    * any: given ranks that satisfy the clauses within each group of mutually recursive functions,
    * shifting the ranks of each group above those of the groups it calls satisfies them all, as
    * the clauses only mention finitely many calls. */
  private def rankClauses(tfd: TypedFunDef, contents: TemplateContents,
                          sites: Seq[(Variable, FunctionInvocation)]): Clauses = if (modes.assumeChecked) Seq.empty else {
    val callers = transitiveCallers(tfd.id)
    val ranked = sites.collect { case (b, fi) if callers(fi.id) => (b, fi, rank(fi.tfd, fi.args)) }
    if (ranked.isEmpty) Seq.empty else {
      val self = rank(tfd, tfd.params.map(_.toVariable))
      val allSymbols = OrderedMap(contents.pathVar) ++ contents.arguments ++ contents.condVars ++ contents.exprVars ++
        contents.lambdas.map(_.ids) ++ contents.quantifications.flatMap(_.mapping) ++ functionCaches.rankSymbols ++
        typeCaches.tpSubst ++ uninterpretedSubst
      val encoder = mkEncoder(allSymbols)
      ranked.flatMap { case (b, fi, callee) =>
        // Calls whose arguments mention symbols that the template doesn't bind aren't ranked
        if (!exprOps.variablesOf(callee).forall(allSymbols.contains)) Seq.empty
        else {
          leftOpen(diverges)
          Rule.Decreases(encoder(b), encoder(GreaterThan(self, callee)), Some(diverges)).clauses
        }
      }
    }
  }

  /** The templates of the interpretations of uninterpreted functions, whose calls are the
    * applications of their free functions (see [[TemplateGenerator.interpretedFunctions]]). */
  object InterpretedTemplate {
    def apply(callee: Interpreted): FunctionTemplate = functionCaches.interpreted.getOrElse(callee, {
      val Lambda(params, body) = interpretation(callee.id, callee.tps).get: @unchecked
      val args = params.map(_.freshen.toVariable)
      val interpreted = exprOps.replaceFromSymbols((params zip args).toOrderedMap, body)

      val start = Variable.fresh("start", BooleanType(), true)
      val pathVar = start -> encodeSymbol(start)
      val arguments = args.map(v => v -> encodeSymbol(v))
      val substMap = arguments.toOrderedMap + pathVar

      val (p, clauses) = mkExprClauses(start, interpreted, substMap)
      val tmplClauses = clauses + (start -> Equals(Application(callee.function, args), p), ClauseTag("function", "body"))

      // The application that the body defines is the call itself, rather than an application on
      // its paths whose failure would be the body's (see [[PartialFunctions.appFailure]])
      val selfApp = uninterpretedSubst(callee.function) -> callee.function.getType.asInstanceOf[FunctionType]
      val (contents, str) = Template.contents(pathVar, arguments, tmplClauses, optCall = Some(callee),
        optApp = Some(selfApp), partial = true,
        source = Some((Some(Application(callee.function, args)), interpreted)))
      val res = new FunctionTemplate(contents, () => "Template for the interpretation of " + callee.signature + " is :\n" + str())
      functionCaches.interpreted(callee) = res
      res
    })
  }

  class FunctionTemplate private[FunctionTemplates](
    val contents: TemplateContents,
    stringRepr: () => String) extends Template {

    private lazy val str : String = stringRepr()
    override def toString : String = str
  }

  def instantiateCall(blocker: Encoded, fi: Call): Clauses = (fi.callee, fi.polarity) match {
    // the unfolding of a call of an exactly typed function is deferred (see [[exactlyTyped]])
    case (Defined(tfd), _) if exactlyTyped(tfd) =>
      state.update(s => s.copy(deferred = s.deferred.register(blocker, currentGeneration, OrderedSet(fi))))
      Seq.empty
    // the call of an equivalence that an equality makes at its polarity unfolds at once, at that
    // polarity, as its body would be encoded there
    case (Defined(tfd), Some(_)) =>
      val failure = if (neverFails(fi.callee)) None else Some(callFailure(fi))
      Rule.Unfold(FunctionTemplate(tfd, fi.polarity), blocker, fi.args ++ fi.tpSubst, failure).clauses
    case _ =>
      state.update(s => s.copy(calls = s.calls.register(blocker, nextGeneration(currentGeneration), OrderedSet(fi))))
      Seq.empty
  }

  def getCalls: Seq[(Encoded, Call)] = state.get.defBlockers.toList.map(p => p._2 -> p._1)

  /** Whether calls of `tfd` can reach an uninterpreted function, in which case ground calls of
    * `tfd` can't be evaluated. */
  private def callsUninterpreted(tfd: TypedFunDef): Boolean = functionCaches.uninterpreted.getOrElseUpdate(tfd.id,
    reachableFunctions(tfd.id).exists { fid =>
      exprOps.exists { case _: UninterpretedCall => true case _ => false } (getFunction(fid).fullBody)
    })

  /** The clauses that say that the values of quotients on which two unfolded calls of a function
    * differ, when they differ on nothing else, are not equivalent if they are distinct, for the
    * calls that the model of a proof check reaches. The solver knows that such calls are equal
    * once the values are, and nothing else may compare the values (see [[QuotientTemplates]]). */
  protected def quotientCongruences(holds: Encoded => Boolean, value: (Encoded, Type) => Option[Expr]): Clauses = {
    // the calls that the model gives the same result have nothing to gain from equal arguments
    def sameResult(tfd: TypedFunDef, call1: Call, call2: Call): Boolean = (for {
      v1 <- value(mkCall(tfd, call1.args.map(_.encoded)), tfd.getType)
      v2 <- value(mkCall(tfd, call2.args.map(_.encoded)), tfd.getType)
    } yield v1 == v2).getOrElse(false)

    // the calls of an equivalence are how the values of its quotient are compared in the first place
    val equivalences = symbols.sorts.values.flatMap(_.quotient.map(_.id)).toOrderedSet

    // an equivalence that quantifies makes calls of its own for each pair it relates, whose
    // arguments this would relate in turn
    def cheap(tpe: Type): Boolean = tpe match {
      case adt: ADTType => adt.getSort.definition.quotient.exists(eqv => !quantifyingEquivalence(eqv.id))
      case _ => false
    }

    val calls = state.get.defBlockers.toSeq.collect {
      case (call @ Call(Defined(tfd), _, _, _), blocker)
      if tfd.params.exists(vd => isQuotientType(vd.getType)) && !equivalences(tfd.id) => (tfd, call, blocker)
    }.orderedGroupBy(_._2.callee)

    (for {
      (_, group) <- calls.toSeq if group.size > 1
      ((tfd, call1, blocker1), i) <- group.zipWithIndex
      (_, call2, blocker2) <- group.drop(i + 1)
      differing = (tfd.params zip (call1.args zip call2.args)).filter(p => p._2._1.encoded != p._2._2.encoded)
      if differing.nonEmpty && differing.forall(p => cheap(p._1.getType)) && holds(blocker1) && holds(blocker2)
      if !sameResult(tfd, call1, call2)
      (_, (e1, e2)) <- differing
      clause <- relateHalf(e1.encoded, e2.encoded, false, unlessCompared = true)
    } yield clause)
  }

  /** The template of the call `tfd(args)` under `blocker`, as the value that the evaluator computed
    * for it. */
  private def valueTemplate(tfd: TypedFunDef, value: Expr, blocker: Encoded, args: Seq[Arg]): Template = {
    val start = Variable.fresh("cs", BooleanType())
    val (p, cls) = mkExprClauses(start, value, OrderedMap(start -> blocker))
    val tmplClauses = cls + (start -> Equals(tfd.applied, p))

    val (valueContents, _) = Template.contents(
      start -> blocker,
      tfd.params.map(_.toVariable) zip args.map(_.encoded),
      tmplClauses,
      optCall = Some(Defined(tfd)),
      partial = !neverFails(Defined(tfd)),
      source = Some((Some(tfd.applied), value))
    )

    new Template { val contents = valueContents }
  }

  private[unrolling] def mkCall(tfd: TypedFunDef, args: Seq[Encoded]): Encoded = {
    val (asT, call) = functionCaches.calls.getOrElse(tfd, {
      val as = tfd.params.map(vd => Variable.fresh("x", vd.getType, true))
      val asT = as.map(encodeSymbol)
      val res = (asT, mkEncoder((as zip asT).toOrderedMap)(tfd.applied(as)))
      functionCaches.calls(tfd) = res
      res
    })

    mkSubstituter((asT zip args).toOrderedMap)(call)
  }

  /** The state of [[functionsManager]], which push saves and pop restores as a whole.
    *
    * @param calls the calls that each blocker guards, which are unfolded with it
    * @param deferred the calls of exactly typed functions that each blocker guards, which are
    *                 only unfolded once a model needs them, and which a model doesn't have to be
    *                 unrolled through otherwise (see [[exactlyTyped]])
    * @param defBlockers the definition blocker of each unfolded call, under which its body is
    *                    instantiated, in the order in which the calls were unfolded
    */
  private[unrolling] case class FunctionsState(
    calls: Pending[Encoded, Call],
    deferred: Pending[Encoded, Call],
    defBlockers: OrderedMap[Call, Encoded])

  private[unrolling] object functionsManager extends Manager {
    private[FunctionTemplates] val state = new Snapshots(FunctionsState(Pending.empty, Pending.empty, OrderedMap.empty))

    private lazy val evaluator = semantics.getEvaluator(using context.withOpts(evaluators.optEvalQuantifiers(false)))

    val incrementals: Seq[IncrementalState] = Seq(state)

    def unrollGeneration: Option[Int] = state.get.calls.generation

    /** Whether calls of exactly typed functions are left to unfold (see [[exactlyTyped]]). */
    def hasDeferred: Boolean = !state.get.deferred.isEmpty

    def satisfactionAssumptions: Seq[Encoded] =
      state.get.calls.keys.toSeq.map(b => functionCaches.negations.getOrElseUpdate(b, mkNot(b))) ++
        (if (functionCaches.rankedCalls) Seq(mkNot(diverges)) else Seq.empty)
    def refutationAssumptions: Seq[Encoded] = Seq.empty

    def promoteBlocker(b: Encoded): Boolean = state.get.calls.promote(b) match {
      case Some(calls) =>
        state.update(_.copy(calls = calls))
        true
      case None =>
        false
    }

    def unroll(focus: Set[Encoded]): Clauses = if (state.get.calls.isEmpty) Seq.empty else {
      val (dueCalls, rest) = state.get.calls.dequeue(focus, identity)
      state.update(_.copy(calls = rest))
      unfold(dueCalls, Seq.empty)
    }

    /** Unfolds all the deferred calls (see [[exactlyTyped]]). */
    def unrollDeferred(): Clauses = if (state.get.deferred.isEmpty) Seq.empty else {
      val due = state.get.deferred.entries.toSeq.map { case (b, (gen, calls)) => (b, gen, calls) }
      state.update(_.copy(deferred = Pending.empty))
      reporter.debug("Unrolling the deferred calls")
      unfold(Seq.empty, due)
    }

    private def unfold(dueCalls: Seq[(Encoded, Int, Set[Call])], dueDeferred: Seq[(Encoded, Int, Set[Call])]): Clauses = {
      val newClauses = new scala.collection.mutable.ListBuffer[Encoded]
      val thisCallInfos = dueCalls ++ dueDeferred
      val remainingBlockers = LinkedHashSet.empty ++ thisCallInfos.map(_._1)

      // an interruption stops the unrolling between blockers, never within the calls of one
      for ((blocker, gen, calls) <- thisCallInfos if calls.nonEmpty && !interrupted;
           _ = remainingBlockers -= blocker;
           call @ Call(callee, args, tpSubst, _) <- calls) {
        val newCls = new scala.collection.mutable.ListBuffer[Encoded]

        val defBlocker = state.get.defBlockers.get(call) match {
          case Some(defBlocker) =>
            // we already have defBlocker => f(args) = body
            defBlocker

          case None =>
            // we need to define this defBlocker and link it to definition
            val defBlocker = encodeSymbol(Variable.fresh("d", BooleanType(), true))
            state.update(s => s.copy(defBlockers = s.defBlockers.updated(call, defBlocker)))

            callee match {
              case interpreted: Interpreted =>
                newCls ++= Rule.Unfold(InterpretedTemplate(interpreted), defBlocker, args, Some(callFailure(call))).clauses
              case Defined(tfd) =>
                // Ground calls are evaluated rather than unfolded, and unfolded when evaluation fails. A call is
                // blocked if a ground argument that runs no functions gets stuck (e.g. `nil.tail`).
                val (inlining, skip) = context.timers.solvers.`eval-call`.run {
                  val groundArgs = (args zip tfd.params).map { p =>
                    decodePartial(p._1.encoded, p._2.getType)
                      .map(e => exprOps.postMap {
                        case IsTyped(v: Variable, ft: FunctionType) =>
                          lambdaTemplates.find(_.ids._1 == v).map(_.lambda)
                        case _ => None
                      } (e))
                      .filter(exprOps.variablesOf(_).isEmpty)
                  }

                  val groundCall =
                    if (groundArgs.forall(_.isDefined)) Some(tfd.applied(groundArgs.map(_.get)))
                    else None

                  def runsFunctions(arg: Expr): Boolean = exprOps.exists {
                    case (_: FunctionInvocation) | (_: Application) => true
                    case adt: ADT => adt.getConstructor.sort.definition.hasInvariant
                    case _ => false
                  } (arg)

                  val stuck = groundArgs.flatten.exists { arg =>
                    !runsFunctions(arg) && (evaluator.eval(arg) match {
                      case evaluators.EvaluationResults.RuntimeError(_) => !interruptManager.isInterrupted
                      case _ => false
                    })
                  }

                  val inlining = if (stuck) None
                    else groundCall.filter(e => !callsUninterpreted(tfd) && isPure(e)).map(e => evaluator.eval(e))
                  (inlining, stuck)
                }

                val failure = if (neverFails(callee)) None else Some(callFailure(call))
                val rule =
                  if (skip) Rule.Unreachable(defBlocker)
                  else inlining.flatMap(_.result) match {
                    case Some(value) =>
                      Rule.Unfold(valueTemplate(tfd, value, defBlocker, args), defBlocker, Seq.empty, failure)
                    case None => Rule.Unfold(FunctionTemplate(tfd, call.polarity), defBlocker, args ++ tpSubst, failure)
                  }
                newCls ++= rule.clauses
            }

            defBlocker
        }

        // We connect it to the defBlocker: blocker => defBlocker
        if (defBlocker != blocker) {
          registerImplication(blocker, defBlocker)
          newCls ++= enables(blocker, defBlocker)
        }

        reporter.debug("Unrolling behind "+call+" ("+newCls.size+")")
        for (cl <- newCls) {
          reporter.debug("  . "+cl)
        }

        newClauses ++= newCls
      }

      // the blockers that an interruption left out are unfolded later
      for ((b, gen, calls) <- dueCalls if remainingBlockers(b)) {
        state.update(s => s.copy(calls = s.calls.register(b, gen, calls)))
      }
      for ((b, gen, calls) <- dueDeferred if remainingBlockers(b)) {
        state.update(s => s.copy(deferred = s.deferred.register(b, gen, calls)))
      }

      reporter.debug(s"   - ${newClauses.size} new clauses")

      newClauses.toSeq
    }
  }
}
