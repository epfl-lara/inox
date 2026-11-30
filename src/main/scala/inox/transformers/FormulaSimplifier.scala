/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package transformers

import inox.collections.*

import evaluators.EvaluationResults._
import solvers.PurityOptions
import scala.util.chaining._

/** A simplifier of the formulas that the solvers are given: the simplification under path
  * conditions of [[SimplifierWithPC]], which here also does what helps the instantiation of
  * quantifiers and evaluates ground terms.
  *
  * In one traversal, the simplification applies the lambdas that the path binds, which inlines
  * those that are bound around quantifiers, simplifies the quantifiers, rewrites the sets, bags
  * and maps that quantifiers are instantiated on, inlines the functions that have quantifiers
  * (see [[inlines]]), lifts the assumptions of the subterms of an assumption and evaluates the
  * ground terms, whose values it then simplifies with: a conditional whose condition evaluates
  * is one of its branches.
  *
  * In the body of a lambda, a ground term is part of how the function is written, and functions
  * are compared as they are written: `x => x + 10 / 2` and `x => x + 5` are not the same
  * function. Such a term is only evaluated if each of its operations is pure whatever its
  * operands are, which a division is not, and neither is the call of a function whose recursion
  * is in the body of a lambda, like `zero = Lang(false, x => zero)`, whose value calls it again.
  *
  * All that is done to a formula is done by one simplifier, which records the steps of what it
  * does in the recorder that it is given with the formula (see
  * [[TransformationRecorder]]): the traversal has it in its path, and the simplifier itself
  * keeps nothing of a formula, so that one simplifier serves the simplifications that are
  * recorded and those that are not. */
trait FormulaSimplifier extends SimplifierWithPath { self =>

  import trees._
  import trees.exprOps._
  import symbols.{given, _}

  private given PurityOptions = opts

  /** The sets, bags and maps of several elements as updates of smaller ones, which the
    * instantiation of quantifiers matches on. */
  private def matcher(e: Expr): Option[Expr] = e match {
    case f @ FiniteSet(elems, base) if elems.nonEmpty =>
      Some(elems.foldLeft(FiniteSet(Seq.empty, base).copiedFrom(f): Expr)(SetAdd(_,_).copiedFrom(f)))
    case f @ FiniteBag(pairs :+ (pair @ (key, _)), base) if pairs.nonEmpty =>
      Some(pairs.foldRight((FiniteBag(Seq(pair), base).copiedFrom(f): Expr, Seq(key))) {
        case (pair @ (key, _), (bag, elems)) => (ifExpr(
          orJoin(elems.map(e => Equals(e, key).copiedFrom(f))).copiedFrom(f),
          bag,
          BagUnion(bag, FiniteBag(Seq(pair), base).copiedFrom(f)).copiedFrom(f)
        ).copiedFrom(f), key +: elems)
      }._1)
    case f @ FiniteMap(pairs, dflt, from, to) if pairs.nonEmpty =>
      Some(pairs.foldLeft(FiniteMap(Seq.empty, dflt, from, to).copiedFrom(f): Expr) {
        (map, pair) => MapUpdated(map, pair._1, pair._2).copiedFrom(f)
      })
    case _ => None
  }

  // The call edges of the functions and which of them are inlined (see [[inlines]]), which only
  // depend on the symbols
  private val callees = new java.util.concurrent.ConcurrentHashMap[Identifier, Set[Identifier]]  // scalafix:ok NoHashCollections; lookups only
  private val inlined = new java.util.concurrent.ConcurrentHashMap[Identifier, java.lang.Boolean]  // scalafix:ok NoHashCollections; lookups only
  private val recursions = new java.util.concurrent.ConcurrentHashMap[Identifier, java.lang.Boolean]  // scalafix:ok NoHashCollections; lookups only
  private val suspendedCallees = new java.util.concurrent.ConcurrentHashMap[Identifier, Set[Identifier]]  // scalafix:ok NoHashCollections; lookups only
  private val suspendedRecursions = new java.util.concurrent.ConcurrentHashMap[Identifier, java.lang.Boolean]  // scalafix:ok NoHashCollections; lookups only

  // the functions that `e` calls: an equality of a sort calls its equality function
  private def calledIn(e: Expr): Set[Identifier] = collect[Identifier] {
    case fi: FunctionInvocation => OrderedSet(fi.id)
    case Equals(IsTyped(_, adt: ADTType), _) if adt.getSort.hasEquality => OrderedSet(adt.getSort.equality.get.id)
    case _ => OrderedSet.empty
  } (e)

  private def calleesOf(id: Identifier): Set[Identifier] =
    callees.computeIfAbsent(id, id => calledIn(getFunction(id).fullBody))

  /** Whether the function `id` is called from its own body, directly or not. */
  private def recursive(id: Identifier): Boolean =
    recursions.computeIfAbsent(id, id => java.lang.Boolean.valueOf {
      val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
      var todo = calleesOf(id).toList
      while (todo.nonEmpty) {
        val callee = todo.head
        todo = todo.tail
        if (seen.add(callee)) todo = calleesOf(callee).toList ++ todo
      }
      seen(id)
    }).booleanValue

  // the functions that each function calls in the bodies of its lambdas
  private def suspendedCalleesOf(id: Identifier): Set[Identifier] =
    suspendedCallees.computeIfAbsent(id, id => collect[Identifier] {
      case Lambda(_, body) => calledIn(body)
      case _ => OrderedSet.empty
    } (getFunction(id).fullBody))

  /** Whether the function `id` is called from its own body, directly or not, through a call in
    * the body of a lambda: its value is then a function that calls it again, like that of
    * `zero = Lang(false, x => zero)`. */
  private def suspendedRecursive(id: Identifier): Boolean =
    suspendedRecursions.computeIfAbsent(id, id => java.lang.Boolean.valueOf {
      // the functions that are reached, and whether through a call in a lambda
      val seen = scala.collection.mutable.LinkedHashSet.empty[(Identifier, Boolean)]
      var todo: List[(Identifier, Boolean)] = List(id -> false)
      var found = false
      while (todo.nonEmpty && !found) {
        val (caller, suspended) = todo.head
        todo = todo.tail
        val inLambdas = suspendedCalleesOf(caller)
        for (callee <- calleesOf(caller); next = callee -> (suspended || inLambdas(callee))) {
          if (next == (id -> true)) found = true
          else if (seen.add(next)) todo ::= next
        }
      }
      found
    }).booleanValue

  /** Whether the calls of the function `id` are inlined: it has a quantifier outside of
    * assumptions, which then has the polarity of the call, and is not (mutually) recursive. Calls
    * are followed through the equalities of sorts, which count as calls of the equality function
    * of the sort.
    *
    * The equalities of a sort whose equality function is inlined are not inlined themselves:
    * they are kept as equalities, of which the solvers know more than the function says (see
    * `EqualityTemplates`). The quantifiers of the function are encoded at the polarity of the
    * equality where its template is generated (see `TemplateGenerator`). */
  def inlines(id: Identifier): Boolean = {
    def hasForall(e: Expr): Boolean = e match {
      case _: Forall => true
      case Assume(_, body) => hasForall(body)
      case Operator(es, _) => es.exists(hasForall)
    }

    inlined.computeIfAbsent(id, id => java.lang.Boolean.valueOf(
      hasForall(getFunction(id).fullBody) && !recursive(id)
    )).booleanValue
  }

  /** Whether the operation of `e` is pure whatever its operands are: with variables for its
    * operands, it is pure without assuming that it is checked. The purity of a function doesn't
    * look at the bodies of its lambdas: a function whose recursion is in one is pure, and its
    * value calls it again, so its call is not such an operation. Neither is a binding, whose
    * body is not an operand. */
  private def total(e: Expr): Boolean = e match {
    case fi: FunctionInvocation if suspendedRecursive(fi.id) => false
    case _: Let => false
    case Operator(es, recons) => isAlwaysPure(recons(es.map(e => Variable.fresh("x", e.getType))))
  }

  /** Whether the operands of `e` are values, or rounding modes, which are their own values.
    * The operands of a term are simplified before it, and evaluated: a ground one that is not
    * a value is one that is not evaluated, and neither is the term then. This is what tells
    * most terms that are not ground, at no cost. The body of a binding is not an operand: it is
    * not ground without its binding. */
  private def ofValues(e: Expr): Boolean = e match {
    case _: Variable => false
    case Let(_, e, _) => isValue(e)
    case Operator(es, _) => es.forall(e => isValue(e) || e.getType == RoundingMode)
  }

  /** The value of the term `e`, if it is ground and not a value, its operands are values,
    * `evaluator` evaluates it and it is pure. In the body of a lambda, where the term is part
    * of how the function is written and functions are compared as they are written, it is only
    * evaluated if its operation is [[total]]: `10 / 2` stays in `x => x + 10 / 2`. */
  private def evaluated(e: Expr, path: Env, evaluator: Expr => Option[Expr]): Option[Expr] =
    if (!ofValues(e) || isValue(e) || !isGround(e)) None
    else if (!(if (path.underLambda) total(e) else symbols.isPure(e))) None
    else evaluator(e).map { v =>
      val value = freshenLocals(v)
      val r = path.recorder
      if (r.active) r.at(e)(value.tap(recordEvaluation(r, e, _)))
      value
    }

  /** Evaluates with `evaluator` the terms of `e` that the occurrences of `value` make ground,
    * from the smallest ones: `e` is a simplified term in which `value`, which is ground, was
    * substituted for a variable. The other terms of `e` are as the simplification left them. */
  private def evaluatedAround(e: Expr, value: Expr, path: Env, evaluator: Expr => Option[Expr]): Expr = {
    val r = path.recorder
    // what `e` becomes, whether `value` occurs in it, and its free variables
    def rec(e: Expr, path: Env): (Expr, Boolean, Set[Variable]) = e match {
      case _ if e eq value => (e, true, OrderedSet.empty)
      case v: Variable => (v, false, OrderedSet(v))
      case _ =>
        val (ids, vs, es, tps, flags, builder) = deconstructor.deconstruct(e)
        val inner = e match { case _: Lambda => path.inLambda case _ => path }
        var occurs = false
        var vars = OrderedSet.empty[Variable]
        def here: Expr = {
          val res = es.map(rec(_, inner))
          occurs = res.exists(_._2)
          vars = vs.foldRight(res.flatMap(_._3).toOrderedSet ++ tps.flatMap(typeOps.variablesOf)) {
            case (v, vars) => vars - v ++ typeOps.variablesOf(v.tpe)
          }
          if (!occurs) e else {
            val node = builder(ids, vs, res.map(_._1), tps, flags).copiedFrom(e)
            if (vars.nonEmpty) node else evaluated(node, path, evaluator).getOrElse(node)
          }
        }
        val res = if (!r.active) here else r.at(e)(here)
        (res, occurs, vars)
    }
    rec(e, path)._1
  }

  /** Simplifies `e` under `path`, and evaluates what it becomes when that is ground and the path
    * has an evaluator. The term is simplified first, so that what the simplification does of a
    * ground term is done by its rules, and recorded as their steps. */
  override protected def simplify(e: Expr, path: Env): (Expr, Boolean) = {
    val res = super.simplify(e, path)
    path.evaluator match {
      case Some(evaluator) => evaluated(res._1, path, evaluator).fold(res)(value => (value, true))
      case None => res
    }
  }

  /** Evaluates the terms of `e` that `value` makes ground, where it was substituted for the
    * variable of a binding that is inlined: these are not simplified again. A term that is not
    * ground makes none. */
  override protected def substituted(e: Expr, value: Expr, path: Env): Expr = path.evaluator match {
    case Some(evaluator) if isGround(value) => evaluatedAround(e, value, path, evaluator)
    case _ => e
  }

  /** The simplification under path conditions, which also
    * - rewrites the terms that [[matcher]] does, for the instantiation of quantifiers;
    * - inlines the calls of the functions that have quantifiers (see [[inlines]]), which gives
    *   the quantifiers the polarity of the call;
    * - lifts the assumptions of the subterms of an assumption into it. */
  override protected def simplifyCore(e: Expr, path: Env): (Expr, Boolean) = matcher(e) match {
    case Some(m) =>
      recorded("matchers", m, path)
      simplify(m, path)

    case None => e match {
      case l: Lambda => super.simplifyCore(l, path.inLambda)

      // the call unfolds into the body under the bindings of its parameters, which `inlined`
      // then drops where they are not used
      case fi: FunctionInvocation if inlines(fi.id) =>
        val inlined = fi.inlined
        recorded("unfold", unfolded(fi), path)
        recorded("logic", inlined, path)
        simplify(inlined, path)

      // The assumptions are lifted before the assumption is simplified, so that the bindings of
      // its body that only they use are dropped, and those that are then used once are inlined,
      // and again after, for those that the simplification brings in (such as by inlining).
      case assumption: Assume => super.simplifyCore(lifted(assumption, path), path) match {
        case (assumption: Assume, pure) => (liftedAssumptions(assumption, path), pure)
        case res => res
      }

      case _ => super.simplifyCore(e, path)
    }
  }

  /** The simplified assumption `assumption` with the assumptions of its subterms lifted into
    * its predicate, which is then simplified again. */
  private def liftedAssumptions(assumption: Assume, path: Env): Expr = {
    val to = lifted(assumption, path)
    if (to eq assumption) assumption else {
      val (rp, _) = simplify(to.pred, path)
      step("logic", assume(rp, to.body).copiedFrom(assumption), path)
    }
  }

  /** The assumption `assumption` with the assumptions of its subterms lifted into its
    * predicate, or `assumption` itself when it has none. */
  private def lifted(assumption: Assume, path: Env): Assume = {
    val Assume(pred, body) = assumption
    val (predAssumptions, newPred) = liftAssumptions(pred)
    val (bodyAssumptions, newBody) = liftAssumptions(body)
    if (predAssumptions.isEmpty && bodyAssumptions.isEmpty) assumption else {
      val lifted = andJoin(predAssumptions ++ (newPred +: bodyAssumptions))
      // The `logic` rule of certificates doesn't look into lambdas and quantifiers: an
      // assumption that is lifted out of one is not a step of that rule.
      def underBinders(e: Expr): Int = count {
        case Lambda(_, body) => count { case _: Assume => 1; case _ => 0 } (body)
        case Forall(_, body) => count { case _: Assume => 1; case _ => 0 } (body)
        case _ => 0
      } (e)
      val to = Assume(lifted, newBody).copiedFrom(assumption)
      recorded(if (underBinders(assumption) == underBinders(to)) "logic" else "lift-assumptions", to, path)
      to
    }
  }

  /** The steps of the evaluation of `e` to `value`, when the simplification is recorded. The
    * evaluator doesn't tell its steps: they are recorded for the evaluations that unfold
    * constants of the program, select fields of their values and test their constructors,
    * and the others are one step, of the rule `evaluate`. */
  private def recordEvaluation(r: Recorder, e: Expr, value: Expr): Unit = {
    if (r.active && e != value) {
      def steps(e: Expr): Expr = e match {
        case fi @ FunctionInvocation(_, _, Seq()) if !isValue(e) =>
          val body = unfolded(fi)
          r.rewrite("unfold", body)
          if (isValue(body)) body else steps(body)
        case ADTSelector(adt, selector) =>
          r.at(adt)(steps(adt)) match {
            case v @ ADT(id, tps, args) =>
              val field = args(v.getConstructor.definition.selectorID2Index(selector))
              r.rewrite("select", field)
              field
            case _ => r.node
          }
        case IsConstructor(adt, id) =>
          r.at(adt)(steps(adt)) match {
            case ADT(cons, _, _) =>
              val res = BooleanLiteral(cons == id)
              r.rewrite("logic", res)
              res
            case _ => r.node
          }
        case _ => e
      }
      val res = steps(e)
      r.rewrite(if (sameUpToLocals(res, value)) "rename" else "evaluate", value)
    }
  }

  /** Simplify all the pure and ground sub-expressions of the given expression,
    * by evaluating them using [[inox.evaluators.Evaluator]].
    * If `force` is omitted, the given expression will only be evaluated if it is
    * ground, pure, and does not contain uninterpreted calls or quantifiers.
    */
  def simplifyGround(expr: Expr, reportErrors: Boolean = false)(using sem: symbols.Semantics, ctx: Context): Expr = {
    val evalCtx = ctx.withOpts(evaluators.optEvalQuantifiers(false))
    val evaluator = sem.getEvaluator(using evalCtx)

    case class SimplifyGroundError(expr: Expr, result: Result[Expr]) {
      def errMsg: String = result match {
        case RuntimeError(msg) =>
          s"runtime error: $msg"
        case EvaluatorError(msg) =>
          s"evaluator error: $msg"
        case _ => ""
      }
      override def toString: String = {
        s"Forced evaluation of expression @ ${expr.getPos} failed because of a $errMsg"
      }
    }

    def evalChildren(e: Expr)(using PurityOptions): Expr = e match {
      case Operator(es, recons) => recons(es.map(rec))
    }

    // TODO: Should we run this within a fixpoint with simplifyByConstructor?
    def rec(e: Expr)(using PurityOptions): Expr = e match {
      case e if isValue(e) =>
        e
      case e if isGround(e) && symbols.isPure(e) =>
        val evaluated = evaluator.eval(e)
        evaluated.result.map { v =>
          val value = freshenLocals(v)
          value
        }.getOrElse {
          if (reportErrors) ctx.reporter.error(SimplifyGroundError(e, evaluated))
          evalChildren(e)
        }
      case l: Lambda =>
        evalChildren(l)(using PurityOptions.unchecked)
      case e =>
        evalChildren(e)
    }

    rec(expr)(using opts)
  }

  /** Simplifies the formula `e`, for the solvers: simplifies it under its path conditions,
    * and evaluates its ground subterms as it does. */
  def simplifyFormula(e: Expr, r: Recorder = noRecorder)(using ctx: Context, sem: symbols.Semantics): Expr = {
    val evaluator = sem.getEvaluator(using ctx.withOpts(evaluators.optEvalQuantifiers(false)))
    val path = Env.of(r, Some((e: Expr) => evaluator.eval(e).result))
    if (!r.active) transform(e, path) else r.at(e, "simplify")(transform(e, path))
  }
}
