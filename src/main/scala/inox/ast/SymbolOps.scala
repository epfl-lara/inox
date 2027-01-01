/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package ast

import inox.collections.*

import scala.collection.mutable.LinkedHashSet

import utils._
import solvers.{PurityOptions, SimplificationOptions}
import evaluators.EvaluationResults._
import transformers._

import scala.collection.mutable.{Map => MutableMap, Set => MutableSet}

object SymbolOps {
  /** Which ground subexpressions [[SymbolOps.normalizeStructure]] lifts out of lambdas into
    * dependencies (foralls are normalized with `Pure`). */
  enum NormalizationLifting {
    /** Only the simple expressions (see [[ExprOps.isSimple]]) that can't fail, so that lambdas
      * aren't lifted, and their locals are normalized with the body. */
    case Simple
    /** The expressions that can't fail, which keeps intensional equality. Partial operations that
      * may fail aren't lifted, since the solvers make the paths on which they fail infeasible, and
      * lifting them out of a lambda would make its creation fail rather than its applications. */
    case Pure
  }

  /** What [[SymbolOps.normalizeStructure]] normalizes the body of. */
  private[ast] enum NormalizationScope {
    /** A lambda, whose body is only evaluated when it is applied. */
    case Function
    /** A forall, whose E-matching patterns and (possibly refined) parameter types are preserved,
      * since refinements restrict the quantification domain. `instantiated` holds when the types
      * of its parameters have instances, so that its body is evaluated. */
    case Quantifier(instantiated: Boolean)
  }

  /** Whether `simplestValue` may run a solver to find a value of a sort with an invariant.
    *
    * It is turned off in the context of that solver, so that extracting its model doesn't start
    * another solver, and so on without end.
    */
  private object optSimplestValueSolver extends FlagOptionDef("simplest-value-solver", true)

  /** How many times the solver of `simplestValue` may unroll. Without a bound, it never ends for a
    * sort whose invariant only holds for infinite values, and the solvers of model extraction don't
    * have a timeout.
    */
  private object optSimplestValueUnrollBound extends IntOptionDef("simplest-value-unroll-bound", 10, "<Int> | -1 (unbounded)")

  private val identifiers = new scala.collection.mutable.ArrayBuffer[Identifier]
  private val indices: MutableMap[Identifier, Int] = MutableOrderedMap.empty
  def getId(index: Int): Identifier = synchronized {
    for (i <- identifiers.size to index) {
      val id = FreshIdentifier("x", true)
      identifiers += id
      indices(id) = i
    }
    identifiers(index)
  }

  /** The index of `id` if it is one of the identifiers of [[getId]]. */
  def normalizedIndex(id: Identifier): Option[Int] = synchronized { indices.get(id) }

  /** Whether `id` is one of the identifiers of [[getId]]. */
  def isNormalized(id: Identifier): Boolean = normalizedIndex(id).isDefined
}

/** Provides functions to manipulate [[Expressions.Expr]] in cases where
  * a symbol table is available (and required: see [[ExprOps]] for
  * simpler tree manipulations).
  *
  * @define encodingof Encoding of
  */
trait SymbolOps extends TypeOps { self =>
  import trees._
  import trees.exprOps._
  import symbols.{given, _}
  import SymbolOps.{NormalizationLifting, NormalizationScope}

  /** Override point for simplifier creation */
  protected def simplifierWithPC(popts: PurityOptions): SimplifierWithPC = {
    class Impl(override val trees: self.trees.type,
               override val symbols: self.symbols.type,
               override val s: self.trees.type,
               override val t: self.trees.type,
               override val opts: inox.solvers.PurityOptions)
      extends SimplifierWithPC with transformers.SimplifierWithPath

    new Impl(self.trees, self.symbols, self.trees, self.trees, popts)
  }

  protected trait SimplifierWithPC extends transformers.SimplifierWithPC {
    // The only values that can be assigned to `trees` and `symbols` are `self.trees` and `self.symbols` respectively,
    // but that has to be done in a concrete class explicitly overriding `trees` and `symbols`.
    // Otherwise, we can run into initialization issue.
    val trees: self.trees.type
    val symbols: self.symbols.type
  }

  private val simplifierCache: MutableMap[PurityOptions, SimplifierWithPC] = MutableOrderedMap.empty
  def simplifier(using purityOpts: PurityOptions): SimplifierWithPC = synchronized {
    simplifierCache.getOrElse(purityOpts, {
      val res = simplifierWithPC(purityOpts)
      simplifierCache(purityOpts) = res
      res
    })
  }

  /** A simplifier of formulas: [[simplifier]], with the passes of [[simplifyFormula]]. It records
    * the steps of what it does, for certificates, in the recorder that it is given with a
    * formula. */
  protected def formulaSimplifierWithPC(popts: PurityOptions): SimplifierWithPC & transformers.FormulaSimplifier = {
    class Impl(override val trees: self.trees.type,
               override val symbols: self.symbols.type,
               override val s: self.trees.type,
               override val t: self.trees.type,
               override val opts: inox.solvers.PurityOptions)
      extends SimplifierWithPC with transformers.FormulaSimplifier

    new Impl(self.trees, self.symbols, self.trees, self.trees, popts)
  }

  private val formulaSimplifierCache: MutableMap[PurityOptions, SimplifierWithPC & transformers.FormulaSimplifier] = MutableOrderedMap.empty
  private[inox] def formulaSimplifier(using purityOpts: PurityOptions): SimplifierWithPC & transformers.FormulaSimplifier = synchronized {
    formulaSimplifierCache.getOrElseUpdate(purityOpts, formulaSimplifierWithPC(purityOpts))
  }

  /** A recorder of the steps of a simplification, for certificates (see [[simplifyFormulaRecorded]]),
    * which is [[noRecorder]] for a simplification that is not recorded. */
  private[inox] type Recorder = transformers.TransformationRecorder { val trees: self.trees.type }

  /** The recorder of the simplifications that are not recorded, which is never active. */
  private[inox] lazy val noRecorder: Recorder = transformers.TransformationRecorder.none(trees)

  /** Whether `a` is `b` up to the names of the variables that they bind. */
  private[inox] def sameUpToLocals(a: Expr, b: Expr): Boolean = (a == b) || {
    def binders(e: Expr): Seq[Identifier] = {
      val ids = scala.collection.mutable.ArrayBuffer[Identifier]()
      preTraversal {
        case Let(vd, _, _) => ids += vd.id
        case Lambda(params, _) => ids ++= params.map(_.id)
        case Forall(params, _) => ids ++= params.map(_.id)
        case _ =>
      } (e)
      ids.toSeq
    }
    val (as, bs) = (binders(a), binders(b))
    as.size == bs.size && as.distinct.size == as.size && {
      val renamer = new ConcreteSelfTransformer {
        type Env = Map[Identifier, Identifier]
        override def transform(id: Identifier, env: Env): Identifier = env.getOrElse(id, id)
      }
      renamer.transform(a, (as zip bs).toOrderedMap) == b
    }
  }

  def simplifyExpr(expr: Expr)(using PurityOptions): Expr = simplifyIn(expr, Path.empty)

  def simplifyIn(e: Expr, path: Path)(using PurityOptions): Expr = {
    val s = simplifier
    val env = path.elements.foldLeft(s.initEnv) {
      case (env, Path.CloseBound(vd, e)) => env `withBinding` (vd -> e)
      case (env, Path.OpenBound(vd)) => env `withBound` vd
      case (env, Path.Condition(cond)) => env `withCond` cond
    }

    s.transform(e, env)
  }

  /** Override point for transformer with PC creation
    *
    * Note that we don't actually need the `PathProvider[P]` here but it will
    * become useful in the Stainless overrides. */
  protected def transformerWithPC[P <: PathLike[P]](
    path: P,
    theExprOp: (Expr, P, TransformerOp[Expr, P, Expr]) => Expr,
    theTypeOp: (Type, P, TransformerOp[Type, P, Type]) => Type
  )(using PathProvider[P]): TransformerWithPC[P] = {
    class Impl(override val s: self.trees.type,
               override val t: self.trees.type) extends TransformerWithPC[P](s, t)
      with TransformerWithExprOp
      with TransformerWithTypeOp {
      override protected def exprOp(expr: s.Expr, env: Env, op: TransformerOp[s.Expr, Env, t.Expr]): t.Expr =
        theExprOp(expr, env, op)

      override protected def typeOp(ty: s.Type, env: Env, op: TransformerOp[s.Type, Env, t.Type]): t.Type =
        theTypeOp(ty, env, op)
    }
    new Impl(self.trees, self.trees)
  }

  protected class TransformerWithPC[P <: PathLike[P]](override val s: self.trees.type,
                                                      override val t: self.trees.type)
    extends transformers.TransformerWithPC {
    self0: TransformerWithExprOp & TransformerWithTypeOp =>

    override type Env = P
  }

  def transformWithOps[P <: PathLike[P]](e: Expr, path: P)(
    exprOp: (Expr, P, TransformerOp[Expr, P, Expr]) => Expr,
    typeOp: (Type, P, TransformerOp[Type, P, Type]) => Type
  )(using PathProvider[P]): Expr =
    transformerWithPC[P](path, exprOp, typeOp).transform(e, path)

  def transformWithOps(e: Expr)(
    exprOp: (Expr, Path, TransformerOp[Expr, Path, Expr]) => Expr,
    typeOp: (Type, Path, TransformerOp[Type, Path, Type]) => Type
  ): Expr = transformWithOps(e, Path.empty)(exprOp, typeOp)

  def transformWithPC[P <: PathLike[P]](e: Expr, path: P, inTypes: Boolean)(
    exprOp: (Expr, P, TransformerOp[Expr, P, Expr]) => Expr
  )(using PathProvider[P]): Expr = {
    val typeOp: (Type, P, TransformerOp[Type, P, Type]) => Type =
      if (inTypes) (tpe: Type, env: P, op: TransformerOp[Type, P, Type]) => op.sup(tpe, env)
      else (tpe: Type, env: P, op: TransformerOp[Type, P, Type]) => tpe

    transformerWithPC[P](path, exprOp, typeOp).transform(e, path)
  }

  def transformWithPC[P <: PathLike[P]](e: Expr, path: P)(
    exprOp: (Expr, P, TransformerOp[Expr, P, Expr]) => Expr
  )(using PathProvider[P]): Expr =
    transformWithPC(e, path, false)(exprOp)

  def transformWithPC(e: Expr, inTypes: Boolean)(
    exprOp: (Expr, Path, TransformerOp[Expr, Path, Expr]) => Expr
  ): Expr = transformWithPC(e, Path.empty, inTypes)(exprOp)

  def transformWithPC(e: Expr)(
    exprOp: (Expr, Path, TransformerOp[Expr, Path, Expr]) => Expr
  ): Expr = transformWithPC(e, false)(exprOp)


  def collectWithPC[P <: PathLike[P], T](e: Expr, path: P, inTypes: Boolean)
                                        (pf: PartialFunction[(Expr, P), T])
                                        (using PathProvider[P]): Seq[T] = {
    var results: Seq[T] = Nil
    var pfLift = pf.lift
    transformWithPC(e, path, inTypes) { (e, path, op) =>
      results ++= pfLift(e, path)
      op.sup(e, path)
    }
    results
  }

  def collectWithPC[P <: PathLike[P], T](e: Expr, path: P)
                                        (pf: PartialFunction[(Expr, P), T])
                                        (using PathProvider[P]): Seq[T] = collectWithPC(e, path, false)(pf)

  def collectWithPC[T](e: Expr, inTypes: Boolean)(pf: PartialFunction[(Expr, Path), T]): Seq[T] =
    collectWithPC(e, Path.empty, inTypes)(pf)

  def collectWithPC[T](e: Expr)(pf: PartialFunction[(Expr, Path), T]): Seq[T] = collectWithPC(e, false)(pf)


  def existsWithPC[P <: PathLike[P]](e: Expr, path: P, inTypes: Boolean)
                                    (p: (Expr, P) => Boolean)
                                    (using PathProvider[P]): Boolean = {
    var result = false
    transformWithPC(e, path, inTypes) { (e, path, op) =>
      if (result || p(e, path)) {
        result = true
        e
      } else {
        op.sup(e, path)
      }
    }
    result
  }

  def existsWithPC[P <: PathLike[P]](e: Expr, path: P)
                                    (p: (Expr, P) => Boolean)
                                    (using PathProvider[P]): Boolean = existsWithPC(e, path, false)(p)

  def existsWithPC(e: Expr, inTypes: Boolean)(p: (Expr, Path) => Boolean): Boolean =
    existsWithPC(e, Path.empty, inTypes)(p)

  def existsWithPC(e: Expr)(p: (Expr, Path) => Boolean): Boolean = existsWithPC(e, false)(p)


  /** Replace each node by its constructor
    *
    * Remap the expression by calling the corresponding constructor
    * for each node of the expression. The constructor will perfom
    * some local simplifications, resulting in a simplified expression.
    */
  def simplifyByConstructors(expr: Expr): Expr = {
    def step(e: Expr): Option[Expr] = e match {
      case Not(t) => Some(not(t))
      case UMinus(t) => Some(uminus(t))
      case ADTSelector(e, sel) => Some(adtSelector(e, sel))
      case IsConstructor(e, id) => Some(isCons(e, id))
      case Equals(t1, t2) => Some(equality(t1, t2))
      case Implies(t1, t2) => Some(implies(t1, t2))
      case Plus(t1, t2) => Some(plus(t1, t2))
      case Minus(t1, t2) => Some(minus(t1, t2))
      case Times(t1, t2) => Some(times(t1, t2))
      case And(args) => Some(andJoin(args))
      case Or(args) => Some(orJoin(args))
      case Tuple(args) => Some(tupleWrap(args))
      case Application(e, es) => Some(application(e, es))
      case IfExpr(c, t, e) => Some(ifExpr(c, t, e))
      case _ => None
    }
    postMap(step)(expr)
  }

  /** Returns 'true' iff the evaluation of expression `expr` cannot lead to a crash. */
  def isPure(expr: Expr)(using PurityOptions): Boolean = isPureIn(expr, Path.empty)

  def isAlwaysPure(expr: Expr) = isPure(expr)(using PurityOptions.unchecked)

  /** Whether `expr` is pure as in partial correctness: its evaluation never gets stuck, though it
    * may diverge. Neither `expr` nor a function that it reaches has an assumption, an error, a
    * partial operation or an uninterpreted call (whose interpretation in a model may fail) that
    * may fail. Unlike [[isPure]], recursive calls are then fine, as an evaluation that gets stuck
    * is finite. The purity of each function
    * is computed assuming that of the functions on its cycles, so all those that `expr` reaches
    * must be pure. */
  def isPartiallyPure(expr: Expr): Boolean = {
    given PurityOptions = PurityOptions(assumeChecked = false, partial = true)
    val called = exprOps.functionCallsOf(expr).map(_.id)
    isPure(expr) && (called ++ transitiveCallees(called)).forall(simplifier.isPureFunction)
  }

  /** The conditions under which the evaluation of `expr` never gets stuck, though it may diverge,
    * where these can be told: the definedness of its partial operations, such as `y != 0` for
    * `x / y` or `t.is(Node)` for `t.left`, under the conditions on the way to them, as
    * `x >= 0 ==> y != 0` in `if (x >= 0) x / y else 0`. `None` if `expr` may get stuck otherwise.
    * As for [[isPartiallyPure]], the functions that `expr` calls must be pure. */
  def partialGuards(expr: Expr): Option[Seq[Expr]] = {
    given PurityOptions = PurityOptions(assumeChecked = false, partial = true)
    val s = simplifier
    def seq(es: Seq[(Expr, Seq[Expr])]): Option[Seq[Expr]] =
      es.foldLeft(Option(Seq.empty[Expr])) { case (acc, (e, cs)) => acc.flatMap(gs => rec(e, cs).map(gs ++ _)) }
    // the operands of a connective, each under the conditions that the ones before it give
    def connective(es: Seq[Expr], cs: Seq[Expr], next: Expr => Expr): Option[Seq[Expr]] =
      seq(es.zip(es.inits.toSeq.reverse).map { case (e, before) => e -> (cs ++ before.map(next)) })
    def rec(e: Expr, cs: Seq[Expr]): Option[Seq[Expr]] = e match {
      case _: Lambda | _: Variable | _: Literal[?] => Some(Seq())
      case IfExpr(c, t, el) => seq(Seq(c -> cs, t -> (cs :+ c), el -> (cs :+ not(c))))
      case And(es) => connective(es, cs, identity)
      case Or(es) => connective(es, cs, not)
      case Implies(l, r) => seq(Seq(l -> cs, r -> (cs :+ l)))
      case Let(vd, v, b) => for (gv <- rec(v, cs); gb <- rec(b, cs))
        yield gv ++ gb.map(g => if (variablesOf(g)(vd.toVariable)) Let(vd, v, g) else g)
      case fi: FunctionInvocation =>
        if ((transitiveCallees(fi.id) + fi.id).forall(s.isPureFunction)) seq(fi.args.map(_ -> cs)) else None
      case (_: Division) | (_: Remainder) | (_: Modulo) | (_: ADTSelector) | (_: FPToReal) =>
        val Operator(es, _) = e: @unchecked
        seq(es.map(_ -> cs)).map(gs => definedness(e).map(g => implies(andJoin(cs), g)).toSeq ++ gs)
      case _ if isImpureExpr(e) => None
      case Operator(es, _) => seq(es.map(_ -> cs))
    }
    rec(expr, Seq())
  }

  /** Returns 'true' iff the evaluation of expression `expr` cannot lead to a crash under the provided path. */
  def isPureIn(e: Expr, path: Path)(using PurityOptions): Boolean = {
    val s = simplifier
    val env = path.elements.foldLeft(s.initEnv) {
      case (env, Path.CloseBound(vd, e)) => env `withBinding` (vd -> e)
      case (env, Path.OpenBound(vd)) => env `withBound` vd
      case (env, Path.Condition(cond)) => env `withCond` cond
    }

    (env `implies` BooleanLiteral(false)) || s.isPure(e, env)
  }

  def isImpureExpr(expr: Expr): Boolean = expr match {
    case Assume(BooleanLiteral(true), _) => false
    case uc: UninterpretedCall => hasInstance(uc.getTpe(stripRefinements = false)) != Some(true)
    case (_: Assume) | (_: Error) | (_: Application) => true
    case (_: Division) | (_: Remainder) | (_: Modulo) | (_: ADTSelector) | (_: FPToReal) =>
      definedness(expr).isDefined
    case adt: ADT => adt.getConstructor.sort.definition.hasInvariant
    case _ => false
  }

  /** The invariant that the construction `adt` must satisfy, unless it trivially holds: the invariant
    * of its sort applied to it, where the tests and selections of the constructed value are those of
    * `adt`, which keeps constructions whose constructor the invariant doesn't constrain unguarded. */
  def constructionInvariant(adt: ADT): Option[Expr] = constructionInvariant(adt, adt.args.forall(isAlwaysPure))

  /** The [[constructionInvariant]] of `adt`, whose fields are pure if `pureFields` holds: the
    * simplifier, which knows it, doesn't check again the fields of each nested construction, such
    * as the tail of a list, which made the simplification of nested constructions exponential. */
  def constructionInvariant(adt: ADT, pureFields: => Boolean): Option[Expr] = adt.getConstructor.sort.invariant.flatMap { tfd =>
    val param = tfd.params.head.toVariable
    val cons = adt.getConstructor
    lazy val pure = pureFields
    val inlined = exprOps.postMap {
      case IsConstructor(`param`, id) => Some(BooleanLiteral(id == adt.id))
      case ADTSelector(`param`, sel) if cons.fields.exists(_.id == sel) && pure =>
        Some(adt.args(cons.definition.selectorID2Index(sel)))
      case _ => None
    }(tfd.fullBody)
    simplifyByConstructors(inlined) match {
      case BooleanLiteral(true) => None
      case body if exprOps.variablesOf(body).contains(param) => Some(tfd.applied(Seq(adt)))
      case body => Some(body)
    }
  }

  /** The condition under which the partial operation `expr` is defined, unless it always is.
    *
    * As in the evaluator, divisions, remainders and modulos of integers and reals fail on a zero
    * divisor, selectors on another constructor, constructions of a sort with an invariant on values
    * that don't satisfy it, and conversions of floating points to reals on NaN and infinities.
    * Bit-vector operations follow SMT-LIB and are total, and so do conversions of
    * floating points to bit-vectors, which saturate as on the JVM.
    */
  def definedness(expr: Expr): Option[Expr] = {
    def finite(e: Expr): Expr = e match {
      case Float32Literal(f) => BooleanLiteral(!f.isNaN && !f.isInfinite)
      case Float64Literal(d) => BooleanLiteral(!d.isNaN && !d.isInfinite)
      case _ => and(Not(FPIsNaN(e)), Not(FPIsInfinite(e)))
    }

    def nonZero(d: Expr): Option[Expr] = d match {
      case IntegerLiteral(i) => if (i != 0) None else Some(BooleanLiteral(false))
      case FractionLiteral(n, _) => if (n != 0) None else Some(BooleanLiteral(false))
      case _ => d.getType match {
        case IntegerType() => Some(Not(Equals(d, IntegerLiteral(0))))
        case RealType() => Some(Not(Equals(d, FractionLiteral(0, 1))))
        case _ => None
      }
    }

    expr match {
      case Division(_, d) => nonZero(d)
      case Remainder(_, d) => nonZero(d)
      case Modulo(_, d) => nonZero(d)
      case FPToReal(e) => Some(finite(e)).filter(_ != BooleanLiteral(true))
      case adt: ADT => constructionInvariant(adt)
      case ADTSelector(adt, sel) => adt.getType match {
        case ADTType(id, tps) =>
          val sort = getSort(id, tps)
          sort.constructors.find(_.fields.exists(_.id == sel)) match {
            case _ if sort.constructors.size == 1 => None
            case Some(cons) => adt match {
              case ADT(id, _, _) if id == cons.id => None
              case _ => Some(IsConstructor(adt, cons.id))
            }
            case None => None
          }
        case _ => None
      }
      case _ => None
    }
  }

  /** Simplify all the pure and ground sub-expressions of the given expression,
    * by evaluating them using [[inox.evaluators.Evaluator]].
    * If `force` is omitted, the given expression will only be evaluated if it is
    * ground, pure, and does not contain uninterpreted calls or quantifiers.
    */
  def simplifyGround(expr: Expr, reportErrors: Boolean = false)(using sem: symbols.Semantics, ctx: Context): Expr =
    formulaSimplifier(using PurityOptions(ctx)).simplifyGround(expr, reportErrors)

  /** Normalizes identifiers in an expression to enable some notion of structural
    * equality between expressions on which usual equality doesn't make sense
    * (i.e. closures).
    *
    * This function relies on the static map `identifiers` to ensure identical
    * structures.
    *
    * @param args The "arguments" (free variables) of `expr`
    * @param expr The expression to be normalized
    * @param scope What `expr` is the body of (see [[SymbolOps.NormalizationScope]]).
    * @param lifting Which ground subexpressions are lifted into dependencies (see [[SymbolOps.NormalizationLifting]]).
    *                Non-simple expressions that aren't lifted are recursed into, which provides
    *                general equality checks between functions even when they have complex closures.
    */
  private def normalizeStructure(
    args: Seq[ValDef],
    expr: Expr,
    scope: NormalizationScope,
    lifting: NormalizationLifting
  )(using opts: PurityOptions): (Seq[ValDef], Expr, Seq[(Variable, Expr, Seq[Expr])]) = {
    val quantified = scope.isInstanceOf[NormalizationScope.Quantifier]
    val inFunction = scope match {
      case NormalizationScope.Function => true
      case NormalizationScope.Quantifier(instantiated) => !instantiated
    }

    val subst: MutableMap[Variable, (Expr, Seq[Expr])] = MutableOrderedMap.empty
    val varSubst: MutableMap[Variable, Variable] = MutableOrderedMap.empty
    val locals: MutableSet[Variable] = LinkedHashSet.empty

    // The free variables of `expr` may be the normalized variables of an enclosing lambda or
    // quantifier, such as those of a lambda in the normalized body of another one. No parameter or
    // dependency of this normalization gets the identifier of one of them (see [[SymbolOps.getId]]):
    // a dependency, whose expression may mention them, would otherwise mention a variable of this
    // normalization that only has its name. The exception is the dependency of such a variable
    // itself, where the identifier comes in its turn, so that normalizing a normalized lambda again
    // gives it back.
    val free = variablesOf(Lambda(args, expr)).flatMap(v => SymbolOps.normalizedIndex(v.id))
    var counter: Int = 0
    def getVariable(e: Expr, tpe: Type, conditions: Seq[Expr] = Seq(), store: Boolean = true): Variable = {
      val own = e match {
        case v: Variable if store => SymbolOps.normalizedIndex(v.id)
        case _ => None
      }
      while (free(counter) && !own.contains(counter)) counter += 1
      val newId = SymbolOps.getId(counter)
      counter += 1
      if (store) subst(Variable(newId, tpe, Seq())) = (e, conditions)
      Variable(newId, tpe, Seq())
    }

    def transformVar(v: Variable): Variable = subst.get(v) match {
      case Some((newV: Variable, _)) => newV
      case Some(_) => v
      case None => varSubst.get(v) match {
        case Some(newV) => newV
        case None =>
          val newV = getVariable(v, v.getType, store = false)
          locals += v
          varSubst += v -> newV
          newV
      }
    }

    object Matcher {
      def unapply(e: Expr): Option[Seq[Expr]] = e match {
        case Application(_, args) => Some(args)
        case ElementOfSet(elem, _) => Some(Seq(elem))
        case MultiplicityInBag(elem, _) => Some(Seq(elem))
        case MapApply(_, key) => Some(Seq(key))
        case FunctionInvocation(_, _, args) => Some(args)
        case _ => None
      }
    }

    def transformVal(vars: Set[Variable], vd: ValDef, inFunction: Boolean, path: Path): ValDef = {
      varSubst.getOrElse(vd.toVariable, {
        val newType = transformType(vars, vd.tpe, inFunction, path)
        val newV = getVariable(vd.toVariable, newType, store = false)
        locals += vd.toVariable
        varSubst += vd.toVariable -> newV
        newV
      }).toVal
    }

    def transformType(vars: Set[Variable], tpe: Type, inFunction: Boolean, path: Path): Type = {
      val tvars = vars map transformVar

      def rec(tpe: Type): Type = tpe match {
        case RefinementType(vd, pred) =>
          val newVd = transformVal(vars, vd, inFunction, path)
          val newPred = transformExpr(vars + vd.toVariable, pred, inFunction, path)
          RefinementType(newVd, newPred)
        case SigmaType(params, to) =>
          // The parameter types are kept even when `to` doesn't depend on them, as they constrain the tuple
          val newParams = params.zipWithIndex.map { (vd, i) =>
            transformVal(vars ++ params.take(i).map(_.toVariable), vd, inFunction, path)
          }
          val newTo = transformType(vars ++ params.map(_.toVariable), to, inFunction, path)
          SigmaType(newParams, newTo)
        case PiType(params, to) =>
          // The parameter types are kept, as they define the domain on which `to` holds
          val newParams = params.zipWithIndex.map { (vd, i) =>
            transformVal(vars ++ params.take(i).map(_.toVariable), vd, true, path)
          }
          val newTo = transformType(vars ++ params.map(_.toVariable), to, true, path)
          PiType(newParams, newTo)
        case NAryType(tps, recons) =>
          recons(tps.map(rec))
      }

      rec(tpe)
    }

    def transformExpr(vars: Set[Variable], body: Expr, inFunction: Boolean, path: Path): Expr = {
      // this registers the argument images into subst
      val tvars = vars map transformVar

      def isLocal(e: Expr, path: Path, unconditional: Boolean): Boolean = {
        val vs = variablesOf(e)
        val tvs = vs flatMap { v => varSubst.get(v) }
        // Note: bound variables in path are transformed, but the variables appearing in the conditions are not.
        val pathBoundVars = path.bound.map(_.toVariable).toOrderedSet
        val allBoundVars = tvars ++ pathBoundVars
        val pathFreeVars = path.freeVariables.map(v => varSubst.getOrElse(v, v))
        (tvs & allBoundVars).isEmpty && (unconditional || (pathFreeVars & allBoundVars).isEmpty)
      }

      // Uninterpreted calls are never lifted, so that closures that call distinct uninterpreted
      // functions remain distinct. Neither are errors and assumptions, whose purity depends on the
      // values of their closures: `() => assume(y > 0, y)` evaluates to `() => assume(true, 1)` when
      // `y` is 1, which must keep the structure of the former and not become `() => 1` when it is
      // evaluated again. Lifting a lambda doesn't evaluate its body, so the calls, errors and
      // assumptions in it don't prevent lifting (e.g. a lambda of a model, `x => f(x)`).
      def containsUnliftable(e: Expr): Boolean = e match {
        case _: UninterpretedCall | _: Error | _: Assume => true
        case _: Lambda => false
        case Operator(es, _) => es.exists(containsUnliftable)
      }

      def containsRecursive(e: Expr): Boolean =
        exists { case fi: FunctionInvocation => fi.tfd.fd.isRecursive case _ => false } (e)

      class Liftable(path: Path) {
        /** The conditions under which `e` is lifted, and the guards under which its evaluation
          * doesn't get stuck, which stay in its place (see the cases below). */
        def unapply(e: Expr): Option[(Seq[Expr], Seq[Expr])] = {
          // The set of minimal conditions that must be met for an expression to be liftable
          val minimal =
            (isSimple(e) || lifting != NormalizationLifting.Simple) && // check whether we want only simple expression
            !containsUnliftable(e)                 && // expressions containing uninterpreted calls, errors or assumptions can't be lifted
            (!inFunction || !containsRecursive(e))    // recursive functions can't be lifted from lambdas

          // Whether the expression is guaranteed to be called, typically in foralls
          lazy val isCalled = !inFunction && args.forall(vd => hasInstance(vd.tpe) contains true)

          // Unless the front-end has checked that assumptions hold, an expression that gets stuck
          // only makes the instances of the quantifier fail, which then don't count, as in a pi type
          // (see `partial-execution.md`): lifted out of the quantifier, it would make the quantifier
          // fail instead. One that may only get stuck on its partial operations, such as `t.left`
          // or `x / y`, is lifted under their definedness, `t.is(Node)` or `y != 0`, which an
          // assumption in its place requires, so that the instances still fail where it would. One
          // that may get stuck otherwise, such as a call that assumes something, isn't lifted.
          lazy val guards = if (opts.assumeChecked) Some(Seq()) else partialGuards(e)

          if (!minimal) None
          else if (isLocal(e, path, true) && isPure(e)) Some((Seq(), Seq()))
          else if (isLocal(e, path, false) && isPureIn(e, path)) Some((path.conditions, Seq()))
          else if (isLocal(e, path, false) && isCalled) guards.map(gs => (path.conditions ++ gs, gs))
          else None
        }

        /** Liftable without guards. */
        object plain {
          def unapply(e: Expr): Option[Seq[Expr]] = Liftable.this.unapply(e).collect { case (cs, Seq()) => cs }
        }
      }

      // An assumption of the guards of a lifted expression, in its place
      def guarded(guards: Seq[Expr], e: Expr, env: Path): Expr =
        if (guards.isEmpty) e else Assume(transformExpr(vars, andJoin(guards), inFunction, env), e)

      // We use `recCounts` to check that we aren't in the outer-most call to `transformWithPC`.
      // This is necessary to avoid lifting a lambda's body into a new lambda with the exact same body
      // (so only sub-expressions of `body` can be lifted into lambdas).
      //
      // @nv: this is a super ugly hack. If someone has a better way of checking this (while still
      //      using `transformWithPC`), please change this horror!
      var recCounts: Int = 0
      transformWithOps(body, path)(
        (e, env, op) => {
          // the first call increases `recCounts` to 1 so `recCounts == 1` iff we're in the first call
          // We use an upper-bound of 2 to avoid integer overflow (although this will probably never happen).
          if (recCounts < 2) recCounts += 1

          val liftable = new Liftable(env)

          e match {
            case v: Variable =>
              if (vars(v) || locals(v)) transformVar(v)
              else getVariable(v, v.getType)

            case Matcher(args) if (
              args.exists { case v: Variable => vars(v) case _ => false } &&
              quantified
            ) =>
              val Operator(es, recons) = e: @unchecked
              recons(es.map(op(_, env)))

            case Let(vd, e @ liftable(conditions, guards), b) =>
              subst(vd.toVariable) = (e, conditions)
              guarded(guards, op(b, env), env)

            case expr @ liftable(conditions, guards) =>
              guarded(guards, getVariable(expr, expr.getType, conditions = conditions), env)

            case f: Forall =>
              val isInstantiated = f.params.forall(vd => hasInstance(vd.tpe) == Some(true))
              val newParams = f.params.map(vd => transformVal(vars, vd, inFunction, path))
              val newBody = transformExpr(vars ++ f.params.map(_.toVariable), f.body, !isInstantiated, env)
              Forall(newParams, newBody)

            case l: Lambda =>
              val newBody = transformExpr(vars ++ l.params.map(_.toVariable), l.body, true, env)
              Lambda(l.params map (vd => transformVar(vd.toVariable).toVal), newBody)

            // Make sure we don't lift applications to applications when they have basic shapes
            case Application(liftable.plain(_), args) if args.forall(liftable.plain.unapply(_).isEmpty) =>
              op.sup(e, env)

            // This case enables lifting of impure expressions into lambdas outside of the expression
            // to normalize to improve normalized structure equality in the presence of impurity.
            // For example:
            //   (v: Int) => 1 + someImpureFunction(v)
            // and
            //   val f = (x: Int) => someImpureFunction(x)
            //   (v: Int) => 1 + f(v)
            // will have the same normalized structure thanks to this case.
            case Operator(es, recons) if (
              // We first make sure not to introduce new matchers in foralls
              (!quantified || !es.exists { case v: Variable => vars(v) case _ => false }) &&
              // Make sure we don't try to normalize outer-most expressions
              // See above about how/why `recCount` is used.
              recCounts > 1 &&
              // Don't lift pure conditions as recursive normalizations will be better
              isImpureExpr(e) &&
              es.exists(liftable.plain.unapply(_).nonEmpty) &&
              es.exists(liftable.plain.unapply(_).isEmpty)
            ) =>
              val conditions = es.collectFirst {
                case liftable.plain(conditions) if conditions.nonEmpty => conditions
              }.getOrElse(Seq())

              val esWithParams = es.map(e => e -> (e match {
                case liftable.plain(_) => None
                case e => Some(ValDef.fresh("v", e.getType))
              }))

              val params = esWithParams.collect { case (_, Some(vd)) => vd }
              val lambda = Lambda(params, recons(esWithParams.map {
                case (_, Some(vd)) => vd.toVariable
                case (e, _) => e
              }))

              Application(
                getVariable(lambda, lambda.getType, conditions = conditions),
                esWithParams.collect { case (e, Some(_)) => e }.map(op(_, env))
              )

            case _ =>
              val (ids, vs, es, tps, flags, recons) = deconstructor.deconstruct(e)
              val newVs = vs map transformVar
              op.sup(recons(ids, newVs, es, tps, flags), env)
          }
        },
        (tpe, env, op) => transformType(vars, tpe, inFunction, env)
      )
    }

    if (quantified) {
      // Register the arguments with their (normalized) declared types before transforming
      // the body, as `transformVar` would otherwise only keep their underlying types.
      args.foldLeft(OrderedSet.empty[Variable]) { (vars, vd) =>
        transformVal(vars, vd, inFunction, Path.empty)
        vars + vd.toVariable
      }
    }

    val newExpr = transformExpr(args.map(_.toVariable).toOrderedSet, expr, inFunction, Path.empty)
    val bindings = args map (vd => transformVar(vd.toVariable).toVal)

    // Reorder the dependencies to make sure inter-dependencies are satisfied
    val deps: Seq[(Variable, Expr, Seq[Expr])] = {
      def rec(v: Variable): Seq[Variable] = {
        val (expr, conds) = subst(v)
        val vars = variablesOf(expr) ++ conds.flatMap(variablesOf)
        (vars & subst.keySet.toOrderedSet - v).toSeq.flatMap(rec) :+ v
      }

      subst.keys.toSeq.flatMap(rec).distinct.map { v =>
        val (expr, conds) = subst(v)
        (v, expr, conds)
      }
    }

    (bindings, newExpr, deps)
  }

  /** Normalizes `lambda` for structural equality: identifiers are normalized, and the ground
    * subexpressions that `lifting` allows are lifted into dependencies, returned with the
    * conditions under which they are evaluated.
    */
  def normalizeStructure(lambda: Lambda, lifting: NormalizationLifting)
                        (using PurityOptions): (Lambda, Seq[(Variable, Expr, Seq[Expr])]) = {
    // Ground values are normalized as variables, so that the solver (closures are variables) and
    // the evaluator (closures are values) agree on lambda equality. With `NormalizationLifting.Simple`,
    // values containing lambdas stay in the body, so their locals get normalized with it.
    val values = MutableOrderedMap.empty[Variable, Expr]
    val abstracted = preMap {
      case v if !v.isInstanceOf[Variable] && isGround(v) && (lifting != NormalizationLifting.Simple || isSimple(v)) && isValue(v) =>
        val w = Variable.fresh("w", v.getType)
        values(w) = v
        Some(w)
      case _ => None
    } (lambda.body)
    val fresh = freshenLocals(Lambda(lambda.params, abstracted).copiedFrom(lambda)).asInstanceOf[Lambda]
    val (args, body, subst) = normalizeStructure(fresh.params, fresh.body, NormalizationScope.Function, lifting)
    val vs = values.toOrderedMap
    (Lambda(args, body), subst.map { case (v, e, conds) =>
      (v, replaceFromSymbols(vs, e), conds.map(replaceFromSymbols(vs, _)))
    })
  }

  /** Normalizes `forall` for structural equality, like lambdas with `NormalizationLifting.Pure`. Its
    * E-matching patterns and (possibly refined) parameter types are preserved. */
  def normalizeStructure(forall: Forall)(using PurityOptions): (Forall, Seq[(Variable, Expr, Seq[Expr])]) = {
    val fresh = freshenLocals(forall).asInstanceOf[Forall]
    val isInstantiated = fresh.params.forall(vd => hasInstance(vd.tpe) == Some(true))
    val (args, body, subst) = normalizeStructure(fresh.params, fresh.body,
      NormalizationScope.Quantifier(isInstantiated), NormalizationLifting.Pure)
    (Forall(args, body), subst)
  }

  /** Normalizes `e`, which must be a lambda (with `NormalizationLifting.Pure`) or a forall. */
  def normalizeStructure(e: Expr)(using PurityOptions): (Expr, Seq[(Variable, Expr, Seq[Expr])]) = e match {
    case lambda: Lambda => normalizeStructure(lambda, NormalizationLifting.Pure)
    case forall: Forall => normalizeStructure(forall)
    case _ => throw new IllegalArgumentException(s"Can only normalize the structure of lambdas and foralls, not ${e.asString(using PrinterOptions())}")
  }

  /** A closure that calls the uninterpreted function `id`, whose value is `res`, so that it is only
    * equal to the closures that call `id`. The model must give `res` for `id` at no type arguments,
    * and the call is never lifted out of the closure (see
    * [[normalizeStructure(lambda:SymbolOps\.this\.trees\.Lambda,lifting:inox\.ast\.SymbolOps\.NormalizationLifting)*]]), so distinct
    * closures remain distinct. */
  def uniquateClosure(id: Identifier, res: Lambda): Lambda = {
    val params = res.params.map(_.freshen)
    val closure = Lambda(params, UninterpretedCall(id, Seq.empty, params.map(_.toVariable), res.getType))
    // The closures that call `id` are then equal, whatever the names of their parameters
    normalizeStructure(closure, NormalizationLifting.Pure)(using PurityOptions.unchecked)._1
  }

  /** The interpretations among `interpretations` of the uninterpreted functions that `expr` may call,
    * directly, in its types, or through the functions and interpretations that it calls. Solving
    * `expr` under a model only needs these, so that solvers that can't operate under a model still
    * solve the expressions that call no uninterpreted function, and their results can be cached.
    * Each function and each uninterpreted function is visited once, so recursive functions and
    * interpretations terminate. Functions are traversed generically and uninterpreted functions
    * are identified by their ids only, so all the instantiations of a reached function are kept,
    * however its type arguments change in (polymorphically) recursive calls. */
  def transitiveInterpretations(expr: Expr, interpretations: Map[(Identifier, Seq[Type]), Expr]): Map[(Identifier, Seq[Type]), Expr] =
    if (interpretations.isEmpty) interpretations else {
      var functions = OrderedSet.empty[Identifier]
      var uninterpreted = OrderedSet.empty[Identifier]
      var todo = List.empty[Either[FunDef, Expr]]

      object collector extends trees.ConcreteSelfTreeTraverser(trees) {
        override def traverse(e: Expr): Unit = {
          e match {
            case fi: FunctionInvocation if !functions(fi.id) =>
              functions += fi.id
              todo ::= Left(getFunction(fi.id))
            case uc: UninterpretedCall if !uninterpreted(uc.id) =>
              uninterpreted += uc.id
              todo :::= interpretations.toList.collect { case ((uc.id, _), body) => Right(body) }
            case _ =>
          }
          super.traverse(e)
        }
      }

      collector.traverse(expr)
      while (todo.nonEmpty) {
        val next = todo.head
        todo = todo.tail
        next.fold(collector.traverse, collector.traverse)
      }
      interpretations.filter { case ((id, _), _) => uninterpreted(id) }
    }

  /** Inlines the uninterpreted functions that `interpretations` give in `expr`, including in its types, such
    * as those that the closures of models call (see [[uniquateClosure]]), for solvers that don't see
    * the model. */
  def inlineUninterpreted(expr: Expr, interpretations: Map[(Identifier, Seq[Type]), Expr]): Expr = {
    class Inliner(seen: Set[(Identifier, Seq[Type])]) extends trees.ConcreteSelfTreeTransformer {
      override def transform(e: Expr): Expr = e match {
        case UninterpretedCall(id, tps, args, _) if !seen(id -> tps) => interpretations.get(id -> tps) match {
          case Some(l: Lambda) if l.params.size == args.size =>
            val body = new Inliner(seen + (id -> tps)).transform(l.body)
            freshenLocals((l.params zip args.map(transform)).foldRight(body) { case ((vd, arg), b) => Let(vd, arg, b) })
          case _ => super.transform(e)
        }
        case _ => super.transform(e)
      }
    }
    new Inliner(OrderedSet.empty).transform(expr)
  }

  /** Generates an instance of type `tpe` such that the following holds:
    * {{{constructExpr(i, tpe) == constructExpr(j, tpe)}}} iff {{{i == j}}}.
    */
  def constructExpr(i: Int, tpe: Type): Expr = tpe match {
    case _ if typeCardinality(tpe).exists(_ <= i) =>
      throw FatalError(s"Cardinality ${typeCardinality(tpe)} of type $tpe too high for index $i")
    case BooleanType() => BooleanLiteral(i == 0)
    case IntegerType() => IntegerLiteral(i)
    case BVType(signed, size) => BVLiteral(signed, i, size)
    case CharType() => CharLiteral(i.toChar)
    case StringType() =>
      // `i` is written in bijective base 26 over the letters, from the empty string up
      def letters(n: Long): List[Int] = if (n == 0) Nil else letters((n - 1) / 26) :+ ('a' + ((n - 1) % 26).toInt)
      StringLiteral(letters(Integer.toUnsignedLong(i)))
    case RealType() => FractionLiteral(i, 1)
    case UnitType() => UnitLiteral()
    case tp: TypeParameter => GenericValue(tp, i)
    case TupleType(tps) =>
      val (0, args) = tps.foldLeft((i, Seq[Expr]())) {
        case ((i, args), tpe) => typeCardinality(tpe) match {
          case Some(card) =>
            // `i` is written in a mixed radix, with one digit per field of finite cardinality
            val arg = constructExpr(i % card, tpe)
            (i / card, args :+ arg)

          case None =>
            val arg = constructExpr(i, tpe)
            (0, args :+ arg)
        }
      }: @unchecked
      Tuple(args)

    case adt: ADTType =>
      val sort = adt.getSort
      def rec(i: Int, conss: Seq[TypedADTConstructor]): (Int, TypedADTConstructor) = {
        val cons +: rest = conss: @unchecked
        constructorCardinality(cons) match {
          case None => i -> cons
          case Some(card) if card > i => i -> cons
          case Some(card) => rec(i - card, rest)
        }
      }

      // the constructors of infinite cardinality that hold no value of the sort come first among them,
      // so that the values built from the others are finite
      def reachesSort(cons: TypedADTConstructor): Boolean = {
        def rec(tpe: Type, seen: Set[Identifier]): Boolean = typeOps.exists {
          case ADTType(id, _) if id == sort.id => true
          case t: ADTType if !seen(t.id) => t.getSort.constructors.exists(_.fields.exists(vd => rec(vd.getType, seen + t.id)))
          case _ => false
        }(tpe)
        cons.fields.exists(vd => rec(vd.getType, OrderedSet.empty))
      }
      val (ni, cons) = rec(i, sort.constructors.sortBy(cons =>
        (constructorCardinality(cons).getOrElse(Int.MaxValue), reachesSort(cons))))
      ADT(cons.id, cons.tps, {
        if (cons.fields.isEmpty) Seq()
        else unwrapTuple(constructExpr(ni, tupleTypeWrap(cons.fields.map(_.getType))), cons.fields.size)
      })

    case SetType(base) => typeCardinality(base) match {
      case None => FiniteSet(Seq(constructExpr(i, base)), base)
      case Some(card) =>
        // the set's elements are the bits of `i` that are set
        def rec(i: Int, c: Int): Seq[Expr] = if (i == 0) Seq.empty else {
          val elem = if (i % 2 == 0) None else Some(constructExpr(c, base))
          elem.toSeq ++ rec(i / 2, c + 1)
        }
        FiniteSet(rec(i, 0), base)
    }

    case MapType(from, to) => (typeCardinality(from), typeCardinality(to)) match {
      case (_, Some(1)) =>
        FiniteMap(Seq.empty, constructExpr(0, to), from, to)
      case (Some(x), _) if x <= 1 =>
        FiniteMap(Seq.empty, constructExpr(i, to), from, to)
      case (_, None) =>
        FiniteMap(Seq.empty, constructExpr(i, to), from, to)
      case (None, _) =>
        FiniteMap(Seq(constructExpr(i, from) -> constructExpr(1, to)), constructExpr(0, to), from, to)
      case (Some(i1), Some(i2)) =>
        val dfltIndex = i % i2
        val default = constructExpr(dfltIndex, to)
        def rec(i: Int, c: Int): Seq[(Expr, Expr)] = if (i == 0) Seq.empty else {
          val elem = if (i % i2 == 0) None else {
            val mod = (i % i2) - 1
            val index = if (mod == dfltIndex) i2 - 1 else mod
            Some(constructExpr(c, from) -> constructExpr(index, to))
          }
          elem.toSeq ++ rec(i / i2, c + 1)
        }
        FiniteMap(rec(i, 0), default, from, to)
    }

    case BagType(base) => if (i == 0) FiniteBag(Seq.empty, base) else {
      val key = constructExpr(0, base)
      FiniteBag(Seq(key -> IntegerLiteral(i)), base)
    }

    case FunctionType(Seq(), to) =>
      Lambda(Seq.empty, constructExpr(i, to))

    case FunctionType(from, to) =>
      // The closures are told apart by the arity of a tuple over their first parameter
      val params = from.map(tpe => ValDef.fresh("x", tpe, true))
      val id = ValDef.fresh("id", tupleTypeWrap(List.fill(i)(params.head.getType)))
      val l = Lambda(params, Let(id, tupleWrap(List.fill(i)(params.head.toVariable)), constructExpr(0, to)))
      val (nl, subst) = normalizeStructure(l)(using PurityOptions.unchecked)
      replaceFromSymbols(subst.map { case (v, e, _) => v -> e }.toOrderedMap, nl)
  }

  /* Inline lambda lets that appear in forall bodies. For example,
   * {{{
   *   val f = (x: BigInt) => x + 1
   *   forall((x: BigInt) => f(x) == x + 1)
   * }}}
   * will be rewritten to
   * {{{
   *   val f = (x: BigInt) => x + 1
   *   forall((x: BigInt) => x + 1 == x + 1)
   * }}}
   */
  def inlineLambdas(e: Expr)(using PurityOptions): Expr = inlineLambdas(e, noRecorder)

  /** [[inlineLambdas]], which records its steps in `r` when it is active. */
  private[inox] def inlineLambdas(e: Expr, r: Recorder)(using PurityOptions): Expr = {
    inline def recordedAt(e: Expr, rule: String = null)(inline body: Expr): Expr = if (!r.active) body else r.at(e, rule)(body)
    inline def recorded(rule: String, inline to: Expr): Unit = if (r.active) r.rewrite(rule, to)

    def rec(e: Expr, lambdas: Map[Variable, Lambda], inForall: Boolean): Expr = recordedAt(e)(e match {
      case Let(vd, l: Lambda, b) =>
        val nl = l.copy(body = rec(l.body, lambdas, false))
        Let(vd, nl, rec(b, lambdas + (vd.toVariable -> nl), inForall))
      case Application(v: Variable, args) if (lambdas contains v) && inForall =>
        val nargs = args.map(rec(_, lambdas, inForall))
        val res = application(lambdas(v), nargs)
        // the variable is the lambda that it is bound to, whose application binds its parameters,
        // which `application` then drops where it can
        recordedAt(v, "expand")(lambdas(v))
        recorded("beta", applied(lambdas(v), nargs))
        recorded("logic", res)
        res
      case Forall(args, body) =>
        Forall(args, rec(body, lambdas, true))
      case Operator(es, recons) =>
        recons(es.map(rec(_, lambdas, inForall)))
    })

    rec(e, OrderedMap.empty, false)
  }

  def simplifyLets(expr: Expr): Expr = preMap {
    case l1 @ Let(v1, Let(v2, e2, b2), b1) => Some(Let(v2, e2, Let(v1, b2, b1).copiedFrom(l1)).copiedFrom(l1))

    case Let(v, e, v2) if v.toVariable == v2 => Some(e)

    case Let(v, ts @ (
      (_: Variable)                |
      TupleSelect(_: Variable, _)  |
      ADTSelector(_: Variable, _)  |
      FiniteMap(Seq(), _, _, _)    |
      FiniteBag(Seq(), _)          |
      FiniteSet(Seq(), _)          |
      IsConstructor(_: Variable, _)
    ), b) => Some(replaceFromSymbols(OrderedMap(v -> ts), b))

    case _ => None
  } (expr)

  /** Fully expands all let expressions. */
  def expandLets(expr: Expr): Expr = {
    def rec(ex: Expr, s: Map[Variable,Expr]) : Expr = ex match {
      case v: Variable if s.isDefinedAt(v) => rec(s(v), s)
      case l @ Let(i,e,b) => rec(b, s + (i.toVariable -> rec(e, s)))
      case i @ IfExpr(t1,t2,t3) => IfExpr(rec(t1, s),rec(t2, s),rec(t3, s)).copiedFrom(i)
      case n @ Operator(args, recons) =>
        var change = false
        val rargs = args.map(a => {
          val ra = rec(a, s)
          if(ra != a) {
            change = true
            ra
          } else {
            a
          }
        })
        if(change)
          recons(rargs).copiedFrom(n)
        else
          n
      case unhandled => scala.sys.error("Unhandled case in expandLets: " + unhandled)
    }

    rec(expr, OrderedMap.empty)
  }

  /** Lifts lets to top level.
    *
    * Does not push any used variable out of scope.
    */
  def liftLets(e: Expr): Expr = {

    type C = Seq[(ValDef, Expr)]

    def combiner(e: Expr, defs: Seq[C]): C = (e, defs) match {
      case (Let(v, ex, b), Seq(inDef, inBody)) =>
        inDef ++ ((v, ex) +: inBody)
      case _ =>
        defs.flatten
    }

    def noLet(e: Expr, defs: C) = e match {
      case Let(_, _, b) => (b, defs)
      // Lets under binders may depend on the bound variables, so they stay under them
      case Lambda(params, body) => (Lambda(params, wrap(defs, body)).copiedFrom(e), Seq())
      case Forall(params, body) => (Forall(params, wrap(defs, body)).copiedFrom(e), Seq())
      case _ => (e, defs)
    }

    def wrap(defs: C, body: Expr): Expr = defs.foldRight(body) { case ((vd, e), body) => Let(vd, e, body) }

    val (bd, defs) = genericTransform[C](noTransformer, noLet, combiner)(Seq())(e)

    wrap(defs, bd)
  }

  protected def hasInstance(tpe: Type, seen: Set[Type], total: Boolean): Option[Boolean] = tpe match {
    case _: TypeParameter => None
    case MapType(_, to) => hasInstance(to, seen, total)
    case TupleType(tpes) => if (tpes.forall(tp => hasInstance(tp, seen, total) contains true)) Some(true) else None
    case SigmaType(params, to) =>
      if ((params.map(_.tpe) :+ to).forall(tp => hasInstance(tp, seen, total) contains true)) Some(true) else None
    case adt: ADTType =>
      val sort = adt.getSort
      if (seen(adt)) None
      else if (sort.hasInvariant) None
      else if (!sort.definition.isWellFormed) Some(false)
      else if (sort.constructors.sortBy(_.fields.size).exists(cons =>
                cons.fields.forall(vd => hasInstance(vd.tpe, seen + adt, total) contains true)))
        Some(true)
      else None
    case _: RefinementType => None
    // a function is typed only where it returns, so one that returns on no input lies in every
    // function type (see `partial-execution.md`); a total one needs a value of the codomain,
    // unless one of its parameter types is empty
    case FunctionType(from, to) =>
      if (!total || (hasInstance(to, seen, total) contains true) || from.exists(tp => hasInstance(tp, seen, total) contains false)) Some(true)
      else None
    case PiType(params, to) =>
      if (!total || (hasInstance(to, seen, total) contains true) || params.exists(vd => hasInstance(vd.tpe, seen, total) contains false)) Some(true)
      else None
    case _ => Some(true)
  }

  /** Whether `tpe` has values, where this is known. Function values are total where `total` holds,
    * as under `optAssumeChecked`, where the front-end has checked that nothing fails: a function
    * type whose codomain may be empty is then not known to have values. */
  final def hasInstance(tpe: Type, total: Boolean): Option[Boolean] = hasInstance(tpe, OrderedSet(), total)

  /** `hasInstance` where function values are total, which holds less types inhabited. */
  final def hasInstance(tpe: Type): Option[Boolean] = hasInstance(tpe, total = true)

  case class NoSimpleValue(tpe: Type) extends Exception(s"No simple value found for type $tpe")

  /** Returns simplest value of a given type */
  protected def simplestValue(tpe: Type, seen: Set[Type], allowSolver: Boolean, inLambda: Boolean)
                             (using sem: symbols.Semantics, ctx: Context): Expr = tpe match {
    case StringType()               => StringLiteral(Seq())
    case BVType(signed, size)       => BVLiteral(signed, 0, size)
    case FPType(exponent, significand) => FPLiteral.plusZero(exponent, significand)
    case RealType()                 => FractionLiteral(0, 1)
    case IntegerType()              => IntegerLiteral(0)
    case CharType()                 => CharLiteral('a')
    case BooleanType()              => BooleanLiteral(false)
    case UnitType()                 => UnitLiteral()
    case SetType(baseType)          => FiniteSet(Seq(), baseType)
    case BagType(baseType)          => FiniteBag(Seq(), baseType)
    case MapType(fromType, toType)  => FiniteMap(Seq(), simplestValue(toType, seen, allowSolver, inLambda), fromType, toType)
    case TupleType(tpes)            => Tuple(tpes.map(simplestValue(_, seen, allowSolver, inLambda)))

    case adt @ ADTType(id, tps) =>
      val sort = adt.getSort
      if (!sort.definition.isWellFormed) throw NoSimpleValue(adt)

      if (seen(adt)) {
        if (inLambda) exprOps.freshUninterpretedCall("value", Seq.empty, adt)
        else throw NoSimpleValue(adt)
      } else if (sort.hasInvariant) {
        if (!allowSolver || !ctx.options.findOptionOrDefault(SymbolOps.optSimplestValueSolver)) {
          throw NoSimpleValue(adt)
        }

        val p = Variable.fresh("p", FunctionType(Seq(adt), BooleanType()))
        val res = Variable.fresh("v", adt)

        import solvers._
        import SolverResponses._

        // Extracting this solver's model may need simplest values, which must not start
        // another solver, and so on without end. The unroll bound makes the search end when
        // no value is small enough, e.g. when the invariant only holds for infinite values.
        val solverCtx = ctx.withOpts(
          SymbolOps.optSimplestValueSolver(false),
          unrolling.optFeelingLucky(false),
          unrolling.optUnrollEvaluation(false),
          unrolling.optUnrollBound(ctx.options.findOptionOrDefault(SymbolOps.optSimplestValueUnrollBound)))
        SimpleSolverAPI(sem.getSolver(using solverCtx)).solveSAT(Application(p, Seq(res))) match {
          case SatWithModel(model) => model.vars.getOrElse(res.toVal, throw NoSimpleValue(adt))
          case _ => throw NoSimpleValue(adt)
        }
      } else {
        sort.constructors.sortBy(_.fields.size).view
          .flatMap { cons =>
            try {
              Some(ADT(
                cons.id,
                cons.tps,
                cons.fields.map(vd => simplestValue(vd.getType, seen + adt, allowSolver, inLambda))
              ))
            } catch {
              case NoSimpleValue(_) => None
            }
          }.headOption.getOrElse(throw NoSimpleValue(adt))
      }

    case tp: TypeParameter =>
      GenericValue(tp, 0)

    // where the codomain has no simple value, the function that fails on every input is one,
    // unless functions are total (under `optAssumeChecked`)
    case ft @ FunctionType(from, to) =>
      val body = try simplestValue(to, seen, allowSolver, true) catch {
        case NoSimpleValue(_) if !ctx.options.findOptionOrDefault(solvers.optAssumeChecked) =>
          Error(to, "No value of type " + to.asString(using PrinterOptions()))
      }
      Lambda(from.map(tpe => ValDef.fresh("x", tpe, true)), body)

    case _ => throw NoSimpleValue(tpe)
  }

  final def simplestValue(tpe: Type, allowSolver: Boolean = true)
                         (using symbols.Semantics, Context): Expr =
    simplestValue(tpe, OrderedSet.empty, allowSolver, false)

  /** Hoists all IfExpr at top level.
    *
    * Guarantees that all IfExpr will be at the top level and as soon as you
    * encounter a non-IfExpr, then no more IfExpr can be found in the
    * sub-expressions, except under binders (lambdas, quantifiers and let
    * bodies), as their conditions may depend on the bound variables.
    *
    * Assumes no match expressions
    */
  def hoistIte(expr: Expr): Expr = {
    def transform(expr: Expr): Option[Expr] = expr match {
      case IfExpr(c, t, e) => None
      case _: Lambda | _: Forall => None

      case nop @ Operator(ts, op) => {
        // Only the value of a let is outside of the scope of its binder
        val candidates = nop match {
          case _: Let => ts.take(1)
          case _ => ts
        }
        val iteIndex = candidates.indexWhere{ case IfExpr(_, _, _) => true case _ => false }
        if(iteIndex == -1) None else {
          val (beforeIte, startIte) = ts.splitAt(iteIndex)
          val afterIte = startIte.tail
          val IfExpr(c, t, e) = startIte.head: @unchecked
          // the branches may contain further conditions to hoist
          Some(IfExpr(c,
            hoistIte(op(beforeIte ++ Seq(t) ++ afterIte).copiedFrom(nop)),
            hoistIte(op(beforeIte ++ Seq(e) ++ afterIte).copiedFrom(nop))
          ).copiedFrom(nop))
        }
      }
      case _ => None
    }

    postMap(transform)(expr)
  }

  /** Lifts the assumptions of `expr` that don't depend on its bound variables out of it, under
    * the conditions of their paths.
    *
    * An assumption is only lifted from where `expr` evaluates it whenever its path holds: not out
    * of the body of a lambda, which `expr` may not apply, nor out of a quantifier, whose instances
    * may fail without it failing, as those of a pi type (see `partial-execution.md`). Under
    * `optAssumeChecked`, the front-end has checked that the assumptions hold where they are
    * evaluated, and they are lifted out of lambdas and quantifiers too, unless the type of a
    * parameter may have no values (such as a refinement that nothing satisfies): the lambda is then
    * never applied, and nothing was checked of its body, and the quantifier holds whatever its
    * body is. */
  private[inox] def liftAssumptions(expr: Expr)(using opts: PurityOptions): (Seq[Expr], Expr) = {
    val vars = variablesOf(expr)
    var assumptions: Seq[Expr] = Seq.empty

    // Note that we avoid transforming types to make sure var/vals types match
    val newExpr = transformWithPC(expr, false)((e, env, op) => e match {
      case Lambda(params, _) if !opts.assumeChecked || !params.forall(vd => certifiablyInhabited(vd.tpe)) => e
      case Forall(params, _) if !opts.assumeChecked || !params.forall(vd => certifiablyInhabited(vd.tpe)) => e
      case Assume(pred, body) if (
        ((env `unboundOf` pred) subsetOf vars) &&
        (env.conditions ++ env.bindings.map(_._2)).forall(isSimple)
      ) =>
        assumptions :+= freshenLocals(env.implies(pred))
        op(body, env `withCond` pred)
      case _ => op.sup(e, env)
    })

    (assumptions, newExpr)
  }

  private[inox] def simplifyFormula(e: Expr)(using ctx: Context, sem: symbols.Semantics): Expr =
    if (SimplificationOptions(ctx).simplify) formulaSimplifier(using PurityOptions(ctx)).simplifyFormula(e) else e

  /** [[simplifyFormula]], with the steps that rewrite `e` into the result, for certificates: the
    * rule of each step and the term after it. */
  private[inox] def simplifyFormulaRecorded(e: Expr)(using ctx: Context, sem: symbols.Semantics):
      (Expr, Seq[(String, Expr)]) = if (!SimplificationOptions(ctx).simplify) (e, Seq()) else {
    // subterms are found by their identity
    val original = transformers.TransformationRecorder.unshared(trees)(e)
    val recorder = transformers.TransformationRecorder(trees)(original)
    val res = formulaSimplifier(using PurityOptions(ctx)).simplifyFormula(original, recorder)
    (res, recorder.result(res))
  }

  // Use this only to debug isValueOfType
  extension (b: Boolean) {
    @inline private def <(msg: => String) = {/*if(!b) println(msg); */b}
  }

  /** Returns true if expr is a value of type t */
  def isValueOfType(e: Expr, t: Type): Boolean = (e, t) match {
    case (_: StringLiteral, StringType()) => true
    case (BVLiteral(s1, _, s), BVType(s2, t)) => s1 == s2 && s == t
    case (FPLiteral(e, s, v), FPType(e2, s2)) => e == e2 && s == s2
    case (IntegerLiteral(_), IntegerType()) => true
    case (CharLiteral(_), CharType()) => true
    case (FractionLiteral(_, _), RealType()) => true
    case (BooleanLiteral(_), BooleanType()) => true
    case (UnitLiteral(), UnitType()) => true
    case (GenericValue(t, _), tp) => t == tp
    case (Tuple(elems), TupleType(bases)) =>
      elems zip bases forall (eb => isValueOfType(eb._1, eb._2))
    case (FiniteSet(elems, tbase), SetType(base)) =>
      tbase == base &&
      (elems forall isValue)
    case (FiniteBag(elements, fbtpe), BagType(tpe)) =>
      fbtpe == tpe &&
      elements.forall{ case (key, value) => isValueOfType(key, tpe) && isValueOfType(value, IntegerType()) }
    case (FiniteMap(elems, default, kt, vt), MapType(from, to)) =>
      (kt == from) < s"$kt not equal to $from" && (vt == to) < s"${default.getType} not equal to $to" &&
      isValueOfType(default, to) < s"${default} not a value of type $to" &&
      (elems forall (kv => isValueOfType(kv._1, from) < s"${kv._1} not a value of type $from" && isValueOfType(kv._2, to) < s"${kv._2} not a value of type ${to}" ))
    case (adt @ ADT(id, tps, args), adt2: ADTType) =>
      isSubtypeOf(adt.getType, adt2) < s"$adt not a subtype of $adt2" &&
      ((args zip adt.getConstructor.fields.map(_.getType)) forall (argstyped => isValueOfType(argstyped._1, argstyped._2) < s"${argstyped._1} not a value of type ${argstyped._2}" ))
    case (Lambda(valdefs, body), FunctionType(ins, out)) =>
      variablesOf(e).isEmpty &&
      (valdefs zip ins forall (vdin => isSubtypeOf(vdin._2, vdin._1.getType) < s"${vdin._2} is not a subtype of ${vdin._1.getType}")) &&
      isSubtypeOf(body.getType, out) < s"${body.getType} is not a subtype of $out"
    case _ => false
  }

  /** Returns true if expr is a value. Stronger than isGround */
  def isValue(e: Expr) = isValueOfType(e, e.getType)

  /** Returns a nested string explaining why this expression is typed the way it is.*/
  def explainTyping(e: Expr)(using PrinterOptions): String = {
    fold[String]{ (e, se) =>
      e match {
        case FunctionInvocation(id, tps, args) =>
          lookupFunction(id, tps) match {
            case Some(tfd) =>
              s"${e.asString} is of type ${e.getType.asString}" +
              se.map(child => "\n  " + "\n".r.replaceAllIn(child, "\n  ")).mkString +
              s" because ${tfd.fd.id.name} was instantiated with " +
              s"${tfd.fd.tparams.zip(tps).map(k => k._1.asString + ":=" + k._2.asString).mkString(",")} " +
              s"with type ${tfd.fd.params.map(_.getType.asString).mkString("(", ",", ")")} => " +
              s"${tfd.fd.getType.asString}"
            case None =>
              s"${e.asString} is of type ${e.getType.asString}" +
              se.map(child => "\n  " + "\n".r.replaceAllIn(child, "\n  ")).mkString +
              s" but couldn't find function $id"
          }
        case ADT(id, tps, args) =>
          lookupConstructor(id, tps) match {
            case Some(tcons) =>
              s"${e.asString} is of type ${e.getType.asString}" +
              se.map(child => "\n  " + "\n".r.replaceAllIn(child, "\n  ")).mkString +
              s" because ${tcons.id.name} was instantiated with " +
              s"${tcons.sort.definition.tparams.zip(tps).map(k => k._1.asString + ":=" + k._2.asString).mkString(",")} " +
              s"with fields ${tcons.fields.map(_.getType.asString).mkString("(", ",", ")")}"
            case None =>
              s"${e.asString} is of type ${e.getType.asString}" +
              se.map(child => "\n  " + "\n".r.replaceAllIn(child, "\n  ")).mkString +
              s" but couldn't find constructor $id"
          }
        case e =>
          s"${e.asString} is of type ${e.getType.asString}" +
          se.map(child => "\n  " + "\n".r.replaceAllIn(child, "\n  ")).mkString
      }
    }(e)
  }

  /* ===================================================
   *        Constructors that require Symbols
   * =================================================== */

  /** Simplifies the construct `TupleSelect(expr, index)`
    * @param originalSize The arity of the tuple. If less or equal to 1, the whole expression is returned.
    * @see [[Expressions.TupleSelect TupleSelect]]
    */
  def tupleSelect(t: Expr, index: Int, originalSize: Int): Expr = tupleSelect(t, index, originalSize > 1)

  /** If `isTuple`:
    * `tupleSelect(tupleWrap(Seq(Tuple(x,y))), 1) -> x`
    * `tupleSelect(tupleExpr,1) -> tupleExpr._1`
    * If not `isTuple` (usually used only in the case of a tuple of arity 1)
    * `tupleSelect(tupleWrap(Seq(Tuple(x,y))),1) -> Tuple(x,y)`.
    * @see [[Expressions.TupleSelect TupleSelect]]
    */
  def tupleSelect(t: Expr, index: Int, isTuple: Boolean): Expr = t match {
    case Tuple(es) if isTuple => es(index-1)
    case _ if t.getType.isInstanceOf[TupleType] && isTuple => TupleSelect(t, index)
    case other if !isTuple => other
    case _ =>
      sys.error(s"Calling tupleSelect on non-tuple $t")
  }

  /** $encodingof ``val id = e; vd``, and returns `bd` if the identifier is not bound in `bd` AND
    * the expression `e` is pure.
    * @see [[Expressions.Let Let]]
    * @see [[SymbolOps.isPure isPure]]
    */
  def let(vd: ValDef, e: Expr, bd: Expr) = {
    if ((variablesOf(bd) contains vd.toVariable) || !isAlwaysPure(e))
      Let(vd, e, bd).setPos(Position.between(vd.getPos, bd.getPos))
    else bd
  }

  /** $encodingof simplified `if (c) t else e` (if-expression).
    * @see [[Expressions.IfExpr IfExpr]]
    */
  def ifExpr(c: Expr, t: Expr, e: Expr): Expr = (t, e) match {
    case (_, `t`) if isAlwaysPure(c) => t
    case (IfExpr(c2, thenn, `e`), _) => ifExpr(and(c, c2), thenn, e)
    case (_, IfExpr(c2, `t`, e2)) => ifExpr(or(c, c2), t, e2)
    case (BooleanLiteral(true), BooleanLiteral(false)) => c
    case (BooleanLiteral(false), BooleanLiteral(true)) => not(c)
    case (BooleanLiteral(true), _) => or(c, e)
    case (_, BooleanLiteral(true)) => or(not(c), t)
    case (BooleanLiteral(false), _) => and(not(c), e)
    case (_, BooleanLiteral(false)) => and(c, t)
    case _ if c == BooleanLiteral(true) => t
    case _ if c == BooleanLiteral(false) => e
    case _ => IfExpr(c, t, e)
  }

  /** The bag `b` as the unions of the empty bag with the singletons of its pairs, in order. In a
    * bag, a later pair of a key overrides an earlier one, where a union adds them: a pair is
    * added only where no later key is equal to its own. A later key that is a literal other
    * than the pair's literal key is not compared. The solvers' matchers and the printers of
    * SMT-LIB and TIP make a bag of several pairs this term, so that a certificate prints a bag
    * as what the simplifier rewrites it into. */
  def bagUnions(b: FiniteBag): Expr = {
    def literal(e: Expr): Boolean = e match {
      case _: IntegerLiteral | _: BVLiteral | _: BooleanLiteral | _: CharLiteral | _: StringLiteral | _: UnitLiteral => true
      case _ => false
    }
    val FiniteBag(pairs, base) = b
    val keys = pairs.map(_._1)
    pairs.zipWithIndex.foldLeft(FiniteBag(Seq.empty, base).copiedFrom(b): Expr) {
      case (bag, (pair @ (key, _), i)) =>
        val added = BagUnion(bag, FiniteBag(Seq(pair), base).copiedFrom(b)).copiedFrom(b)
        val later = keys.drop(i + 1).filterNot(k => literal(k) && literal(key) && k != key)
        if (later.isEmpty) added
        else ifExpr(orJoin(later.map(k => Equals(k, key).copiedFrom(b))), bag, added).copiedFrom(b)
    }
  }

  /** $encodingof simplified `fn(realArgs)` (function application).
   * Transforms
   * {{{ ((x: A, y: B) => g(x, y))(c, d) }}}
   * into
   * {{{
   *   val x0 = c
   *   val y0 = d
   *   g(x0, y0)
   * }}}
   * and further simplifies it.
   * @see [[Expressions.Lambda Lambda]]
   * @see [[Expressions.Application Application]]
   */
  def application(fn: Expr, realArgs: Seq[Expr]): Expr = fn match {
    case Lambda(formalArgs, body) =>
      assert(realArgs.size == formalArgs.size, "Invoking lambda with incorrect number of arguments")

      var defs: Seq[(ValDef, Expr)] = Seq()

      val subst = formalArgs.zip(realArgs).map {
        case (vd, to:Variable) =>
          vd -> to
        case (vd, e) =>
          val fresh = vd.freshen
          defs :+= (fresh -> e)
          vd -> fresh.toVariable
      }.toOrderedMap

      defs.foldRight(exprOps.replaceFromSymbols(subst, body)) {
        case ((vd, bd), body) => let(vd, bd, body)
      }

    case Assume(pred, l: Lambda) =>
      assume(pred, application(l, realArgs))

    case _ =>
      Application(fn, realArgs).copiedFrom(fn)
  }


  /** Simplifies the provided adt selector.
    * @see [[Expressions.ADTSelector ADTSelector]]
    */
  def adtSelector(adt: Expr, selector: Identifier): Expr = {
    adt match {
      case a @ ADT(id, tps, fields) =>
        val cons = a.getConstructor
        if (!cons.sort.hasInvariant && cons.fields.exists(_.id == selector) && fields.forall(isAlwaysPure)) {
          fields(cons.definition.selectorID2Index(selector))
        } else {
          ADTSelector(adt, selector).copiedFrom(adt)
        }
      case _ =>
        ADTSelector(adt, selector).copiedFrom(adt)
    }
  }

  /** $encodingof expr.isInstanceOf[tpe], simplifies to `true` or `false` in clear cases. */
  def isCons(expr: Expr, id: Identifier) = expr.getType match {
    case adt: ADTType if adt.getSort.constructors.size == 1 =>
      BooleanLiteral(true).copiedFrom(expr)
    case _ => IsConstructor(expr, id)
  }

  /** $encodingof simplified `forall(args, body)` (universal quantification).
   *
   * The variables that the body doesn't mention are dropped when their types have values. Unless
   * the front-end has checked that nothing fails, a quantifier holds whatever the instances that
   * fail are, as a pi type does, so it keeps its variables when its body mentions none of them:
   * `forall x. e` holds where `e` fails. (The solver drops them where the body can't fail.)
   * @see [[Expressions.Forall Forall]]
   */
  def forall(args: Seq[ValDef], body: Expr)(using opts: PurityOptions): Expr = {
    if (body == BooleanLiteral(true)) BooleanLiteral(true)
    else if (args.isEmpty) body
    else {
      val vars = exprOps.variablesOf(body)
      val newArgs = args.filter(vd => vars(vd.toVariable) || hasInstance(vd.tpe) != Some(true))
      if (newArgs.size == args.size) Forall(args, body)
      else if (newArgs.isEmpty && !opts.assumeChecked) Forall(args, body)
      else forall(newArgs, body)
    }
  }

  /** [[forall]], which records the step from the quantifier over `args` when the simplification
    * is recorded: the variables that the body doesn't mention are dropped, which is the rule
    * `unused` of certificates for the types that are known to have values. */
  private def recordedForall(args: Seq[ValDef], body: Expr, r: Recorder)(using PurityOptions): Expr = {
    val res = forall(args, body)
    if (r.active && r.node != res) {
      val vars = exprOps.variablesOf(body)
      val dropped = args.filterNot(vd => vars(vd.toVariable))
      val known = body == BooleanLiteral(true) || dropped.forall(vd => certifiablyInhabited(vd.tpe))
      r.rewrite(if (known) "unused" else "drop-variables", res)
    }
    res
  }

  /** Whether `tpe` is known to have values, by a criterion that the checker of certificates shares:
    * simplifications that are only sound over such types rely on it too (see `inhabited` in
    * `proofs`): it doesn't decide the types with refinements nor the type parameters. */
  private[inox] def certifiablyInhabited(tpe: Type, seen: Set[Type] = OrderedSet()): Boolean = tpe match {
    case IntegerType() | BooleanType() | RealType() | StringType() | CharType() | UnitType() | BVType(_, _) => true
    case SetType(_) | BagType(_) => true
    case MapType(_, to) => certifiablyInhabited(to, seen)
    case FunctionType(_, to) => certifiablyInhabited(to, seen)
    case TupleType(tps) => tps.forall(certifiablyInhabited(_, seen))
    case adt: ADTType => !seen(adt) && !adt.getSort.hasInvariant &&
      adt.getSort.constructors.exists(_.fields.forall(vd => certifiablyInhabited(vd.getType, seen + adt)))
    case _ => false
  }

  /** The call `fi` as the body of its function under the bindings of its parameters, which is
    * what the `unfold` rule of certificates makes of it. */
  private[inox] def unfolded(fi: FunctionInvocation): Expr = {
    val tfd = fi.tfd
    (tfd.params zip fi.args).foldRight(tfd.fullBody) { case ((vd, e), body) => Let(vd, e, body) }
  }

  /** The application of `l` as its body under the bindings of its parameters, which is what the
    * `beta` rule of certificates makes of it. */
  private[inox] def applied(l: Lambda, args: Seq[Expr]): Expr =
    (l.params zip args).foldRight(l.body) { case ((vd, e), body) => Let(vd, e, body) }

  def simpForall(args: Seq[ValDef], body: Expr)(using PurityOptions): Expr = simpForall(args, body, noRecorder)

  /** [[simpForall]], which records its steps in `r` when it is active: the quantifier is then
    * the subterm that the recorded simplification is at. */
  private[inox] def simpForall(args: Seq[ValDef], body: Expr, r: Recorder)(using PurityOptions): Expr =
    if (!r.active) simpForallSteps(args, body, r) else r.at(Forall(args, body), "quantifiers")(simpForallSteps(args, body, r))

  private def simpForallSteps(args: Seq[ValDef], body: Expr, r: Recorder)(using opts: PurityOptions): Expr = {
    // The quantifiers of the operands `es` of the body that `lifted` holds of become the outer
    // one's. This would not preserve the body for all quantifiers:
    //  - a quantifier in the premise of an implication is an existential one of the implication:
    //    `forall x. (forall y. p) ==> q` is `forall x. exists y. p ==> q`;
    //  - a quantifier over a type without values holds, whereas the conjunction that it is an
    //    operand of may not: `forall x. (forall y. p) && q` is `forall x. q` then, and
    //    `forall x, y. p && q` holds. Type parameters may be instantiated with such types. Unless
    //    the front-end has checked that nothing fails, the same goes for a quantifier whose body
    //    fails on every value, which holds as a pi type does, so none comes out of a conjunction;
    //  - a quantifier that is not the last operand of a disjunction may be false where the
    //    disjunction holds, while the operands after it are evaluated with its body for each
    //    value, which may have no value for some and be false for others: `forall x. (forall
    //    y. p) || q` holds when `p` is false for some `y` and `q` holds, and `forall x, y. p || q`
    //    has no value when `p` has none for another `y`.
    def liftForalls(es: Seq[Expr], recons: Seq[Expr] => Expr, lifted: (Forall, Int) => Boolean): Expr = {
      val (allArgs, allBodies) = es.zipWithIndex.map {
        case (f: Forall, i) if lifted(f, i) =>
          val Forall(args, body) = exprOps.freshenLocals(f): @unchecked
          (args, body)
        case (e, _) =>
          (Seq[ValDef](), e)
      }.unzip

      val flatArgs = allArgs.flatten
      val newBody = recons(allBodies)
      if (flatArgs.isEmpty) {
        // the constructor of the connective may simplify it
        if (r.active) r.at(body, "logic")(newBody)
        recordedForall(args, newBody, r)
      } else {
        if (r.active) {
          // The rule `prenex` of certificates: the quantifiers that come out of a conjunction are
          // over types that are known to have values, and a disjunction or the conclusion of an
          // implication holds as the quantifier does over a type without values.
          val Operator(_, same) = body: @unchecked
          val lifted = same(allBodies)
          r.rewrite("prenex", Forall(args ++ flatArgs, lifted))
          r.at(lifted, "logic")(newBody)
        }
        simpForall(args ++ flatArgs, newBody, r)
      }
    }

    body match {
      case Forall(args2, body) =>
        if (r.active) r.rewrite("merge", Forall(args ++ args2, body))
        simpForall(args ++ args2, body, r)
      case And(es) => liftForalls(es, andJoin, (f, _) => opts.assumeChecked && f.params.forall(vd => certifiablyInhabited(vd.tpe)))
      case Or(es) => liftForalls(es, orJoin, (_, i) => i == es.size - 1)
      case Implies(l, r) => liftForalls(Seq(l, r), es => implies(es(0), es(1)), (_, i) => i == 1)
      case _ => recordedForall(args, body, r)
    }
  }
}
