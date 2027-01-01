/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.*

import scala.collection.mutable.LinkedHashSet

import utils._
import certificates.ClauseTag

import scala.collection.generic.CanBuildFrom
import scala.collection.mutable.{Set => MutableSet}
import scala.collection.immutable.ListSet

trait Templates
  extends TemplateGenerator
     with FunctionTemplates
     with LambdaTemplates
     with QuantificationTemplates
     with QuotientTemplates
     with TypeTemplates
     with WitnessTemplates
     with BlockerGraph
     with PartialFunctions
     with OpenJunctions
     with RuleKernel
     with RuleChecker
     with SolverFacades
     with IncrementalStateWrapper {

  val program: Program
  val context: Context
  protected val semantics: program.Semantics
  given givenSemantics: semantics.type = semantics

  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  given givenDebugSection: DebugSectionSolver.type = DebugSectionSolver

  type Encoded

  def asString(e: Encoded): String

  /** Whether the solver was interrupted. Only the managers' `unroll` loops read it, between the
    * items they unroll, and they keep the items they skip for later. An instantiation that has
    * started always completes, so the clauses it produces never depend on timing. */
  def interrupted: Boolean

  def encodeSymbol(v: Variable): Encoded
  def mkEncoder(bindings: Map[Variable, Encoded])(e: Expr): Encoded
  def mkSubstituter(map: Map[Encoded, Encoded]): Encoded => Encoded

  def mkNot(e: Encoded): Encoded
  def mkOr(es: Encoded*): Encoded
  def mkAnd(es: Encoded*): Encoded
  def mkEquals(l: Encoded, r: Encoded): Encoded
  def mkImplies(l: Encoded, r: Encoded): Encoded

  /** A first-order uninterpreted function of the underlying solver, which an SMT-LIB solver declares
    * with `declare-fun`. Unlike first-class functions, these are never values. */
  type Function

  def mkFunction(name: String, from: Seq[Type], to: Type): Function
  def mkFunApp(f: Function, args: Seq[Encoded]): Encoded
  /** The application of `f` to `args` in a source (see [[Source]]), which only solvers that log
    * the rules have. */
  def functionSource(f: Function, args: Seq[Expr]): Expr =
    throw new UnsupportedOperationException("The sources of templates are only kept when the rules are logged")

  def extractNot(e: Encoded): Option[Encoded]
  def decodePartial(e: Encoded, tpe: Type): Option[Expr]

  private[unrolling] lazy val trueT = mkEncoder(OrderedMap.empty)(BooleanLiteral(true))
  private[unrolling] lazy val falseT = mkEncoder(OrderedMap.empty)(BooleanLiteral(false))

  /** The modes of the unfolding that the options select. */
  lazy val modes: UnfoldingModes = new UnfoldingModes(options)

  private var currentGen: Int = 0
  protected def currentGeneration: Int = currentGen
  protected def nextGeneration(gen: Int): Int = gen + 3 + modes.deferFactor

  trait Manager extends IncrementalStateWrapper {
    def unrollGeneration: Option[Int]

    /** Unrolls the items that are due at the current generation, or where `focus` isn't empty,
      * the items of these blockers only, whatever their generation (see [[Templates.unroll]]). */
    def unroll(focus: Set[Encoded] = OrderedSet.empty): Clauses
    def satisfactionAssumptions: Seq[Encoded]
    def refutationAssumptions: Seq[Encoded]
    def promoteBlocker(b: Encoded): Boolean
  }

  /** The pending unfoldings of a manager, as an immutable value: the items to unfold under each
    * key (a blocker, or an application whose unfolding a blocker guards), and the generation at
    * which they are unfolded, in the order in which the keys were first registered. Items registered
    * under a pending key join it, at the earliest of their generations, and a promoted key is
    * unfolded at the current generation. */
  final case class Pending[K, I](entries: OrderedMap[K, (Int, Set[I])]) {
    def isEmpty: Boolean = entries.isEmpty
    def keys: Iterable[K] = entries.keySet
    def contains(key: K): Boolean = entries.contains(key)

    /** The earliest generation of the pending keys, if any. */
    def generation: Option[Int] = if (entries.isEmpty) None else Some(entries.values.map(_._1).min)

    // the items of a key are kept in the order in which they were registered (see [[Items]])
    def register(key: K, gen: Int, items: Set[I]): Pending[K, I] = entries.get(key) match {
      case Some((exGen, exItems)) => Pending(entries.updated(key, (gen min exGen, ListSet.from(exItems) ++ items)))
      case None => Pending(entries.updated(key, (gen, ListSet.from(items))))
    }

    /** Replaces the items of the pending `key`, which keeps its generation. */
    def replace(key: K, items: Set[I]): Pending[K, I] = entries.get(key) match {
      case Some((gen, _)) => Pending(entries.updated(key, (gen, items)))
      case None => this
    }

    /** The pending items with `key` moved to the current generation, if `key` is pending. */
    def promote(key: K): Option[Pending[K, I]] =
      entries.get(key).map { case (_, items) => Pending(entries.updated(key, (currentGeneration, items))) }

    /** The keys that are due at the current generation, or where `focus` isn't empty, the keys
      * whose blocker (see `blocker`) it holds, whatever their generation, with their items, and
      * the keys left. */
    def dequeue(focus: Set[Encoded], blocker: K => Encoded): (Seq[(K, Int, Set[I])], Pending[K, I]) = {
      val (due, rest) =
        if (focus.nonEmpty) entries.partition { case (k, _) => focus(blocker(k)) }
        else entries.partition(_._2._1 <= currentGeneration)
      (due.toSeq.map { case (k, (gen, items)) => (k, gen, items) }, Pending(rest))
    }
  }

  object Pending {
    def empty[K, I]: Pending[K, I] = Pending(OrderedMap.empty)
  }

  private val managers: Seq[Manager] = Seq(
    functionsManager,
    typesManager,
    quotientManager,
    lambdasManager,
    quantificationsManager
  )

  protected def canUnroll: Boolean = managers.exists(_.unrollGeneration.isDefined)
  /** Unrolls the items of the next generation, or where `focus` isn't empty, the items of these
    * blockers only, whatever their generation, without starting a new generation. The
    * instantiations of quantifiers that are due at the current generation are unrolled either way. */
  protected def unroll(focus: Set[Encoded] = OrderedSet.empty): Clauses = {
    if (focus.isEmpty) {
      assert(canUnroll, "Impossible to unroll further")
      currentGen = managers.flatMap(_.unrollGeneration).min + 1
      reporter.debug("Unrolling generation [" + currentGen + "]")
    } else {
      reporter.debug("Unrolling the " + focus.size + " focused blockers")
    }
    managers.flatMap(_.unroll(focus))
  }

  /** Whether unfoldings are deferred until a model needs them (see [[TemplateGenerator.exactlyTyped]]). */
  protected def hasDeferred: Boolean = functionsManager.hasDeferred

  /** Unfolds the deferred calls (see [[TemplateGenerator.exactlyTyped]]). */
  protected def unrollDeferred(): Clauses = functionsManager.unrollDeferred()

  /** The pending blockers. */
  protected def pendingBlockers: Seq[Encoded] = managers.flatMap(_.satisfactionAssumptions).flatMap(b => extractNot(b))

  protected def satisfactionAssumptions: Seq[Encoded] = managers.flatMap(_.satisfactionAssumptions)
  protected def refutationAssumptions: Seq[Encoded] = managers.flatMap(_.refutationAssumptions)

  // Set of variables that have already been declared in this solver
  private val declared = new IncrementalSet[(Variable, Encoded)]

  val incrementals: Seq[IncrementalState] =
    managers ++ Seq(witnessState, blockerGraph, partialFunctionState, declared, ruleCheckerState)

  protected def promoteBlocker(b: Encoded, force: Boolean = false): Boolean = {
    var seen: Set[Encoded] = OrderedSet.empty
    var promoted: Boolean = false
    var blockers: Seq[Set[Encoded]] = Seq(OrderedSet(b))

    // do-while, Scala 3 style
    // See https://docs.scala-lang.org/scala3/reference/dropped-features/do-while.html
    while ({
      val (bs +: rest) = blockers: @unchecked
      blockers = rest

      val allBs = bs ++ bs.flatMap(blockerEquals)
      val next = (for (b <- allBs if !seen(b)) yield {
        seen += b

        for (manager <- managers) {
          val p = manager.promoteBlocker(b)
          promoted = promoted || p
        }

        if (force) {
          blockerChildren(b, strict = false)
        } else {
          Seq.empty[Encoded]
        }
      }).flatten

      if (next.nonEmpty) {
        blockers :+= next
      }
      // The line below is the do-while condition
      !promoted && blockers.nonEmpty}) () // This trailing () is important! If we remove it, it messes with the next statement

    promoted
  }

  type Arg = Either[Encoded, Matcher]

  extension (arg: Arg) {
    def encoded: Encoded = arg match {
      case Left(value) => value
      case Right(matcher) => matcher.encoded
    }

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Arg = arg match {
      case Left(v) => msubst.get(v) match {
        case Some(m) => Right(m)
        case None => Left(substituter(v))
      }
      case Right(m) => Right(m.substitute(substituter, msubst))
    }
  }

  /** The function that a call unfolds: a function of the program, or an uninterpreted function
    * that the model which the solver operates under interprets (see [[interpretation]]). */
  sealed abstract class Callee {
    def signature: String
    def getType: Type
  }

  case class Defined(tfd: TypedFunDef) extends Callee {
    def signature: String = tfd.signature
    def getType: Type = tfd.getType
  }

  /** The uninterpreted function `id` at `tps`, whose calls are the applications of its free function
    * (see [[TemplateGenerator.uninterpretedFunctions]]). */
  case class Interpreted(id: Identifier, tps: Seq[Type]) extends Callee {
    def signature: String = id.asString + tps.map(_.asString).mkString("[", ", ", "]")
    def function: Variable = uninterpretedFunctions(id -> tps)._1
    def getType: Type = function.getType.asInstanceOf[FunctionType].to
  }

  /** An item that a template guards by a blocker: a call, an application, a matcher, a collection
    * read, an equality or a typing. Instantiating the template under the blocker instantiates its
    * items (see [[Instantiation]]). */
  trait Item {
    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Item
  }

  /** Represents a named function call in the unfolding procedure */
  case class Call(callee: Callee, args: Seq[Arg], tpSubst: Seq[Arg], polarity: Option[Boolean] = None) extends Item {
    override def toString: String = {
      def pArgs(args: Seq[Arg]): String = args.map {
        case Right(m) => m.toString
        case Left(v) => asString(v)
      }.mkString("(", ", ", ")")

      def rec(tpe: Type, args: Seq[Arg]): String = tpe match {
        case ft: FunctionType =>
          val (currArgs, nextArgs) = args.splitAt(ft.from.size)
          pArgs(currArgs) + rec(ft.to, nextArgs)
        case _ => pArgs(args)
      }

      callee.signature + rec(callee.getType, args) + pArgs(tpSubst)
    }

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Call = copy(
      args = args.map(_.substitute(substituter, msubst)),
      tpSubst = tpSubst.map(_.substitute(substituter, msubst))
    )
  }

  /** Represents an application of a first-class function in the unfolding procedure */
  case class App(caller: Encoded, tpe: FunctionType, args: Seq[Arg], encoded: Encoded) extends Item {
    override def toString: String =
      "(" + asString(caller) + " : " + tpe.asString + ")" + args.map(a => asString(a.encoded)).mkString("(", ",", ")")

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): App = copy(
      caller = substituter(caller),
      args = args.map(_.substitute(substituter, msubst)),
      encoded = substituter(encoded)
    )
  }

  /** Represents an E-matching matcher that will be used to instantiate relevant quantified propositions */
  case class Matcher(key: Either[(Encoded, Type), TypedFunDef], args: Seq[Arg], encoded: Encoded) extends Item {
    override def toString: String = (key match {
      case Left((c, tpe)) => asString(c)
      case Right(tfd) => tfd.signature
    }) + args.map {
      case Right(m) => m.toString
      case Left(v) => asString(v)
    }.mkString("(", ",", ")")

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Matcher = copy(
      key = key.left.map(p => substituter(p._1) -> p._2),
      args = args.map(_.substitute(substituter, msubst)),
      encoded = substituter(encoded)
    )
  }

  /** Represents a read of the map, set or bag `collection` of type `tpe` at `key`: a map application,
    * a set membership or a bag multiplicity, or a key that a built collection defines. The value it
    * reads is typed for the free collections that `collection` may equal (@see
    * [[TypeTemplates.Collection]]), as the results of the applications of free functions are. */
  case class Read(tpe: Type, collection: Encoded, key: Encoded) extends Item {
    override def toString: String = asString(collection) + "(" + asString(key) + ")"

    def substitute(substituter: Encoded => Encoded): Read = copy(
      collection = substituter(collection),
      key = substituter(key)
    )

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Read = substitute(substituter)
  }

  /** The keys at which the decompositions of collection types unfold their collection, e.g. `e` in
    * `s == Set(e) ++ rest` (@see [[TemplateGenerator.mkTypeClauses]]). A decomposition types what it
    * unfolds, so the collections it builds at these keys aren't reads. As reads, they would pair
    * the decomposition of each free collection with all the free collections of its type. */
  private[unrolling] val decompositionKeys: MutableSet[Expr] = LinkedHashSet.empty

  /** The symbols that the decompositions of collection types pick, such as `e` and `rest` in
    * `s == Set(e) ++ rest`: no clause defines them. */
  private[unrolling] val decompositionParts: MutableSet[Expr] = LinkedHashSet.empty

  /** Template instantiations
    *
    * [[Template]] instances, when provided with concrete arguments and a
    * blocker, will generate three outputs used for program unfolding:
    * - clauses: clauses that will be added to the underlying solver
    * - call blockers: bookkeeping information necessary for named
    *                  function unfolding
    * - app blockers: bookkeeping information necessary for first-class
    *                 function unfolding
    *
    * This object provides helper methods to deal with the triplets
    * generated during unfolding.
    */

  extension [A,B](map: Map[A,Set[B]]) {
    @annotation.targetName("mergeMapSetMap")
    // Keeps the keys and the elements in insertion order, so that the clauses don't depend on hash codes
    def merge(that: Map[A,Set[B]]): Map[A,Set[B]] = that.foldLeft(OrderedMap.from(map)) {
      case (acc, (k, bs)) => acc.updated(k, ListSet.from(acc.getOrElse(k, ListSet.empty)) ++ bs)
    }
    @annotation.targetName("mergeMapSetTuple")
    def merge(that: (A,B)): Map[A,Set[B]] =
      OrderedMap.from(map).updated(that._1, ListSet.from(map.getOrElse(that._1, ListSet.empty)) + that._2)
  }

  extension [A,B](map: Map[A,Seq[B]]) {
    @annotation.targetName("mergeMapSeqMap")
    // Keeps the keys in insertion order, so that the clauses don't depend on hash codes
    def merge(that: Map[A,Seq[B]]): Map[A,Seq[B]] = that.foldLeft(OrderedMap.from(map)) {
      case (acc, (k, bs)) => acc.updated(k, (acc.getOrElse(k, Seq.empty) ++ bs).distinct)
    }

    @annotation.targetName("mergeMapSeqTuple")
    def merge(that: (A,B)): Map[A,Seq[B]] = map + (that._1 -> (map.getOrElse(that._1, Seq.empty) :+ that._2))
  }

  /** Abstract templates
    *
    * Pre-compiled sets of clauses with extra bookkeeping information that enables
    * efficient unfolding of function calls and applications.
    * [[Template]] is a super-type for all such clause sets that can be instantiated
    * given a concrete argument list and a blocker in the decision-tree.
    */
  type Clauses    = Seq[Encoded]
  type Apps       = Map[Encoded, Set[App]]
  type Calls      = Map[Encoded, Set[Call]]
  type Types      = Map[Encoded, Set[Typing]]
  type Matchers   = Map[Encoded, Set[Matcher]]
  type Reads = Map[Encoded, Set[Read]]
  type Pointers   = Map[Encoded, Encoded]

  /** The items of a template under their blockers. The blockers and the items under each blocker
    * are kept in the order in which they were found (as [[OrderedMap]]s and [[ListSet]]s), so that the
    * order in which they are instantiated, and thus the order of the clauses, doesn't depend on the
    * hash codes of the encoded terms. */
  type Items      = Map[Encoded, Set[Item]]

  extension (items: Items) {
    /** The items that `select` picks, under their blockers. */
    def ofKind[I](select: PartialFunction[Item, I]): Map[Encoded, Set[I]] = OrderedMap.from(items).flatMap { case (b, is) =>
      val selected = ListSet.from(is.iterator.collect(select))
      if (selected.isEmpty) None else Some(b -> selected)
    }

    def calls: Calls = ofKind { case c: Call => c }
    def apps: Apps = ofKind { case a: App => a }
    def matchers: Matchers = ofKind { case m: Matcher => m }
    def reads: Reads = ofKind { case r: Read => r }
    def typings: Types = ofKind { case t: Typing => t }
  }

  /** The items of a map from blockers to items of one kind. */
  def asItems[I <: Item](guarded: Map[Encoded, Set[I]]): Items =
    OrderedMap.from(guarded).map { case (b, is) => b -> (ListSet.from(is): Set[Item]) }

  object TemplateContents {
    def empty(pathVar: (Variable, Encoded), args: Seq[(Variable, Encoded)]) =
      TemplateContents(pathVar, args, OrderedMap(), OrderedMap(), OrderedMap(), Seq(), OrderedMap(), Seq(), Seq(), OrderedMap())
  }

  /** What a template is of, in the solver's terms (see [[certificates.Source]]). The certificates
    * of the solver's answers hold it, so that a checker relates the clauses to it. */
  type Source = certificates.Source[Encoded]

  /** The source of a template whose clauses `clauses` are those of `expr`, over its start blocker
    * and arguments, when the rules are logged: `expr` holds, or it is the value of `call` if
    * there is one. The meanings of the symbols and markers of the template that the source names
    * (see [[TemplateGenerator]]) are those of the clauses and `meanings`.
    *
    * With `definition`, `expr` is the body of the definition of the called function (see
    * [[FunctionTemplates.definition]]) at the type arguments and arguments of the call, and the
    * source is that definition, which names the subterms that the template has another term
    * for: the symbol of a lambda, the instantiations of a quantifier, or a construction or
    * uninterpreted call under the assumptions that the clauses make of it (see
    * [[TemplateGenerator.sourceExpr]]). It is the function with its body when replacing the
    * named subterms doesn't give the template's term for the body. */
  private[unrolling] def templateSource(clauses: TemplateClauses, bindings: Map[Variable, Encoded], call: Option[Expr], expr: Expr,
                                        meanings: Seq[(Expr, Expr)] = Seq(), definition: Boolean = false,
                                        original: Option[(Expr, Seq[(String, Expr)])] = None): Option[Source] =
    if (!loggingRules) None else {
      import certificates.Source._
      val encoder = mkEncoder(bindings)
      val source = sourceExpr(_: Expr, clauses.lambdas, clauses.bound, clauses.abstracted)
      val enc = encoder.compose(source)
      // the meaning of the literal of a quantifier that the source abstracts is the quantifier, whose
      // body is that of the source
      val where = (clauses.meanings ++ meanings).map {
        case (l, f @ Forall(ps, b)) if source(f) == l => enc(l) -> encoder(Forall(ps, source(b)))
        case (l, r) => enc(l) -> enc(r)
      }.distinct
      lazy val names = differences(expr, source(expr)).distinct
      Some(call match {
        case None => Expression(enc(expr), where, original.filter(_._1 != expr).map { (o, steps) =>
          val allNames = nestedDifferences(expr, source(expr)).distinct
          certificates.Source.Original(encoder(o), allNames.map((sub, name) => encoder(name) -> encoder(sub)),
            steps.map((rule, term) => rule -> encoder(term)))
        })
        case Some(c) if definition && names.map(_._1).distinct.size == names.size && renamed(expr, names.toOrderedMap) == source(expr) =>
          Definition(enc(c), names.map((original, name) => encoder(name) -> encoder(original)), where)
        case Some(c) => Function(enc(c), enc(expr), where)
      })
    }

  /** The outermost subterms of `body` that `source` has another term for, with that term. */
  private def differences(body: Expr, source: Expr): Seq[(Expr, Expr)] = (body, source) match {
    case _ if body == source => Seq.empty
    // a negated quantifier is one term of the definition, which may print it as its dual
    case (Not(_: Forall), Not(_)) => Seq(body -> source)
    case (Operator(bs, _), Operator(ss, recons)) if body.getClass == source.getClass && bs.size == ss.size && recons(bs) == body =>
      (bs zip ss).flatMap(differences(_, _))
    case _ => Seq(body -> source)
  }

  /** The [[differences]] of `body` and `source`, and those of the named subterms with what their
    * names hold of them: the body of a quantifier that the source assumes, the arguments of an
    * uninterpreted call that the source applies its free function to, and the fields of a
    * construction that the source assumes the invariant of. */
  private def nestedDifferences(body: Expr, source: Expr): Seq[(Expr, Expr)] = {
    def assumed(s: Expr): Expr = s match {
      case Assume(_, b) => assumed(b)
      case _ => s
    }
    differences(body, source).flatMap { case (b, s) =>
      val inner = (b, s) match {
        case (_, Assume(q, BooleanLiteral(true))) => nestedDifferences(b, q).filter(_ != (b -> q))
        case (UninterpretedCall(_, _, args, _), _: Assume) => assumed(s) match {
          case Application(_, as) if as.size == args.size => (args zip as).flatMap(nestedDifferences(_, _))
          case _ => Seq.empty
        }
        case (_: ADT, _: Assume) => nestedDifferences(b, assumed(s)).filter(_ != (b -> assumed(s)))
        case _ => Seq.empty
      }
      (b -> s) +: inner
    }
  }

  /** `body` where each outermost subterm that `names` names is its name. */
  private def renamed(body: Expr, names: Map[Expr, Expr]): Expr = names.getOrElse(body, body match {
    case Operator(es, recons) => recons(es.map(renamed(_, names)))
  })

  case class TemplateContents(
    val pathVar   : (Variable, Encoded),
    val arguments : Seq[(Variable, Encoded)],

    val condVars   : Map[Variable, Encoded],
    val exprVars   : Map[Variable, Encoded],
    val condTree   : Map[Variable, Set[Variable]],

    val clauses : Clauses,

    /** The calls, applications, matchers, collection reads and typings under each blocker. */
    val items   : Items,

    val lambdas         : Seq[LambdaTemplate],
    val quantifications : Seq[QuantificationTemplate],

    val pointers : Pointers,

    /** The failure literals of the body of a function or lambda, which define whether it fails
      * (see [[Instantiation.itemClauses]]), or `None` if the template asserts that they don't hold. */
    val failures : Option[Seq[Encoded]] = None,

    /** What the template is of, when the rules are logged and it has one
      * (see [[Source]]). */
    val source : Option[Source] = None,

    /** The symbol of whether the body of a function fails, which guards the equation of its
      * result: instantiating the body as that of a call gives it the failure literal of the call,
      * and otherwise `false` (see [[Template.instantiate]]). */
    val self : Option[Encoded] = None,

    /** The tags of the clauses that the template generator tagged, when the rules are logged
      * (see [[certificates.ClauseTag]]). */
    val tags : Map[Encoded, ClauseTag] = OrderedMap.empty) {

    lazy val args = arguments.map(_._2)

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateContents =
      TemplateContents(
        pathVar._1 -> substituter(pathVar._2),
        arguments, condVars, exprVars, condTree,
        clauses.map(substituter),
        OrderedMap.from(items).map { case (b, is) => substituter(b) -> ListSet.from(is.iterator.map(_.substitute(substituter, msubst))) },
        lambdas.map(_.substitute(substituter, msubst)),
        quantifications.map(_.substitute(substituter, msubst)),
        pointers.map(p => substituter(p._1) -> substituter(p._2)),
        failures.map(_.map(substituter)),
        source.map(_.map(substituter)),
        self.map(substituter),
        tags.map((c, t) => substituter(c) -> t)
      )

    /** Instantiates the contents under `aVar`, where the arguments take the values `args`. */
    def instantiation(aVar: Encoded, args: Seq[Arg]): Instantiation =
      instantiation(aVar, (this.args zip args).toOrderedMap + (pathVar._2 -> Left(aVar)))

    /** Instantiates the contents under `aVar`, where `baseSubst` gives the values of their symbols,
      * of which those of `fresh` are fresh symbols that the instance makes. The instance is made
      * right away by instances of the axioms `chain` (see [[Axiom.instantiateSubsts]]). */
    def instantiation(aVar: Encoded, baseSubst: Map[Encoded, Arg], fresh: Seq[Encoded] = Seq.empty,
                      chain: Set[Axiom] = OrderedSet.empty): Instantiation =
      new Instantiation(this, aVar, baseSubst, fresh, chain)

    def merge(
      condVars   : Map[Variable, Encoded],
      exprVars   : Map[Variable, Encoded],
      condTree   : Map[Variable, Set[Variable]],
      clauses    : Clauses,
      items      : Items,
      lambdas         : Seq[LambdaTemplate],
      quantifications : Seq[QuantificationTemplate],
      pointers : Pointers,
      tags : Map[Encoded, ClauseTag] = OrderedMap.empty
    ): TemplateContents = TemplateContents(
      pathVar,
      arguments,
      this.condVars ++ condVars,
      this.exprVars ++ exprVars,
      this.condTree `merge` condTree,
      this.clauses ++ clauses,
      this.items `merge` items,
      this.lambdas ++ lambdas,
      this.quantifications ++ quantifications,
      this.pointers ++ pointers,
      this.failures,
      self = this.self,
      tags = tags ++ this.tags
    )
  }

  trait Template { self =>
    val contents: TemplateContents

    lazy val start = contents.pathVar._2

    def instantiate(aVar: Encoded, args: Seq[Arg]): Clauses =
      instantiate(contents.instantiation(aVar, withSelf(aVar, args, falseT)))

    /** Instantiates the body of a function or lambda, which fails iff `failure` holds. */
    def instantiate(aVar: Encoded, args: Seq[Arg], failure: Encoded): Clauses =
      contents.instantiation(aVar, withSelf(aVar, args, failure)).clauses(failure = Some(failure))

    /** The values of the symbols of the contents for `args`, where the symbol of whether the body
      * fails is `failure`. */
    private def withSelf(aVar: Encoded, args: Seq[Arg], failure: Encoded): Map[Encoded, Arg] =
      (contents.args zip args).toOrderedMap + (contents.pathVar._2 -> Left(aVar)) ++
        contents.self.map(_ -> Left(failure))

    protected def instantiate(instantiation: Instantiation): Clauses = instantiation.clauses()

    override def toString : String = "Instantiated template"
  }

  /** Semi-template used for inner-template equality
    *
    * We introduce a structure here that resembles a [[Template]] that is instantiated
    * ONCE when the corresponding template becomes of interest. */
  class TemplateStructure(

    /** The normalized expression that is shared between all templates that are "equal".
      * Template equality is conditioned on [[body]] equality.
      *
      * @see [[dependencies]] for the other component of equality
      */
    val body: Expr,

    /** The closed expressions (independent of the arguments to [[body]]) contained in
      * the inner-template. Equality is conditionned on equality of [[dependencies]]
      * (inside the solver).
      *
      * @see [[body]] for the other component of equality
      */
    val dependencies: Seq[Encoded],

    val contents: TemplateContents) {

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]) = new TemplateStructure(
      body,
      dependencies.map(substituter),
      contents.substitute(substituter, msubst)
    )

    /** The [[key]] value (triplet of [[body]], a normalization of the `pathVar` of [[contents]] and [[locals]])
      * is used to determine syntactic equality between inner-templates. If the key of two such
      * templates are equal, then they must necessarily be equal in every model.
      *
      * The [[instantiation]] consists of the clause set instantiation (in the sense of
      * [[Instantiation]] that is required for [[dependencies]] to make sense in the solver
      * (introduces blockers, lambdas, quantifications, etc.) Since [[dependencies]] CHANGE during
      * instantiation and [[key]] makes no sense without the associated instantiation, the implicit
      * contract here is that whenever a new key appears during unfolding, its associated
      * instantiation MUST be added to the set of instantiations managed by the solver. However, if
      * an identical (or subsuming) pre-existing key has already been found, then the associated
      * instantiation must already appear in the handled by the solver and the new one can be discarded.
      *
      * The [[locals]] value consists of the [[dependencies]] on which the substitution resulting
      * from instantiation has been applied. The [[dependencies]] should not be directly used here
      * as they may depend on closure and quantifier ids that were only obtained when [[instantiation]]
      * was computed.
      *
      * The [[instantiationSubst]] substitution corresponds that applied to [[dependencies]] when
      * constructing [[locals]].
      */
    lazy val (key, instantiation, locals, instantiationSubst) = {
      val inst = contents.instantiation(contents.pathVar._2, OrderedMap.empty[Encoded, Arg])
      val instantiation = Rule.Instance(inst, InstanceOf.Expression(_ => false)).clauses
      val substMap = inst.substMap

      val deps = dependencies.map(inst.substituter)
      val key = (body, blockerPath(contents.pathVar._2), deps)

      val sortedDeps = exprOps.variablesOf(body).toSeq.sortBy(_.id)
      val locals = sortedDeps zip deps
      (key, instantiation, locals, substMap.view.mapValues(_.encoded).toOrderedMap)
    }

    override def equals(that: Any): Boolean = that match {
      case (struct: TemplateStructure) => key == struct.key
      case _ => false
    }

    override def hashCode: Int = key.hashCode

    def subsumes(that: TemplateStructure): Boolean = {
      key._1 == that.key._1 && key._3 == that.key._3 && key._2.subsetOf(that.key._2)
    }
  }

  object Template {

    private def collectSelectors(expr: Expr, ptr: Expr): Seq[(Expr, Variable)] = expr match {
      case adt @ ADT(id, tps, es) => (adt.getConstructor.fields zip es).flatMap {
        case (vd, e) => collectSelectors(e, ADTSelector(ptr, vd.id))
      }

      case Tuple(es) => es.zipWithIndex.flatMap {
        case (e, i) => collectSelectors(e, TupleSelect(ptr, i + 1))
      }

      case IsTyped(v: Variable, _: FunctionType) => Seq(ptr -> v)
      case _ => Seq.empty
    }

    private def resultPointers(encoder: Expr => Encoded)(expr: Expr): Map[Encoded, Encoded] = {
      val pointers = expr match {
        case Implies(_, eq: Equals) => return resultPointers(encoder)(eq)
        case Equals(v @ (_: Variable | _: FunctionInvocation | _: Application), e) => collectSelectors(e, v).toOrderedMap
        case Equals(e, v @ (_: Variable | _: FunctionInvocation | _: Application)) => collectSelectors(e, v).toOrderedMap
        case _ => OrderedMap.empty[Expr, Variable]
      }

      pointers.map(p => encoder(p._1) -> encoder(p._2))
    }

    def lambdaPointers(encoder: Expr => Encoded)(expr: Expr): Map[Encoded, Encoded] = {

      val pointers = exprOps.collect {
        case FunctionInvocation(_, _, es) => es.flatMap(e => collectSelectors(e, e)).toOrderedSet
        case Application(_, es) => es.flatMap(e => collectSelectors(e, e)).toOrderedSet
        case e: Tuple => collectSelectors(e, e).toOrderedSet
        case e: ADT => collectSelectors(e, e).toOrderedSet
        case _ => OrderedSet.empty[(Expr, Variable)]
      } (expr).toOrderedMap

      pointers.map(p => encoder(p._1) -> encoder(p._2))
    }

    /** The calls, applications, matchers and collection reads of an expression, and its lambda pointers. */
    case class ExtractedCalls(items: Set[Item], pointers: Pointers)

    /** The encoding of [[TemplateClauses]]: the encoded clauses and the items under each blocker,
      * i.e. the calls, applications, matchers and collection reads of the clauses, and their
      * equalities and typings (see [[encode]]). */
    case class Encoding(clauses: Clauses, items: Items, pointers: Pointers, stringRepr: () => String,
                        tags: Map[Encoded, ClauseTag] = OrderedMap.empty)

    def extractCalls(
      expr: Expr,
      substMap: Map[Variable, Encoded] = OrderedMap.empty[Variable, Encoded],
      optCall: Option[(Callee, Seq[Arg])] = None,
      optApp: Option[App] = None
    ): ExtractedCalls = {
      val encoder : Expr => Encoded = mkEncoder(substMap)

      val pointers = lambdaPointers(encoder)(expr)

      val exprToMatcher = exprOps.fold[Map[Expr, Matcher]] { (expr, res) =>
        val result = res.flatten.toOrderedMap

        result ++ (expr match {
          case QuantificationMatcher(c, args) =>
            // Note that we rely here on the fact that foldRight visits the matcher's arguments first,
            // so any Matcher in arguments will belong to the `result` map
            val encodedArgs = args.map(arg => result.get(arg) match {
              case Some(matcher) => Right(matcher)
              case None => Left(encoder(arg))
            })

            Some(expr -> Matcher(Left(encoder(c) -> c.getType), encodedArgs, encoder(expr)))
          case FunctionMatcher(tfd, args) =>
            // see comment above
            val encodedArgs = args.map(arg => result.get(arg) match {
              case Some(matcher) => Right(matcher)
              case None => Left(encoder(arg))
            })

            Some(expr -> Matcher(Right(tfd), encodedArgs, encoder(expr)))
          case _ => None
        })
      }(expr)

      def encodeArg(arg: Expr): Arg = exprToMatcher.get(arg) match {
        case Some(matcher) => Right(matcher)
        case None => Left(encoder(arg))
      }

      // The items are collected in their order of occurrence rather than in hash order (see [[Items]]).
      val calls = exprOps.collectPreorder[Call] {
        case fi @ FunctionInvocation(id, tps, args) =>
          val tpVars = tps.flatMap(variableSeq).distinct
          Seq(Call(Defined(getFunction(id, tps)), args.map(encodeArg), tpVars.map(encodeArg), polarizedCalls.get(fi).flatten))
        // The applications of the free functions of interpreted uninterpreted functions unfold their
        // interpretations
        case Application(f: Variable, args) => interpretedFunctions.get(f) match {
          case Some(callee) => Seq(Call(callee, args.map(encodeArg), Seq.empty))
          case None => Seq.empty
        }
        case _ => Seq.empty
      } (expr).filter { case Call(callee, args, _, _) =>
        !optCall.exists(p => p._1 == callee && p._2 == args)
      }

      val apps = exprOps.collectPreorder[Application] {
        case app: Application => Seq(app)
        case _ => Seq.empty
      } (expr).map { case app @ Application(c, args) =>
        val tpe = c.getType.asInstanceOf[FunctionType]
        App(encoder(c), tpe, args.map(encodeArg), encoder(app))
      }.filter(i => Some(i) != optApp)

      // The finite collections are read at their keys, which no other matcher reads: `SetAdd`,
      // `MapUpdated` and `BagAdd` are matchers of the collections they update at their keys.
      def finiteMatchers(c: Expr, keys: Seq[Expr], read: Expr => Expr): Seq[Matcher] =
        keys.map(k => Matcher(Left(encoder(c) -> c.getType), Seq(encodeArg(k)), encoder(read(k))))
      val matchers = exprOps.collectPreorder[Matcher] {
        case m @ FiniteMap(pairs, _, _, _) => finiteMatchers(m, pairs.map(_._1), MapApply(m, _))
        case s @ FiniteSet(elems, _) => finiteMatchers(s, elems, ElementOfSet(_, s))
        case b @ FiniteBag(pairs, _) if pairs.size > 1 => finiteMatchers(b, pairs.map(_._1), MultiplicityInBag(_, b))
        case e => exprToMatcher.get(e).toSeq
      } (expr)
        .filter(i => Some(i.encoded) != optApp.map(_.encoded))
        .filter {
          case Matcher(Right(tfd), args, _) => !optCall.exists(p => p._1 == Defined(tfd) && p._2 == args)
          case _ => true
        }

      // The keys that a built collection defines: the elements of a finite set or bag, the keys of
      // a finite or updated map, and the keys that the collections it is built from define
      def definedKeys(e: Expr): Seq[Expr] = e match {
        case FiniteMap(pairs, _, _, _) => pairs.map(_._1)
        case MapUpdated(m, k, _) => k +: definedKeys(m)
        case FiniteSet(elems, _) => elems
        case SetAdd(s, e) => e +: definedKeys(s)
        case SetUnion(s1, s2) => definedKeys(s1) ++ definedKeys(s2)
        case SetIntersection(s1, s2) => definedKeys(s1) ++ definedKeys(s2)
        case SetDifference(s1, _) => definedKeys(s1)
        case FiniteBag(pairs, _) => pairs.map(_._1)
        case BagAdd(b, e) => e +: definedKeys(b)
        case BagUnion(b1, b2) => definedKeys(b1) ++ definedKeys(b2)
        case BagIntersection(b1, b2) => definedKeys(b1) ++ definedKeys(b2)
        case BagDifference(b1, _) => definedKeys(b1)
        case _ => Seq.empty
      }

      // A collection is read where the formula looks it up, and where it is built at the keys it
      // defines, so that a free collection that equals a built one types these keys. The collections
      // that type decompositions build are left out (see [[decompositionKeys]]).
      val reads = exprOps.collectPreorder[Read] {
        case MapApply(m, k) => Seq(Read(m.getType, encoder(m), encoder(k)))
        case ElementOfSet(e, s) => Seq(Read(s.getType, encoder(s), encoder(e)))
        case MultiplicityInBag(e, b) => Seq(Read(b.getType, encoder(b), encoder(e)))
        case c @ (_: FiniteMap | _: MapUpdated | _: FiniteSet | _: SetAdd | _: SetUnion | _: SetIntersection |
                  _: SetDifference | _: FiniteBag | _: BagAdd | _: BagUnion | _: BagIntersection | _: BagDifference) =>
          definedKeys(c).filterNot(decompositionKeys).map(k => Read(c.getType, encoder(c), encoder(k)))
        case _ => Seq.empty
      } (expr)

      ExtractedCalls(ListSet.from[Item](calls ++ apps ++ matchers ++ reads), pointers)
    }

    /** The failure literals among the expression variables of a template (see [[failureSymbols]]). */
    def failures(exprVars: Map[Variable, Encoded]): Seq[Encoded] =
      exprVars.toSeq.collect { case (v, vT) if failureSymbols(v) => vT }

    /** The encodings of the symbols of a template. */
    def symbols(pathVar: (Variable, Encoded), arguments: Seq[(Variable, Encoded)], tmplClauses: TemplateClauses,
                substMap: Map[Variable, Encoded]): Map[Variable, Encoded] =
      tmplClauses.condVars ++ tmplClauses.exprVars + pathVar ++ arguments ++ substMap ++
        tmplClauses.lambdas.map(_.ids) ++ tmplClauses.quantifications.flatMap(_.mapping) ++
        typeCaches.tpSubst ++ uninterpretedSubst

    def encode(
      pathVar: (Variable, Encoded),
      arguments: Seq[(Variable, Encoded)],
      tmplClauses: TemplateClauses,
      substMap: Map[Variable, Encoded] = OrderedMap.empty[Variable, Encoded],
      optCall: Option[Callee] = None,
      optApp: Option[(Encoded, FunctionType)] = None,
      partial: Boolean = false
    ): Encoding = {
      import tmplClauses.{condVars, exprVars, guardedExprs, equations => eqs, lambdas, quantifications => quants, definitions}

      val idToTrId : Map[Variable, Encoded] = symbols(pathVar, arguments, tmplClauses, substMap)
      val encoder: Expr => Encoded = mkEncoder(idToTrId)

      val optIdCall = optCall.map { callee => (callee, arguments.map(p => Left(p._2))) }
      val optIdApp = optApp.map { case (idT, tpe) =>
        App(idT, tpe, arguments.map(p => Left(p._2)), mkApp(idT, tpe, arguments.map(_._2)))
      }

      val (clauses, items, pointers) = {
        var clauses  : Clauses  = Seq.empty
        var items    : Items    = asItems(tmplClauses.types)
        var pointers : Pointers = OrderedMap.empty

        val pv = pathVar._1
        for ((b,es) <- guardedExprs `merge` definitions `merge` OrderedMap(pv -> eqs)) {
          var bItems : Set[Item] = ListSet.empty
          for (e <- es) {
            val extracted = extractCalls(e, idToTrId, optIdCall, optIdApp)
            bItems ++= extracted.items
            pointers ++= extracted.pointers
          }

          if (bItems.nonEmpty) items = items `merge` OrderedMap(idToTrId(b) -> bItems)
        }

        for (e <- guardedExprs.getOrElse(pv, Seq.empty)) {
          pointers ++= resultPointers(encoder)(e)
        }

        clauses ++= (for ((b,es) <- guardedExprs.toSeq; e <- es) yield encoder(Implies(b, e)))
        clauses ++= eqs.map(encoder)
        clauses ++= definitions.values.flatten.map(encoder)

        // The failure literals of the body of a function or lambda define whether it fails (see
        // [[Instantiation.itemClauses]]), while other templates assert that they don't hold
        if (!partial) clauses ++= failures(exprVars).map(mkNot)

        (clauses, items, pointers)
      }

      val stringRepr : () => String = () => {
        val (blockers, applications, matchers, reads) = (items.calls, items.apps, items.matchers, items.reads)
        " * Activating boolean : " + pathVar._1.asString + "\n" +
        " * Control booleans   : " + condVars.keySet.map(_.asString).mkString(", ") + "\n" +
        " * Expression vars    : " + exprVars.keySet.map(_.asString).mkString(", ") + "\n" +
        " * Clauses            : " + (if (guardedExprs.isEmpty) "\n" else {
          "\n   " + (for ((b,es) <- guardedExprs; e <- es) yield (b.asString + " ==> " + e.asString)).mkString("\n   ") + "\n"
        }) +
        " * Invocation-blocks  :" + (if (blockers.isEmpty) "\n" else {
          "\n   " + blockers.map(p => asString(p._1) + " ==> " + p._2).mkString("\n   ") + "\n"
        }) +
        " * Application-blocks :" + (if (applications.isEmpty) "\n" else {
          "\n   " + applications.map(p => asString(p._1) + " ==> " + p._2).mkString("\n   ") + "\n"
        }) +
        " * Matchers           :" + (if (matchers.isEmpty) "\n" else {
          "\n   " + matchers.map(p => asString(p._1) + " ==> " + p._2).mkString("\n   ") + "\n"
        }) +
        " * Collection reads   :" + (if (reads.isEmpty) "\n" else {
          "\n   " + reads.map(p => asString(p._1) + " ==> " + p._2).mkString("\n   ") + "\n"
        }) +
        " * Lambdas            :\n" + lambdas.map { case template =>
          " +> " + template.toString.split("\n").mkString("\n    ") + "\n"
        }.mkString("\n") +
        " * Foralls            :\n" + quants.map { case template =>
          " +> " + template.toString.split("\n").mkString("\n    ") + "\n"
        }.mkString("\n")
      }

      // the failure literals that the template asserts don't hold are tagged as such
      val tags = if (!loggingRules) OrderedMap.empty[Encoded, ClauseTag] else
        tmplClauses.tags.map((c, t) => encoder(c) -> t) ++
          (if (partial) OrderedMap() else failures(exprVars).map(f => mkNot(f) -> ClauseTag("root", "no-failure")))

      Encoding(clauses, items, pointers, stringRepr, tags)
    }

    def contents(
      pathVar: (Variable, Encoded),
      arguments: Seq[(Variable, Encoded)],
      tmplClauses: TemplateClauses,
      substMap: Map[Variable, Encoded] = OrderedMap.empty,
      optCall: Option[Callee] = None,
      optApp: Option[(Encoded, FunctionType)] = None,
      partial: Boolean = false,
      source: Option[(Option[Expr], Expr)] = None,
      definition: Boolean = false,
      original: Option[(Expr, Seq[(String, Expr)])] = None,
      self: Option[Encoded] = None
    ): (TemplateContents, () => String) = {

      val encoding = Template.encode(
        pathVar, arguments, tmplClauses, substMap = substMap, optCall = optCall, optApp = optApp, partial = partial)

      val contents = TemplateContents(
        pathVar, arguments, tmplClauses.condVars, tmplClauses.exprVars, tmplClauses.condTree,
        encoding.clauses, encoding.items, tmplClauses.lambdas, tmplClauses.quantifications, encoding.pointers,
        if (partial) Some(failures(tmplClauses.exprVars)) else None,
        // the sources are only kept when the rules are logged
        source.filter(_ => loggingRules).flatMap { (call, expr) =>
          // equal lambdas have symbols of their own, which mean the lambda that the source names
          // by the symbol of the last of them (see [[sourceExpr]])
          val sameLambdas = tmplClauses.lambdas.orderedGroupBy(_.lambda).values.toSeq.flatMap { ts =>
            ts.init.filter(_.ids._1 != ts.last.ids._1).map(t => (t.ids._1: Expr) -> (ts.last.ids._1: Expr))
          }
          templateSource(tmplClauses, symbols(pathVar, arguments, tmplClauses, substMap), call, expr, sameLambdas, definition, original)
        },
        self,
        encoding.tags
      )

      (contents, encoding.stringRepr)
    }

  }

  /** The instantiation of the contents of a template under the blocker `aVar`, where `baseSubst`
    * gives the values of the arguments (and of the start blocker of the contents).
    *
    * Instantiation proceeds in two stages. Creating an [[Instantiation]] runs the substitution
    * stage, which builds [[substMap]] by
    *  1. giving fresh symbols to the expression and condition variables,
    *  2. instantiating the typings, which registers functions before the matchers of the
    *     quantifications are instantiated,
    *  3. instantiating the lambdas, in the order of their dependencies,
    *  4. instantiating the quantifications, the positive ones last, and
    *  5. registering the lambda pointers.
    *
    * [[clauses]] then runs the item stage, which instantiates
    *  6. the calls and applications, which define whether the template fails, and then
    *  7. the matchers and collection reads.
    */
  final class Instantiation private[unrolling] (
    contents: TemplateContents,
    aVar: Encoded,
    baseSubst: Map[Encoded, Arg],
    fresh: Seq[Encoded] = Seq.empty,
    chain: Set[Axiom] = OrderedSet.empty
  ) {
    private val matcherSubst = baseSubst.collect { case (c, Right(m)) => c -> m }
    private var subst: Map[Encoded, Arg] = baseSubst
    private val buffer = new scala.collection.mutable.ListBuffer[Encoded]
    // the symbols of the contents whose values the instantiation makes, in the order it makes them
    private val made = new scala.collection.mutable.ListBuffer[Encoded] ++= fresh

    private def substitution: Map[Encoded, Encoded] = subst.view.mapValues(_.encoded).toOrderedMap

    private def freshSymbols(): Unit = {
      val freshSubst = contents.exprVars.map { case (v, vT) => vT -> encodeSymbol(v) } ++
                       freshConds(aVar, contents.condVars, contents.condTree)
      subst = freshSubst.view.mapValues(Left(_)).toOrderedMap ++ baseSubst
      // The representative that is read of a value of a quotient has one symbol for the value,
      // when the instance makes no part of the value: a symbol for each instance would be
      // another term for each, which the matchers over it would never be done with.
      val bound = mkSubstituter(baseSubst.view.mapValues(_.encoded).toOrderedMap)
      val full = mkSubstituter(substitution)
      for ((_, tps) <- contents.items.typings; case Typing(_, value, QuotientRead(rep)) <- tps
           if !baseSubst.contains(rep) && bound(value) == full(value)) {
        subst += rep -> Left(quotientReadSymbols.getOrElseUpdate(bound(value), full(rep)))
      }
      made ++= freshSubst.keys.filterNot(baseSubst.contains)
    }

    // We instantiate types before quantifications in order to register functions
    // before trying to instantiate matchers introduced by quantifications
    private def typings(): Unit = {
      val substituter = mkSubstituter(substitution)
      for ((b, tps) <- contents.items.typings; bp = substituter(b); tp <- tps) {
        buffer ++= instantiateType(bp, tp.substitute(substituter, matcherSubst))
      }
    }

    // /!\ CAREFUL /!\
    // We have to be wary while computing the lambda subst map since lambdas can
    // depend on each other. However, these dependencies cannot be cyclic so it
    // suffices to make sure the traversal order is correct.
    private def lambdas(): Unit = {
      var seen : Set[LambdaTemplate] = OrderedSet.empty

      val lambdaKeys = contents.lambdas.map(lambda => lambda.ids._2 -> lambda).toOrderedMap
      def extractSubst(lambda: LambdaTemplate): Unit = {
        for {
          dep <- lambda.closures.map(_._2) flatMap lambdaKeys.get
          if !seen(dep)
        } extractSubst(dep)

        if (!seen(lambda)) {
          val substLambda = lambda.substitute(mkSubstituter(substitution), matcherSubst)
          val (idT, cls, fresh) = instantiateLambda(substLambda)
          subst += lambda.ids._2 -> Left(idT)
          if (fresh) made += lambda.ids._2
          buffer ++= cls
          seen += lambda
        }
      }

      for (l <- contents.lambdas) extractSubst(l)
    }

    // instantiate positive quantifications last to avoid introducing
    // extra quantifier instantiations that arise due to empty domains
    private def quantifications(): Unit = {
      val (others, positives) = contents.quantifications.partition(_.polarity.isNegative)
      for (q <- others ++ positives) {
        val substQuant = q.substitute(mkSubstituter(substitution), matcherSubst)
        val (map, cls, fresh) = instantiateQuantification(substQuant, chain)
        subst ++= map.view.mapValues(Left(_)).toOrderedMap
        if (fresh) made ++= map.keys
        buffer ++= cls
      }
    }

    private def pointers(): Unit = {
      val substituter = mkSubstituter(substitution)
      for ((ptr, lambda) <- contents.pointers) {
        registerLambda(substituter(ptr), substituter(lambda))
      }
    }

    freshSymbols()
    typings()
    lambdas()
    quantifications()
    pointers()

    /** The clauses of the substitution stage. */
    val substClauses: Clauses = buffer.toSeq

    /** The values of the symbols of the contents. */
    val substMap: Map[Encoded, Arg] = subst

    /** The values that the instantiation makes, which are fresh: those of the symbols of the
      * contents other than its parameters, except a lambda or a quantifier whose structure is that
      * of one instantiated before, which has the value of that one, and those of `fresh`, such as
      * the literal of the instances of a quantifier that its counterexample defines. */
    val madeValues: Seq[Encoded] = made.toSeq.map(substituter)

    lazy val substituter: Encoded => Encoded = mkSubstituter(substitution)
    lazy val msubst: Map[Encoded, Matcher] = substMap.collect { case (c, Right(m)) => c -> m }

    /** The clauses of both stages (see [[itemClauses]]). */
    def clauses(
      failure: Option[Encoded] = None,
      exempt: App => Boolean = _ => false,
      onMatcher: (Encoded, Matcher) => Clauses = instantiateMatcher(_, _, chain)
    ): Clauses = substClauses ++ itemClauses(failure, exempt, onMatcher)

    /** Instantiates the clauses and the items of the contents under their blockers: first the calls
      * and applications, then the matchers and collection reads.
      *
      * The body of a function or lambda fails iff `failure` holds, while other templates assert
      * that their failure literals don't hold. The applications that `exempt` picks may fail. The
      * templates that handle matchers differently pass `onMatcher`, which receives them under their
      * substituted blockers. */
    def itemClauses(
      failure: Option[Encoded] = None,
      exempt: App => Boolean = _ => false,
      onMatcher: (Encoded, Matcher) => Clauses = instantiateMatcher(_, _, chain)
    ): Clauses = {
      val literals = contents.failures.getOrElse(Seq.empty)

      val allClauses = new scala.collection.mutable.ListBuffer[Encoded]
      if (failure.isEmpty) allClauses ++= literals.flatMap(f => Rule.Unreachable(substituter(f)).clauses)
      allClauses ++= generated(contents, substMap.view.mapValues(_.encoded).toOrderedMap, madeValues, contents.clauses.map(substituter))

      // Applies `f` to the items that `select` picks, under their substituted blockers
      def each[I](select: PartialFunction[Item, I])(f: (Encoded, I) => Unit): Unit =
        for ((b, is) <- contents.items; bp = substituter(b); i <- is.collect(select)) f(bp, i)

      // The calls and applications that may fail, under their blockers
      val failing = new scala.collection.mutable.ListBuffer[Encoded]
      def mayFail(b: Encoded, fails: => Encoded): Unit = if (modes.partialFunctions) {
        if (failure.isDefined) failing += mkAnd(b, fails) else allClauses ++= Rule.Unreachable(fails, Some(b)).clauses
      }

      each { case c: Call => c } { (bp, fi) =>
        val call = fi.substitute(substituter, msubst)
        if (!neverFails(call.callee)) mayFail(bp, callFailure(call))
        allClauses ++= instantiateCall(bp, call)
      }

      each { case a: App => a } { (bp, fa) =>
        val app = fa.substitute(substituter, msubst)
        if (!exempt(app)) mayFail(bp, appFailure(app))
        allClauses ++= instantiateApp(bp, app)
      }

      // The body of a function or lambda fails iff one of its failure literals holds, or one of the
      // calls and applications on its paths fails
      for (self <- failure if modes.partialFunctions) {
        val sources = literals.map(substituter) ++ failing
        val fails = sources match {
          case Seq() => falseT
          case Seq(source) => source
          case _ => mkOr(sources.toSeq*)
        }
        allClauses ++= Rule.Define(Some(substituter(contents.pathVar._2)), self, fails).clauses
      }
      allClauses ++= newFailureDefinitions()

      each { case m: Matcher => m } { (bp, m) =>
        allClauses ++= onMatcher(bp, m.substitute(substituter, msubst))
      }

      each { case r: Read => r } { (bp, r) =>
        allClauses ++= instantiateRead(bp, r.substitute(substituter))
      }

      allClauses.toSeq
    }
  }

  /** The clauses of the expression that `gen` gives, with the expression that they are the
    * clauses of if it is the source of a template, and the expression before the solver
    * simplified it if it did, under a fresh start blocker, which `root` gives the clauses of. */
  private def instantiate(
    bindings: Map[Variable, Encoded],
    gen: (Variable, Encoded) => (TemplateClauses, Option[Expr], Option[(Expr, Seq[(String, Expr)])]),
    exempt: App => Boolean = _ => false,
    root: Encoded => Clauses = Rule.Root(_).clauses
  ): Clauses = {
    val start = Variable.fresh("start", BooleanType(), true)
    val encodedStart = encodeSymbol(start)

    val (tmplClauses, source, original) = gen(start, encodedStart)

    val (contents, _) = Template.contents(start -> encodedStart, bindings.toSeq, tmplClauses,
      source = source.map(None -> _), original = original)
    val instance =
      Rule.Instance(contents.instantiation(encodedStart, OrderedMap.empty[Encoded, Arg]), InstanceOf.Expression(exempt)).clauses
    val allClauses = root(encodedStart) ++ instance

    for (cl <- allClauses) {
      reporter.debug("  . " + cl)
    }

    allClauses
  }

  protected def instantiateVariable(v: Variable, bindings: Map[Variable, Encoded]): Clauses = {
    if (declared `contains` (v -> bindings(v))) {
      Seq.empty
    } else {
      declared += v -> bindings(v)
      instantiate(bindings, { (start, encodedStart) =>
        (mkClauses1(start, v.tpe, v, bindings + (start -> encodedStart))(using FreeGenerator),
          Some(freeTyping(v.tpe, v)), None)
      })
    }
  }

  /** Instantiates a distinguishing input for the first-class functions `f1` and `f2` of type `tpe`.
    *
    * Fresh witness arguments `ws` are introduced such that `f1` and `f2` differ on `ws` whenever
    * `guard` holds and `f1 != f2`: one of `f1(ws)` and `f2(ws)` fails and the other doesn't, or
    * neither fails and `f1(ws) != f2(ws)`. The applications on `ws` are the only ones whose failure
    * the witness doesn't exclude. Where functions are partial and have distinguishing inputs, a
    * fresh literal, which model checks assume on demand when extracted models need a non-failing
    * distinguishing input, states that neither fails (see [[UnfoldingModes.definedWitnesses]]). The
    * witnesses are typed as free variables, so function-typed witnesses are themselves registered as
    * free functions (and will in turn receive witnesses).
    *
    * @see [[LambdaTemplates]] for a discussion of how these witnesses are used.
    */
  def instantiateWitness(guard: Encoded, tpe: FunctionType, f1: Encoded, f2: Encoded): Clauses = {
    val v1 = Variable.fresh("f", tpe, true)
    val v2 = Variable.fresh("g", tpe, true)
    val ws = tpe.from.map(tp => Variable.fresh("w", tp, true))
    val bindings = OrderedMap(v1 -> f1, v2 -> f2) ++ ws.map(w => w -> encodeSymbol(w))
    recordDistinguishingInput(f1, f2, tpe, ws.map(bindings))

    // the compared functions have already been typed where they were registered
    declared += v1 -> f1
    declared += v2 -> f2

    // whether the results of the applications on `ws` differ
    val differ = Variable.fresh("differ", BooleanType(), true)
    val differT = encodeSymbol(differ)
    val wsT = ws.map(bindings)
    // Functions that only differ in where they fail are distinct, whatever the function equality:
    // under `none` as well, identifying them could make a model of the query fail.
    val partial = modes.partialFunctions
    def isWitnessApp(app: App): Boolean = partial &&
      (app.caller == f1 || app.caller == f2) && app.tpe == tpe && app.args.map(_.encoded) == wsT
    val failures = if (partial) Some((appFailure(f1, tpe, wsT), appFailure(f2, tpe, wsT))) else None

    // the witness condition starts the instantiation, where the query would be its root
    var witnessStart: Option[Encoded] = None
    def root(encodedStart: Encoded): Clauses = {
      witnessStart = Some(encodedStart)
      Rule.Define(None, encodedStart, mkAnd(guard, mkNot(mkEquals(f1, f2)))).clauses ++
        Rule.Witness(encodedStart, differT, failures).clauses
    }

    val clauses = instantiate(bindings + (differ -> differT), { (start, encodedStart) =>
      val substMap = bindings + (differ -> differT) + (start -> encodedStart)
      val tmplClauses = mkClauses0(start,
        Equals(differ, Not(Equals(Application(v1, ws), Application(v2, ws)))), substMap)
      val tpeClauses = ws.map { w =>
        declared += w -> bindings(w)
        mkClauses1(start, w.tpe, w, substMap)(using FreeGenerator)
      }

      val source = ws.foldRight(Equals(differ, Not(Equals(Application(v1, ws), Application(v2, ws)))): Expr) {
        (w, e) => Assume(freeTyping(w.tpe, w), e)
      }

      (tpeClauses.foldLeft(tmplClauses)(_ ++ _), Some(source), None)
    }, isWitnessApp, root)

    // the literal under which the model checks look for an input where neither function fails
    // (see [[UnfoldingModes.definedWitnesses]]), once the failures are defined
    val defined = failures.filter(_ => modes.definedWitnesses).toSeq.flatMap { (err1, err2) =>
      val literal = encodeSymbol(Variable.fresh("b_def", BooleanType(), true))
      recordDefinedWitness(f1, f2, literal)
      Rule.Hypothesis(literal, witnessStart.get, mkAnd(mkNot(err1), mkNot(err2))).clauses
    }

    clauses ++ newFailureDefinitions() ++ defined
  }

  /** Instantiates the comparison of the bodies of the lambdas of `t1` and `t2`, which are both defined
    * when `cond` holds, under a fresh literal that only the checks deciding their equality assume
    * (see [[WitnessTemplates.lambdaComparison]]). Returns the literal and the arguments on which the
    * bodies are compared.
    *
    * The bodies are instantiated on fresh arguments `ws`, as the bodies of fresh functions `c1` and
    * `c2` rather than of the lambdas themselves: the query may make the lambdas equal, and their
    * applications on `ws` would then be equal as well, whatever their bodies. The bodies are
    * unfolded under a first literal `unfold`, under which the arguments also lie in their types, and
    * a second literal `differ` states, with `cond`, that the bodies differ on them: exactly one of
    * them fails, or neither does and their results differ. So if a check that assumes both literals
    * and `cond` is unsatisfiable, the bodies agree on every input wherever `cond` holds. Like the
    * other hypotheses, the clauses hold when the literals are false.
    *
    * The literals are two so that each symbol of the comparison is defined before the symbols whose
    * definitions mention it, as the checkers of certificates check the fresh symbols in that order:
    * the failures of the bodies are defined under `unfold`, and the fact of `differ` mentions them.
    * The fact of `unfold` is `cond` itself, which only gives it a hypothesis of its own. Both have
    * the condition `cond`, so that their clauses have the shape `(=> (and literal cond) fact)` that
    * the checkers read, which a condition `true` would simplify. */
  def instantiateComparison(cond: Encoded, t1: LambdaTemplate, t2: LambdaTemplate): (Seq[Encoded], Seq[Encoded], Clauses) = {
    val tpe = t1.tpe
    val unfold = encodeSymbol(Variable.fresh("b_unf", BooleanType(), true))
    val literal = encodeSymbol(Variable.fresh("b_cmp", BooleanType(), true))
    val ws = tpe.from.map(tp => Variable.fresh("w", tp, true))
    val wsT = ws.map(encodeSymbol)
    val partial = modes.partialFunctions

    def body(t: LambdaTemplate): (Encoded, Option[Encoded], Clauses) = {
      val copy = encodeSymbol(Variable.fresh("body", tpe, true))
      val template = t.substitute(mkSubstituter(OrderedMap(t.ids._2 -> copy)), OrderedMap.empty)
      val failure = if (partial) Some(encodeSymbol(Variable.fresh("fails", BooleanType(), true))) else None
      (mkApp(copy, tpe, wsT), failure, Rule.Unfold(template, unfold, wsT.map(Left(_)), failure).clauses)
    }
    val (res1, fail1, clauses1) = body(t1)
    val (res2, fail2, clauses2) = body(t2)

    val differ = mkNot(mkEquals(res1, res2))
    val distinguished = (fail1, fail2) match {
      case (Some(e1), Some(e2)) => mkOr(mkNot(mkEquals(e1, e2)), mkAnd(mkNot(e1), mkNot(e2), differ))
      case _ => differ
    }

    val bindings = (ws zip wsT).toOrderedMap
    val typing = instantiate(bindings, { (start, encodedStart) =>
      val substMap = bindings + (start -> encodedStart)
      val tpeClauses = ws.map { w =>
        declared += w -> bindings(w)
        mkClauses1(start, w.tpe, w, substMap)(using FreeGenerator)
      }
      val source = ws.foldRight(BooleanLiteral(true): Expr)((w, e) => Assume(freeTyping(w.tpe, w), e))
      (tpeClauses.foldLeft(mkClauses0(start, BooleanLiteral(true), substMap))(_ ++ _), Some(source), None)
    }, root = Rule.Define(None, _, unfold).clauses)

    val clauses = Rule.Hypothesis(unfold, cond, cond).clauses ++
      clauses1 ++ clauses2 ++ typing ++ newFailureDefinitions() ++
      Rule.Hypothesis(literal, cond, distinguished).clauses
    for (cl <- clauses) reporter.debug("  . " + cl)
    (Seq(unfold, literal), wsT, clauses)
  }

  /** Instantiates the applications of the functions `f1` and `f2` of type `tpe` to the values `args`
    * where `cond` holds, so that `f1` and `f2` can only be equal if they agree on `args`: equal
    * functions have the same applications, which the bodies of lambdas then define. The applications
    * may fail. The free variables of `args` stand for the encoded `terms`, which are already typed. */
  def instantiateProbe(cond: Encoded, tpe: FunctionType, f1: Encoded, f2: Encoded, args: Seq[Expr],
      terms: Map[Variable, Encoded]): Clauses = {
    val v1 = Variable.fresh("f", tpe, true)
    val v2 = Variable.fresh("g", tpe, true)
    val agree = Variable.fresh("agree", BooleanType(), true)
    val bindings = terms ++ OrderedMap(v1 -> f1, v2 -> f2, agree -> encodeSymbol(agree))
    // the compared functions have already been typed where they were registered, and so have the terms
    declared += v1 -> f1
    declared += v2 -> f2
    for ((v, e) <- terms) declared += v -> e

    val partial = modes.partialFunctions
    def isProbeApp(app: App): Boolean = partial && (app.caller == f1 || app.caller == f2) && app.tpe == tpe

    val expr = Equals(agree, Equals(Application(v1, args), Application(v2, args)))
    instantiate(bindings, { (start, encodedStart) =>
      (mkClauses0(start, expr, bindings + (start -> encodedStart)), Some(expr), None)
    }, isProbeApp, Rule.Define(None, _, cond).clauses) ++ newFailureDefinitions()
  }

  protected def instantiateExpr(expr: Expr, bindings: Map[Variable, Encoded]): Clauses = {
    instantiate(bindings, { (start, encodedStart) =>
      // with the steps of the simplification, when certificates need them
      val (instExpr, steps) = timers.solvers.simplify.run {
        if (loggingRules) simplifyFormulaRecorded(expr) else (simplifyFormula(expr), Seq())
      }

      val tmplClauses = mkClauses0(start, instExpr, bindings + (start -> encodedStart), polarity = Some(true))
      val typed = bindings.filterNot(declared `contains` _).toSeq
      val tpeClauses = typed.map { case (v, s) =>
        declared += v -> s
        mkClauses1(start, v.tpe, v, bindings + (start -> encodedStart))(using FreeGenerator)
      }
      // the formula holds of values that lie in their types
      def typedExpr(e: Expr) = typed.foldRight(e) { case ((v, _), e) => Assume(freeTyping(v.tpe, v), e) }

      // with the formula before it was simplified, which certificates relate it to
      (tpeClauses.foldLeft(tmplClauses)(_ ++ _), Some(typedExpr(instExpr)),
        Some(typedExpr(expr) -> steps.map((rule, term) => rule -> typedExpr(term))))
    })
  }
}
