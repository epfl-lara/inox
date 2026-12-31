/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.*

import utils._

import scala.collection.mutable.{Map => MutableMap}

/** Relates the values of quotients (see [[ast.Definitions.IsQuotient]]).
  *
  * A quotient `Q = abs(rep: R)` with equivalence `eqv` on `R` has the classes of `eqv` as its
  * values. The solvers compare them with their own equality, so that the quotient can be the
  * element type of sets, bags and maps, and every function respects that equality. `Q` is a
  * datatype in the underlying solver, whose values stand both for the constructions of the
  * program, as the datatype has them (the representations), and for the classes, each of which
  * is the construction of one of its members: its representative. A first-order function `abs_Q`
  * of the underlying solver (see [[TemplateGenerator.quotientClass]]) maps a construction to the
  * representative of its class. The clauses are:
  *  - a construction `abs(r)` of the program is the class `abs_Q(abs(r))` of the construction of
  *    the datatype, a variable `a` that is registered as built from that representation;
  *  - a value `q` of `Q` that is free (a free variable, a read of a collection, the result of
  *    an application of a free function, and so on, which are typed as their invariants would be)
  *    is its own representative: `q == abs_Q(q)`, and it is registered as built from itself;
  *  - for each pair of values `a1` and `a2`, built or free, under both of their blockers, the
  *    classes are equal iff the representations that the values are built from are equivalent:
  *    `a1 == a2 <==> eqv(r1, r2)`, where `eqv` is unrolled like any call. This is quadratic in
  *    the number of values of each type, as the equalities of lambdas are. Each value is also
  *    related to itself, which is what the proofs that two values are equivalent often unfold from;
  *  - a read `q.rep` in the program of a value that is known to be built from `r` (the term of
  *    `q` is registered as built, or is a call that returns such a term) is `r` itself, `v == r`,
  *    which leaves the equivalence folded: the functions of the program give the same result on
  *    every member of the class (see [[ast.Definitions.IsQuotient]]), so they may as well read
  *    this one, as the evaluator does. A value that is not known to be built is read as its
  *    representative, the solver's value, which is typed as a free value is;
  *  - a quantifier over values of `Q` that is asserted ranges over the representatives alone, as the
  *    values of the datatype include other constructions: its instance at `q` is guarded by
  *    `q == abs_Q(q)`, which the value that it is instantiated at is typed to satisfy;
  *  - whether a value is built is known where the template is generated if it is built there,
  *    and otherwise when the read is instantiated: at once if its term is registered as built,
  *    and after the calls of the next generation are unfolded if not, as the term may be one of
  *    these calls. A model is not trusted before that;
  *  - a model shows a built value as the representative of its class, which nothing above makes
  *    equivalent to the representation the value is built from unless the value is read. Before a
  *    model is extracted, the representatives of the built values that it defines are tied to
  *    their representations (see [[modelTies]]);
  *  - an equality `q1 == q2` of the program that is refuted is said to be `eqv(r1, r2)` where it is
  *    when `eqv` quantifies (see [[TemplateGenerator]]): the body of `eqv` is encoded there at that
  *    polarity.
  *
  * These clauses are satisfiable when `eqv` is an equivalence and the program respects it, whichever
  * member of its class each read gives (see [[ast.Definitions.IsQuotient]]): take a member in each
  * class of `eqv` and `abs_Q` as the function that maps a construction to that of the member of its
  * class. Nothing checks either: where they don't hold,
  * the clauses are inconsistent (the calls of a function that reads the first component of an
  * unordered pair as it is built are equal on `(1, 2)` and `(2, 1)`, and are `1` and `2`), so the
  * users of quotients must ensure it, as Stainless does with the congruence laws of the functions
  * of a quotient class.
  */
trait QuotientTemplates { self: Templates =>

  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  /** The symbol of the representative that is read of each value of a quotient that no instance
    * of a template makes a part of (see [[Templates.Instantiation]]), which push and pop leave
    * as they are. */
  private[unrolling] val quotientReadSymbols: MutableMap[Encoded, Encoded] =
    MutableOrderedMap.empty

  /** The caches of the quotient templates, which push and pop leave as they are. */
  private object quotientCaches {
    /** The template of the pairs of values of each quotient type (see [[QuotientPairTemplate]]). */
    val templates: MutableMap[ADTType, QuotientPairTemplate] = MutableOrderedMap.empty
    /** The templates of the reads of the representatives of each quotient type (see [[QuotientReadTemplate]]). */
    val reads: MutableMap[(ADTType, Boolean), QuotientReadTemplate] = MutableOrderedMap.empty
    /** The templates of the values that are the representatives of their classes (see [[QuotientOwnTemplate]]). */
    val owns: MutableMap[ADTType, QuotientOwnTemplate] = MutableOrderedMap.empty
    /** The templates of the halves of the relation of each quotient type (see [[QuotientHalfTemplate]]). */
    val halves: MutableMap[(ADTType, Boolean), QuotientHalfTemplate] = MutableOrderedMap.empty
    /** The templates of the ties of the representatives of each quotient type (see [[QuotientTieTemplate]]). */
    val ties: MutableMap[ADTType, QuotientTieTemplate] = MutableOrderedMap.empty
    /** The templates of the instances of the equivalence of each quotient type at points (see [[QuotientPointTemplate]]). */
    val points: MutableMap[ADTType, Option[QuotientPointTemplate]] = MutableOrderedMap.empty
  }

  /** The template that relates two values `a1` and `a2` of the quotient type `tpe`:
    * `a1 == a2 <==> eqv(a1.rep, a2.rep)`, where the values are read as they are built. */
  class QuotientPairTemplate private(val tpe: ADTType, val contents: TemplateContents) extends Template

  object QuotientPairTemplate {
    def apply(tpe: ADTType): QuotientPairTemplate = quotientCaches.templates.getOrElse(tpe, {
      val eqv = tpe.getSort.definition.quotient.get

      val args @ Seq(a1, a2) = Seq("a1", "a2").map(s => Variable.fresh(s, tpe))
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)

      val rep = tpe.getSort.definition.representation.id
      val body = Equals(Equals(a1, a2), FunctionInvocation(eqv.id, tpe.tps, Seq(a1, a2).map(ADTSelector(_, rep))))
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)
      relatingQuotients = true
      val tmplClauses = try mkClauses0(pathVar, body, bindings) finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientPairTemplate(tpe, contents)
      quotientCaches.templates(tpe) = res
      res
    })
  }

  /** The template of the representation `v` that the value `q` of the quotient type `tpe` is read
    * as: the representation `r` that `q` is built from if it is known to be built (`v == r`), and
    * the representative of the class otherwise (`v == q`), where `q` is typed as a free value is. */
  class QuotientReadTemplate private(val tpe: ADTType, val built: Boolean, val contents: TemplateContents) extends Template

  object QuotientReadTemplate {
    def apply(tpe: ADTType, built: Boolean): QuotientReadTemplate = quotientCaches.reads.getOrElse(tpe -> built, {
      val q = Variable.fresh("q", tpe)
      val v = Variable.fresh("v", tpe)
      val r = Variable.fresh("r", tpe)
      val args = if (built) Seq(q, v, r) else Seq(q, v)
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)

      val body = Equals(v, if (built) r else q)
      relatingQuotients = true
      val tmplClauses = try {
        val clauses = mkClauses0(pathVar, body, bindings)
        if (built) clauses else clauses ++ mkClauses1(pathVar, tpe, q, bindings)(using FreeGenerator)
      } finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, if (built) body else Assume(freeTyping(tpe, q), body)))
      )

      val res = new QuotientReadTemplate(tpe, built, contents)
      quotientCaches.reads(tpe -> built) = res
      res
    })
  }

  /** The template of the value `q` of the quotient type `tpe` that is typed as a free value is, and so is the
    * representative of its class. */
  class QuotientOwnTemplate private(val tpe: ADTType, val contents: TemplateContents) extends Template

  object QuotientOwnTemplate {
    def apply(tpe: ADTType): QuotientOwnTemplate = quotientCaches.owns.getOrElse(tpe, {
      val q = Variable.fresh("q", tpe)
      val qT = encodeSymbol(q)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)
      val bindings = Seq(q -> qT, pathVar -> pathVarT).toOrderedMap

      val body = BooleanLiteral(true)
      relatingQuotients = true
      val tmplClauses = try {
        mkClauses0(pathVar, body, bindings) ++ mkClauses1(pathVar, tpe, q, bindings)(using FreeGenerator)
      } finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, Seq(q -> qT), tmplClauses,
        source = Some((None, Assume(freeTyping(tpe, q), body)))
      )

      val res = new QuotientOwnTemplate(tpe, contents)
      quotientCaches.owns(tpe) = res
      res
    })
  }

  /** Records that `abs` is a term of a value of the quotient type `tpe` that is built from `rep`. */
  def registerQuotientResult(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    quotientManager.state.update(s => s.copy(built =
      s.built.updated(adt, s.built.getOrElse(adt, Seq.empty) :+ (blocker, rep, abs))))
    Seq.empty
  }

  /** The clauses that define `rep`, the read of the representative of the value `value` of the
    * quotient type `tpe` under `blocker`. A value that isn't known to be built is read at the next
    * generation, once the calls that are registered with the read are unfolded: the value may be
    * the result of one of them (see [[registerQuotientResult]]). */
  def registerQuotientRead(blocker: Encoded, tpe: Type, value: Encoded, rep: Encoded): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    if (builtFrom(adt, value).isDefined || branchesOf(value).nonEmpty) readQuotient(blocker, QuotientReading(adt, value, rep)) else {
      quotientManager.state.update(s => s.copy(reads = s.reads.register(blocker,
        nextGeneration(currentGeneration), OrderedSet(QuotientReading(adt, value, rep)))))
      Seq.empty
    }
  }

  /** The clauses that say that `value`, at which a quantifier over the quotient type `tpe` is
    * instantiated under `blocker`, is the representative of its class (see [[QuotientOwnTemplate]]), unless
    * it is typed as a free value, which already says it. */
  def registerQuotientOwn(blocker: Encoded, tpe: Type, value: Encoded): Clauses = {
    val adt = tpe.getType.asInstanceOf[ADTType]
    val state = quotientManager.state.get
    if (state.built.getOrElse(adt, Seq.empty).exists(v => v._2 == value && v._3 == value &&
        (v._1 == blocker || blockerPath(blocker).contains(v._1)))) Seq.empty
    else Rule.Unfold(QuotientOwnTemplate(adt), blocker, Seq(Left(value)), None).clauses
  }

  /** The read `rep` of the representative of `value`. */
  private[unrolling] case class QuotientReading(tpe: ADTType, value: Encoded, rep: Encoded)

  // the clauses of the read `rep` of `value`, which is built from the representation `r`
  private def readBuilt(blocker: Encoded, read: QuotientReading, r: Encoded): Clauses =
    Rule.Unfold(QuotientReadTemplate(read.tpe, true), blocker, Seq(Left(read.value), Left(read.rep), Left(r)), None).clauses

  // The term of a built value is only met where the value is built, or in what unfolds from
  // there (the body of a call on it, and so on), so the blocker of the construction holds
  private def builtFrom(tpe: ADTType, value: Encoded): Option[Encoded] = {
    val state = quotientManager.state.get
    state.built.getOrElse(tpe, Seq.empty).find(_._3 == value).map(_._2)
      .orElse(state.same.get(value).flatMap(builtFrom(tpe, _)))
  }

  // the branches of a term of a value that is built under conditions, with their representations
  private def branchesOf(value: Encoded): Seq[(Encoded, Encoded, Boolean)] = {
    val state = quotientManager.state.get
    state.branches.getOrElse(value, state.same.get(value).map(branchesOf).getOrElse(Seq.empty))
  }

  /** Records that `abs` is a term of a value of the quotient type `tpe` that is built from `rep`
    * where `blocker` holds. */
  def registerQuotientBranch(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded, total: Boolean): Clauses = {
    quotientManager.state.update(s => s.copy(branches =
      s.branches.updated(abs, s.branches.getOrElse(abs, Seq.empty) :+ (blocker, rep, total))))
    Seq.empty
  }

  /** Records that the selections of the `fields` of `container`, a construction of the datatype
    * `tpe` that is no quotient, are terms of the values of quotients that it is built with. */
  def registerQuotientHeld(tpe: Type, container: Encoded, fields: Seq[(Identifier, Encoded)]): Clauses = {
    val v = Variable.fresh("v", tpe)
    for ((id, value) <- fields) {
      val field = mkEncoder(OrderedMap(v -> container))(ADTSelector(v, id))
      if (field != value) quotientManager.state.update(s => s.copy(same = s.same.updated(field, value)))
    }
    Seq.empty
  }

  /** Records the fields of the representation `rep` that are values of quotients. */
  def registerQuotientFields(blocker: Encoded, tpe: Type, rep: Encoded, fields: Seq[(Identifier, Encoded)]): Clauses = {
    quotientManager.state.update(s => s.copy(fields = s.fields.updated(rep, fields)))
    // The values that a representation of another quotient holds, such as the elements of an
    // encoded set, are related to the values of their type at once: the equivalence of the
    // quotient that holds them compares them with terms that only unfolding reaches. The
    // operands that a value of the same quotient is built from are read, and not compared.
    val adt = tpe.asInstanceOf[ADTType]
    val fieldTypes = adt.getSort.constructors.flatMap(_.fields).map(vd => vd.id -> vd.getType).toOrderedMap
    registerQuotientHolds(fields.collect { case (id, value) if fieldTypes.get(id).exists(_ != adt) => value })
  }

  /** The clauses that relate at once the values `held`, which a representation of another
    * quotient holds, to the values of their types. */
  def registerQuotientHolds(held: Seq[Encoded]): Clauses = {
    quotientManager.state.update(s => s.copy(held = s.held ++ held))
    for {
      value <- held
      (_, _, pair) <- quotientManager.state.get.waiting if pair.abs1 == value || pair.abs2 == value
      equal <- Seq(true, false)
      clause <- relateHalf(pair.abs1, pair.abs2, equal)
    } yield clause
  }

  /** Records that the value `value`, a call, is built from the representation `rep`, a function
    * of the arguments of the call, which the reads of the value as it is built are equal to. */
  def registerQuotientTerm(blocker: Encoded, tpe: Type, value: Encoded, rep: Encoded): Clauses = {
    val state = quotientManager.state.get
    if (state.terms.contains(value)) Seq.empty else {
      quotientManager.state.update(s => s.copy(terms = s.terms.updated(value, rep)))
      state.builtReads.getOrElse(value, Seq.empty).flatMap { case (b, r) => readTerm(b, tpe.asInstanceOf[ADTType], value, r, rep) }
    }
  }

  // the read `rep` of `value` is the representation `term` of the call that `value` is
  private def readTerm(blocker: Encoded, tpe: ADTType, value: Encoded, rep: Encoded, term: Encoded): Clauses =
    Rule.Unfold(QuotientReadTemplate(tpe, true), blocker, Seq(Left(value), Left(rep), Left(term)), None).clauses

  private def readQuotient(blocker: Encoded, read: QuotientReading): Clauses =
    readQuotient0(blocker, read) ++ {
      quotientManager.state.update(s => s.copy(builtReads =
        s.builtReads.updated(read.value, s.builtReads.getOrElse(read.value, Seq.empty) :+ (blocker, read.rep))))
      quotientManager.state.get.terms.get(read.value).toSeq.flatMap(rep => readTerm(blocker, read.tpe, read.value, read.rep, rep))
    }

  private def readQuotient0(blocker: Encoded, read: QuotientReading): Clauses = {
    val clauses = builtFrom(read.tpe, read.value) match {
      case Some(r) =>
        // the fields of the read that are values of quotients are terms of the values that the
        // representation holds there, which may be built as well
        val v = Variable.fresh("v", read.tpe)
        for ((id, value) <- quotientManager.state.get.fields.getOrElse(r, Seq.empty)) {
          val field = mkEncoder(OrderedMap(v -> read.rep))(ADTSelector(v, id))
          quotientManager.state.update(s => s.copy(same = s.same.updated(field, value)))
        }
        readBuilt(blocker, read, r)
      case None if branchesOf(read.value).nonEmpty =>
        // the value is read as the representation of the branch that holds
        val branches = branchesOf(read.value)
        val total = branches.forall(_._3)
        val state = quotientManager.state.get
        val buffer = new scala.collection.mutable.ListBuffer[Encoded]
        // a field that one branch alone has is the value it holds there
        if (total) {
          val v = Variable.fresh("v", read.tpe)
          val fields = branches.flatMap(b => state.fields.getOrElse(b._2, Seq.empty))
          for ((id, value) <- fields if fields.count(_._1 == id) == 1) {
            val field = mkEncoder(OrderedMap(v -> read.rep))(ADTSelector(v, id))
            quotientManager.state.update(s => s.copy(same = s.same.updated(field, value)))
          }
        }
        for ((b, r, _) <- branches) {
          val (guard, guardClauses) = encodeBlockers(OrderedSet(blocker, b))
          buffer ++= guardClauses
          buffer ++= readBuilt(guard, read, r)
        }
        if (!total) {
          val other = encodeSymbol(Variable.fresh("b", BooleanType(), true))
          buffer ++= Rule.Define(None, other, mkAnd((blocker +: branches.map(b => mkNot(b._1)))*)).clauses
          buffer ++= Rule.Unfold(QuotientReadTemplate(read.tpe, false), other, Seq(Left(read.value), Left(read.rep)), None).clauses
        }
        buffer.toSeq
      case None =>
        Rule.Unfold(QuotientReadTemplate(read.tpe, false), blocker, Seq(Left(read.value), Left(read.rep)), None).clauses
    }

    reporter.debug("Reading the quotient value " + asString(read.value) + " (" + clauses.size + ")")
    for (cl <- clauses) {
      reporter.debug("  . " + cl)
    }

    clauses
  }

  /** The template of one half of what relates two values `a1` and `a2` of the quotient type `tpe`:
    * `a1 == a2 ==> eqv(a1.rep, a2.rep)` if `equal`, and `a1 != a2 ==> !eqv(a1.rep, a2.rep)`
    * otherwise, where the values are read as they are built. Each half
    * says the equivalence at a known polarity, so an equivalence that quantifies is encoded by its
    * body, whose quantifiers are instantiated in the first half and skolemized in the second. */
  class QuotientHalfTemplate private(val tpe: ADTType, val equal: Boolean, val contents: TemplateContents) extends Template

  object QuotientHalfTemplate {
    def apply(tpe: ADTType, equal: Boolean): QuotientHalfTemplate = quotientCaches.halves.getOrElse(tpe -> equal, {
      val eqv = tpe.getSort.definition.quotient.get

      val args @ Seq(a1, a2) = Seq("a1", "a2").map(s => Variable.fresh(s, tpe))
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)

      val rep = tpe.getSort.definition.representation.id
      val call = FunctionInvocation(eqv.id, tpe.tps, Seq(a1, a2).map(ADTSelector(_, rep)))
      val equivalent = equivalenceOf(eqv.id, tpe.tps, call.args)
      val body =
        if (equal) IfExpr(Equals(a1, a2), equivalent, BooleanLiteral(true))
        else IfExpr(Equals(a1, a2), BooleanLiteral(true), Not(equivalent))
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)
      relatingQuotients = true
      val tmplClauses = try mkClauses0(pathVar, body, bindings, polarity = Some(true)) finally relatingQuotients = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientHalfTemplate(tpe, equal, contents)
      quotientCaches.halves(tpe -> equal) = res
      res
    })
  }

  /** The template of the instance of the equivalence of the quotient type `tpe` at the points
    * `xs`, where the equivalence quantifies, `eqv(r1, r2) = forall xs. p(r1, r2, xs)`:
    * `a1 == a2 ==> p(a1.rep, a2.rep, xs)`, where the values are read as they are built. It is
    * what the first half of the relation of two values says at `xs`, which a model that makes the
    * values equal and falsifies `p` there is refuted by: the quantifier is instantiated where the
    * model needs it, and not wherever its matchers are met. */
  class QuotientPointTemplate private(val tpe: ADTType, val points: Seq[ValDef], val contents: TemplateContents) extends Template

  object QuotientPointTemplate {
    def apply(tpe: ADTType): Option[QuotientPointTemplate] = quotientCaches.points.getOrElseUpdate(tpe, {
      val eqv = tpe.getSort.definition.quotient.get
      quantifiedEquivalence(tpe).map { case (params, vds, prop) =>
        val args @ Seq(a1, a2) = Seq("a1", "a2").map(s => Variable.fresh(s, tpe))
        val xs = vds.map(vd => Variable.fresh(vd.id.name, vd.getType))
        val argsT = (args ++ xs).map(encodeSymbol)

        val pathVar = Variable.fresh("b", BooleanType(), true)
        val pathVarT = encodeSymbol(pathVar)

        val rep = tpe.getSort.definition.representation.id
        val at = exprOps.freshenLocals(exprOps.replaceFromSymbols(
          (params zip Seq(a1, a2).map(ADTSelector(_, rep))).toOrderedMap ++ (vds zip xs).toOrderedMap, prop))
        val body = IfExpr(Equals(a1, a2), at, BooleanLiteral(true))
        val bindings = ((args ++ xs) zip argsT).toOrderedMap + (pathVar -> pathVarT)
        relatingQuotients = true
        val tmplClauses = try mkClauses0(pathVar, body, bindings, polarity = Some(true)) finally relatingQuotients = false

        val (contents, _) = Template.contents(
          pathVar -> pathVarT, (args ++ xs) zip argsT, tmplClauses,
          source = Some((None, body))
        )
        new QuotientPointTemplate(tpe, xs.map(_.toVal), contents)
      }
    })
  }

  /** The parameters, the quantified variables and the body of the equivalence of the quotient
    * type `tpe`, if it quantifies at its top: `eqv(r1, r2) = forall xs. p(r1, r2, xs)`. */
  private def quantifiedEquivalence(tpe: ADTType): Option[(Seq[ValDef], Seq[ValDef], Expr)] =
    quantifiedBody(tpe.getSort.definition.quotient.get.id, tpe.tps)

  /** The values of the model of the representations that the values of `pair` are built from. */
  private def modelRepresentations(pair: QuotientPair, value: (Encoded, Type) => Option[Expr]): Option[(Expr, Expr)] = {
    val rep = pair.tpe.getSort.definition.representation.id
    def of(abs: Encoded): Option[Expr] =
      builtFrom(pair.tpe, abs).orElse(if (branchesOf(abs).isEmpty) Some(abs) else None).flatMap(value(_, pair.tpe)).collect {
        case ADT(_, _, Seq(field)) => field
      }
    for (r1 <- of(pair.abs1); r2 <- of(pair.abs2)) yield (r1, r2)
  }

  /** Points at which the model, whose values `value` gives, makes the values of `pair` equal
    * though their representations are not equivalent there: values of the types of the quantified
    * variables of the equivalence that the representations hold, at which `evaluated` says that
    * the body of the equivalence is false. None if the equivalence doesn't quantify, or if the
    * model doesn't say; Some(None) if the body holds at every such point. */
  private def violatedAt(pair: QuotientPair, value: (Encoded, Type) => Option[Expr],
                         evaluated: Expr => Option[Boolean]): Option[Option[Seq[Expr]]] = for {
    (params, vds, prop) <- quantifiedEquivalence(pair.tpe)
    _ <- QuotientPointTemplate(pair.tpe)
    (r1, r2) <- modelRepresentations(pair, value)
  } yield {
    def values(tpe: Type): Seq[Expr] = (exprOps.collect[Expr] { e =>
      if (exprOps.variablesOf(e).isEmpty && e.getType == tpe) OrderedSet(e) else OrderedSet.empty
    } (Tuple(Seq(r1, r2)))).toSeq.distinct
    val candidates = vds.foldLeft(Seq(Seq.empty[Expr])) { (acc, vd) =>
      for (xs <- acc; v <- values(vd.getType)) yield xs :+ v
    }.take(64)
    candidates.find { xs =>
      evaluated(exprOps.replaceFromSymbols((params zip Seq(r1, r2)).toOrderedMap ++ (vds zip xs).toOrderedMap, prop)) == Some(false)
    }
  }

  /** The instance of the equivalence of the values of `pair` at `xs` under `blocker`, unless it was
    * instantiated already. */
  private def pointInstance(blocker: Encoded, pair: QuotientPair, xs: Seq[Expr]): Option[Clauses] = {
    val state = quotientManager.state.get
    if (state.instantiated(pair -> xs)) None else QuotientPointTemplate(pair.tpe).flatMap { template =>
      scala.util.Try(xs.map(x => mkEncoder(OrderedMap.empty)(x))).toOption.map { encoded =>
        quotientManager.state.update(s => s.copy(instantiated = s.instantiated + (pair -> xs)))
        Rule.Unfold(template, blocker, (Seq(pair.abs1, pair.abs2) ++ encoded).map(Left(_)), None).clauses
      }
    }
  }

  /** The instance of the equivalence of the values of `pair` at the terms `ts` under `blocker`,
    * unless it was instantiated already. */
  private def pointInstanceAt(blocker: Encoded, pair: QuotientPair, ts: Seq[Encoded]): Option[Clauses] = {
    val state = quotientManager.state.get
    if (state.instantiatedAt(pair -> ts)) None else QuotientPointTemplate(pair.tpe).map { template =>
      quotientManager.state.update(s => s.copy(instantiatedAt = s.instantiatedAt + (pair -> ts)))
      Rule.Unfold(template, blocker, (Seq(pair.abs1, pair.abs2) ++ ts).map(Left(_)), None).clauses
    }
  }

  private val structural: MutableMap[Type, Boolean] = MutableOrderedMap.empty

  /** Whether equal values of type `tpe` have the same structure in the underlying solver. */
  private def structuralValues(tpe: Type): Boolean = structural.getOrElseUpdate(tpe, {
    var seen: Set[Type] = OrderedSet.empty
    def rec(tpe: Type): Boolean = seen(tpe) || { seen += tpe; tpe match {
      case _: SetType | _: BagType | _: MapType | _: FunctionType | _: TypeParameter => false
      case adt: ADTType => adt.getSort.constructors.forall(_.fields.forall(vd => rec(vd.getType)))
      case NAryType(tps, _) => tps.forall(rec)
    }}
    rec(tpe)
  })

  /** Whether pairs of values wait for a model to relate them (see [[modelQuotients]]). */
  protected def hasWaitingQuotients: Boolean = quotientManager.state.get.waiting.nonEmpty

  /** The clauses that relate the pairs of values that a model defines and doesn't relate yet,
    * where `holds` tells whether the model satisfies a literal, if it says.
    *
    * The values of a quotient are not related to each other as they are registered: the solver
    * is free to make them equal or distinct, which only makes it harder to refute the clauses.
    * A model must respect the equivalence, however, so each of its pairs gets the half of its
    * relation that the model depends on: equal values must be equivalent, and distinct ones must
    * not be. The other half follows if a later model makes the other choice. This keeps the
    * equivalence away from the pairs that no model reaches, and says it at a known polarity. */
  protected def modelQuotients(holds: Encoded => Option[Boolean], value: (Encoded, Type) => Option[Expr],
                               equivalent: (ADTType, Expr, Expr) => Option[Boolean] = (_, _, _) => None,
                               evaluated: Expr => Option[Boolean] = _ => None): Clauses = {
    val cache = MutableOrderedMap.empty[Encoded, Option[Boolean]]
    def cached(e: Encoded): Option[Boolean] = cache.getOrElseUpdate(e, holds(e))

    // The values of the model are compared as the underlying solver compares them, which is by
    // structure, and not with the equivalence as the evaluator would. Values that hold
    // collections or functions have several structures, so the model doesn't say.
    val values = MutableOrderedMap.empty[Encoded, Option[Expr]]
    def valueOf(tpe: ADTType, abs: Encoded): Option[Expr] = values.getOrElseUpdate(abs, value(abs, tpe))
    def same(pair: QuotientPair): Option[Boolean] = if (!structuralValues(pair.tpe)) None else for {
      v1 <- valueOf(pair.tpe, pair.abs1)
      v2 <- valueOf(pair.tpe, pair.abs2)
    } yield v1 == v2

    // the value of the representation that a value is built from, or of its representative
    val representations = MutableOrderedMap.empty[Encoded, Option[Expr]]
    def representationValue(tpe: ADTType, abs: Encoded): Option[Expr] = representations.getOrElseUpdate(abs,
      builtFrom(tpe, abs) match {
        case Some(rep) => value(rep, tpe)
        case None => if (branchesOf(abs).isEmpty) value(abs, tpe) else None
      })

    // Whether the underlying solver's model makes the two values equal, as it compares them. The
    // models that the evaluator evaluates compare them with the equivalence instead, so that values
    // that are equal without having the same structure may be distinct for the solver.
    def modelEqual(pair: QuotientPair): Option[Boolean] =
      value(mkEquals(pair.abs1, pair.abs2), BooleanType()).collect {
        case BooleanLiteral(false) => false
        case BooleanLiteral(true) if valueOf(pair.tpe, pair.abs1).exists(valueOf(pair.tpe, pair.abs2).contains) => true
      }

    val clauses = new scala.collection.mutable.ListBuffer[Encoded]
    for ((b1, b2, pair) <- quotientManager.state.get.waiting
         if cached(b1) != Some(false) && cached(b2) != Some(false)) {
      val related = quotientManager.state.get.halves
      val compared = quotientManager.state.get.compared
      // Where the values don't say (of a type parameter), the model's equality of the two does:
      // otherwise the half of equal values would be instantiated at a new point in each round,
      // where the model keeps them distinct and the element type has no bound.
      val needed = same(pair).orElse(modelEqual(pair)).map(Seq(_)).getOrElse(Seq(true, false)).filterNot(equal => related(pair -> equal) ||
        compared.getOrElse(pair -> equal, Seq.empty).exists(b => cached(b) == Some(true)) ||
        // a half that the model satisfies, as the evaluation of the equivalence of the
        // representations tells, has nothing to add to it
        (!inlinedEquality(pair.tpe.getSort.definition.quotient.get.id) && (for {
          r1 <- representationValue(pair.tpe, pair.abs1)
          r2 <- representationValue(pair.tpe, pair.abs2)
          eqv <- equivalent(pair.tpe, r1, r2)
        } yield eqv == equal).getOrElse(false)))

      if (needed.nonEmpty) {
        val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(b1, b2))
        clauses ++= blockerClauses
        for (equal <- needed) {
          // Where the equivalence quantifies, equal values are told that their representations
          // are equivalent at a point where the model says they aren't, if there is one, rather
          // than everywhere (see [[QuotientPointTemplate]])
          val points = if (!equal) None else violatedAt(pair, value, evaluated)
          points match {
            case Some(None) =>
            case Some(Some(xs)) if pointInstance(pairBlocker, pair, xs).map(cls => clauses ++= cls).isDefined =>
            case _ =>
              clauses ++= Rule.Unfold(QuotientHalfTemplate(pair.tpe, equal), pairBlocker,
                Seq(Left(pair.abs1), Left(pair.abs2)), None).clauses
              quotientManager.state.update(s => s.copy(halves = s.halves + (pair -> equal)))
          }
        }
        val done = quotientManager.state.get.halves
        if (done(pair -> true) && done(pair -> false))
          quotientManager.state.update(s => s.copy(waiting = s.waiting.filterNot(_._3 == pair)))
      }
    }

    if (clauses.nonEmpty) {
      reporter.debug("Relating the quotient values of the model (" + clauses.size + ")")
      for (cl <- clauses) {
        reporter.debug("  . " + cl)
      }
    }

    clauses.toSeq
  }

  /** The pairs of values that the model of a proof check makes equal and that aren't known to be
    * equivalent, each as a literal that says the two are distinct, with the clauses that define
    * the new literals. The model is free to make values equal for no reason, in which case the
    * query holds as well with these literals assumed, and nothing needs to be said. Otherwise the
    * equalities that the query forces must be equivalences (see [[forcedQuotients]]). The values
    * whose equivalence quantifies are instead told that it holds at the terms of the matchers where
    * the model breaks it, in the clauses, and the last result says whether there were any. */
  protected def equatedQuotients(holds: Encoded => Option[Boolean], value: (Encoded, Type) => Option[Expr],
                                 evaluated: Expr => Option[Boolean]): (Clauses, Seq[Encoded], Boolean) = {
    var pointed = false
    val cache = MutableOrderedMap.empty[Encoded, Option[Boolean]]
    def cached(e: Encoded): Option[Boolean] = cache.getOrElseUpdate(e, holds(e))
    val values = MutableOrderedMap.empty[Encoded, Option[Expr]]

    val clauses = new scala.collection.mutable.ListBuffer[Encoded]
    val literals = new scala.collection.mutable.ListBuffer[Encoded]
    for ((b1, b2, pair) <- quotientManager.state.get.waiting
         if cached(b1) != Some(false) && cached(b2) != Some(false)) {
      val state = quotientManager.state.get
      val equal = !structuralValues(pair.tpe) || (for {
        v1 <- values.getOrElseUpdate(pair.abs1, value(pair.abs1, pair.tpe))
        v2 <- values.getOrElseUpdate(pair.abs2, value(pair.abs2, pair.tpe))
      } yield v1 == v2).getOrElse(true)
      if (equal && QuotientPointTemplate(pair.tpe).isDefined && !state.halves(pair -> true) &&
          !state.compared.getOrElse(pair -> true, Seq.empty).exists(b => cached(b) == Some(true))) {
        // the model's values are no terms of the proof: the equivalence is instantiated at the
        // arguments of the matchers at whose values the model breaks it
        for {
          (params, vds, prop) <- quantifiedEquivalence(pair.tpe)
          (r1, r2) <- modelRepresentations(pair, value)
        } {
          val terms = vds.map(vd => matcherArguments(vd.getType).flatMap(t =>
            values.getOrElseUpdate(t, value(t, vd.getType)).map(t -> _)))
          val tuples = terms.foldLeft(Seq(Seq.empty[(Encoded, Expr)])) { (acc, ts) => for (a <- acc; t <- ts) yield a :+ t }
          val broken = tuples.filter { ts =>
            !quotientManager.state.get.instantiatedAt(pair -> ts.map(_._1)) &&
            evaluated(exprOps.replaceFromSymbols((params zip Seq(r1, r2)).toOrderedMap ++ (vds zip ts.map(_._2)).toOrderedMap, prop)) == Some(false)
          }.take(4)
          if (broken.nonEmpty) {
            val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(b1, b2))
            clauses ++= blockerClauses
            for (ts <- broken; cls <- pointInstanceAt(pairBlocker, pair, ts.map(_._1))) {
              clauses ++= cls
              pointed = true
            }
          }
        }
      }
      // The values whose equivalence quantifies are related at the points where the models break
      // the equivalence (see [[modelQuotients]]), and here at the terms of these points, rather
      // than everywhere: the models of the proof check are free to break it at new values in each
      // round, but not at new terms
      if (equal && !state.halves(pair -> true) && QuotientPointTemplate(pair.tpe).isEmpty &&
          !state.compared.getOrElse(pair -> true, Seq.empty).exists(b => cached(b) == Some(true))) {
        literals += state.distinct.getOrElse(pair, {
          val lit = encodeSymbol(Variable.fresh("ne", BooleanType(), true))
          clauses ++= Rule.Define(None, lit, mkNot(mkEquals(pair.abs1, pair.abs2))).clauses
          quotientManager.state.update(s => s.copy(distinct = s.distinct.updated(pair, (lit, b1, b2))))
          (lit, b1, b2)
        })._1
      }
    }
    (clauses.toSeq, literals.toSeq, pointed)
  }

  // the half of the relation of the waiting pair of `v1` and `v2`, if it is still missing
  protected def relateHalf(v1: Encoded, v2: Encoded, equal: Boolean, unlessCompared: Boolean = false): Clauses = {
    val state = quotientManager.state.get
    state.waiting.find { case (_, _, p) => (p.abs1 == v1 && p.abs2 == v2) || (p.abs1 == v2 && p.abs2 == v1) } match {
      case Some((b1, b2, pair)) if !state.halves(pair -> equal) && !(unlessCompared && state.compared.contains(pair -> equal)) =>
        val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(b1, b2))
        quotientManager.state.update(s => s.copy(halves = s.halves + (pair -> equal)))
        blockerClauses ++ Rule.Unfold(QuotientHalfTemplate(pair.tpe, equal), pairBlocker,
          Seq(Left(pair.abs1), Left(pair.abs2)), None).clauses
      case _ => Seq.empty
    }
  }

  /** The clauses that say that the values of the pairs that `literals` stand for are equivalent
    * if they are equal (see [[equatedQuotients]]). */
  protected def forcedQuotients(literals: Set[Encoded]): Clauses = {
    val clauses = new scala.collection.mutable.ListBuffer[Encoded]
    for ((pair, (lit, b1, b2)) <- quotientManager.state.get.distinct
         if literals(lit) && !quotientManager.state.get.halves(pair -> true)) {
      val (pairBlocker, blockerClauses) = encodeBlockers(OrderedSet(b1, b2))
      clauses ++= blockerClauses
      clauses ++= Rule.Unfold(QuotientHalfTemplate(pair.tpe, true), pairBlocker,
        Seq(Left(pair.abs1), Left(pair.abs2)), None).clauses
      quotientManager.state.update(s => s.copy(halves = s.halves + (pair -> true),
        merged = s.merged + (pair.abs1 -> pair.abs2) + (pair.abs2 -> pair.abs1)))
      if (quotientManager.state.get.halves(pair -> false))
        quotientManager.state.update(s => s.copy(waiting = s.waiting.filterNot(_._3 == pair)))
      // What a value is compared with is compared with the values it must be equal to: the
      // solver chains its own equalities, and not the equivalences
      for (((QuotientPair(_, x, y), equal), _) <- quotientManager.state.get.compared.toSeq;
           (v, other) <- Seq(pair.abs1 -> pair.abs2, pair.abs2 -> pair.abs1) if x == v && y != other) {
        clauses ++= relateHalf(other, y, equal)
      }
    }
    if (clauses.nonEmpty) reporter.debug("Relating the quotient values that must be equal (" + clauses.size + ")")
    clauses.toSeq
  }

  /** Two values `abs1` and `abs2` of the quotient type `tpe`. */
  private[unrolling] case class QuotientPair(tpe: ADTType, abs1: Encoded, abs2: Encoded)

  private def relate(blocker: Encoded, pair: QuotientPair): Clauses =
    Rule.Unfold(QuotientPairTemplate(pair.tpe), blocker, Seq(Left(pair.abs1), Left(pair.abs2)), None).clauses

  /** Records that the clauses under `blocker` say what the equality of `v1` and `v2` means, at
    * the polarity `pol` if it has one. */
  def registerQuotientComparison(blocker: Encoded, tpe: Type, v1: Encoded, v2: Encoded, pol: Option[Boolean]): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    val keys = for {
      pair <- Seq(QuotientPair(adt, v1, v2), QuotientPair(adt, v2, v1))
      equal <- pol.map(Seq(_)).getOrElse(Seq(true, false))
    } yield pair -> equal
    quotientManager.state.update(s => s.copy(compared = keys.foldLeft(s.compared) {
      (acc, key) => acc.updated(key, acc.getOrElse(key, Seq.empty) :+ blocker)
    }))
    // the values that these must be equal to are compared as well (see [[forcedQuotients]])
    val merged = quotientManager.state.get.merged
    (for {
      (v, w) <- Seq(v1 -> v2, v2 -> v1)
      (x, other) <- merged.toSeq if x == v && other != w
      equal <- pol.map(Seq(_)).getOrElse(Seq(true, false))
      clause <- relateHalf(other, w, equal)
    } yield clause)
  }

  /** The clauses that relate the value `abs`, the application of the free function of the
    * quotient type `tpe` to `rep` under `blocker`, to the values of its type registered so far. */
  def registerQuotientValue(blocker: Encoded, tpe: Type, rep: Encoded, abs: Encoded, built: Boolean): Clauses = {
    val adt = tpe.asInstanceOf[ADTType]
    // a field of a representation that is read as the built value it holds is no other value
    if (quotientManager.state.get.same.get(abs).exists(v => builtFrom(adt, v).isDefined || branchesOf(v).nonEmpty)) return Seq.empty
    if (built) quotientManager.state.update(s => s.copy(built =
      s.built.updated(adt, s.built.getOrElse(adt, Seq.empty) :+ (blocker, rep, abs))))
    val value = (blocker, rep, abs)
    val state = quotientManager.state.get
    val known = state.values.getOrElse(adt, Seq.empty)
    val aliases = state.aliases.getOrElse(adt, Seq.empty)
    // whether the value `v` is registered wherever `blocker` holds
    def covers(v: (Encoded, Encoded, Encoded)): Boolean = v._1 == blocker || blockerPath(blocker).contains(v._1)
    if ((known ++ aliases).exists(v => v._2 == rep && v._3 == abs && covers(v))) Seq.empty else {
      val clauses = new scala.collection.mutable.ListBuffer[Encoded]

      known.find(v => v._3 == abs && covers(v)) match {
        case Some(v) =>
          // Another representation of a registered value, which is already related to the others
          quotientManager.state.update(s => s.copy(aliases = s.aliases.updated(adt, aliases :+ value)))
        case None =>
          quotientManager.state.update(s => s.copy(values = s.values.updated(adt, known :+ value)))
          // The value is equal to itself, so its representation is equivalent to itself: a proof
          // that two representations are equivalent often rests on what this unfolds to
          // (an equivalence that quantifies holds of a value and itself at once)
          if (!quantifyingEquivalence(adt.getSort.definition.quotient.get.id)) clauses ++= relate(blocker, QuotientPair(adt, abs, abs))
          // the other values are related once a model needs it (see [[modelQuotients]])
          quotientManager.state.update(s => s.copy(waiting =
            s.waiting ++ known.map(v => (blocker, v._1, QuotientPair(adt, abs, v._3)))))
          // except for the values that a representation of another quotient holds
          val held = quotientManager.state.get.held
          for (v <- known if held(abs) || held(v._3); equal <- Seq(true, false))
            clauses ++= relateHalf(abs, v._3, equal)
      }

      reporter.debug("Relating the quotient value " + asString(abs) + " (" + clauses.size + ")")
      for (cl <- clauses) {
        reporter.debug("  . " + cl)
      }

      clauses.toSeq
    }
  }

  /** The template that ties the representative `z` of the class of a built value `a` of the
    * quotient type `tpe` to the representation `r` that `a` is built from:
    * `z == a && (z == r || eqv(z.rep, a.rep))`, where `z` is read as it is and `a` as its representation.
    * The representative that is the representation itself needs no unfolding of the equivalence. */
  class QuotientTieTemplate private(val tpe: ADTType, val contents: TemplateContents) extends Template

  object QuotientTieTemplate {
    def apply(tpe: ADTType): QuotientTieTemplate = quotientCaches.ties.getOrElse(tpe, {
      val eqv = tpe.getSort.definition.quotient.get

      val args @ Seq(z, a, r) = Seq("z", "a", "r").map(s => Variable.fresh(s, tpe))
      val argsT = args.map(encodeSymbol)

      val pathVar = Variable.fresh("b", BooleanType(), true)
      val pathVarT = encodeSymbol(pathVar)

      val rep = tpe.getSort.definition.representation.id
      val call = FunctionInvocation(eqv.id, tpe.tps, Seq(z, a).map(ADTSelector(_, rep)))
      val equivalent = equivalenceOf(eqv.id, tpe.tps, call.args)
      val body = And(Equals(z, a), IfExpr(Equals(z, r), BooleanLiteral(true), equivalent))
      val bindings = (args zip argsT).toOrderedMap + (pathVar -> pathVarT)
      plainQuotientEqualities = true
      val tmplClauses = try mkClauses0(pathVar, body, bindings, polarity = Some(true)) finally plainQuotientEqualities = false

      val (contents, _) = Template.contents(
        pathVar -> pathVarT, args zip argsT, tmplClauses,
        source = Some((None, body))
      )

      val res = new QuotientTieTemplate(tpe, contents)
      quotientCaches.ties(tpe) = res
      res
    })
  }

  /** The clauses that tie the representatives of the built values that a model defines to the
    * representations these values are built from, where `holds` tells whether the model
    * satisfies a literal, if it says.
    *
    * The underlying solver gives a built value as the representative of its class, a value of
    * the datatype that the clauses of [[QuotientTemplates]] only compare with the other values of
    * its type. Nothing there makes it equivalent to the representation that the value is built
    * from, which refutations don't need: such a representative exists. A model shows it,
    * however, and the evaluator reads it, so the representatives of the built values of a model
    * are said to be equivalent to their representations before the model is trusted. The
    * representative is a fresh term that is equal to the value and that is read as it is. */
  protected def modelTies(holds: Encoded => Option[Boolean], only: Set[Encoded]): Clauses = {
    val state = quotientManager.state.get
    val untied = state.built.toSeq.flatMap { case (tpe, values) =>
      values.collect { case (blocker, rep, abs) if rep != abs && only(abs) && !state.tied(abs) && holds(blocker) != Some(false) => (blocker, tpe, rep, abs) }
    }

    val clauses = untied.flatMap { case (blocker, tpe, rep, abs) =>
      val z = encodeSymbol(Variable.fresh("rep", tpe, true))
      quotientManager.state.update(s => s.copy(
        built = s.built.updated(tpe, s.built.getOrElse(tpe, Seq.empty) :+ (blocker, z, z)),
        tied = s.tied + abs))
      Rule.Unfold(QuotientTieTemplate(tpe), blocker, Seq(Left(z), Left(abs), Left(rep)), None).clauses
    }

    if (clauses.nonEmpty) {
      reporter.debug("Tying the representatives of the model (" + clauses.size + ")")
      for (cl <- clauses) {
        reporter.debug("  . " + cl)
      }
    }

    clauses
  }

  /** The built values that the model defines and whose representatives aren't tied, each with a
    * literal that says that the representative is the representation that the value is built
    * from, and the clauses that define the new literals. A model that these literals hold in
    * needs no other tie, and the equivalence stays folded (see [[modelTies]]).
    *
    * The representative of a class only has to be tied to one of its members, as the members of a
    * class of a model are equivalent (see [[modelQuotients]]): to a free value, which is its own
    * representative, or to a built value that is tied already (`assumed` are the values whose
    * literals are) or else that is built from the representative in the model. */
  protected def untiedQuotients(holds: Encoded => Option[Boolean], value: (Encoded, Type) => Option[Expr],
                                assumed: Encoded => Boolean, evaluable: Boolean): (Clauses, Seq[(Encoded, Encoded)]) = {
    val clauses = new scala.collection.mutable.ListBuffer[Encoded]

    // The values without another member of their class that ties it. Only where the equivalence is
    // evaluated on the members of each class, and not at some points.
    def needed(tpe: ADTType, values: Seq[(Encoded, Encoded, Encoded)]): Seq[(Encoded, Encoded, Encoded)] = {
      def own(v: (Encoded, Encoded, Encoded)) = v._2 == v._3 || quotientManager.state.get.tied(v._3) || assumed(v._3)
      if (!evaluable || !structuralValues(tpe)) values
      else {
        val classes = values.filter(v => holds(v._1) != Some(false)).map(v => value(v._3, tpe) -> v)
        val tied = classes.collect { case (Some(cls), v) if own(v) => cls }.toOrderedSet
        // those that are built from the representative in the model come first
        val (direct, others) = classes.collect { case (Some(cls), v) if !tied(cls) => cls -> v }
          .partition { case (cls, v) => value(v._2, tpe) == Some(cls) }
        classes.collect { case (None, v) => v } ++ (direct ++ others).distinctBy(_._1).map(_._2)
      }
    }

    val untied = for {
      (tpe, values) <- quotientManager.state.get.built.toSeq
      // an equivalence that quantifies is not evaluated on the values of a model
      if evaluable != inlinedEquality(tpe.getSort.definition.quotient.get.id)
      (blocker, rep, abs) <- needed(tpe, values)
      if rep != abs && !quotientManager.state.get.tied(abs) && holds(blocker) != Some(false)
    } yield abs -> quotientManager.state.get.direct.getOrElse(abs -> rep, {
      val lit = encodeSymbol(Variable.fresh("tie", BooleanType(), true))
      clauses ++= Rule.Hypothesis(lit, blocker, mkEquals(abs, rep)).clauses
      quotientManager.state.update(s => s.copy(direct = s.direct.updated(abs -> rep, lit)))
      lit
    })
    (clauses.toSeq, untied)
  }

  /** The state of [[quotientManager]], which push saves and pop restores as a whole.
    *
    * @param values the values of each quotient type, with their blockers and representations, in the
    *               order in which they were registered
    * @param aliases the other representations of these values, which are related to them only
    * @param built the terms of the values that are built, with the representations they are built from
    * @param reads the reads of the values that aren't known to be built, which are defined with
    *              their blocker
    * @param waiting the pairs of values that aren't fully related yet, with the blockers of both
    * @param halves the halves of the relations of the pairs that were instantiated */
  private[unrolling] case class QuotientState(
    values: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    aliases: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    built: Map[ADTType, Seq[(Encoded, Encoded, Encoded)]],
    reads: Pending[Encoded, QuotientReading],
    waiting: Seq[(Encoded, Encoded, QuotientPair)] = Seq.empty,
    halves: Set[(QuotientPair, Boolean)] = OrderedSet.empty,
    compared: Map[(QuotientPair, Boolean), Seq[Encoded]] = OrderedMap.empty,
    distinct: Map[QuotientPair, (Encoded, Encoded, Encoded)] = OrderedMap.empty,
    fields: Map[Encoded, Seq[(Identifier, Encoded)]] = OrderedMap.empty,
    same: Map[Encoded, Encoded] = OrderedMap.empty,
    held: Set[Encoded] = OrderedSet.empty,
    merged: Set[(Encoded, Encoded)] = OrderedSet.empty,
    branches: Map[Encoded, Seq[(Encoded, Encoded, Boolean)]] = OrderedMap.empty,
    direct: Map[(Encoded, Encoded), Encoded] = OrderedMap.empty,
    terms: Map[Encoded, Encoded] = OrderedMap.empty,
    builtReads: Map[Encoded, Seq[(Encoded, Encoded)]] = OrderedMap.empty,
    tied: Set[Encoded] = OrderedSet.empty,
    instantiated: Set[(QuotientPair, Seq[Expr])] = OrderedSet.empty,
    instantiatedAt: Set[(QuotientPair, Seq[Encoded])] = OrderedSet.empty)

  private[unrolling] object quotientManager extends Manager {
    private[QuotientTemplates] val state = new Snapshots(
      QuotientState(OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, Pending.empty))
    private val negations: MutableMap[Encoded, Encoded] = MutableOrderedMap.empty

    val incrementals: Seq[IncrementalState] = Seq(state)

    def unrollGeneration: Option[Int] = state.get.reads.generation

    // a read that isn't defined yet has any value
    def satisfactionAssumptions: Seq[Encoded] =
      state.get.reads.keys.toSeq.map(b => negations.getOrElseUpdate(b, mkNot(b)))
    def refutationAssumptions: Seq[Encoded] = Seq.empty

    def promoteBlocker(b: Encoded): Boolean = state.get.reads.promote(b) match {
      case Some(reads) =>
        state.update(_.copy(reads = reads))
        true
      case None =>
        false
    }

    // after the calls of the generation are unfolded (see [[registerQuotientRead]])
    def unroll(focus: Set[Encoded]): Clauses = if (state.get.reads.isEmpty) Seq.empty else {
      val (due, rest) = state.get.reads.dequeue(focus, identity)
      state.update(_.copy(reads = rest))
      (for ((blocker, _, reads) <- due; read <- reads) yield readQuotient(blocker, read)).flatten
    }
  }
}
