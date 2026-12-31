/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package certificates

import java.nio.file.{Files, Paths}

/** Checks the certificates that Inox prints for its unsat answers (see `certificates/README.md`),
  * from their text alone: it shares no code with the solver.
  *
  * Given the templates, it checks that the rules account for the script that the proof refutes:
  *  - each rule is an instance of its kind, whose clauses, built from its arguments, are the
  *    asserts that it names. For a rule that instantiates a template, they are clauses of the
  *    template under the values of its symbols;
  *  - every assert of the script is a clause that a rule names, or an assumption;
  *  - each fresh symbol is introduced once: those that a `Define`, `Hypothesis`, `Root` or
  *    `Outside` rule introduces, the lambda whose body a template is, which only that template defines, and the
  *    symbol that the instance of an expression `(= p e)` defines, where `p` is a parameter;
  *  - an assumption that an open conjunction or disjunction is complete is a literal;
  *  - the assumptions of the CPC proof are asserts of the script.
  *
  * It doesn't check the CPC proof, which Ethos does (see `check.sh`), nor that the templates are
  * those of the query and of its functions. */
object Checker {

  sealed trait SExpr
  final case class Atom(text: String) extends SExpr { override def toString: String = text }
  final case class SList(items: List[SExpr]) extends SExpr { override def toString: String = items.mkString("(", " ", ")") }

  final class Failure(msg: String) extends Exception(msg)
  private[certificates] def fail(msg: String): Nothing = throw new Failure(msg)

  /** The version of the certificates that the checker checks. */
  val Version = "9"

  /** The s-expressions of `text`, whose atoms keep their text. */
  def parse(text: String): List[SExpr] = {
    var stack = List(List.newBuilder[SExpr])
    var i = 0
    val n = text.length
    def closing(end: Char): Int = {
      val j = text.indexOf(end, i + 1)
      if (j < 0) fail(s"unterminated $end at $i") else j + 1
    }
    while (i < n) text(i) match {
      case c if c.isWhitespace => i += 1
      case ';' => i = { val j = text.indexOf('\n', i); if (j < 0) n else j + 1 }
      case '(' => stack = List.newBuilder[SExpr] :: stack; i += 1
      case ')' =>
        if (stack.tail.isEmpty) fail(s"unbalanced ) at $i")
        val items = stack.head.result()
        stack = stack.tail
        stack.head += SList(items)
        i += 1
      case '|' =>
        val j = closing('|')
        stack.head += Atom(text.substring(i, j))
        i = j
      case '"' =>
        val start = i
        var j = closing('"')
        while (j < n && text(j) == '"') { i = j; j = closing('"') }
        stack.head += Atom(text.substring(start, j))
        i = j
      case _ =>
        var j = i
        while (j < n && !text(j).isWhitespace && "();|\"".indexOf(text(j)) < 0) j += 1
        stack.head += Atom(text.substring(i, j))
        i = j
    }
    if (stack.tail.nonEmpty) fail("unbalanced (")
    stack.head.result()
  }

  // Formulas

  private val True = Atom("true")
  private val False = Atom("false")

  private def app(op: String, args: SExpr*): SExpr = SList(Atom(op) :: args.toList)
  private def not(e: SExpr): SExpr = app("not", e)
  private def and(es: SExpr*): SExpr = app("and", es*)
  private def or(es: SExpr*): SExpr = app("or", es*)
  private def implies(l: SExpr, r: SExpr): SExpr = app("=>", l, r)
  private def equal(l: SExpr, r: SExpr): SExpr = app("=", l, r)

  /** A normal form of the propositional structure of `e`, which is equivalent to it: implications
    * are disjunctions, negations are on the atoms, conjunctions and disjunctions are flat, without
    * their units and repeated operands, and in the order of their text. The solver builds its
    * clauses with constructors that simplify them, which this doesn't depend on. */
  def normal(e: SExpr): SExpr = positive(e)

  private def junction(op: String, unit: Atom, zero: Atom, es: List[SExpr]): SExpr = {
    val flat = es.flatMap { case SList(Atom(`op`) :: inner) => inner; case other => List(other) }
    val operands = flat.filter(_ != unit).distinct.sortBy(_.toString)
    if (operands.contains(zero)) zero
    else operands match {
      case Nil => unit
      case List(one) => one
      case several => SList(Atom(op) :: several)
    }
  }

  private def positive(e: SExpr): SExpr = e match {
    // cvc5 prints the testers `((_ is C) e)` and `(is-C e)` as `(is C e)` in its proofs
    case SList(Atom(tester) :: args) if tester.startsWith("is-") => SList(Atom("is") :: Atom(tester.drop(3)) :: args.map(positive))
    case SList(SList(List(Atom("_"), Atom("is"), constructor)) :: args) => SList(Atom("is") :: constructor :: args.map(positive))
    // and the indexed operators `((_ f i ...) e ...)` as `(f i ... e ...)`, and the bit-vector
    // literals in binary
    case SList(SList(Atom("_") :: Atom(op) :: indices) :: args) => SList(Atom(renamed.getOrElse(op, op)) :: indices ++ args.map(positive))
    case BitVector(bits) => Atom("#b" + bits)
    // and the conversions between bit-vectors and integers by their names of SMT-LIB 2.7
    case SList(Atom(op) :: args) if renamed.contains(op) => SList(Atom(renamed(op)) :: args.map(positive))
    case SList(List(Atom("not"), a)) => negative(a)
    case SList(Atom("and") :: es) => junction("and", True, False, es.map(positive))
    case SList(Atom("or") :: es) => junction("or", False, True, es.map(positive))
    case SList(Atom("=>") :: es) if es.size >= 2 => junction("or", False, True, es.init.map(negative) :+ positive(es.last))
    case SList(items) => SList(items.map(positive))
    case other => other
  }

  private val renamed = Map("bv2nat" -> "ubv_to_int", "int2bv" -> "int_to_bv")

  /** The bits of a bit-vector literal: `#b...`, `#x...` or `(_ bvN w)`. */
  private object BitVector {
    def unapply(e: SExpr): Option[String] = e match {
      case Atom(a) if a.startsWith("#x") && a.length > 2 && a.drop(2).forall(c => Character.digit(c, 16) >= 0) =>
        Some(a.drop(2).map(c => String.format("%4s", Integer.toBinaryString(Character.digit(c, 16))).replace(' ', '0')).mkString)
      case SList(List(Atom("_"), Atom(v), Atom(w))) if v.startsWith("bv") && v.drop(2).nonEmpty &&
          v.drop(2).forall(_.isDigit) && w.nonEmpty && w.forall(_.isDigit) && w.toInt > 0 =>
        val bits = BigInt(v.drop(2)).toString(2)
        if (bits.length > w.toInt) None else Some("0" * (w.toInt - bits.length) + bits)
      case _ => None
    }
  }

  private def negative(e: SExpr): SExpr = e match {
    case True => False
    case False => True
    case SList(List(Atom("not"), a)) => positive(a)
    case SList(Atom("and") :: es) => junction("or", False, True, es.map(negative))
    case SList(Atom("or") :: es) => junction("and", True, False, es.map(negative))
    case SList(Atom("=>") :: es) if es.size >= 2 => junction("and", True, False, es.init.map(positive) :+ negative(es.last))
    case other => not(positive(other))
  }

  private val binders = Set("let", "forall", "exists", "lambda", "choose")

  /** The names that the binders in `e` bind, and all the symbols of a `match`, whose patterns
    * bind names. */
  private def bound(e: SExpr): Set[String] = e match {
    case SList(Atom("match") :: _) => symbols(e)
    case SList(List(Atom(k), SList(decls), body)) if binders(k) =>
      decls.collect { case SList(Atom(x) :: _) => x }.toSet ++ decls.flatMap(bound) ++ bound(body)
    case SList(items) => items.flatMap(bound).toSet
    case _ => Set()
  }
  /** The symbols of `e`. */
  private def symbols(e: SExpr): Set[String] = e match {
    case Atom(x) => Set(x)
    case SList(items) => items.flatMap(symbols).toSet
  }

  /** `e` with each `let` replaced by its body with the terms of its bindings for its variables,
    * as in SMT-LIB, where terms always have a value. A `let` whose body binds a name of a symbol of
    * its terms, which the substitution would capture, or one of its own variables, stays. */
  def inlined(e: SExpr): SExpr = e match {
    case SList(List(Atom("let"), SList(bindings), body)) =>
      val pairs = bindings.collect { case SList(List(Atom(x), v)) => x -> inlined(v) }
      val inner = inlined(body)
      val names = pairs.map(_._1).toSet
      if (pairs.size != bindings.size || (bound(inner) & (names ++ pairs.flatMap((_, v) => symbols(v)))).nonEmpty)
        SList(List(Atom("let"), SList(pairs.map((x, v) => SList(List(Atom(x), v)))), inner))
      else substitute(inner, pairs.map((x, v) => (Atom(x): SExpr) -> v).toMap)
    case SList(items) => SList(items.map(inlined))
    case atom => atom
  }

  private def substitute(e: SExpr, subst: Map[SExpr, SExpr]): SExpr = subst.getOrElse(e, e match {
    case SList(items) => SList(items.map(substitute(_, subst)))
    case atom => atom
  })

  // Certificates

  private def asserts(script: List[SExpr]): Vector[SExpr] =
    script.collect { case SList(List(Atom("assert"), t)) => t }.toVector

  private def index(e: SExpr, bound: Int, what: String): Int = e match {
    case Atom(text) if text.nonEmpty && text.forall(_.isDigit) && text.toInt < bound => text.toInt
    case other => fail(s"$other is not the index of an assert of $what")
  }

  /** The arguments of a rule, by name. */
  private final class Arguments(kind: String, args: List[SExpr]) {
    private val byName: Map[String, List[SExpr]] = args.map {
      case SList(Atom(name) :: terms) => name -> terms
      case other => fail(s"$other is not an argument of a $kind rule")
    }.toMap
    if (byName.size != args.size) fail(s"a $kind rule has an argument twice")

    def has(name: String): Boolean = byName.contains(name)
    def opt(name: String): Option[SExpr] = byName.get(name).map {
      case List(term) => term
      case terms => fail(s"the argument $name of a $kind rule has ${terms.size} terms")
    }
    def one(name: String): SExpr = opt(name).getOrElse(fail(s"a $kind rule has no argument $name"))
    def several(name: String, size: Int = -1): List[SExpr] = byName.get(name) match {
      case Some(terms) if size < 0 || terms.size == size => terms
      case Some(terms) => fail(s"the argument $name of a $kind rule has ${terms.size} terms")
      case None => fail(s"a $kind rule has no argument $name")
    }
    /** Checks that the rule only has the arguments `names`. */
    def only(names: String*): Unit =
      for (name <- byName.keys if !names.contains(name)) fail(s"a $kind rule has no argument $name")
  }

  /** The clauses of the rule of kind `kind` on `args`, for the rules that don't instantiate a
    * template (see `unrolling.RuleKernel` in Inox). */
  private def clauses(kind: String, args: Arguments): List[SExpr] = {
    import args._
    def guarded(guard: Option[SExpr], e: SExpr) = guard.fold(e)(implies(_, e))
    kind match {
      case "Define" =>
        only("guard", "literal", "value")
        List(guarded(opt("guard"), equal(one("literal"), one("value"))))
      case "Enables" =>
        only("blocker", "target")
        List(implies(one("blocker"), one("target")))
      case "Hypothesis" =>
        only("literal", "condition", "fact")
        List(implies(and(one("literal"), one("condition")), one("fact")))
      case "Root" =>
        only("start")
        List(one("start"))
      case "Typed" =>
        only("blocker", "typing")
        List(implies(one("blocker"), equal(one("typing"), True)))
      case "Holds" =>
        only("blocker", "quantification")
        List(implies(one("blocker"), one("quantification")))
      case "Unreachable" =>
        only("literal", "under")
        List(guarded(opt("under"), not(one("literal"))))
      case "Decreases" =>
        only("blocker", "decrease", "unless")
        List(implies(one("blocker"), opt("unless").fold(one("decrease"))(or(one("decrease"), _))))
      case "Congruence" =>
        only("premises", "result")
        List(implies(and(several("premises")*), one("result")))
      case "Witness" =>
        only("start", "differ", "failures")
        val distinguished = if (!has("failures")) one("differ") else {
          val List(err1, err2) = several("failures", 2): @unchecked
          or(not(equal(err1, err2)), and(not(err1), not(err2), one("differ")))
        }
        List(implies(one("start"), distinguished))
      case "Outside" =>
        only("start", "element", "sets", "bags")
        def mentions(e: SExpr): Boolean = e == one("element") || (e match {
          case SList(items) => items.exists(mentions)
          case _ => false
        })
        val sets = if (has("sets")) several("sets") else Nil
        val bags = if (has("bags")) several("bags") else Nil
        if (sets.isEmpty && bags.isEmpty) fail("an Outside rule has no set nor bag")
        if ((sets ++ bags).exists(mentions)) fail("a set or a bag of an Outside rule mentions its element")
        sets.map(set => implies(one("start"), not(app("set.member", one("element"), set)))) ++
          bags.map(bag => implies(one("start"), equal(app("bag.multiplicity", one("element"), bag), Atom("0"))))
      case "Dispatched" =>
        only("blocker", "rest")
        List(implies(not(one("rest")), not(one("blocker"))))
      case "DispatchFailure" =>
        only("enabler", "application", "body")
        List(implies(one("enabler"), equal(one("application"), one("body"))))
      case "SameLambda" =>
        only("start", "lambda", "representative")
        List(implies(one("start"), equal(one("lambda"), one("representative"))))
      case "LambdaEquality" =>
        only("blocker", "lambdas", "closures", "intensional")
        val List(lambda1, lambda2) = several("lambdas", 2): @unchecked
        val equals = equal(lambda1, lambda2)
        (opt("closures"), has("intensional")) match {
          case (Some(eqs), true) => List(implies(one("blocker"), equal(eqs, equals)))
          case (None, true) => List(implies(one("blocker"), not(equals)))
          case (Some(eqs), false) => List(implies(and(one("blocker"), eqs), equals))
          case (None, false) => Nil
        }
      case other => fail(s"$other is not a kind of rule")
    }
  }

  /** The clauses of the rule of kind `kind` on the arguments `args`, each a list of its name and
    * terms as a certificate prints them. */
  def ruleClauses(kind: String, args: List[SExpr]): List[SExpr] = clauses(kind, new Arguments(kind, args))

  /** What a certificate has, once checked. */
  final case class Checked(asserts: Int, rules: Int, instances: Int, assumptions: Int, cpc: List[SExpr],
                           templates: Int = 0, unexplained: List[String] = Nil, trusted: Int = 0,
                           functionTypes: String = "partial") {
    /** Whether the theorem of the certificate is over total function types (see
      * [[Simplifications.functionTypes]]). */
    def totalFunctions: Boolean = functionTypes == "total"

    /** Whether the certificate is over the program and the query that the solver was given: whether
      * the steps of all of its simplifications are given (and they then hold). */
    def original: Boolean = unexplained.isEmpty
  }

  /** Whether `step` is a trusted step of a CPC proof, which concludes what it trusts. */
  def isTrusted(step: SExpr): Boolean = step match {
    case SList(Atom("step") :: items) => items.sliding(2).exists {
      case List(Atom(":rule"), Atom("trust")) => true
      case _ => false
    }
    case _ => false
  }

  /** `certificate` without its section `(unconstrained ...)`, which lists the symbols that the
    * unrolling left open: the checker in Lean reads them in place of finding them, and this one
    * doesn't use them (see `inox.solvers.certificates`). */
  private def withoutUnconstrained(certificate: SExpr): SExpr = certificate match {
    case SList(items) => SList(items.filter {
      case SList(Atom("unconstrained") :: _) => false
      case _ => true
    })
    case other => other
  }

  /** Checks `certificate`, and fails with a [[Failure]] that says why when it doesn't hold. Its
    * proof may have trusted steps only when `trusted`: the certificate then holds only if what
    * they conclude does. */
  def check(certificate: SExpr, trusted: Boolean = false): Checked = withoutUnconstrained(certificate) match {
    case SList(List(Atom("inox-certificate"), Atom(version),
      SList(Atom("script") :: script),
      SList(Atom("templates") :: SList(Atom("script") :: templateScript) :: templateLines),
      SList(Atom("rules") :: ruleLines),
      SList(List(Atom("assumptions"), SList(Atom("query") :: query), SList(Atom("complete") :: complete))),
      SList(Atom("solver-symbols") :: solverSymbols),
      SList(Atom("source-definitions") :: sourceDefinitions),
      SList(Atom("source-symbols") :: sourceSymbols),
      SList(Atom("simplifications") :: simplifications),
      SList(Atom("input") :: input),
      // the lowering witness, which only the checker in Lean reads (see `inox.solvers.certificates`)
      SList(Atom("lowering") :: _),
      SList(Atom("cpc") :: cpc))) =>

      if (version != Version) fail(s"the certificate has version $version, and the checker checks version $Version")

      // the constraints of the input are encoded as the certificate states
      Encoders.check(input, sourceDefinitions, sourceSymbols, simplifications)

      val clauses = asserts(script)
      val templateClauses = asserts(templateScript)

      // the sources, in the syntax of the session
      val tables = new Lowering.Tables(script ++ templateScript, solverSymbols, sourceDefinitions, sourceSymbols)
      val sources: Vector[Sources.Source] = templateLines.zipWithIndex.map {
        case (SList(_ :: _ :: Sources.Source(s) :: _), n) =>
          try tables.lower(s)
          catch { case r: Lowering.Refused => fail(s"the source of template $n can't be lowered: ${r.why}") }
        case (_, n) => fail(s"template $n has no source")
      }.toVector

      // the simplifications rewrite the program and the expressions that the solver was given
      // into the source definitions and the expressions of the sources
      val unexplained = Simplifications.check(simplifications, sourceDefinitions, i => templateLines.lift(i).collect {
        case SList(_ :: _ :: Sources.Source(Sources.Expression(e, _)) :: _) => e
      })

      // the functions are those that the scripts declare, and those that templates define
      val declared = Sources.Signature(script ++ templateScript)
      val signature = declared.copy(functions = declared.functions ++ sources.collect {
        case Sources.Function(g: Atom, _, _) => g
      }, classes = solverSymbols.map(Lowering.entry).collect { case e if e.kind == "quotient-class" => e.name }.toSet,
        quotients = tables.quotients, quotientTruths = tables.quotientTruths)
      var ranks = Set.empty[(Atom, Atom)]
      var calls = Set.empty[(Atom, Set[Atom])]
      var diverges = Set.empty[Atom]
      val templates: Vector[(List[SExpr], Vector[SExpr])] = templateLines.zipWithIndex.map {
        case (SList(Atom(i) :: SList(Atom("params") :: params) :: _ :: rest), n) if i == n.toString =>
          val (indices, _) = Tags.split(rest, n)
          if (params.distinct.size != params.size) fail(s"template $n has a parameter twice")
          val source = sources(n)
          val body = indices.map(i => templateClauses(index(i, templateClauses.size, "the templates"))).toVector
          // whether the clauses are those of the template's source
          Sources.check(params, body, source, signature) match {
            case Left(why) => fail(s"template $n is not that of its source: $why")
            case Right(Sources.Ranks(rs, cs, ds)) => ranks ++= rs; calls ++= cs; diverges ++= ds
          }
          (params, body)
        case (other, n) => fail(s"$other is not template $n")
      }.toVector

      // each function has one rank, which is the rank of no other function, and one symbol holds
      // when a call diverges
      for ((f, rs) <- ranks.groupMap(_._1)(_._2) if rs.size > 1) fail(s"the function $f has the ranks ${rs.mkString(", ")}")
      for ((r, fs) <- ranks.groupMap(_._2)(_._1) if fs.size > 1) fail(s"$r is the rank of the functions ${fs.mkString(", ")}")
      for ((r, called) <- calls; f <- ranks.collectFirst { case (f, `r`) => f } if !called(f))
        fail(s"$r is the rank of $f, and of a call of ${called.mkString(" or ")}")
      if (diverges.size > 1) fail(s"the calls diverge under ${diverges.mkString(", ")}")

      // the symbol of each template that its instances introduce, if any: the lambda whose body the
      // template is, `(@ f x1 .. xn)`, which must be a symbol of the template and not a parameter,
      // as its instances define the lambda, and the parameter `p` of an expression `(= p e)` (under
      // its assumptions), such as the result of a probe, which its instance defines as `e`
      // A typing `(= p ((as typing!k S) mode x ..))`, such as that of the result of a call, may
      // instead be instantiated at `p = true`: the instance then defines nothing, and states the
      // typing, which the semantics of the certificates takes as `true` like every typing (see
      // `Lowering.Tables.isTyping`). Any other instance must give `p` a symbol that it introduces.
      def defined(e: SExpr): Option[(SExpr, Boolean)] = e match {
        case SList(List(Atom("assume"), _, body)) => defined(body)
        case SList(List(Atom("="), p: Atom, t)) => Some(p -> tables.isTyping(t))
        case _ => None
      }
      final case class Fresh(symbol: SExpr, lambda: Boolean, typing: Boolean = false)
      val freshSymbols: Vector[Option[Fresh]] = templateLines.zipWithIndex.map {
        case (SList(_ :: SList(Atom("params") :: params) :: Sources.Source(source) :: _), n) => source match {
          case Sources.Function(SList(SList(List(Atom("as"), Atom("@"), _)) :: f :: _), _, _) =>
            if (params.contains(f)) fail(s"the lambda $f whose body template $n is is one of its parameters")
            Some(Fresh(f, lambda = true))
          case Sources.Expression(e, _) => defined(e).filter((p, _) => params.contains(p)).map((p, typing) => Fresh(p, false, typing))
          case _ => None
        }
        case _ => None
      }.toVector
      // the value `e` of the expression `(= p e)` that the instances of a template define `p` as
      val definitionValue: Vector[Option[SExpr]] = templateLines.zipWithIndex.map {
        case (SList(_ :: SList(Atom("params") :: params) :: Sources.Source(Sources.Expression(e, _)) :: _), _) =>
          def value(e: SExpr): Option[SExpr] = e match {
            case SList(List(Atom("assume"), _, body)) => value(body)
            case SList(List(Atom("="), p: Atom, v)) if params.contains(p) && !Sources.mentions(v, p) => Some(v)
            case _ => None
          }
          value(e)
        case _ => None
      }.toVector

      val named = Array.fill(clauses.size)(false)
      // the symbols that the rules and the instances introduce, with what does
      val introduced = scala.collection.mutable.Map[SExpr, String]()
      def introduce(symbol: SExpr, by: String, again: Boolean = false): Unit = {
        if (!symbol.isInstanceOf[Atom] || symbol == True || symbol == Atom("false")) fail(s"$symbol, which $by introduces, is not a symbol")
        for (other <- introduced.get(symbol) if !again || other != by) fail(s"$symbol is introduced by both $other and $by")
        introduced(symbol) = by
      }
      var instances = 0

      // the values that the instances of expressions `(= p e)` define each symbol as, with the
      // blocker of each instance (none for an `Instance` rule): instances that define a symbol as
      // the same value, such as the read of the representation of a value of a quotient under
      // several blockers, define it alike, and instances under blockers that can't both hold,
      // such as the reads of a value in the branches that build it, define it in turn
      //
      // Instances also define a symbol in turn where each value is that of a term of the instance
      // (a witness) where its blocker holds, which the facts show: the reads of the representation
      // of a value of a quotient, as the construction that the body of a call builds it from, or as
      // the representation of the call, are each the value of the call where they are read.
      val definedAs = scala.collection.mutable.Map[SExpr, List[(Option[SExpr], SExpr, Set[SExpr])]]()

      // The facts that the witnesses are shown from: the clauses of the `Define` rules and of the
      // instances that define no symbol, such as the bodies of functions, and those of the
      // `Unreachable` rules, which hold however the symbols that instances define are defined. The blockers that they define as conjunctions
      // of literals are the values of these blockers.
      val blockers = scala.collection.mutable.Map[SExpr, SExpr]()
      // what holds where a blocker does: the blockers that its `Enables` rules enable, and that the
      // calls under it don't fail, as its `Unreachable` rules say
      val enabled = scala.collection.mutable.Map[SExpr, List[SExpr]]()
      // what holds everywhere: that the calls of the `Unreachable` rules under no blocker don't fail
      val always = scala.collection.mutable.Set[SExpr]()
      // the blockers that enable a blocker, which only holds where one of them does
      val enablers = scala.collection.mutable.Map[SExpr, Set[SExpr]]()
      // an equation holds where all its guards do, such as the equation of the result of a call
      // that may fail, which holds where its path does and the call doesn't fail
      val equations = scala.collection.mutable.ListBuffer[(List[SExpr], SExpr, SExpr)]()
      for (case SList(Atom(kind) :: SList(Atom("args") :: _) :: rest) <- ruleLines) {
        val (template, indices) = rest match {
          case SList(Atom("instance") :: t :: _) :: is => (Some(t), is)
          case is => (None, is)
        }
        val fact = kind == "Define" || template.exists { t =>
          val n = index(t, templates.size, "the templates")
          freshSymbols(n).isEmpty && definitionValue(n).isEmpty
        }
        if (kind == "Enables") for (i <- indices.map(index(_, clauses.size, "the script"))) clauses(i) match {
          case SList(List(Atom("=>"), b, target)) =>
            enabled(b) = target :: enabled.getOrElse(b, Nil)
            enablers(target) = enablers.getOrElse(target, Set.empty) + b
          case _ =>
        }
        if (kind == "Unreachable") for (i <- indices.map(index(_, clauses.size, "the script"))) clauses(i) match {
          case SList(List(Atom("=>"), b, literal)) => enabled(b) = literal :: enabled.getOrElse(b, Nil)
          case literal => always += literal
        }
        if (fact) for (i <- indices.map(index(_, clauses.size, "the script"))) clauses(i) match {
          case SList(List(Atom("="), b: Atom, v @ SList(Atom("and") :: _))) => blockers(b) = v
          case SList(List(Atom("="), b: Atom, v: Atom)) if kind == "Define" => blockers(b) = SList(List(Atom("and"), v))
          case SList(List(Atom("=>"), g, SList(List(Atom("=>"), u, SList(List(Atom("="), l, r)))))) =>
            equations += ((List(g, u), l, r))
          case SList(List(Atom("=>"), g, SList(List(Atom("="), l, r)))) => equations += ((List(g), l, r))
          case SList(List(Atom("="), l, r)) => equations += ((Nil, l, r))
          case _ =>
        }
      }
      // the representations of the calls of functions are the calls, as members of the classes that
      // the calls are (see `Ref.CallRepresentation` in Inox)
      val entries = solverSymbols.map(Lowering.entry)
      val functionsByRef = entries.collect { case e if e.kind == "function" => (e.descriptions, e.sort) -> e.name }.toMap
      val representations: Map[SExpr, SExpr] = entries.collect {
        case e if e.kind == "call-representation" && functionsByRef.contains((e.descriptions, e.sort)) =>
          (e.name: SExpr) -> (functionsByRef((e.descriptions, e.sort)): SExpr)
      }.toMap
      val classFunctions: Set[SExpr] = entries.collect { case e if e.kind == "quotient-class" => e.name: SExpr }.toSet
      // `e` with its classes as their representations (the class functions are the identity on
      // the classes of the session) and the representations of calls as the calls
      def normalized(e: SExpr): SExpr = e match {
        case SList(List(f, x)) if classFunctions(f) => normalized(x)
        case SList(f :: args) if representations.contains(f) => SList(representations(f) :: args.map(normalized))
        case SList(items) => SList(items.map(normalized))
        case a => a
      }
      lazy val normalEquations = equations.toList.map((gs, l, r) => (gs, normalized(l), normalized(r)))
      // the values of `implied`
      val implications = scala.collection.mutable.Map[SExpr, Set[SExpr]]()
      // the facts show that `witness` is `value` where `blocker` holds, without the facts that
      // mention `symbol`, which the instance defines
      def shows(witness: SExpr, value: SExpr, blocker: Option[SExpr], symbol: SExpr): Boolean = {
        val target = normalized(value)
        val seen = scala.collection.mutable.LinkedHashSet[SExpr](normalized(witness))
        var frontier = seen.toList
        while (frontier.nonEmpty && !seen(target) && seen.size < 256) {
          frontier = for {
            t <- frontier
            (gs, l, r) <- normalEquations
            if gs.forall(g => always(g) || blocker.exists(entails(_, g))) && !Sources.mentions(l, symbol.asInstanceOf[Atom]) &&
              !Sources.mentions(r, symbol.asInstanceOf[Atom])
            next <- (if (l == t) List(r) else Nil) ++ (if (r == t) List(l) else Nil)
            if seen.add(next)
          } yield next
        }
        seen(target)
      }
      // what holds where `b` does: the literals of the conjunctions that hold, the blockers that they
      // enable, the only blockers that enable them, and, with `several`, what holds where each of the
      // blockers that enable them does
      def closure(b: SExpr, several: Boolean): Set[SExpr] = {
        val holding = scala.collection.mutable.LinkedHashSet[SExpr](b)
        var frontier = List(b)
        while (frontier.nonEmpty) frontier = for {
          x <- frontier
          y <- (blockers.get(x) match {
            case Some(SList(Atom("and") :: xs)) => xs
            case _ => Nil
          }) ++ enabled.getOrElse(x, Nil) ++ (enablers.get(x) match {
            case Some(bs) if bs.size == 1 => bs.toList
            case Some(bs) if several => bs.map(closure(_, false)).reduce(_ intersect _).toList
            case _ => Nil
          })
          if holding.add(y)
        } yield y
        holding.toSet
      }
      def implied(b: SExpr): Set[SExpr] = implications.getOrElseUpdate(b, closure(b, true))
      // `b` entails `x`: `x` holds where `b` does, or is the conjunction of literals that do
      def entails(b: SExpr, x: SExpr, depth: Int = 0): Boolean = depth < 64 && (implied(b)(x) || (blockers.get(x) match {
        case Some(SList(Atom("and") :: xs)) => xs.forall(entails(b, _, depth + 1))
        case _ => false
      }))
      // the negated literals of the conjunction that `b` is
      def negated(b: SExpr, depth: Int = 0): List[SExpr] = if (depth >= 64) Nil else b match {
        case SList(List(Atom("not"), x)) => List(x)
        case _ => blockers.get(b) match {
          case Some(SList(Atom("and") :: bs)) => bs.flatMap(negated(_, depth + 1))
          case _ => Nil
        }
      }
      def disjoint(b1: SExpr, b2: SExpr): Boolean =
        negated(b1).exists(entails(b2, _)) || negated(b2).exists(entails(b1, _))

      for (line <- ruleLines) line match {
        case SList(Atom(kind) :: SList(Atom("args") :: args) :: rest) =>
          val arguments = new Arguments(kind, args)
          val (instance, indices) = rest match {
            case SList(List(Atom("instance"), _, SList(_))) :: _ => fail(s"an instance of a $kind rule doesn't list the values that it makes")
            case SList(List(Atom("instance"), template, SList(values), SList(Atom("made") :: made))) :: indices =>
              (Some((template, values, made)), indices)
            case indices => (None, indices)
          }
          val is = indices.map(index(_, clauses.size, "the script"))
          if (is.isEmpty) fail(s"a $kind rule names no assert")
          is.foreach(named(_) = true)

          (kind, instance) match {
            case ("Unfold" | "Instance", Some((template, values, made))) =>
              if (kind == "Unfold") arguments.only("blocker", "failure")
              else {
                arguments.only("expression", "axiom", "counterexample", "failure")
                if (Seq("expression", "axiom", "counterexample").count(arguments.has) != 1) fail("an Instance rule is of one kind")
                if (arguments.has("failure") && arguments.has("expression")) fail("the instance of an expression doesn't fail")
              }
              val (params, body) = templates(index(template, templates.size, "the templates"))
              val pairs = values.map {
                case SList(List(symbol, value)) => symbol -> value
                case other => fail(s"$other is not the value of a symbol")
              }
              if (pairs.map(_._1).distinct.size != pairs.size) fail(s"an instance gives a symbol two values")
              if (pairs.map(_._1).take(params.size) != params) fail(s"an instance doesn't give the values of its template's parameters first")
              // the template's other symbols are replaced by symbols of the instance
              for ((symbol, value) <- pairs.drop(params.size) if !symbol.isInstanceOf[Atom] || !value.isInstanceOf[Atom])
                fail(s"$symbol is replaced by $value, and they are not both symbols")
              // the values that the instance makes are values of its template's symbols
              for (m <- made if !pairs.exists(_._2 == m))
                fail(s"$m is made by an instance, and it is not the value of one of its template's symbols")
              // the counterexamples of a quantifier are values of its template's symbols
              val skolems = if (arguments.has("counterexample")) arguments.several("counterexample") else Nil
              if (arguments.has("counterexample") && skolems.isEmpty) fail("a counterexample instance doesn't give its counterexample")
              for (k <- skolems if !pairs.exists(_._2 == k))
                fail(s"$k is a counterexample of an instance, and it is not the value of one of its template's symbols")
              val subst: Map[SExpr, SExpr] = pairs.toMap
              val instantiated = body.map(substitute(_, subst)).toSet
              val normalized = instantiated.map(normal)
              for (i <- is if !instantiated(clauses(i)) && !normalized(normal(clauses(i))))
                fail(s"assert $i, ${clauses(i)}, is not a clause of the instance that a $kind rule names")
              // the instances of a lambda's template all define the same lambda
              val n = index(template, templates.size, "the templates")
              for (Fresh(symbol, lambda, typing) <- freshSymbols(n);
                   s = subst.getOrElse(symbol, symbol) if !(typing && s == True)) {
                val value = definitionValue(n).map(substitute(_, subst))
                val blocker = if (kind == "Unfold") Some(arguments.one("blocker")) else None
                // an instance that defines the symbol as the value that each other instance defined
                // it as, or under a blocker that can't hold with theirs, introduces nothing new
                val earlier = definedAs.getOrElse(s, Nil)
                // the terms of the instance that the value is, where its blocker holds
                val witnesses: Set[SExpr] = value.toSet.flatMap { v =>
                  pairs.take(params.size).map(_._2).filter(w => w != s && (w == v || shows(w, v, blocker, s)))
                }
                val agrees = value.isDefined && earlier.nonEmpty && earlier.forall { case (b, v, ws) =>
                  value.contains(v) || (b.isDefined && blocker.isDefined && disjoint(b.get, blocker.get)) ||
                    ws.exists(witnesses)
                }
                if (!agrees) introduce(s, s"an instance of template $template", again = lambda)
                value.foreach(v => definedAs(s) = earlier :+ (blocker, v, witnesses))
              }
              instances += 1

            case ("Unfold" | "Instance", None) => fail(s"a $kind rule has no instance")
            case (_, Some(_)) => fail(s"a $kind rule has an instance")

            case (_, None) =>
              val expected = Checker.clauses(kind, arguments).map(normal).toSet
              for (i <- is if !expected(normal(clauses(i))))
                fail(s"assert $i, ${clauses(i)}, is not a clause of the $kind rule that names it" +
                  expected.headOption.map(e => s" ($e)").getOrElse(""))
              kind match {
                case "Define" | "Hypothesis" =>
                  introduce(arguments.one("literal"), s"a $kind rule")
                case "Root" => introduce(arguments.one("start"), "a Root rule")
                case "Outside" => introduce(arguments.one("element"), "an Outside rule")
                case _ =>
              }
          }
        case other => fail(s"$other is not a rule")
      }

      val queryIndices = query.map(index(_, clauses.size, "the script"))
      val completeIndices = complete.map(index(_, clauses.size, "the script"))
      for (i <- queryIndices ++ completeIndices) {
        if (named(i)) fail(s"assert $i is both an assumption and the clause of a rule, or an assumption twice")
        named(i) = true
      }
      for (i <- completeIndices) clauses(i) match {
        case _: Atom | SList(List(Atom("not"), _: Atom)) =>
        case other => fail(s"the assumption $other doesn't state that an open conjunction or disjunction is complete")
      }
      for (i <- named.indices if !named(i)) fail(s"assert $i, ${clauses(i)}, is the clause of no rule and no assumption")

      // the proof refutes the script, where its definitions name terms
      val asserted = clauses.toSet
      // the solver may inline the bindings of a term that it asserts
      val normalAsserted = asserted.map(normal) ++ asserted.map(a => normal(inlined(a)))
      var definitions = Map[SExpr, SExpr]()
      for (step <- cpc) step match {
        case SList(List(Atom("define"), name: Atom, SList(Nil), term)) =>
          definitions += name -> substitute(term, definitions)
        case SList(List(Atom("assume"), _, formula)) =>
          val assumed = substitute(formula, definitions)
          if (!asserted(assumed) && !normalAsserted(normal(assumed)) && !normalAsserted(normal(inlined(assumed)))) fail(s"the proof assumes $assumed, which the script doesn't assert")
        case _ =>
      }

      val trustedSteps = cpc.count(isTrusted)
      if (trustedSteps > 0 && !trusted)
        fail(s"the proof has $trustedSteps trusted steps, which the checker trusts only with --trusted")

      Checked(clauses.size, ruleLines.size, instances, queryIndices.size + completeIndices.size, cpc, templates.size, unexplained,
        trustedSteps, Simplifications.functionTypes(simplifications))

    case SList(Atom("inox-certificate") :: Atom(version) :: _) if version != Version =>
      fail(s"the certificate has version $version, and the checker checks version $Version")
    case _ => fail("this is not a certificate")
  }

  /** The certificates of `text`, such as what Inox prints for a file: the s-expressions that start
    * a line with `(inox-certificate`, since Inox prints other lines there too. */
  def certificates(text: String): List[SExpr] = {
    val starts = Iterator.iterate(text.indexOf("(inox-certificate"))(i => text.indexOf("(inox-certificate", i + 1))
      .takeWhile(_ >= 0).filter(i => i == 0 || text(i - 1) == '\n').toList
    starts.map { start =>
      // the end of the s-expression
      var i = start
      var depth = 0
      while ({
        if (i >= text.length) fail("unbalanced (")
        text(i) match {
          case '(' => depth += 1
          case ')' => depth -= 1
          case '|' => i = text.indexOf('|', i + 1).max(i)
          case '"' => i = text.indexOf('"', i + 1).max(i)
          case _ =>
        }
        i += 1
        depth > 0
      }) ()
      parse(text.substring(start, i)).head
    }
  }

  /** Checks the certificates of each file, and with `--cpc <dir>`, writes their CPC proofs to
    * `<dir>/<file>.<n>.cpc` for a CPC checker. With `--trusted`, a proof may have trusted steps,
    * which it says. Exits with 1 unless every certificate holds. */
  def main(args: Array[String]): Unit = {
    val trusted = args.contains("--trusted")
    val (cpcDir, files) = args.toList.filter(_ != "--trusted") match {
      case "--cpc" :: dir :: files => (Some(Paths.get(dir)), files)
      case files => (None, files)
    }
    if (files.isEmpty) {
      Console.err.println("usage: Checker [--trusted] [--cpc <dir>] <file>...")
      sys.exit(2)
    }
    cpcDir.foreach(Files.createDirectories(_))
    var failed = false
    var total = 0
    for (file <- files) {
      val path = Paths.get(file)
      try {
        for ((certificate, n) <- certificates(Files.readString(path)).zipWithIndex) {
          total += 1
          try {
            val checked = check(certificate, trusted)
            println(s"ok   $file ${n + 1}: ${checked.asserts} asserts, ${checked.rules} rules, ${checked.instances} instances, " +
              s"${checked.templates} templates, " +
              (if (checked.original) "over the original program" else s"over the simplified program (${checked.unexplained.head})") +
              (if (checked.totalFunctions) ", of total function types" else "") +
              (if (checked.trusted > 0) s", trusting ${checked.trusted} steps of the proof" else ""))
            for (dir <- cpcDir)
              Files.writeString(dir.resolve(s"${path.getFileName}.${n + 1}.cpc"), checked.cpc.map(_.toString + "\n").mkString)
          } catch {
            case e: Failure => failed = true; println(s"FAIL $file ${n + 1}: ${e.getMessage}")
          }
        }
      } catch {
        case e: Failure => failed = true; println(s"FAIL $file: ${e.getMessage}")
      }
    }
    println(s"$total certificates" + (if (failed) ", not all of which hold" else ", which all hold"))
    if (failed) sys.exit(1)
  }
}
