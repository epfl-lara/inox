/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package certificates

import inox.collections.*


import scala.annotation.unchecked.uncheckedVariance
import scala.util.control.NonFatal

/** Has the solvers that can produce proofs do so: the unrolling solver logs the rules that it
  * applies, and cvc5 runs with proofs. Proof production slows the solver down from its first
  * assertion, so that it is set only where proofs will be asked for: Inox sets it for an input
  * that asks for a proof (see [[Main]]). */
object optProduceProofs extends FlagOptionDef("produce-proofs", false)


object Certificates {
  /** What the unrolling solver checked in a refutation, in its terms `E`: the clauses that it
    * asserted and the assumptions of the check that answered unsat, in the order of the asserts
    * of the solver's session, the rules that gave the clauses, and the templates that they
    * instantiate, which a rule names by their index, and the symbols that the unrolling left open
    * (see [[unrolling.RuleChecker.leftOpen]]), which no rule defines. */
  final case class Refutation[E](clauses: Seq[E], assumptions: Seq[Assumed[E]], templates: Seq[TemplateClauses[E]], rules: Seq[AppliedRule[E]],
                                 input: Option[Encoding[E]] = None, open: Seq[E] = Seq(),
                                 solverRefs: Identifier => Option[Ref] = _ => None)

  /** What relates the sources of a refutation to the input of the solver: the constraints that
    * were asserted, as terms of the program before the encoders `encoders`, which `printer`
    * prints, each with the term that the encoders make of it, and as well, for each function
    * that the sources define, the call of the function on its parameters and its body after the
    * encoders: those of the functions defined so far, which printing sources defines more of.
    * The simplifications of the certificate relate these terms to the sources. The
    * `interpretations` are, for each uninterpreted function of the input under its type
    * arguments, the variable of the session that stands for it, whose applications are its calls
    * (see [[unrolling.TemplateGenerator.uninterpretedFunctions]]). */
  final case class Encoding[E](encoders: Seq[(String, Seq[Identifier])], printer: Printer[E], constraints: Seq[(E, E)],
                               definitions: () => Seq[(E, E)] = () => Seq(),
                               interpretations: () => Seq[(Ref.Uninterpreted, Ref.Variable)] = () => Seq(),
                               invariants: () => Seq[(Identifier, Identifier)] = () => Seq(),
                               fields: (Identifier, Seq[inox.trees.Type], Int) => Option[inox.trees.Type] = (_, _, _) => None)

  /** An assumption of the check, and whether it states that an open conjunction or disjunction
    * is complete, which refutations may assume (see [[unrolling.OpenJunctions]]), or is one of
    * the query. */
  final case class Assumed[E](assumption: E, complete: Boolean)

  /** A template: its start blocker and arguments, its clauses, and its source. */
  final case class TemplateClauses[E](params: Seq[E], clauses: Seq[E], source: Source[E], tags: Seq[Option[ClauseTag]] = Seq())

  /** A rule that the solver applied (see [[unrolling.RuleKernel]]): its kind, its arguments, its
    * clauses, and when they are an instance of the clauses of a template, the instance. */
  final case class AppliedRule[E](kind: String, arguments: Seq[Argument[E]], instance: Option[Instance[E]], clauses: Seq[E])

  /** A solver whose session prints its terms, as the certificates of an unrolling solver over it
    * need for the terms that its session doesn't have. */
  trait CertificatePrinter { self: AbstractSolver =>
    /** The printer of the terms and sources of the session's certificates. */
    def certificatePrinter: Printer[Trees]
  }

  /** The printer of a certificate: of terms in the solver's session, and of the sources of
    * templates in Inox's SMT-LIB 3 syntax with the symbols of the session for their variables,
    * with the declarations that the sources make and the sorts of the symbols. The sources of a
    * session are those of one printer. */
  trait Printer[-E] {
    /** `es` as terms of the session, and the declarations of their symbols that printing them made. */
    def printTerms(es: Seq[E]): Printed

    /** `es` as sources, and the declarations of the session's symbols that printing them made. */
    def printSources(es: Seq[E]): Printed

    /** Has the printer define a function with the body that `body` gives, over the function's
      * parameters and type parameters, for the definitions that it hasn't printed yet: the body
      * that the solver unfolds (see [[Source.Definition]]). */
    def define(body: Identifier => E): Unit = ()

    /** The declarations and definitions that printing the sources and sorts made, in the
      * printer's syntax. */
    def declarations: Seq[SExpr]

    /** Gives the printer the steps of the simplification of the body of each function into the
      * body that it is defined with (see [[define]]): the rule of each step and the body after
      * it. */
    def defineSteps(steps: Identifier => Seq[(String, E)]): Unit = ()

    /** The body of each function that the printer defined, before the solver simplified it (the
      * body of the function in the solver's program), by the symbol of the function, and the
      * steps of its simplification (see [[defineSteps]]): terms over the parameters of the
      * definition, as the definition prints them. Printing them may define more functions, whose
      * original bodies are printed too. */
    def originals: Seq[(SExpr, SExpr, Seq[(String, SExpr)])] = Seq()
    /** The printer of the input of the session: of the terms of `program`, the program before
      * the encoders that give the session's, as sources, where the symbols of the identifiers
      * that the session's program keeps are those of this printer, and a variable `v` is the
      * variable `encode(v)` of the session. Its declarations are those of the input. None when
      * the printer prints no input, or not that of this program. */
    def input(program: Program, encode: (E @uncheckedVariance) => (E @uncheckedVariance)): Option[Printer[E]] = None

    /** The sort, as the printer of the sources prints it, of the type that a symbol stands for
      * when the symbol of the session that stands for an expression depends on its type: the
      * function type of an application, the type of a constructor, selector or tester, or of a
      * variable, and the sorts of the type arguments of a function, as a list. None for the
      * other symbols.
      *
      * Distinct types have distinct sorts: it fails when two types that it was asked for
      * print as the same sort (see [[DistinctSorts]]). */
    def sort(ref: Ref): Option[SExpr]
  }

  /** The types that sorts were printed for, by the text of their sort, which fails when two
    * distinct types print as the same sort: a checker picks the symbol of the session that a
    * symbol of the sources stands for by its sort. */
  final class DistinctSorts[T](show: T => String) {
    private val types = MutableOrderedMap[String, T]()

    /** `text`, the sort of `tpe`. */
    def apply(text: String, tpe: T): String = {
      for (other <- types.get(text) if other != tpe)
        throw new IllegalStateException(s"the types ${show(other)} and ${show(tpe)} have the same sort $text")
      types(text) = tpe
      text
    }
  }

  /** Terms as the solver's session prints them, and the declarations that printing them made. */
  final case class Printed(terms: Seq[SExpr], declarations: Seq[SExpr])

  /** The certificate that a solver's session has no model, which the unrolling solver checked and
    * the solver proved with `proof`, where the asserts of the session are the clauses and then
    * the assumptions of `refutation`, or why there is none. There is none when a clause is the
    * clause of no rule, such as one of a template that was instantiated outside of a rule. It prints as:
    * {{{
    * (inox-certificate <version>
    * (script
    * <the SMT-LIB script that asserts the clauses, then the assumptions>
    * )
    * (templates
    * (script
    * <the SMT-LIB script that asserts the clauses of the templates, after the declarations of the script>
    * )
    * (<index> (params <its start blocker and arguments>) <its source> <the indices of the asserts of its clauses> [(tags <a tag per clause> ...)])
    * ...)
    * (rules
    * (<kind> (args (<name> <term> ...) ...) <the indices of the asserts of its clauses>)
    * (<kind> (args ...) (instance <template index> ((<template symbol> <value>) ...) (made <value> ...)) <the indices>)
    * ...)
    * (assumptions (query <the indices of their asserts>) (complete <the indices of their asserts>))
    * (unconstrained <the symbols of the session that the unrolling left open> ...)
    * (solver-symbols
    * (<symbol of the session> <kind> "<identifier, type or index>" ... [<sort>])
    * ...)
    * (source-definitions
    * <the declarations of the datatypes, with their invariants, and the definitions of the functions of the sources>
    * )
    * (source-symbols
    * (<symbol of the sources> <kind> "<identifier, type or index>" ... [<sort>])
    * ...)
    * (simplifications
    * <the original bodies and expressions that the solver simplified, and the steps that rewrite them>
    * )
    * (input
    * (encoders "<name>" ...)
    * (definitions
    * <the declarations of the datatypes and the definitions of the functions of the input>
    * )
    * (constraint <a constraint of the input> (encoded <what the encoders make of it>))
    * ...
    * (symbols
    * (<symbol of the input> <kind> "<identifier, type or index>" ... [<sort>])
    * ...))
    * (cpc
    * <the solver's CPC proof that the script has no model>
    * ))
    * }}}
    * The source of a template is `(function <call> <body>)` for the template of a function, where
    * the body is the value of the call, or `(definition <call> [(names (<name> <subterm>) ...)])`
    * when that body is the one that the source definitions define the function with, at the
    * arguments of the call, where each named subterm is its name (see [[Source.Definition]]). It is
    * `(expression <term>)` for one of an expression that holds, such as the query. A source is
    * followed by `(where (<lhs> <rhs>) ...)` when the source names
    * markers or symbols of the template whose meanings it gives (see [[unrolling.TemplateGenerator.markers]]).
    * Every template has a source. Sources are terms of Inox's SMT-LIB 3 syntax (see
    * [[inox.smtlib3.Printer]]), with the `(assume <condition> <body>)` and `(error <sort> "<message>")` of Inox's expressions,
    * whose symbols are those of the printer and, for their variables, those of the session: the
    * source symbols say what they stand for. A marker of the sources is applied to its arguments
    * and qualified by the sort of the type that it is about, such as
    * `((as typing!0 <sort>) "<mode>" <value> <closures>)`. The source definitions are the commands
    * that printing the sources made: the declarations of the datatypes and uninterpreted
    * functions, and the definitions of the functions, with the bodies that the solver unfolds
    * (see [[Printer.define]]). The symbols of the session that depend on a type (see [[Printer.sort]]) and
    * the variables of the sources end with the SMT-LIB 3 sort of that type, as the printer of the
    * sources prints it, and a source prints each symbol whose symbol of the session depends on a
    * type under that sort, `(as <symbol> <sort>)`, so that a checker reads the symbol of the
    * session that it stands for from the tables.
    * The arguments of a rule are those that its clauses are built from, by name (see
    * [[unrolling.RuleKernel.Rule.arguments]]). The values of an instance's symbols are those of
    * the template's start blocker and arguments, then of the fresh symbols that replace its other
    * symbols. The symbols are those of the solver's session, with the Inox definition that each
    * one stands for (see [[Ref.describe]]). `printer` prints the terms in the solver's session, and
    * the sources with their declarations and sorts.
    *
    * The proof's assumptions are the script's asserts. Given the templates, a checker checks that
    * each rule is an instance of its kind, that its clauses are the asserts it names, that every
    * assert is named, and the proof (see `proofs/certificates`). */
  def certificate[E](proof: ScriptProof, refutation: Refutation[E], printer: Printer[E],
                     functionEquality: String = "none", totalFunctions: Boolean = false): Either[String, Certificate] = {
    val Refutation(clauses, assumptions, templates, rules, encoding, open, solverRefs) = refutation
    val asserts = proof.asserts.size
    val ruled = rules.flatMap(_.clauses).toOrderedSet
    if (asserts != clauses.size + assumptions.size) {
      Left(s"the solver's session has $asserts asserts, for ${clauses.size} clauses and ${assumptions.size} assumptions")
    } else if (!clauses.forall(ruled)) {
      Left(s"clause ${clauses.indexWhere(c => !ruled(c))} of the solver's session is the clause of no rule")
    } else try {
      // a clause may be asserted several times
      val index = clauses.zipWithIndex.foldLeft(OrderedMap[E, Seq[Int]]()) {
        case (m, (e, i)) => m + (e -> (m.getOrElse(e, Seq()) :+ i))
      }
      def names(es: Seq[E]): Seq[Int] = es.flatMap(index).distinct

      // all terms are printed at once, along with the declarations that they need
      val values = rules.flatMap(_.instance.toSeq.flatMap(_.values))
      val Printed(terms, declarations) = printer.printTerms(templates.flatMap(t => t.params ++ t.clauses) ++
        values.flatMap(v => Seq(v.symbol, v.value)) ++ rules.flatMap(_.arguments.flatMap(_.terms)))
      val it = terms.iterator

      // a source is printed on its own, as it has expressions that the clauses don't
      val sessionDeclarations = scala.collection.mutable.ListBuffer[SExpr]()
      val sourceSeq = templates.map { t =>
        val Printed(terms, declarations) = printer.printSources(t.source.terms)
        sessionDeclarations ++= declarations
        val printed = terms.iterator
        t.source.map(_ => printed.next())
      }

      val templateAsserts = scala.collection.mutable.ListBuffer[SExpr]()
      val templateSeq = (templates zip sourceSeq).map { case (t, source) =>
        val ps = t.params.map(_ => it.next())
        val first = templateAsserts.size
        templateAsserts ++= t.clauses.map(_ => SList(Seq(Atom("assert"), it.next())))
        Template(ps, first until templateAsserts.size, source, t.tags)
      }
      val instances = rules.map(_.instance.map { i =>
        val printed = i.values.map(v => v -> Value(it.next(), it.next()))
        // the values that the instance makes, as the values of its symbols are printed
        val made = i.made.flatMap(m => printed.collectFirst { case (v, p) if v.value == m => p.value })
        Instance(i.template, printed.map(_._2), made)
      })
      val ruleSeq = (rules zip instances).map { case (r, instance) =>
        Rule(r.kind, r.arguments.map(a => Argument(a.name, a.terms.map(_ => it.next()))), instance, names(r.clauses))
      }
      val (complete, query) = (clauses.size until asserts).partition(i => assumptions(i - clauses.size).complete)
      // what the encoders make of the constraints of the input are sources
      val encoded = encoding.map { case Encoding(encoders, _, constraints, _, _, _, _) =>
        Input(encoders.map(_._1), Seq(), printer.printSources(constraints.map(_._2)).terms.map(a => Constraint(a, a)))
      }
      // the functions that the sources define, after those of `done`: printing a function may
      // define more of them, until the sources define them all
      def definitions(done: Seq[Constraint]): Seq[Constraint] = encoding.fold(done) { e =>
        Iterator.iterate(done.toVector) { done =>
          done ++ e.definitions().drop(done.size).map { (call, body) =>
            val printed = printer.printSources(Seq(call, body)).terms
            Constraint(printed(0), printed(1))
          }
        }.sliding(2).collectFirst { case Seq(a, b) if a.size == b.size => b }.get
      }
      // the simplifications of the functions defined so far, and the functions of the input
      def withDefinitions(c: Certificate): Certificate = {
        val withSimplifications = c.copy(simplifications = simplified(sourceSeq, printer, functionEquality, totalFunctions))
        withSimplifications.copy(input = c.input.map(in => in.copy(functions = definitions(in.functions))))
      }
      val certificate = withDefinitions(Certificate(proof, declarations ++ sessionDeclarations ++ templateAsserts, templateSeq,
        ruleSeq, Assumptions(query, complete), input = encoded, solverRefs = solverRefs))
      // the sorts of the symbols, which may declare more datatypes in the printer, whose
      // declarations are then those of the sources: of the symbols of the session that depend on a
      // type, and of the variables and uninterpreted functions of the sources and definitions
      def sorts(refs: Seq[Ref]): Map[Ref, SExpr] = refs.distinct.flatMap(ref => printer.sort(ref).map(ref -> _)).toOrderedMap
      def ofSources(ref: Ref) = ref.isInstanceOf[Ref.Variable] || ref.isInstanceOf[Ref.Uninterpreted]
      val solverSorts = sorts(certificate.solverSymbols.map(_._2).filterNot(_.isInstanceOf[Ref.Variable]))
      def sourceSortsOf(c: Certificate) = sorts(c.copy(sourceDefinitions = printer.declarations).sourceSymbols.map(_._2).filter(ofSources))
      // printing the sorts may define more functions (such as the equality of a sort), whose
      // simplifications and symbols may define more, until the printer defines nothing more
      var withSorts = certificate
      var defined = -1
      while (defined != printer.declarations.size) {
        defined = printer.declarations.size
        sourceSortsOf(withSorts)
        withSorts = withDefinitions(withSorts)
      }
      val sourceSorts = sourceSortsOf(withSorts)
      // the input: its constraints are printed by its printer, whose declarations they make
      val input = encoding.map { case Encoding(encoders, inputPrinter, constraints, _, _, _, _) =>
        val before = inputPrinter.printSources(constraints.map(_._1)).terms
        val in = Input(encoders.map(_._1), inputPrinter.declarations, (before zip encoded.get.constraints).map { case (b, c) => c.copy(input = b) },
          functions = withSorts.input.get.functions)
        val inputSorts = in.symbols.map(_._2).filter(ofSources).distinct.flatMap(ref => inputPrinter.sort(ref).map(ref -> _)).toOrderedMap
        // the sorts may declare more datatypes
        in.copy(definitions = inputPrinter.declarations, sorts = inputSorts)
      }
      // the open symbols that the script has; printing the others would only declare them
      val scriptSymbols = proof.script.flatMap(_.symbols).map(_.text).toOrderedSet
      val unconstrained = printer.printTerms(open).terms.filter(_.symbols.map(_.text).forall(scriptSymbols))
      val result = withSorts.copy(sourceDefinitions = printer.declarations, solverSorts = solverSorts, sourceSorts = sourceSorts,
        input = input, unconstrained = unconstrained)
      Right(result.copy(lowering = (input zip encoding).toSeq.flatMap { (in, e) =>
        lowering(in.symbols, result.solverSymbols, e.interpretations(), e.invariants(), e.fields,
          result.sourceSymbols, e.encoders)
      }))
    } catch {
      case NonFatal(e) =>
        Left(s"the certificate's terms or sources can't be printed in SMT-LIB (${e.getMessage})")
    }
  }

  /** The lowering of the input to the session, as far as the names go: the symbols of the session
    * that each symbol of the input `input` stands for in the session `session`, by the Inox
    * definitions that they stand for, which the encoders keep the identifiers of. It is a witness
    * that a checker may use in place of matching the input with the session's terms, and that it
    * checks as it would check a match it found:
    * {{{
    * (lowering
    * (names (<symbol of the input> <symbol of the session>) ...)
    * (interpretations (<uninterpreted function of the input> <variable of the session>) ...)
    * (dispatchers (<variable or uninterpreted function of the input> <application of the session>) ...)
    * (invariants (<sort of the input> <function of the session>) ...)
    * (encoders (<encoder> <symbol of the sources> ...) ...))
    * }}}
    * `names` pairs the variables, the functions (one pair for each of the instances of a function
    * that the session has), the constructors, the selectors, the testers and the datatypes;
    * `interpretations` pairs each uninterpreted function with the variable of the session that
    * stands for it at the type arguments of the input; `dispatchers` pairs each variable of a
    * function type, and each uninterpreted function, with the function of the session that its
    * applications call, that of its type without refinements; `invariants` pairs each sort with the
    * function of the session that is its invariant. The symbols of the definitions that the
    * encoders add, which the encoded constraints and functions of the input use, are those of the
    * sources `sources`, and are paired as those of the input are; `encoders` lists, for each
    * encoder that adds definitions, the symbols of the sources of its sorts, constructors and
    * functions (`encoders`). */
  private[certificates] def lowering(input: Seq[(String, Ref)], session: Seq[(String, Ref)],
                                     interpretations: Seq[(Ref.Uninterpreted, Ref.Variable)],
                                     invariants: Seq[(Identifier, Identifier)] = Seq(),
                                     fields: (Identifier, Seq[inox.trees.Type], Int) => Option[inox.trees.Type] = (_, _, _) => None,
                                     sources: Seq[(String, Ref)] = Seq(),
                                     encoders: Seq[(String, Seq[Identifier])] = Seq()): Seq[SExpr] = {
    import inox.trees as t
    def idOf(r: Ref): Option[Identifier] = r match {
      case Ref.Function(f, _) => Some(f)
      case Ref.Constructor(Some(c), _) => Some(c)
      case Ref.Selector(Some(c), _, _) => Some(c)
      case Ref.Tester(Some(c), _) => Some(c)
      case Ref.Sort(t.ADTType(s, _)) => Some(s)
      case _ => None
    }
    // the symbols of the sources of the definitions that the encoders add
    val encoderIds = encoders.flatMap(_._2)
    val ofEncoders = sources.filter((a, r) => idOf(r).exists(encoderIds.contains) && !input.exists(_._1 == a))
    val encoded = input ++ ofEncoders
    def same(a: Ref, b: Ref): Boolean = (a, b) match {
      case (Ref.Variable(v), Ref.Variable(w)) => v.id == w.id
      case (Ref.Function(f, _), Ref.Function(g, _)) => f == g
      case (Ref.Constructor(Some(c), _), Ref.Constructor(Some(d), _)) => c == d
      case (Ref.Selector(Some(c), _, i), Ref.Selector(Some(d), _, j)) => c == d && i == j
      case (Ref.Tester(Some(c), _), Ref.Tester(Some(d), _)) => c == d
      case (Ref.Sort(t.ADTType(s, _)), Ref.Sort(t.ADTType(r, _))) => s == r
      case _ => false
    }
    def pair(a: String, b: String): SExpr = SList(Seq(Atom(a), Atom(b)))
    val names = for ((a, ra) <- encoded; (b, rb) <- session if same(ra, rb)) yield pair(a, b)
    // the variable of the session of each uninterpreted function of the input, at its type arguments
    // or, of one with type parameters, that of its one instance
    val interpreted: Seq[(String, String, t.Variable)] = for {
      case (a, ra @ Ref.Uninterpreted(id, _)) <- input
      (u, v) <- interpretations.filter((u, _) => (u: Ref) == ra) match {
        case Seq() => interpretations.filter((u, _) => u.id == id) match {
          case one @ Seq(_) => one
          case _ => Seq()
        }
        case exact => exact
      }
      (b, rb) <- session if rb == v
    } yield (a, b, v.v)
    // without refinements, as the session's applications have them (see `SMTLIBTarget.declareLambda`)
    def erased(tpe: t.Type): t.Type = t.typeOps.postMap {
      case t.RefinementType(vd, _) => Some(vd.tpe)
      case t.PiType(params, to) => Some(t.FunctionType(params.map(_.tpe), to))
      case t.SigmaType(params, to) => Some(t.TupleType(params.map(_.tpe) :+ to))
      case _ => None
    }(tpe)
    val dispatchersOf: Seq[(t.Type, String)] = session.collect { case (b, Ref.Lambda(tpe)) => (erased(tpe), b) }
    def dispatcher(tpe: t.Type): Option[String] = dispatchersOf.collectFirst { case (d, b) if d == erased(tpe) => b }
    val variables: Seq[(String, t.Variable)] = for {
      case (a, Ref.Variable(v)) <- input
      case (b, Ref.Variable(w)) <- session if a == b && v.id == w.id
    } yield (a, w)
    // the fields of function values, whose applications call the dispatcher of their type; that
    // of a field whose type has type parameters depends on the instance that the query selects
    // it from, which the witness doesn't say
    val functionFields: Seq[SExpr] = for {
      case (a, Ref.Selector(Some(c), t.ADTType(_, tps), i)) <- input
      tpe <- fields(c, tps, i).toSeq
      if erased(tpe).isInstanceOf[t.FunctionType] && t.typeOps.typeParamsOf(tpe).isEmpty
      b <- dispatcher(tpe).toSeq
    } yield pair(a, b)
    val dispatchers = (variables ++ interpreted.map((a, _, v) => (a, v))).flatMap { (a, v) =>
      dispatcher(v.tpe).map(pair(a, _))
    } ++ functionFields
    // the function of the session that is the invariant of each sort of the input
    val invariantsOf = for {
      case (a, Ref.Sort(t.ADTType(s, _))) <- encoded
      (s2, inv) <- invariants if s2 == s
      case (b, Ref.Function(f, _)) <- session if f == inv
    } yield pair(a, b)
    def block(name: String, rows: Seq[SExpr]): SExpr = SList(Atom(name) +: rows.distinct)
    Seq(block("names", names), block("interpretations", interpreted.map((a, b, _) => pair(a, b))),
      block("dispatchers", dispatchers), block("invariants", invariantsOf),
      block("encoders", encoders.flatMap { (name, ids) =>
        val symbols = ofEncoders.collect { case (a, r @ (_: Ref.Function | _: Ref.Sort)) if idOf(r).exists(ids.contains) => Atom(a) }.distinct
        if (symbols.isEmpty) None else Some(SList(Atom(name) +: symbols))
      }))
  }

  /** The simplifications of a certificate whose templates have the sources `sources`, printed by
    * `printer`: for each function whose body the solver simplified, and for each expression
    * source that it simplified, the original and the steps that rewrite it into what the
    * certificate has, which the simplifiers recorded (see `transformers.TransformationRecorder`):
    * {{{
    * (function-equality <none, intensional or extensional>)
    * (function-types <partial or total>)
    * (function <symbol> <original body> <steps>)
    * (expression <template index> <original> (names (<name> <subterm>) ...) <steps>)
    * }}}
    * where `<steps>` is `(steps (<rule> <position> <subterm>) ...)`, the rule of each step, the
    * position of the subterm that it rewrites and what the subterm becomes. The rules are the
    * names that the simplifiers give to what they do: the checker checks those that it knows,
    * and reports the others. The body of a function is that of its definition, over the
    * parameters of the definition, and the simplified expression is that of the source, where
    * each name is the subterm that it names. The first entry is how the program compares
    * functions: the checker only checks steps when it doesn't (see `proofs/certificates`). The
    * second is whether the values of function types are total, as under `optAssumeChecked`, or
    * partial (the `function-types` of the program in `proofs/semantics.md`). */
  private def simplified[E](sources: Seq[Source[SExpr]], printer: Printer[E], functionEquality: String,
                            totalFunctions: Boolean): Seq[SExpr] = {
    // A step is recorded as the whole term after it. The certificate only has what the step
    // rewrites: the position of the smallest subterm outside of which the term is the one before
    // the step, and that subterm after the step.
    def steps(original: SExpr, recorded: Seq[(String, SExpr)]): SExpr = {
      var current = original
      SList(Atom("steps") +: recorded.flatMap { (rule, term) =>
        if (term == current) None else {
          val position = difference(current, term)
          val subterm = position.foldLeft(term) { case (SList(items), i) => items(i); case (t, _) => t }
          current = term
          Some(SList(Seq(Atom(rule), SList(position.map(i => Atom(i.toString))), subterm)))
        }
      })
    }
    def difference(a: SExpr, b: SExpr): List[Int] = (a, b) match {
      case (SList(xs), SList(ys)) if xs.size == ys.size =>
        xs.indices.filter(i => xs(i) != ys(i)).toList match {
          case List(i) => i :: difference(xs(i), ys(i))
          case _ => Nil
        }
      case _ => Nil
    }
    val functions = printer.originals.collect {
      case (f, original, recorded) if recorded.exists(_._2 != original) =>
        SList(Seq(Atom("function"), f, original, steps(original, recorded)))
    }
    val expressions = sources.zipWithIndex.collect {
      case (Source.Expression(expr, _, Some(Source.Original(original, names, recorded))), i) =>
        val names_ = SList(Atom("names") +: names.map((n, t) => SList(Seq(n, t))))
        SList(Seq(Atom("expression"), Atom(i.toString), original, names_, steps(original, recorded)))
    }
    SList(Seq(Atom("function-equality"), Atom(functionEquality))) +:
      SList(Seq(Atom("function-types"), Atom(if (totalFunctions) "total" else "partial"))) +: (functions ++ expressions)
  }

  /** The CPC proof that cvc5 answers to `(get-proof)`, or why it isn't one. Its trusted steps,
    * which cvc5 gives where it can't prove a step, as of the theory of floating-point numbers, are
    * kept: each concludes what it trusts, and it is the checkers' to accept or refuse them. */
  def cpc(answer: String): Either[String, Seq[SExpr]] = SExpr.parse(answer) match {
    case Left(why) => Left(s"cvc5's proof can't be read ($why)")
    case Right(Seq(SList(Atom("error") +: _))) => Left(s"cvc5 answered: ${answer.take(200)}")
    // cvc5 wraps the proof in parentheses, which the checkers don't accept
    case Right(Seq(SList(steps))) => Right(steps)
    case _ => Left(s"cvc5 answered: ${answer.take(200)}")
  }
}
