/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import utils._

/** Checks the clauses and the assumptions of the unrolling against the rule kernel as it runs (see
  * [[RuleChecker]]). This is meant for tests: it records every clause that the rules build. */
object optCheckRules extends FlagOptionDef("check-rules", false)

/** What [[RuleChecker]] reports. Unlike the errors of the solver, it doesn't turn into an `Unknown`
  * answer, so a test that runs into it fails. */
class RuleCheckFailure(msg: String) extends Exception(msg)

/** Checks, while the solver runs, what the soundness of its proofs relies on (see [[RuleKernel]]):
  *  - every clause that the solver asserts is built by a rule. For [[Rule.Unfold]] and
  *    [[Rule.Instance]], these are the clauses that the generator gave for the template, once
  *    substituted, while the clauses of the items of the instantiation come from rules of their own.
  *    A template that is instantiated outside a rule fails the check right away;
  *  - every template that is logged has a source (see [[Source]]);
  *  - each fresh symbol that a rule introduces, the literal of a [[Rule.Define]] or of a
  *    [[Rule.Hypothesis]], or the root blocker of a [[Rule.Root]], is introduced by one rule
  *    application only, as their arguments require;
  *  - every check whose unsatisfiable answer the solver returns only assumes the assumptions of
  *    the query and the completeness of the open conjunctions and disjunctions that refutations may
  *    assume (see [[OpenJunctions.AssumedComplete]]), and has no clauses that only restrict its
  *    models, such as those of the finite range check.
  *
  * These are the properties whose arguments span several places in the code. It doesn't build the
  * clauses of each rule a second time: [[Rule.clauses]] states each one in a line, and a second copy
  * would only repeat it. The solver calls it when [[optCheckRules]] is set, and the tests set it. */
trait RuleChecker { self: Templates =>
  import context.{given, _}

  /** Whether the rules are checked (see [[optCheckRules]]). */
  lazy val checkingRules: Boolean = options.findOptionOrDefault(optCheckRules)

  private[unrolling] object ruleCheckerState extends IncrementalStateWrapper {
    /** The clauses that the rules built. */
    private[RuleChecker] val built = new IncrementalSet[Encoded]

    /** The fresh symbols that the rules introduced, with the name of the rule. */
    private[RuleChecker] val introduced = new IncrementalMap[Encoded, String]

    /** The completeness assumptions that the refutation checks may make. */
    private[RuleChecker] val refutable = new IncrementalSet[Encoded]

    val incrementals: Seq[IncrementalState] = Seq(built, introduced, refutable)
  }

  import ruleCheckerState._

  /** The rule applications in progress, innermost first, each with the clauses that the generator
    * gave for its instantiation. */
  private var instantiations: List[(Rule, scala.collection.mutable.ListBuffer[Encoded])] = Nil

  private def fail(msg: String): Nothing = throw new RuleCheckFailure(msg)

  /** Whether the rules that the solver applies are logged (see [[logged]]), such as for the
    * certificates of its answers (see [[certificates.Certificates]]). */
  protected def loggingRules: Boolean = false

  /** Called, when [[loggingRules]], with each rule application of kind `kind`, its arguments (see
    * [[Rule.arguments]]) and the clauses that it builds: for [[Rule.Unfold]] and [[Rule.Instance]],
    * the clauses that the generator gave for `template`, the instantiated template contents with
    * the values of their symbols. */
  protected def logged(kind: String, arguments: Seq[(String, Seq[Encoded])],
                       template: Option[(TemplateContents, Map[Encoded, Encoded])], clauses: Clauses,
                       made: Seq[Encoded] = Seq.empty): Unit = ()

  private def tracking: Boolean = checkingRules || loggingRules

  /** The clauses that `build` builds for `rule`, which are recorded as its clauses. */
  private[unrolling] def applying(rule: Rule)(build: => Clauses): Clauses = if (!tracking) build else {
    val generated = scala.collection.mutable.ListBuffer.empty[Encoded]
    instantiations = (rule -> generated) :: instantiations
    val clauses = try build finally instantiations = instantiations.tail

    rule match {
      case _: Rule.Unfold | _: Rule.Instance => // logged as they are generated
      case _ => if (loggingRules && clauses.nonEmpty) logged(rule.productPrefix, rule.arguments, None, clauses)
    }

    if (checkingRules) {
      built ++= (rule match {
        case _: Rule.Unfold | _: Rule.Instance => generated
        case _ => clauses
      })

      val symbol = rule match {
        case Rule.Define(_, literal, _) => Some(literal)
        case Rule.Hypothesis(literal, _, _) => Some(literal)
        case Rule.Root(start) => Some(start)
        case _ => None
      }

      for (s <- symbol) introduced.get(s) match {
        case Some(other) =>
          fail(s"${asString(s)} is introduced by both a ${other} and a ${rule.productPrefix} rule")
        case None =>
          introduced += s -> rule.productPrefix
      }
    }

    clauses
  }

  /** The clauses that the generator gave for `contents`, substituted with `subst`, which give the
    * values of their start blocker and arguments and the symbols that replace their other symbols,
    * of which the instantiation makes `made`, and which the innermost rule application
    * instantiates. */
  private[unrolling] def generated(contents: TemplateContents, subst: Map[Encoded, Encoded], made: Seq[Encoded],
                                   clauses: Clauses): Clauses = {
    if (tracking) instantiations match {
      case (rule, gen) :: _ =>
        gen ++= clauses
        if (loggingRules && clauses.nonEmpty) {
          if (checkingRules && contents.source.isEmpty)
            fail("A template has no source: " + clauses.map(asString).mkString(", "))
          logged(rule.productPrefix, rule.arguments, Some(contents -> subst), clauses, made)
        }
      case Nil =>
        if (checkingRules) fail("A template is instantiated outside of a rule: " + clauses.map(asString).mkString(", "))
    }
    clauses
  }

  /** Records the open conjunction or disjunction `junction`, whose `rest` may be fresh. */
  private[unrolling] def declared(junction: OpenJunction[?]): Unit = {
    if (tracking && junction.assumedComplete == AssumedComplete.Always) {
      refutable += junction.completenessAssumption
    }
    leftOpen(junction.rest)
  }

  /** Records, when the rules are logged, that the Boolean `symbol` stands for something that the
    * unrolling defines only when it goes further, if ever: the `rest` of an open conjunction or
    * disjunction, which [[OpenJunction.link]] defines, `diverges`, the result of a typing, which
    * unrolling the typing defines, and the flag of an empty type parameter. Until then no rule
    * defines it, so that a checker that extends a model of the query to the fresh symbols may
    * interpret it as it likes. Certificates list those that a refutation leaves open (see
    * [[openSymbols]]). */
  private[unrolling] def leftOpen(symbol: Encoded): Unit =
    if (loggingRules) open += symbol

  /** The symbols that the unrolling may have left open (see [[leftOpen]]), in the order of their
    * creation. They are kept across scopes, as a symbol such as `diverges` is created once: a
    * certificate lists those that its script has and that none of its rules defines. */
  private val open = scala.collection.mutable.LinkedHashSet.empty[Encoded]

  def openSymbols: Seq[Encoded] = open.toSeq

  /** Whether `assumption` is the completeness of an open conjunction or disjunction that the
    * refutation checks may assume (see [[OpenJunctions.AssumedComplete]]). The rules are tracked
    * when this is asked. */
  def assumedComplete(assumption: Encoded): Boolean = refutable(assumption)

  /** Checks that `clause`, which the solver asserts for good, is built by a rule. */
  def checkAsserted(clause: Encoded): Unit =
    if (checkingRules && !built(clause)) fail("The solver asserts a clause that no rule built: " + asString(clause))

  /** Checks that the check that gave an unsatisfiable answer may refute the query: it assumed
    * `assumptions`, if it had no clauses of its own, and the query assumes `allowed`. */
  def checkRefutation(assumptions: Option[Iterable[Encoded]], allowed: Set[Encoded]): Unit =
    if (checkingRules) assumptions match {
      case None =>
        fail("An unsatisfiable answer comes from a check with clauses that only restrict its models")
      case Some(as) =>
        for (a <- as if !allowed(a) && !refutable(a)) {
          fail("An unsatisfiable answer relies on " + asString(a) + ", which refutations don't assume")
        }
    }
}
