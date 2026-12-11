/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package evaluators

object optIgnoreContracts extends FlagOptionDef("ignore-contracts", false)
object optEvalQuantifiers extends FlagOptionDef("eval-quantifiers", true)

/** Whether a quantifier holds only when all of its instances evaluate to `true`, as in the
  * semantics, so that one with an instance that fails and none that is false has no value. Off, it
  * holds when none of its instances is false. Model validation reads the quantifiers of typing
  * conditions with it off, as an application that fails has any type (see
  * `solvers/unrolling/partial-execution.md`). */
private[inox] object optStrictQuantifiers extends FlagOptionDef("strict-quantifiers", true)


trait Evaluator {
  val program: Program
  val context: Context
  import program.trees._

  /** The type of value that this [[Evaluator]] calculates
    * Typically, it will be [[ast.Expressions.Expr Expr]] for deterministic evaluators, and
    * `Stream[[ast.Expressions.Expr Expr]]` for non-deterministic ones.
    */
  type Value

  type EvaluationResult = EvaluationResults.Result[Value]

  /** Evaluates an expression, using `model` as a valuation function for the free variables. */
  def eval(expr: Expr, model: program.Model) : EvaluationResult

  /** Evaluates a ground expression. */
  final def eval(expr: Expr) : EvaluationResult = eval(expr, Model.empty(program))

  /** Compiles an expression into a function, where the arguments are the free variables in the expression.
    * `argorder` specifies in which order the arguments should be passed.
    * The default implementation uses the evaluation function each time, but evaluators are free
    * to (and encouraged to) apply any specialization.
    */
  def compile(expr: Expr, args: Seq[ValDef]) : Option[program.Model => EvaluationResult] = Some(
    (model: program.Model) => if (args.exists(arg => !model.vars.isDefinedAt(arg))) {
      EvaluationResults.EvaluatorError("Wrong number of arguments for evaluation.")
    } else {
      eval(expr, model)
    }
  )
}

trait DeterministicEvaluator extends Evaluator {
  type Value = program.trees.Expr
}

