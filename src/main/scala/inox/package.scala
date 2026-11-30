/* Copyright 2009-2018 EPFL, Lausanne */

import scala.language.implicitConversions

/** Core package of the Inox solving interface
  *
  * == Structure ==
  *
  * The package is organized in the following subpackages:
  *
  * [[inox.ast]]: Provides definitions for expressions, types and definitions,
  *   as well as operations on them
  * [[inox.evaluators]]: Evaluators of Inox expressions
  * [[inox.solvers]]: Interfaces to SMT-solvers
  * [[inox.tip]]: Parsing and printing for TIP problems
  * [[inox.transformers]]: Tree transformations for Inox expressions
  * [[inox.utils]]: Utility methods
  */
package object inox {

import inox.{OrderedSet, toOrderedSet, toOrderedMap, orderedGroupBy, orderedGroupMap}
  extension (cond: Boolean) {
    def option[A](v: => A) = if (cond) Some(v) else None
  }

  case class FatalError(msg: String) extends Exception(msg)

  class Unsupported(msg: String) extends Exception(msg)

  /** We provide aliases to [[ast.Identifier]] and [[ast.FreshIdentifier]] here
    * for a more natural import experience.
    * 
    * Indeed, as Inox typically follows a pattern of nesting package clauses with
    * the outer-most being {{{package inox}}}, including these basic definitions
    * in the default imports makes my (@nv) life easier.
    */
  type Identifier = ast.Identifier

  /** @see [[Identifier]] for why this is here */
  val FreshIdentifier = ast.FreshIdentifier

  /** The sets and maps that iterate in insertion order, and the operations that build them, which
    * Inox uses instead of hash sets and maps (see [[utils.OrderedSet]] and [[utils.OrderedMap]]). */
  export utils.{OrderedSet, OrderedMap, MutableOrderedMap}
  export utils.OrderedCollections.*

  type InoxProgram = Program { val trees: inox.trees.type }

  object InoxProgram {
    def apply(
      functions: Seq[inox.trees.FunDef],
      sorts: Seq[inox.trees.ADTSort]): InoxProgram =
        Program(inox.trees)(new inox.trees.Symbols(
          functions.map(fd => fd.id -> fd).toOrderedMap,
          sorts.map(s => s.id -> s).toOrderedMap))

    def apply(symbols: inox.trees.Symbols): InoxProgram = Program(inox.trees)(symbols)
  }

  object trees extends ast.Trees with ast.SimpleSymbols {
    case class Symbols(
      functions: Map[Identifier, FunDef],
      sorts: Map[Identifier, ADTSort],
      override val modes: ast.TypingModes = ast.TypingModes()
    ) extends SimpleSymbols {
      override val symbols: this.type = this
    }

    override def mkSymbols(functions: Map[Identifier, FunDef], sorts: Map[Identifier, ADTSort]): Symbols =
      Symbols(functions, sorts)

    override def mkSymbols(functions: Map[Identifier, FunDef], sorts: Map[Identifier, ADTSort], modes: ast.TypingModes): Symbols =
      Symbols(functions, sorts, modes)

    object printer extends ast.Printer { val trees: inox.trees.type = inox.trees }
  }

  val inoxSemantics: SemanticsProvider { val trees: inox.trees.type } = new SemanticsProvider {
    val trees: inox.trees.type = inox.trees

    def getSemantics(p: Program { val trees: inox.trees.type }): p.Semantics = new inox.Semantics { self =>
      val trees: p.trees.type = p.trees
      val symbols: p.symbols.type = p.symbols

      // @nv: type system is unfortunately a little weak here...
      val program: Program { val trees: p.trees.type; val symbols: p.symbols.type } =
        p.asInstanceOf[Program { val trees: p.trees.type; val symbols: p.symbols.type }]

      protected def createSolver(ctx: Context): solvers.SolverFactory {
        val program: self.program.type
        type S <: solvers.combinators.TimeoutSolver { val program: self.program.type }
      } = solvers.SolverFactory(self.program, ctx)

      override protected def createSolver(ctx: Context, model: self.program.Model): solvers.SolverFactory {
        val program: self.program.type
        type S <: solvers.combinators.TimeoutSolver { val program: self.program.type }
      } = solvers.SolverFactory.getFromSettings(self.program, ctx, Some(model))(
        transformers.ProgramEncoder.empty(self.program))(using self.asInstanceOf[self.program.Semantics])

      protected def createEvaluator(ctx: Context): evaluators.DeterministicEvaluator {
        val program: self.program.type
      } = evaluators.RecursiveEvaluator(self.program, ctx)
    }.asInstanceOf[p.Semantics]
  }
  given givenInoxSemantics: inoxSemantics.type = inoxSemantics
}
