/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package princess

import inox.collections.*


import ap._
import ap.parser.{Context => _, _}

import unrolling._

import scala.collection.mutable.{Map => MutableMap}

class PrincessSolver(override val program: Program)
                    (override val prog: program.type,
                     override val context: Context,
                     override val enc: transformers.ProgramTransformer {val sourceProgram: program.type})
                    (using semantics: prog.Semantics,
                     semanticsProvider: SemanticsProvider {val trees: enc.targetProgram.trees.type})
  extends AbstractUnrollingSolver(program, context, enc)
    (fullEncoder => solvers.theories.Princess(fullEncoder, nativeStrings = true)(semantics.getEvaluator(using context))) { self =>

  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  override val name = "Princess"

  protected val underlying: AbstractPrincessSolver { val program: targetProgram.type } =
    new Underlying(targetProgram, context)

  type Encoded = IExpression

  val templates = new TemplatesImpl(targetProgram, context)

  protected def declareVariable(v: t.Variable): IExpression = underlying.declareVariable(v)

  protected def wrapModel(model: underlying.Model): ModelWrapper = ModelWrapperImpl(model)

  private case class ModelWrapperImpl(model: underlying.Model) extends ModelWrapper {
    private val interpretations: MutableMap[Identifier, t.Expr] = MutableOrderedMap.empty
    import IExpression._

    def extractConstructor(v: IExpression, tpe: t.ADTType): Option[Identifier] = {
      val optFun = underlying.princessToInox.simplify(v)(model) match {
        case IFunApp(fun, _) if underlying.constructors `containsB` fun => Some(fun)
        case it: ITerm => model.evalToTerm(it) match {
          case Some(IFunApp(fun, _)) => Some(fun)
          case _ => None
        }
        case _ => None
      }

      optFun.map(fun => underlying.constructors.toA(fun).asInstanceOf[underlying.ADTCons].id)
    }

    def extractSet(v: IExpression, tpe: t.SetType) = scala.sys.error("Should never happen")
    def extractBag(v: IExpression, tpe: t.BagType) = scala.sys.error("Should never happen")
    def extractMap(v: IExpression, tpe: t.MapType) = scala.sys.error("Should never happen")

    def modelEval(elem: IExpression, tpe: t.Type): Option[t.Expr] = timers.solvers.princess.eval.run {
      val (res, cs) = underlying.princessToInox(elem, tpe)(using model)
      interpretations ++= cs
      res
    }

    def getUninterpreted(id: Identifier): Option[t.Expr] = interpretations.get(id)

    override def toString = model.toString
  }

  private class Underlying(override val program: targetProgram.type,
                           override val context: Context)
                          (using override val semantics: targetSemantics.type)
    extends AbstractPrincessSolver(program, context)

  private class TemplatesImpl(override val program: targetProgram.type,
                              override val context: Context)
                             (using override val semantics: targetProgram.Semantics) extends Templates {
    import program.trees._

    type Encoded = self.Encoded

    def asString(ast: IExpression): String = ast.toString
    def interrupted: Boolean = self.abort
    def interpretation(id: Identifier, tps: Seq[Type]): Option[Lambda] = self.interpretation(id, tps)

    def encodeSymbol(v: Variable): IExpression = underlying.freshSymbol(v)

    def mkEncoder(bindings: Map[Variable, IExpression])(e: Expr): IExpression =
      underlying.inoxToPrincess(e)(using bindings)

    def mkSubstituter(substMap: Map[IExpression, IExpression]): IExpression => IExpression = {
      val visitor = new CollectingVisitor[Unit, IExpression] {
        override def preVisit(t: IExpression, unit: Unit): PreVisitResult = substMap.get(t) match {
          case Some(nt) => ShortCutResult(nt)
          case _ => KeepArg
        }

        def postVisit(t: IExpression, unit: Unit, subs: Seq[IExpression]): IExpression = t update subs
      }

      (iexpr: IExpression) => visitor.visit(iexpr, ())
    }

    import scala.language.implicitConversions
    private implicit def exprToFormula(iexpr: IExpression): IFormula = iexpr.asInstanceOf[IFormula]

    def mkNot(e: IExpression) = ! e
    def mkAnd(es: IExpression*) = es.tail.foldLeft(es.head)((p,q) => p & q)
    def mkOr(es: IExpression*) = es.tail.foldLeft(es.head)((p,q) => p | q)
    def mkImplies(e1: IExpression, e2: IExpression) = e1 ==> e2
    def mkEquals(e1: IExpression, e2: IExpression) = (e1, e2) match {
      case (f1: IFormula, f2: IFormula) => f1 <=> f2
      case (t1: ITerm, t2: ITerm) => t1 === t2
      case _ => throw underlying.PrincessSolverException(s"Unhandled equality between $e1 and $e2")
    }

    // Princess encodes Boolean terms as integers, 0 being true
    type Function = (IFunction, Boolean)
    def mkFunction(name: String, from: Seq[Type], to: Type) =
      (underlying.declareFunction(name, from.size), to == BooleanType())
    def mkFunApp(f: (IFunction, Boolean), args: Seq[IExpression]) = {
      val app = IFunApp(f._1, args.map {
        case t: ITerm => t
        case f: IFormula => ITermITE(f, 0, 1)
      })
      if (f._2) app === 0 else app
    }

    def extractNot(e: IExpression) = e match {
      case INot(e2) => Some(e2)
      case _ => None
    }

    def decodePartial(e: Encoded, tpe: Type): Option[Expr] = underlying.princessToInox.asGround(e, tpe)
  }

  override def push(): Unit = {
    super.push()
    underlying.push()
  }

  override def pop(): Unit = {
    super.pop()
    underlying.pop()
  }

  // The templates cache Princess symbols (e.g. of function calls), which Princess forgets
  // when it is reset, so a reset solver would build formulas over unknown symbols.
  override def reset(): Unit = throw new CantResetException(this)

  override def interrupt(): Unit = {
    underlying.interrupt()
    super.interrupt()
  }

  override def free(): Unit = {
    super.free()
    underlying.free()
  }
}
