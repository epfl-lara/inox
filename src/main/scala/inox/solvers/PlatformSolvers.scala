/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers

import inox.collections.*


import transformers._
import inox.solvers.invariant.AbstractInvariantSolver
import inox.solvers.invariant.InvariantSolver

/** The solver back ends that need JVM-only libraries: the Z3 native
  * interface (JNI), Princess, Vik and Eldarica. [[SolverFactory]] handles the
  * back ends that only need the Scala standard library and external solver
  * binaries, and falls back to this registry for the others.
  *
  * The Scala Native build of Inox (see `native/`) replaces this file with
  * an empty registry.
  */
private[solvers] object PlatformSolvers {
  import SolverFactory.{create, nonIncrementalWrap}
  import evaluators._
  import combinators._
  import unrolling._

  /** Whether the Z3 native interface is available: the Z3 JAR bundles the native libraries of
    * the platforms it supports, and extracts and loads those of the current one on first use.
    */
  lazy val hasNativeZ3: Boolean = try {
    _root_.z3.Z3Wrapper.ensureLoaded()
    true
  } catch {
    case _: java.lang.UnsatisfiedLinkError => false
    case _: java.lang.NoClassDefFoundError => false
  }

  val solverNames: Map[String, String] = OrderedMap(
    "nativez3"      -> "Native Z3 with z3-templates for unrolling",
    "nativez3-opt"  -> "Native Z3 optimizer with z3-templates for unrolling",
    "unrollz3"      -> "Native Z3 with inox-templates for unrolling",
    "princess"      -> "Princess with inox unrolling",
    "smt-princess"  -> "Princess through SMT-LIB in a separate JVM",
    "vik"           -> "Vik through its Scala API with Inox unrolling",
    "smt-vik"       -> "Vik through SMT-LIB in a separate JVM",
    "inv-eld"       -> "Horn solver using Eldarica"
  )

  val fallbacks: Map[String, (() => Boolean, Seq[String], String)] = OrderedMap(
    "nativez3"     -> (() => hasNativeZ3, Seq("smt-z3", "smt-cvc4", "smt-cvc5", "princess"),   "Z3 native interface"),
    "nativez3-opt" -> (() => hasNativeZ3, Seq("smt-z3-opt"),                                   "Z3 native interface"),
    "unrollz3"     -> (() => hasNativeZ3, Seq("smt-z3", "smt-cvc4", "smt-cvc5", "princess"),   "Z3 native interface"),
    "inv-eld"      -> (() => NativeImageFlags.WITH_ELDARICA, Seq("inv-z3"),                      "Eldarica solver"),
    "princess"     -> (() => NativeImageFlags.WITH_PRINCESS, Seq("nativez3", "smt-z3"),          "Princess solver"),
    "smt-princess" -> (() => NativeImageFlags.WITH_PRINCESS, Seq("nativez3", "smt-z3"),          "Princess solver"),
    "vik"          -> (() => NativeImageFlags.WITH_VIK, Seq("princess", "smt-z3"),              "Vik solver"),
    "smt-vik"      -> (() => NativeImageFlags.WITH_VIK, Seq("smt-princess", "smt-z3"),            "Vik solver")
  )

  def getFromName(finalName: String, nonIncremental: Boolean)
                 (p: Program, ctx: Context, model: p.Model)
                 (enc: ProgramTransformer {
                    val sourceProgram: p.type
                    val targetProgram: Program { val trees: inox.trees.type }
                  })(using sem: p.Semantics): Option[SolverFactory { val program: p.type; type S <: TimeoutSolver { val program: p.type } }] = {
    finalName match {
      case "nativez3" => Some(create(p)(finalName, {
        class NativeZ3Impl(override val program: p.type)
                          (override val enc: transformers.ProgramTransformer {
                            val sourceProgram: program.type
                            val targetProgram: Program { val trees: inox.trees.type }
                          })
          extends z3.NativeZ3Solver(program)(program, ctx, enc)
            with TimeoutSolver
            with tip.TipDebugger {

          // encoder is from TipDebugger and enc from AbstractUnrollingSolver
          override protected val encoder = enc

          override protected def partialModel = model
        }
        () => new NativeZ3Impl(p)(enc)
      }))

      case "nativez3-opt" => Some(create(p)(finalName, {
        // Override of `program` is needed as we need to have `program: p.type`
        class NativeZ3OptImpl(override val program: p.type)
          extends z3.Z3Unrolling(program)(program, ctx, enc) with z3.NativeZ3Optimizer with TimeoutSolver {
          override protected def partialModel = model
        }

        () => new NativeZ3OptImpl(p)
      }))

      case "unrollz3" => Some(create(p)(finalName, {
        class UnrollZ3Impl(override val program: p.type)
                          (override val enc: transformers.ProgramTransformer {
                            val sourceProgram: program.type
                            val targetProgram: Program { val trees: inox.trees.type }
                          })
          extends AbstractUnrollingSolver(program, ctx, enc)(fullEncoder => theories.Z3(fullEncoder.targetProgram))
            with UnrollingSolver
            with TimeoutSolver
            with tip.TipDebugger { self =>

          class Underlying(override val program: targetProgram.type)
            extends z3.UninterpretedZ3Solver(targetProgram, ctx)

          protected val underlying = nonIncrementalWrap(ctx, nonIncremental)(targetProgram)(finalName, targetSemantics, () => new Underlying(targetProgram))

          // encoder is from TipDebugger and enc from AbstractUnrollingSolver
          override protected val encoder = enc

          override protected def partialModel = model

          override def resourceLimitReached: Boolean = underlying.resourceLimitReached
        }

        () => new UnrollZ3Impl(p)(enc)
      }))

      case "inv-eld" if NativeImageFlags.WITH_ELDARICA => Some(create(p)(finalName, {
        val emptyEnc = ProgramEncoder.empty(enc.targetProgram)
        class SMTEldaricaImpl(override val program: enc.targetProgram.type)
          extends AbstractInvariantSolver (program, ctx)(program)(emptyEnc)(emptyEnc)(using program.getSemantics, emptyEnc.targetProgram.getSemantics)
            with InvariantSolver
            with TimeoutSolver
            with tip.TipDebugger {

          override val name = "inv-eld" 

          class Underlying(override val program: targetProgram.type)
            extends smtlib.SMTLIBSolver(program, context)
              with smtlib.EldaricaSolver

          override protected val underlyingHorn = Underlying(targetProgram)

          // encoder is from TipDebugger and enc from AbstractUnrollingSolver
          override protected val encoder = emptyEnc
        }

        class EncodedImpl(program: p.type, enc: transformers.ProgramTransformer {
                         val sourceProgram: program.type
                         val targetProgram: Program { val trees: inox.trees.type }
                       }, underlying: Solver {val program: enc.targetProgram.type}) 
              extends EncodingSolver(program, enc, underlying) with TimeoutSolver

        () => new EncodedImpl(p, enc, SMTEldaricaImpl(enc.targetProgram))
      }))

      case "princess" if NativeImageFlags.WITH_PRINCESS => Some(create(p)(finalName, {
        class PrincessImpl(override val program: p.type)
          extends princess.PrincessSolver(p)(p, ctx, enc) with TimeoutSolver {
          override protected def partialModel = model
        }

        () => new PrincessImpl(p)
      }))

      case "smt-princess" if NativeImageFlags.WITH_PRINCESS => Some(create(p)(finalName, {
        val ev = sem.getEvaluator(using ctx)
        class SMTPrincessImpl(override val program: p.type)
                             (override val enc: ProgramTransformer {
                               val sourceProgram: program.type
                               val targetProgram: Program { val trees: inox.trees.type }
                             })
          // The strings of Princess's SMT-LIB interpreter have the characters of the BMP (see `SMTPrincessSolver`)
          extends AbstractUnrollingSolver(program, ctx, enc)(fullEncoder =>
            theories.Princess(fullEncoder, nativeStrings = maxStringChar(ctx.options) == 0xFFFF)(ev))
            with UnrollingSolver
            with TimeoutSolver
            with tip.TipDebugger {

          class Underlying(override val program: targetProgram.type)
            extends smtlib.SMTLIBSolver(program, ctx) with princess.SMTPrincessSolver

          protected val underlying = new Underlying(targetProgram)

          override protected val encoder = enc
          override protected def partialModel = model
          override def getSmtLibFileId: Option[Int] = underlying.getSmtLibFileId
        }

        () => new SMTPrincessImpl(p)(enc)
      }))

      case "vik" if NativeImageFlags.WITH_VIK => Some(create(p)(finalName, {
        val ev = sem.getEvaluator(using ctx)
        class VikImpl(override val program: p.type)
                     (override val enc: ProgramTransformer {
                       val sourceProgram: program.type
                       val targetProgram: Program { val trees: inox.trees.type }
                     })
          extends AbstractUnrollingSolver(program, ctx, enc)(fullEncoder => theories.Vik(fullEncoder)(ev))
            with UnrollingSolver
            with TimeoutSolver
            with tip.TipDebugger {

          class Underlying(override val program: targetProgram.type)
            extends vik.VikSolver(program, ctx)

          protected val underlying = new Underlying(targetProgram)

          override protected val encoder = enc
          override protected def partialModel = model
          override def resourceLimitReached: Boolean = underlying.resourceLimitReached
        }

        () => new VikImpl(p)(enc)
      }))

      case "smt-vik" if NativeImageFlags.WITH_VIK => Some(create(p)(finalName, {
        val ev = sem.getEvaluator(using ctx)
        class SMTVikImpl(override val program: p.type)
                        (override val enc: ProgramTransformer {
                          val sourceProgram: program.type
                          val targetProgram: Program { val trees: inox.trees.type }
                        })
          extends AbstractUnrollingSolver(program, ctx, enc)(fullEncoder => theories.Vik(fullEncoder)(ev))
            with UnrollingSolver
            with TimeoutSolver
            with tip.TipDebugger {

          class Underlying(override val program: targetProgram.type)
            extends smtlib.SMTLIBSolver(program, ctx) with vik.SMTVikSolver

          protected val underlying = new Underlying(targetProgram)

          override protected val encoder = enc
          override protected def partialModel = model
          override def getSmtLibFileId: Option[Int] = underlying.getSmtLibFileId
          override def resourceLimitReached: Boolean = underlying.resourceLimitReached
        }

        () => new SMTVikImpl(p)(enc)
      }))

      case "princess" | "smt-princess" | "vik" | "smt-vik" | "inv-eld" =>
        throw FatalError(s"Solver $finalName is not included in this build of Inox")

      case _ => None
    }
  }
}
