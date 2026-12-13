/* Copyright 2009-2018 EPFL, Lausanne */

package inox

import inox.collections.*


import solvers._

import java.io.File

trait MainHelpers {

  protected def getDebugSections: Set[DebugSection] = OrderedSet(
    utils.DebugSectionTimers,
    solvers.DebugSectionSolver,
    solvers.smtlib.DebugSectionSMT,
    tip.DebugSectionTip
  )

  protected final val debugSections = getDebugSections

  object optDebug extends OptionDef[Set[DebugSection]] {
    import OptionParsers._
    val name = "debug"
    val default = OrderedSet[DebugSection]()
    val usageRhs = "d1,d2,..."

    private val debugParser: OptionParser[Set[DebugSection]] = s => {
      if (s == "all") Some(debugSections)
      else debugSections.find(_.name == s).map(OrderedSet(_))
    }

    val parser: String => Option[Set[DebugSection]] = {
      setParser[Set[DebugSection]](debugParser)(_).map(_.flatten)
    }
  }

  object optHelp extends MarkerOptionDef("help")
  object optPrintProgram extends FlagOptionDef("print-program", false)

  abstract class Format
  case object Tip extends Format
  case object SMTLIB3 extends Format
  case class Binary(methodName: Option[String]) extends Format

  object optFormat extends OptionDef[Format] {
    val name: String = "format"
    val usageRhs: String = "tip|smtlib3|binary[:<method-name>]"
    val default: Format = Tip

    private val BinaryRegex = """binary:?(.+)?""".r

    override def parser: OptionParsers.OptionParser[Format] = s => s.toLowerCase match {
      case "tip" => Some(Tip)
      case "smtlib3" | "smt3" => Some(SMTLIB3)
      // Option.apply takes care of potential null in regex match
      case BinaryRegex(methodName) => Some(Binary(Option(methodName)))
      case _ => None
    }
  }

  abstract class ModelFormat
  case object InoxModels extends ModelFormat
  case object SMTLIBModels extends ModelFormat

  object optModelFormat extends OptionDef[ModelFormat] {
    val name: String = "model-format"
    val usageRhs: String = "inox|smtlib"
    val default: ModelFormat = InoxModels

    override def parser: OptionParsers.OptionParser[ModelFormat] = s => s.toLowerCase match {
      case "inox" => Some(InoxModels)
      case "smtlib" => Some(SMTLIBModels)
      case _ => None
    }
  }

  abstract class Category
  case object General extends Category
  case object Solvers extends Category
  case object Evaluators extends Category
  case object Printing extends Category

  protected case class Description(category: Category, description: String)

  protected def getOptions: Map[OptionDef[?], Description] = OrderedMap(
    optHelp -> Description(General, "Show help message"),
    optNoColors -> Description(General, "Disable colored output and non-ascii characters (enable this option for better support in IDEs)"),
    optTimeout -> Description(General, "Set a timeout for the solver (in sec.)"),
    optSelectedSolvers -> Description(General, {
      "Use solvers s1,s2,...\nAvailable: " +
      solvers.SolverFactory.solverNames.toSeq.sortBy(_._1).map {
        case (name, desc) =>
          // f interpolator does not process escape sequence, we workaround that with the following trick.
          // See https://github.com/lampepfl/dotty/issues/11750
          val nl = '\n'
          f"$nl  $name%-14s : $desc"
      }.mkString("") +
      "\nYou can prefix the solvers unrollz3, smt-z3, smt-z3:<exec> and smt-cvc4, with 'no-inc:' to use them in non-incremental mode"
    }),
    optDebug -> Description(General, {
      val sects = debugSections.toSeq.map(_.name).sorted
      val (first, second) = sects.splitAt(sects.length/2 + 1)
      "Enable detailed messages per component.\nAvailable:\n" +
        "  " + first.mkString(", ") + ",\n" +
        "  " + second.mkString(", ")
    }),
    optFormat -> Description(General,
      "Choose input format (if 'binary' also choose method to use as expression). " +
      "Files ending in .smt3 are read as SMT-LIB 3 unless another format is given"),
    optPrintProgram -> Description(Printing, "Print the entire program"),
    ast.optQuantifiers -> Description(Solvers, "Whether quantifiers are booleans, which can be used as values and are evaluated by solvers, or propositions, which can only state specifications"),
    optModelFormat -> Description(Printing,
      "Answer format: 'inox' (default, human readable) or 'smtlib' (one of sat/unsat/unknown on its own line, " +
      "followed for sat by the model as ((x v) ...) with SMT-LIB values)"),
    optPrintInterpretations -> Description(Printing, "Display partial models for interpretations when printing models"),
    ast.optPrintPositions -> Description(Printing, "Attach positions to trees when printing"),
    ast.optPrintUniqueIds -> Description(Printing, "Always print unique ids"),
    ast.optPrintTypes -> Description(Printing, "Attach types to trees when printing"),
    ast.optPrintUnicode -> Description(Printing, "Print unicode characters for mathematical symbols instead of their ASCII variant"),
    solvers.optAssumeChecked -> Description(Solvers, "Assume that all impure expression have been checked"),
    solvers.optNoSimplifications -> Description(Solvers, "Disable selector/quantifier simplifications in solvers"),
    solvers.optStringsBMP -> Description(Solvers, "Restrict the characters of strings to the BMP (0 to 0xFFFF)"),
    solvers.optCheckModels -> Description(Solvers, "Double-check counter-examples with evaluator"),
    solvers.optIgnoreModels -> Description(Solvers, s"Do not request models from solvers.\nOverrides and disables ${optCheckModels.name} and ${unrolling.optFeelingLucky.name}."),
    solvers.optSilentErrors -> Description(Solvers, "Fail silently into UNKNOWN when encountering an error"),
    solvers.unrolling.optUnrollBound -> Description(Solvers, "Maximum number of unroll steps to perform"),
    solvers.unrolling.optUnrollFactor -> Description(Solvers, "Number of unrollings to perform between each interaction with the SMT solver"),
    solvers.unrolling.optFeelingLucky -> Description(Solvers, "Use evaluator to find counter-examples early"),
    solvers.unrolling.optUnrollEvaluation -> Description(Solvers, "Unroll the calls that the evaluation of a model reaches, to find counter-examples early"),
    solvers.unrolling.optLuckyTimeout -> Description(Solvers, s"Time in milliseconds after which a model found by ${unrolling.optFeelingLucky.name} is given up,\nwhen a solver has no resource limit (--z3-rlimit, --cvc4-rlimit, --cvc5-rlimit)"),
    solvers.unrolling.optLuckyWork -> Description(Solvers, s"Scale how much work the validation of a model found by ${unrolling.optFeelingLucky.name} may do when each solver has a\nresource limit, instead of --lucky-timeout: 1.0 is 50000 function calls, and 5 million resource units per check for z3,\n1 million for cvc4 and cvc5, 8 million for Vik and 8 unrollings for each query of the nested solvers"),
    solvers.unrolling.optCheckRules -> Description(Solvers, "Check the clauses of the unrolling against the rules that build them (slow, for testing)"),
    solvers.unrolling.optUnrollAssumptions -> Description(Solvers, "Use unsat-assumptions to drive unfolding while remaining fair"),
    solvers.unrolling.optModelFinding -> Description(Solvers, "Enhance model-finding capabilities of solvers by given aggressivity"),
    solvers.unrolling.optFunctionEquality -> Description(Solvers, "Semantics of equality between first-class functions: none (functions can't be compared), intensional or extensional"),
    solvers.smtlib.optCVC4Options -> Description(Solvers, "Pass extra options to CVC4"),
    solvers.smtlib.optCVC5Options -> Description(Solvers, "Pass extra options to CVC5"),
    solvers.smtlib.optZ3Rlimit -> Description(Solvers, "Set z3's resource limit, in millions of resource units, which may be a fraction such as 0.1 (deterministic alternative to a wall clock timeout, 0 = no limit).\nAt most 4294, larger values are capped.\nThe limit applies to each solver query separately, not to a whole verification condition,\nwhich may take many queries.\nApplies to the solvers that run on z3 (smt-z3, nativez3, unrollz3 and their variants)"),
    solvers.smtlib.optCVC4Rlimit -> Description(Solvers, "Set cvc4's resource limit, in millions of resource units, which may be a fraction such as 0.1 (deterministic alternative to a wall clock timeout, 0 = no limit).\nThe limit applies to each solver query separately, not to a whole verification condition,\nwhich may take many queries.\nOnly applies to the smt-cvc4 solver"),
    solvers.smtlib.optCVC5Rlimit -> Description(Solvers, "Set cvc5's resource limit, in millions of resource units, which may be a fraction such as 0.1 (deterministic alternative to a wall clock timeout, 0 = no limit).\nThe limit applies to each solver query separately, not to a whole verification condition,\nwhich may take many queries.\nOnly applies to the smt-cvc5 solver"),
    solvers.smtlib.optVikRlimit -> Description(Solvers, "Set Vik's resource limit per SMT check, in millions of work units (0 = no limit)."),
    solvers.smtlib.optSMTCache -> Description(Solvers, "Keep the answers of the SMT-LIB solvers in the directory DIR, and answer the queries\nthat a previous run sent the same way from there, without solving them again"),
    solvers.smtlib.cvcSimplesModelOpt -> Description(Solvers, "Use --model-cores=simple with cvc family solvers to produce simpler models when queries are sat"),
    evaluators.optMaxCalls -> Description(Evaluators, "Maximum function invocations allowed during evaluation"),
    evaluators.optIgnoreContracts -> Description(Evaluators, "Don't fail on invalid contracts during evaluation")
  )

  final val options = getOptions

  protected def getCategories: Seq[Category] = {
    General +: (options.map(_._2.category).toOrderedSet - General).toSeq.sortBy(_.toString)
  }

  protected def displayVersion(reporter: Reporter) = {
    reporter.title("Inox solver (https://github.com/epfl-lara/inox)")
    reporter.info(s"Version: ${Build.version}")
  }

  protected def getName: String = "inox"

  protected def displayUsage(reporter: Reporter) = {
    reporter.info("Usage: " +
      Console.BOLD + getName + Console.RESET +
      " [" + Console.UNDERLINED + "OPTION" + Console.RESET + "]... " +
      Console.UNDERLINED + "FILE" + Console.RESET + "..."
    )
  }

  protected def displayHelp(reporter: Reporter, error: Boolean) = {
    val categories = getCategories
    val margin = options.map(_._1.usageDesc.size).max + 2
    var first = true

    for {
      category <- categories
      opts = options.filter(_._2.category == category)
      if opts.nonEmpty
    } {
      if (!first) reporter.info("")
      first = false

      reporter.title(category)
      for ((opt, Description(_, description)) <- opts.toSeq.sortBy(_._1.name)) {
        val default = if (opt.formatDefault.isEmpty) "" else s" (default: ${opt.formatDefault})"
        val desc = if (description.contains('\n')) {
          val first :: rest = description.split('\n').toList: @unchecked
          ((first ++ default) :: rest).mkString("\n")
        } else description ++ default
        val paddedDesc = desc.replaceAll("\n", "\n" + " " * margin)
        reporter.info(s"%-${margin}s".format(opt.usageDesc) ++ paddedDesc)
      }
    }

    exit(error)
  }

  /** The current files on which Inox is running.
    *
    * This option cannot be filled through option parsing and must always be
    * instantiated manually (see [[parseArguments]]). We therefore MUST NOT add
    * it to the [[options]] map!
    */
  object optFiles extends OptionDef[Seq[File]] {
    val name = "files"
    val default = Seq[File]()
    val usageRhs = "No possible usage"
    val parser = { (_: String) => throw FatalError("Unparsable option \"files\"") }
  }

  protected def newReporter(debugSections: Set[DebugSection]): inox.Reporter =
    new DefaultReporter(debugSections)

  protected def parseArguments(args: Seq[String])(using initReporter: Reporter): Context = {
    val opts = args.filter(_.startsWith("--"))

    val files = args.filterNot(_.startsWith("-")).map(new File(_))

    val inoxOptions: Seq[OptionValue[?]] = opts.map { opt =>
      val (name, value) = OptionsHelpers.nameValue(opt) getOrElse initReporter.fatalError(
        s"Malformed option $opt. Options should have the form --name or --name=value"
      )

      // find respective OptionDef, or report an error
      val df = options.keys.find(_.name == name) getOrElse initReporter.fatalError(
        s"Unknown option: $name\nTry the --help option for more information."
      )

      df.parse(value)
    }

    processOptions(files, inoxOptions)
  }

  protected def processOptions(files: Seq[File], inoxOptions: Seq[OptionValue[?]])
                              (using initReporter: Reporter): Context = {

    for ((optDef, values) <- inoxOptions.orderedGroupBy(_.optionDef) if values.size > 1)
      initReporter.fatalError(s"Duplicate option: ${optDef.name}")

    val reporter = newReporter(
      inoxOptions.collectFirst {
        case OptionValue(`optDebug`, sections) => sections.asInstanceOf[Set[DebugSection]]
      }.getOrElse(OrderedSet[DebugSection]())
    )

    reporter.whenDebug(DebugSectionOptions) { debug =>
      debug("Options considered:")
      for (io <- inoxOptions) debug(io.toString)
    }

    Context(
      reporter = reporter,
      options = Options(inoxOptions :+ optFiles(files)),
      interruptManager = new utils.InterruptManager(reporter)
    )
  }

  def exit(error: Boolean) = sys.exit(if (error) 1 else 0)

  def getFilesOrExit(ctx: Context): Seq[File] = {
    val files = ctx.options.findOptionOrDefault(optFiles)
    if (files.isEmpty) {
      ctx.reporter.error(s"Input file was not specified.\nTry the --help option for more information.")
      exit(error = true)
    }
    files
  }

  def setup(args: Array[String]): Context = {
    val initReporter = newReporter(OrderedSet())

    val ctx = try {
      parseArguments(args.toList)(using initReporter)
    } catch {
      case FatalError(msg) =>
        exit(error = true)
    }

    if (ctx.options.findOptionOrDefault(optHelp)) {
      displayVersion(ctx.reporter)
      ctx.reporter.info("")
      displayUsage(ctx.reporter)
      ctx.reporter.info("")
      displayHelp(ctx.reporter, error = false)
    } else {
      ctx.interruptManager.registerSignalHandler()
      ctx
    }
  }
}

object Main extends InoxMain {
  def main(args: Array[String]): Unit = run(args)
}

/** The Inox command line, separate from [[Main]] so that tests can override [[exit]]. */
class InoxMain extends MainHelpers {
  import inox.trees._

  def run(args: Array[String]): Unit = {
    val ctx = setup(args)
    var error: Boolean = false

    for {
      file <- getFilesOrExit(ctx)
      (program, exprOpt, getProof, queryCtx) <- parse(ctx, file)
    } {
      val ctx = queryCtx
      import ctx.{given, _}
      import program._

      if (ctx.options.findOptionOrDefault(optPrintProgram)) {
        ctx.reporter.info(s"Program in $file:\n\n")
        ctx.reporter.info(program.asString)
      }

      exprOpt.foreach { expr =>
        // with a get-proof, the solvers that can produce proofs do so
        val solverCtx = if (getProof) ctx.withOpts(solvers.certificates.optProduceProofs(true)) else ctx
        val sf = ctx.options.findOption(optTimeout) match {
          case Some(to) => program.getSolver(solverCtx).withTimeout(to)
          case None => program.getSolver(solverCtx)
        }

        import SolverResponses._
        val smtlibOutput = ctx.options.findOptionOrDefault(optModelFormat) == SMTLIBModels
        // with a get-proof, an unsat answer comes with the proof
        SimpleSolverAPI(sf).solveSAT(expr, proof = getProof) match {
          case SatWithModel(model) if smtlibOutput =>
            val printer = new tip.ValuePrinter(program, ctx)
            val printed = try Some(printer.model(model.vars)) catch {
              case e: program.trees.UnsupportedTree =>
                reporter.warning(e.getMessage)
                None
            } finally printer.free()
            println(if (printed.isDefined) "sat" else "unknown")
            printed.foreach(println)
            if (printed.isEmpty) error = true
          case Unsat if smtlibOutput =>
            println("unsat")
          case UnsatWithProof(proof) if smtlibOutput =>
            println("unsat")
            println(answer(proof))
          case Unknown if smtlibOutput =>
            println("unknown")
            error = true
          case SatWithModel(model) =>
            reporter.info(s"$file => SAT")
            reporter.info("  " + model.asString.replaceAll("\n", "\n  "))
          case Unsat =>
            reporter.info(s"$file => UNSAT")
          case UnsatWithProof(proof) =>
            reporter.info(s"$file => UNSAT")
            println(answer(proof))
          case Unknown =>
            reporter.info(s"$file => UNKNOWN")
            error = true
        }
      }
    }

    val asciiOnly = ctx.options.findOptionOrDefault(optNoColors)
    ctx.reporter.whenDebug(utils.DebugSectionTimers) { debug =>
      ctx.timers.outputTable(debug, asciiOnly)
    }

    exit(error)
  }

  /** The answer to a `get-proof` after a query that Inox proved: the solver's certificate (see
    * [[solvers.certificates.Certificates]]), or an error that says why there is none. */
  private def answer(proof: Either[String, solvers.certificates.Proof]): String = proof match {
    case Right(certificate) => certificate.toString
    case Left(why) => "(error \"" + why.replace("\"", "\"\"") + "\")"
  }

  /** The queries of `file`, with whether a `get-proof` follows each of them, and the context of
    * each: the options of the command line, with those that the script sets before the query. */
  protected def parse(ctx: Context, file: File): Seq[(InoxProgram, Option[Expr], Boolean, Context)] = {
    // the input formats only have booleans, so the propositions are inferred
    parseFile(ctx, file).map { case (p, e, getProof, options) =>
      val queryCtx = withScriptOptions(ctx, options)
      val quantifiers = queryCtx.options.findOptionOrDefault(ast.optQuantifiers)
      val inference = transformers.PropositionInference(inox.trees)
      val symbols = inference.transform(p.symbols.withQuantifiers(quantifiers))
      (InoxProgram(symbols), e.map(inference.transform(_)(using symbols)), getProof, queryCtx)
    }
  }

  /** `ctx` with the `set-option`s of a script that are options of Inox, such as
    * `(set-option :function-equality extensional)`. The others, such as those of SMT-LIB, are
    * ignored. */
  private def withScriptOptions(ctx: Context, options: Map[String, String]): Context =
    ctx.withOpts(options.toSeq.flatMap { case (name, value) =>
      this.options.keys.find(_.name == name).map(_.parse(value)(using ctx.reporter))
    }*)

  private def parseFile(ctx: Context, file: File): Seq[(InoxProgram, Option[Expr], Boolean, Map[String, String])] =
    ctx.options.findOption(optFormat).getOrElse(if (file.getName.endsWith(".smt3")) SMTLIB3 else Tip) match {
      case SMTLIB3 =>
        smtlib3.Parser(file).parseQueries.map(q => (q.program, Some(q.expr), q.getProof, q.options))

      case Tip =>
        tip.Parser(file).parseQueries.map(q => (q.program, Some(q.expr), q.getProof, q.options))

      case Binary(None) =>
        Seq((InoxProgram(deserializeSymbols(ctx, file)), None, false, OrderedMap.empty))

      case Binary(Some(methodName)) =>
        val symbols = deserializeSymbols(ctx, file)
        Seq(
          (
            InoxProgram(symbols),
            symbols.functions.find(_._1.name == methodName).map(_._2.fullBody),
            false,
            OrderedMap.empty
          )
        )

    }

  private def deserializeSymbols(ctx: Context, file: File): Symbols = {
    import java.io._
    try {
      val serializer = utils.Serializer(inox.trees)
      val in = new FileInputStream(file)
      serializer.deserialize[Symbols](in)
    } catch {
      case _: FileNotFoundException =>
        ctx.reporter.error(s"Input file was not found:\n  $file")
        exit(error = true)
      case _: IOException =>
        ctx.reporter.error(s"Error reading from file:\n  $file")
        exit(error = true)
    }
  }
}
