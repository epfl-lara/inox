/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package certificates

import org.scalatest.funsuite.AnyFunSuite

/** Fast, solver-free combinatorial check of certificate emission across
  * `Ty x Expr/theory x function-equality x (function-types partial|total)`,
  * matching `proofs/lean/feature_matrix.py`. `GenericValue` is excluded as out of scope. */
class FeatureMatrixCertificateSuite extends AnyFunSuite {
  import Certificates.{AppliedRule, Assumed}
  import inox.trees._

  private val natId = FreshIdentifier("Nat")
  private val fracId = FreshIdentifier("Frac")
  private val vdPos = ValDef.fresh("k", IntegerType())
  private val tpT = TypeParameter.fresh("T")
  private val higherOrderFnType =
    FunctionType(Seq(FunctionType(Seq(IntegerType()), IntegerType())), FunctionType(Seq(IntegerType()), IntegerType()))

  // All 20 `Ty` constructors of `proofs/semantics/Inox/Semantics.lean` (no `GenericValue`).
  private val featureTypes: Seq[(String, Type)] = Seq(
    "IntegerType" -> IntegerType(),
    "BooleanType" -> BooleanType(),
    "UnitType" -> UnitType(),
    "CharType" -> CharType(),
    "RealType" -> RealType(),
    "StringType" -> StringType(),
    "BVType(signed)" -> BVType(true, 8),
    "BVType(unsigned)" -> BVType(false, 8),
    "FPType" -> FPType(8, 24),
    "RoundingModeType" -> RoundingMode,
    "TypeParameter" -> tpT,
    "TupleType" -> TupleType(Seq(IntegerType(), BooleanType())),
    "SetType" -> SetType(IntegerType()),
    "BagType" -> BagType(IntegerType()),
    "MapType" -> MapType(IntegerType(), BooleanType()),
    "FunctionType" -> FunctionType(Seq(IntegerType()), BooleanType()),
    "ADTType" -> ADTType(natId, Seq()),
    "RefinementType" -> RefinementType(vdPos, GreaterThan(vdPos.toVariable, IntegerLiteral(BigInt(0)))),
    "PropType" -> PropType(),
    "PiType" -> PiType(Seq(vdPos), IntegerType()),
    "SigmaType" -> SigmaType(Seq(vdPos), BooleanType())
  )

  // Representative theory families matching `proofs/lean/feature_matrix.py`.
  private val theoryCases: Seq[(String, String, Seq[String])] = Seq(
    ("core", "core-bool", Seq("BooleanType")),
    ("arithmetic", "arith-int", Seq("IntegerType", "BooleanType")),
    ("real", "arith-real", Seq("RealType", "BooleanType")),
    ("bitvectors", "bitvectors-unsigned-signed", Seq("BVType(signed)", "BVType(unsigned)", "IntegerType")),
    ("strings", "strings-chars-unit", Seq("StringType", "CharType", "UnitType")),
    ("floating-point", "floating-point-rounding", Seq("FPType", "RoundingModeType", "RealType", "BVType(unsigned)")),
    ("adt", "adt-and-type-parameter", Seq("ADTType", "TypeParameter")),
    ("tuples", "tuples-and-sigma", Seq("TupleType", "SigmaType")),
    ("sets", "sets-basic", Seq("SetType", "IntegerType")),
    ("bags", "bags-basic", Seq("BagType", "IntegerType")),
    ("maps", "maps-basic", Seq("MapType", "SetType", "IntegerType")),
    ("functions", "functions-and-pi", Seq("FunctionType", "PiType", "RefinementType")),
    ("functions", "higher-order-functions", Seq("FunctionType", "IntegerType", "BooleanType")),
    ("quantifiers", "quantifiers-and-propositions", Seq("PropType", "IntegerType", "BooleanType")),
    ("quotients", "quotient-sorts", Seq("ADTType", "RefinementType", "IntegerType", "BooleanType")),
    ("refinements", "let-bound-refinements", Seq("RefinementType", "IntegerType", "BooleanType")),
    ("maps", "finite-key-maps", Seq("MapType", "BooleanType", "IntegerType", "BVType(unsigned)")),
    ("quotients", "quotients-lambda-captures", Seq("ADTType", "RefinementType", "FunctionType", "IntegerType", "BooleanType")),
    ("refinements", "refined-uninterpreted-calls", Seq("RefinementType", "IntegerType", "BooleanType")),
    ("refinements", "scalar-refinement-literals", Seq("RefinementType", "UnitType", "CharType", "RealType", "BVType(unsigned)", "FPType", "RoundingModeType", "StringType", "BooleanType")),
    ("bags", "polymorphic-bags-and-functions", Seq("BagType", "ADTType", "TypeParameter", "IntegerType", "BooleanType")),
    ("adt", "abstract-sort-unused-variable", Seq("TypeParameter", "FunctionType", "ADTType", "BooleanType")),
    ("refinements", "error-in-refinement", Seq("RefinementType", "IntegerType", "BooleanType")),
    ("bitvectors", "bv-signed-unsigned-conversions", Seq("BVType(signed)", "BVType(unsigned)", "IntegerType", "BooleanType")),
    ("quotients", "quotients-in-maps-and-sets", Seq("ADTType", "RefinementType", "MapType", "SetType", "IntegerType", "BooleanType")),
    ("tuples", "nested-tuples-sigma-and-pi", Seq("TupleType", "SigmaType", "PiType", "RefinementType", "IntegerType", "BooleanType")),
    ("bags", "bag-refined-elements", Seq("BagType", "RefinementType", "IntegerType", "BooleanType")),
    ("quotients", "quotient-key-counts-maps", Seq("ADTType", "RefinementType", "MapType", "IntegerType", "BooleanType")),
    ("maps", "finite-key-map-unit-and-bool", Seq("MapType", "UnitType", "BooleanType", "TupleType", "IntegerType")),
    ("refinements", "refined-uninterpreted-domain-and-result", Seq("RefinementType", "IntegerType", "BooleanType")),
    ("refinements", "error-in-nested-refinements", Seq("RefinementType", "IntegerType", "BooleanType")),
    ("floating-point", "fraction-and-nan-literal-eq", Seq("RealType", "FPType", "BooleanType")),
    ("quantifiers", "prop-quantifiers-nested", Seq("PropType", "IntegerType", "BooleanType")),
    ("sets", "outside-sets-extensional", Seq("SetType", "FunctionType", "IntegerType", "BooleanType")),
    ("quotients", "quotient-lambda-capture-tuple-hof", Seq("ADTType", "RefinementType", "FunctionType", "TupleType", "IntegerType", "BooleanType")),
    ("refinements", "guarded-unint-refinement-chain", Seq("RefinementType", "TupleType", "IntegerType", "BooleanType")),
    ("adt", "transitive-congruence-hof-adt", Seq("ADTType", "FunctionType", "TupleType", "IntegerType", "BooleanType")),
    ("quantifiers", "called-predicate-existential-witness", Seq("PropType", "ADTType", "RefinementType", "IntegerType", "BooleanType")),
    ("sets", "disjunctive-blockers-sets-maps", Seq("SetType", "MapType", "ADTType", "IntegerType", "BooleanType")),
    ("quantifiers", "drop-inhabty-prop-pi-sigma", Seq("PropType", "RefinementType", "FunctionType", "PiType", "SigmaType", "MapType", "TupleType", "IntegerType", "BooleanType")),
    ("quotients", "quotient-count-bisim-bag-map", Seq("ADTType", "RefinementType", "BagType", "MapType", "BooleanType", "BVType(unsigned)", "IntegerType")),
    ("bags", "multi-bag-literal-in-refinement", Seq("BagType", "RefinementType", "IntegerType", "BooleanType")),
    ("refinements", "lift-conn-left-assume-let", Seq("RefinementType", "IntegerType", "BooleanType"))
  )

  private val functionEqualities: Seq[String] = Seq("none", "intensional", "extensional")
  private val functionTypesModes: Seq[Boolean] = Seq(false, true)

  private val printer = new Certificates.Printer[String] {
    def printTerms(es: Seq[String]) = Certificates.Printed(es.map(Atom(_)), Seq())
    def printSources(es: Seq[String]) = Certificates.Printed(es.map(Atom(_)), Seq())
    def declarations = Seq()
    def sort(ref: Ref) = None
  }

  private def asserting(term: SExpr): SExpr = SList(Seq(Atom("assert"), term))

  private def emitCertificate(label: String, v: Variable, eqMode: String, totalFunctions: Boolean): Certificate = {
    val sym = Sym(s"v_$label", Ref.Variable(v))
    val refutation = Certificates.Refutation(
      Seq("c0"),
      Seq(Assumed("a0", false)),
      Seq(Certificates.TemplateClauses(Seq("p0"), Seq("c0"), Source.Expression("s0"))),
      Seq(AppliedRule("Root", Seq(Argument("start", Seq("c0"))), None, Seq("c0")))
    )
    val proof = ScriptProof(
      Seq(asserting(sym), asserting(Atom("a0"))),
      Seq(SList(Seq(Atom("assume"), Atom("@p1"), sym)))
    )
    Certificates.certificate(proof, refutation, printer, functionEquality = eqMode, totalFunctions = totalFunctions) match {
      case Right(cert) => cert
      case Left(why) => fail(s"certificate emission failed for $label ($eqMode, total=$totalFunctions): $why")
    }
  }

  test("Certificates emit and parse cleanly across all Ty x function-types x function-equality modes") {
    var count = 0
    for ((tyName, tpe) <- featureTypes) {
      val v = Variable.fresh("x", tpe)
      for (totalFunctions <- functionTypesModes; eqMode <- functionEqualities) {
        val ftLabel = if (totalFunctions) "total" else "partial"
        val cert = emitCertificate(s"$count", v, eqMode, totalFunctions)
        val text = cert.toString
        assert(text.startsWith("(inox-certificate 9\n"), s"$tyName/$eqMode/$ftLabel: $text")
        assert(text.contains(s"(simplifications\n(function-equality $eqMode)\n(function-types $ftLabel)\n)"),
          s"$tyName/$eqMode/$ftLabel: $text")
        assert(!text.contains("GenericValue"), s"$tyName/$eqMode/$ftLabel unexpectedly mentions GenericValue")
        assert(cert.solverSymbols == Seq(s"v_$count" -> Ref.Variable(v)), s"$tyName/$eqMode/$ftLabel")
        SExpr.parse(text) match {
          case Right(_) => ()
          case Left(why) => fail(s"emitted certificate for $tyName/$eqMode/$ftLabel failed to parse: $why\n$text")
        }
        count += 1
      }
    }
    assert(count == featureTypes.size * functionTypesModes.size * functionEqualities.size)
  }

  test("Theory matrix covers all Ty entries and emits valid certificates for both partial and total function-types") {
    val covered = theoryCases.flatMap(_._3).distinct
    val missing = featureTypes.map(_._1).filterNot(covered.contains)
    assert(missing.isEmpty, s"theory matrix missing types: ${missing.mkString(", ")}")

    for ((theory, caseName, tyNames) <- theoryCases; totalFunctions <- functionTypesModes) {
      val eqModes =
        if (theory == "functions" ||
            caseName == "quotients-lambda-captures" ||
            caseName == "outside-sets-extensional" ||
            caseName == "quotient-lambda-capture-tuple-hof" ||
            caseName == "transitive-congruence-hof-adt" ||
            caseName == "drop-inhabty-prop-pi-sigma") functionEqualities
        else Seq("none")
      for (eqMode <- eqModes) {
        val ftLabel = if (totalFunctions) "total" else "partial"
        val headType = featureTypes.find(_._1 == tyNames.head).get._2
        val v = Variable.fresh(theory, headType)
        val cert = emitCertificate(caseName, v, eqMode, totalFunctions)
        val text = cert.toString
        assert(text.contains(s"(function-equality $eqMode)\n(function-types $ftLabel)"),
          s"$theory/$caseName/$eqMode/$ftLabel: $text")
        assert(SExpr.parse(text).isRight, s"$theory/$caseName/$eqMode/$ftLabel did not parse")
      }
    }
  }

  test("Quotient sorts and higher-order function values emit valid certificates without GenericValue") {
    val fracTy = ADTType(fracId, Seq())
    for (totalFunctions <- functionTypesModes) {
      val ftLabel = if (totalFunctions) "total" else "partial"
      val sym = Sym(s"quot_$ftLabel", Ref.QuotientClass(fracTy))
      val refutation = Certificates.Refutation(
        Seq("c0"),
        Seq(Assumed("a0", false)),
        Seq(Certificates.TemplateClauses(Seq("p0"), Seq("c0"), Source.Expression("s0"))),
        Seq(AppliedRule("Root", Seq(Argument("start", Seq("c0"))), None, Seq("c0")))
      )
      val proof = ScriptProof(
        Seq(asserting(sym), asserting(Atom("a0"))),
        Seq(SList(Seq(Atom("assume"), Atom("@p1"), sym)))
      )
      val cert = Certificates.certificate(proof, refutation, printer, functionEquality = "none", totalFunctions = totalFunctions) match {
        case Right(c) => c
        case Left(why) => fail(s"quotient certificate emission failed ($ftLabel): $why")
      }
      val text = cert.toString
      assert(text.contains("quotient-class"), s"quotient/$ftLabel: $text")
      assert(text.contains(s"(function-types $ftLabel)"), s"quotient/$ftLabel: $text")
      assert(!text.contains("GenericValue"), s"quotient/$ftLabel unexpectedly mentions GenericValue")
      assert(SExpr.parse(text).isRight, s"quotient/$ftLabel did not parse: $text")

      val hoVar = Variable.fresh("compose", higherOrderFnType)
      for (eqMode <- functionEqualities) {
        val hoCert = emitCertificate(s"hof_${ftLabel}_$eqMode", hoVar, eqMode, totalFunctions)
        val hoText = hoCert.toString
        assert(hoText.contains(s"(function-equality $eqMode)\n(function-types $ftLabel)"), s"hof/$eqMode/$ftLabel: $hoText")
        assert(!hoText.contains("GenericValue"), s"hof/$eqMode/$ftLabel unexpectedly mentions GenericValue")
        assert(SExpr.parse(hoText).isRight, s"hof/$eqMode/$ftLabel did not parse: $hoText")
      }
    }
  }
}
