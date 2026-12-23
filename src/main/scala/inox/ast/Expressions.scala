/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package ast

import inox.collections.*

import scala.collection.immutable.BitSet

/** Expression definitions for Pure Scala.
  *
  * Every expression in Inox inherits from [[Expressions.Expr]].
  * Expressions can be manipulated with functions in [[Constructors]] and [[ExprOps]].
  *
  * If you are looking for things such as function or class definitions,
  * please have a look in [[inox.ast.Definitions]].
  *
  * @define encodingof Encoding of
  * @define noteBitvector (32-bit vector)
  * @define noteReal (Real)
  */
trait Expressions { self: Trees =>

  /** Represents an expression in Inox. */
  abstract class Expr extends Tree with Typed

  /** Trait which gets mixed-in to expressions without subexpressions */
  trait Terminal {
    self: Expr =>
  }


  /** Local assumption
    *
    * @param pred The predicate to be assumed
    * @param body The expression following `assume(pred)`
    */
  sealed case class Assume(pred: Expr, body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkProposition(pred, body.getTpe(stripRefinements))
  }


  /** Variable
    *
    * @param id The identifier of this variable
    */
  sealed case class Variable(id: Identifier, tpe: Type, flags: Seq[Flag])
    extends Expr with Terminal with VariableSymbol {

    /** Transforms this [[Variable]] into a [[Definitions.ValDef ValDef]] */
    def toVal = to[ValDef]
    def freshen = copy(id.freshen)

    override def equals(that: Any) = super[VariableSymbol].equals(that)
    override def hashCode = super[VariableSymbol].hashCode

    def copy(id: Identifier = id, tpe: Type = tpe, flags: Seq[Flag] = flags) =
      Variable(id, tpe, flags).copiedFrom(this)
  }

  object Variable {
    def fresh(name: String, tpe: Type, alwaysShowUniqueID: Boolean = false) =
      Variable(FreshIdentifier(name, alwaysShowUniqueID), tpe, Seq.empty)
  }


  /** $encodingof `val ... = ...; ...`
    *
    * @param vd The ValDef used in body, defined just after '''val'''
    * @param value The value assigned to the identifier, after the '''=''' sign
    * @param body The expression following the ``val ... = ... ;`` construct
    * @see [[SymbolOps.let the let constructor]]
    */
  sealed case class Let(vd: ValDef, value: Expr, body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamType(value, vd.getType, body.getTpe(stripRefinements))
  }

  /* Higher-order Functions */

  /** $encodingof `callee(args...)`, where [[callee]] is an expression of a function type (not a method) */
  sealed case class Application(callee: Expr, args: Seq[Expr]) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      val calleTpe = if (stripRefinements) callee.getType else callee.getTpe(stripRefinements = false).stripToplevelRefinement
      calleTpe match {
        // the arguments must be accepted by the function: a boolean parameter can't be given
        // a proposition. The result keeps the callee's refinements (`checkParamTypes` strips them)
        case FunctionType(from, to) if args.size == from.size &&
            (args zip from).forall((arg, tpe) => s.isSubtypeOf(arg.getType, tpe.getType)) => to
        // case PiType(params, to) => ???
        case _ => Untyped
      }
    }
  }

  /** $encodingof `(args) => body` */
  sealed case class Lambda(params: Seq[ValDef], body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      FunctionType(params.map(_.getTpe(stripRefinements)), body.getTpe(stripRefinements)).getTpe(stripRefinements)

    def paramSubst(realArgs: Seq[Expr]) = {
      require(realArgs.size == params.size)
      (params zip realArgs).toOrderedMap
    }

    def withParamSubst(realArgs: Seq[Expr], e: Expr) = {
      exprOps.replaceFromSymbols(paramSubst(realArgs), e)
    }
  }

  /** $encodingof `forall(...)` (universal quantification)
    *
    * A quantifier is a boolean or a proposition, depending on the [[QuantifierMode]] of the
    * symbols it is typed under. One can't quantify over propositions. */
  sealed case class Forall(params: Seq[ValDef], body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type =
      if (params.exists(vd => s.containsProposition(vd.getType))) Untyped
      else s.modes.quantifiers match {
        case QuantifierMode.Boolean => body.getTpe(stripRefinements)
        case QuantifierMode.Propositional => checkProposition(body, PropType())
      }
  }

  /** $encodingof a call to an uninterpreted function `id` at the type arguments `tps`, which
    * returns an arbitrary value of the result type of `tpe`, with equal results on equal arguments.
    *
    * The function needs no definition in the program: it is only known through
    * its calls, and models give it a value at `tps` (see [[inox.Model.interpretations]]). The type arguments
    * are part of the call, so instantiating the type parameters they mention instantiates the call.
    * All calls to `id` must have the same type parameters in `tps` and the same `tpe` up to the
    * instantiation of these type parameters.
    *
    * @param id The uninterpreted function
    * @param tps The type arguments of the function
    * @param args The arguments of the call
    * @param tpe The type of the function at `tps`: a [[PiType]] whose result type may refer to its
    *            parameters, which the call binds to `args`, or a [[FunctionType]]
    */
  sealed case class UninterpretedCall(id: Identifier, tps: Seq[Type], args: Seq[Expr], tpe: Type)
    extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      def accepts(formal: Seq[Type]): Boolean =
        args.size == formal.size && (args zip formal).forall((arg, tpe) => s.isSubtypeOf(arg.getType, tpe.getType))
      tpe match {
        case FunctionType(from, to) if accepts(from) => to.getTpe(stripRefinements)
        case PiType(params, to) if accepts(params.map(_.tpe)) =>
          typeOps.replaceFromSymbols((params zip args).toOrderedMap, to).getTpe(stripRefinements)
        case _ => Untyped
      }
    }
  }

  /** $encodingof an error, i.e. a program point that must never be reached.
    *
    * Errors have any type. Evaluating one fails with `message`, and solvers never consider
    * a path that reaches one (as for `assume(false)`).
    *
    * @param tpe The type of this expression
    * @param message The message that evaluating this error fails with
    */
  sealed case class Error(tpe: Type, message: String) extends Expr with Terminal {
    override def getTpe(stripRefinements: Boolean)(using Symbols): Type = tpe.getTpe(stripRefinements)
  }

  /* Control flow */

  /** $encodingof  `function(...)` (function invocation) */
  sealed case class FunctionInvocation(id: Identifier, tps: Seq[Type], args: Seq[Expr])
    extends Expr with CachingTyped {

    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      s.lookupFunction(id)
        .filter(fd => tps.size == fd.tparams.size && args.size == fd.params.size)
        .map(_.typed(tps))
        // equality at a type parameter is a boolean, so it can't be a type of propositions
        .filter(_ => !tps.exists(tp => s.containsProposition(tp.getType)))
        .map(tfd => checkParamTypes(args, tfd.params.map(_.getType), tfd.getTpe(stripRefinements)))
        .getOrElse(Untyped)
    }

    def tfd(using s: Symbols): TypedFunDef = s.getFunction(id, tps)

    def inlined(using s: Symbols): Expr = {
      val tfd = this.tfd
      exprOps.freshenLocals((tfd.params zip args).foldRight(tfd.fullBody) {
        case ((vd, e), body) => s.let(vd, e, body)
      })
    }
  }

  /** $encodingof `if(...) ... else ...` */
  sealed case class IfExpr(cond: Expr, thenn: Expr, elze: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      if (s.isSubtypeOf(cond.getType, BooleanType())) s.leastUpperBound(thenn.getTpe(stripRefinements), elze.getTpe(stripRefinements))
      // the branches of a condition that is a proposition must be propositions, or functions
      // that return propositions, so that no value depends on it
      else if (cond.getType == PropType()) getPropositionalType(thenn, elze) match {
        case Untyped =>
          val lub = s.leastUpperBound(thenn.getTpe(stripRefinements), elze.getTpe(stripRefinements))
          if (s.carriesProposition(lub.getType)) lub else Untyped
        case _ => PropType()
      }
      else Untyped
    }
  }


  /** Literals */

  sealed abstract class Literal[+T] extends Expr with Terminal {
    val value: T
  }

  /** $encodingof a character literal */
  sealed case class CharLiteral(value: Char) extends Literal[Char] {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = CharType()
  }

  /** $encodingof a n-bit bitvector literal */
  sealed case class BVLiteral(signed: Boolean, value: BitSet, size: Int) extends Literal[BitSet] {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = BVType(signed, size)
    def toBigInt: BigInt = {
      val res = value.foldLeft(BigInt(0))((res, i) => res + BigInt(2).pow(i-1))
      if (signed && value(size))
        res - BigInt(2).pow(size)
      else
        res
    }
  }

  object BVLiteral {
    def apply(signed: Boolean, bi: BigInt, size: Int): BVLiteral = {
      assert(bi >= 0 || signed, "You can only create an unsigned BVLiteral from a non-negative number.")
      def extract(bi: BigInt): BitSet = (1 to size).foldLeft(BitSet.empty) {
        case (res, i) => if ((bi & BigInt(2).pow(i-1)) > 0) res + i else res
      }

      val bitSet = if (bi >= 0 || !signed) extract(bi) else {
        val bs = extract(-bi)
        (1 to size).foldLeft((BitSet.empty, false)) { case ((res, seen1), i) =>
          if (bs(i) && !seen1) (res + i, true)
          else (if (!seen1 || bs(i)) res else res + i, seen1)
        }._1
      }

      BVLiteral(signed, bitSet, size)
    }
  }

  object Int8Literal {
    def apply(x: Byte): BVLiteral = BVLiteral(true, BigInt(x), 8)
    def unapply(e: Expr): Option[Byte] = e match {
      case b @ BVLiteral(true, _, 8) => Some(b.toBigInt.toByte)
      case _ => None
    }
  }

  object Int16Literal {
    def apply(x: Short): BVLiteral = BVLiteral(true, BigInt(x), 16)
    def unapply(e: Expr): Option[Short] = e match {
      case b @ BVLiteral(true, _, 16) => Some(b.toBigInt.toShort)
      case _ => None
    }
  }

  object Int32Literal {
    def apply(x: Int): BVLiteral = BVLiteral(true, BigInt(x), 32)
    def unapply(e: Expr): Option[Int] = e match {
      case b @ BVLiteral(true, _, 32) => Some(b.toBigInt.toInt)
      case _ => None
    }
  }

  object Int64Literal {
    def apply(x: Long): BVLiteral = BVLiteral(true, BigInt(x), 64)
    def unapply(e: Expr): Option[Long] = e match {
      case b @ BVLiteral(true, _, 64) => Some(b.toBigInt.toLong)
      case _ => None
    }
  }

  /** $encodingof an infinite precision integer literal */
  sealed case class IntegerLiteral(value: BigInt) extends Literal[BigInt] {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = IntegerType()
  }

  /** $encodingof a fraction literal
    *
    * A fraction literal is in lowest terms, with a positive denominator, whatever numbers it was
    * built from: literals are then equal iff they are the same real. A denominator of zero, which
    * stands for a division by zero, is left as it is, with its numerator.
    */
  sealed case class FractionLiteral private (numerator: BigInt, denominator: BigInt) extends Literal[(BigInt, BigInt)] {
    val value = (numerator, denominator)
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = RealType()
  }

  object FractionLiteral {
    def apply(numerator: BigInt, denominator: BigInt): FractionLiteral =
      if (denominator == 0) new FractionLiteral(numerator, denominator)
      else {
        val divisor = numerator.gcd(denominator) * denominator.signum
        new FractionLiteral(numerator / divisor, denominator / divisor)
      }
  }

  /** $encodingof a floating point literal
    *
    * The bits of `value` are numbered from 1, the least significant. As in SMT-LIB, a format has a
    * single NaN, so a NaN literal always has the bits of [[FPLiteral.NaN]], whatever bits it was
    * built from: literals are then equal iff they are the same value.
    */
  sealed case class FPLiteral private (exponent: Int, significand: Int, value: BitSet) extends Literal[BitSet] {
    override def getTpe(stripRefinements: Boolean)(using Symbols) = FPType(exponent, significand)
    def toBV: BVLiteral = BVLiteral(true, value, exponent + significand)
  }

  object FPLiteral {
    def apply(exponent: Int, significand: Int, value: BitSet): FPLiteral = {
      // NaNs have all the exponent bits set, and a non-zero fraction
      val isNaN =
        (significand until exponent + significand).forall(value) && (1 until significand).exists(value)
      new FPLiteral(exponent, significand, if (isNaN) nanBits(exponent, significand) else value)
    }
    private def nanBits(exponent: Int, significand: Int) = BitSet(Range(significand - 1, exponent + significand)*)

    def fromBV(exponent: Int, significand: Int, bv: BVLiteral): FPLiteral = FPLiteral(exponent, significand, bv.value)
    def plusZero(exponent: Int, significand: Int) = FPLiteral(exponent, significand, BitSet.empty)
    def minusZero(exponent: Int, significand: Int) = FPLiteral(exponent, significand, BitSet(exponent + significand))
    def NaN(exponent: Int, significand: Int) = FPLiteral(exponent, significand, nanBits(exponent, significand))
    def minusInfinity(exponent: Int, significand: Int) = FPLiteral(exponent, significand, BitSet(Range(significand, exponent + significand + 1)*))
    def plusInfinity(exponent: Int, significand: Int) = FPLiteral(exponent, significand, BitSet(Range(significand, exponent + significand)*))
  }

  object Float32Literal {
    def apply(value: Float): FPLiteral = FPLiteral.fromBV(8, 24, Int32Literal(java.lang.Float.floatToIntBits(value)))

    def unapply(e: Expr): Option[Float] = e match {
      case f @ FPLiteral(8, 24, b) if b.maxOption.getOrElse(-1) <= 32 =>
        f.toBV match {
          case Int32Literal(i) => Some(java.lang.Float.intBitsToFloat(i))
          case _ => None
        }
      case _ => None
    }
  }

  object Float64Literal {
    def apply(value: Double): FPLiteral = FPLiteral.fromBV(11, 53, Int64Literal(java.lang.Double.doubleToLongBits(value)))

    def unapply(e: Expr): Option[Double] = e match {
      case f @ FPLiteral(11, 53, b) if b.maxOption.getOrElse(-1) <= 64 =>
        f.toBV match {
          case Int64Literal(i) => Some(java.lang.Double.longBitsToDouble(i))
          case _ => None
        }
      case _ => None
    }
  }

  /** $encodingof a boolean literal '''true''' or '''false''' */
  sealed case class BooleanLiteral(value: Boolean) extends Literal[Boolean] {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = BooleanType()
  }

  /** $encodingof a string literal
    *
    * As in SMT-LIB, a string is a sequence of characters that are Unicode code points, from 0 to
    * [[StringLiteral.MaxCodePoint]] (0x2FFFF). The solvers can be restricted to the BMP with `--strings-bmp`.
    *
    * A literal built from a Java string has a character for each of its UTF-16 code units, as on the JVM:
    * `StringLiteral("😀")` is the two characters 0xD83D and 0xDE00, unlike
    * `StringLiteral.fromUTF8("😀".getBytes(UTF_8))`, which is the single character 0x1F600. For compatibility with
    * literals that held Java strings, the pattern `StringLiteral(s)` matches the Java string of the
    * characters: match the literal by type and use `value` for the characters.
    */
  sealed case class StringLiteral(value: Seq[Int]) extends Literal[Seq[Int]] {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = StringType()

    /** The Java string of these characters. Characters outside of the BMP become surrogate pairs, so the
      * result is only read back to the same characters from its code points, with [[StringLiteral.fromUTF8]] for example.
      */
    def toJavaString: String = {
      val sb = new java.lang.StringBuilder
      value.foreach(sb.appendCodePoint)
      sb.toString
    }
  }

  object StringLiteral {
    /** The largest character of SMT-LIB strings. */
    val MaxCodePoint: Int = 0x2FFFF

    /** The literal with a character for each UTF-16 code unit of `s`, as on the JVM. */
    def apply(s: String): StringLiteral = StringLiteral(s.map(_.toInt))

    /** The literal of the code points that the UTF-8 bytes `bytes` encode. Malformed sequences are
      * replaced by U+FFFD, as by `new String(bytes, UTF_8)`.
      */
    def fromUTF8(bytes: Array[Byte]): StringLiteral =
      StringLiteral(new String(bytes, java.nio.charset.StandardCharsets.UTF_8).codePoints.toArray.toSeq)

    /** Matches a literal as the Java string of its characters (see [[StringLiteral.toJavaString]]), as
      * when literals held Java strings. Match the literal by type and use `value` for its characters.
      */
    def unapply(s: StringLiteral): Some[String] = Some(s.toJavaString)
  }

  /** $encodingof the unit literal `()` */
  sealed case class UnitLiteral() extends Literal[Unit] {
    val value = ()
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = UnitType()
  }

  /** Generic values. Represent values of the generic type `tp`.
    * This is useful e.g. to present counterexamples of generic types.
    */
  sealed case class GenericValue(tp: TypeParameter, id: Int) extends Expr with Terminal {
    def getTpe(stripRefinements: Boolean)(using Symbols): Type = tp.getTpe(stripRefinements)
  }

  /** $encodingof `ct(args...)`
    *
    * @param ct The case class name and inherited attributes
    * @param args The arguments of the case class
    */
  sealed case class ADT(id: Identifier, tps: Seq[Type], args: Seq[Expr]) extends Expr with CachingTyped {

    def getConstructor(using s: Symbols) = s.getConstructor(id, tps)

    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type =
      s.lookupConstructor(id).flatMap { cons =>
        s.lookupSort(cons.sort)
          .filter(_.tparams.size == tps.size)
          .flatMap { sort =>
            sort.typed(tps).constructors
              .find(_.id == id)
              .filter(_.fields.size == args.size)
              .map(tcons => checkParamTypes(args, tcons.fields.map(_.getType), ADTType(sort.id, tps)))
          }
      }.getOrElse(Untyped)
  }

  /** $encodingof `.isInstanceOf[...]` */
  sealed case class IsConstructor(expr: Expr, id: Identifier) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = getADTType(expr) match {
      case ADTType(sort, _) => (s.lookupSort(sort), s.lookupConstructor(id)) match {
        case (Some(sort), Some(cons)) if sort.id == cons.sort => BooleanType()
        case _ => Untyped
      }
      case _ => Untyped
    }
  }

  /** $encodingof `value.selector` where value is of a case class type
    *
    * If you are not sure about the requirement you should use
    * [[SymbolOps.adtSelector the adtSelector constructor]]
    */
  sealed case class ADTSelector(adt: Expr, selector: Identifier) extends Expr with CachingTyped {

    def constructor(using Symbols) = {
      val tpe = getADTType(adt).asInstanceOf[ADTType]
      tpe.getSort.constructorOf(selector)
    }

    def selectorIndex(using Symbols) = constructor.definition.selectorID2Index(selector)

    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      val adtType = if stripRefinements then getADTType(adt) else adt.getTpe(stripRefinements = false).stripToplevelRefinement
      adtType match {
        case ADTType(id, tps) =>
          s.lookupSort(id)
            .filter(_.tparams.size == tps.size)
            .map(_.typed(tps)).toSeq
            .flatMap(_.constructors.flatMap(_.fields))
            .find(_.id == selector).map(_.getType).getOrElse(Untyped)
        case _ => Untyped
      }
    }
  }

  /** $encodingof `... == ...` */
  sealed case class Equals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      s.leastUpperBound(lhs.getType, rhs.getType) match {
        case Untyped => Untyped
        // an equivalence between propositions, or between values that hold them
        case tpe if s.containsProposition(tpe) =>
          if (s.hasPropositionalEquality(tpe)) PropType() else Untyped
        case _ => BooleanType()
      }
    }
  }


  /* Propositional logic */

  /** $encodingof `... && ...`
    *
    * [[exprs]] must contain at least two elements; if you are not sure about this,
    * you should use [[Constructors.and the and constructor]]
    * or [[Constructors.andJoin the andJoin constructor]]
    */
  sealed case class And(exprs: Seq[Expr]) extends Expr with CachingTyped {
    require(exprs.size >= 2)
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getPropositionalType(exprs*)
  }

  object And {
    def apply(a: Expr, b: Expr): Expr = And(Seq(a, b))
  }

  /** $encodingof `... || ...`
    *
    * [[exprs]] must contain at least two elements; if you are not sure about this,
    * you should use [[Constructors#or the or constructor]] or
    * [[Constructors#orJoin the orJoin constructor]]
    */
  sealed case class Or(exprs: Seq[Expr]) extends Expr with CachingTyped {
    require(exprs.size >= 2)
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getPropositionalType(exprs*)
  }

  object Or {
    def apply(a: Expr, b: Expr): Expr = Or(Seq(a, b))
  }

  /** $encodingof `... ==> ...` (logical implication).
    *
    * @see [[Constructors.implies]]
    */
  sealed case class Implies(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getPropositionalType(lhs, rhs)
  }

  /** $encodingof `!...`
    *
    * @see [[Constructors.not]]
    */
  sealed case class Not(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getPropositionalType(expr)
  }


  /* String Theory */

  /** $encodingof `lhs + rhs` for strings */
  sealed case class StringConcat(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkAllTypes(Seq(lhs, rhs), StringType(), StringType())
  }

  /** $encodingof `lhs.subString(start, end)` for strings */
  sealed case class SubString(expr: Expr, start: Expr, end: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamTypes(Seq(expr, start, end), Seq(StringType(), IntegerType(), IntegerType()), StringType())
  }

  /** $encodingof `lhs.length` for strings */
  sealed case class StringLength(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamType(expr, StringType(), IntegerType())
  }

  /* General arithmetic */

  /** $encodingof `... +  ...` */
  sealed case class Plus(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getRealType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `... -  ...` */
  sealed case class Minus(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getRealType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `- ...` */
  sealed case class UMinus(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(expr) `orElse` getRealType(expr) `orElse` getBVType(expr)
  }

  /** $encodingof `... * ...` */
  sealed case class Times(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getRealType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `... /  ...`
    *
    * On integers, this is SMT-LIB's euclidean `div`: the quotient `q` of `x` by `y` satisfies
    * `x == y * q + r` for `0 <= r < |y|`, where `r` is `Modulo(x, y)`. For example, `-7 / 2 == -4`
    * and `7 / -2 == -3`. This differs from Scala's `BigInt./`, which rounds toward zero.
    *
    * On reals, this is SMT-LIB's `/`. Division by zero is unspecified on integers and reals.
    *
    * On bit-vectors, this is SMT-LIB's `bvsdiv` for signed ones and `bvudiv` for unsigned ones, which
    * round toward zero. Division by zero gives a value with all its bits set (1 for a negative signed
    * dividend).
    */
  sealed case class Division(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getRealType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `... %  ...`
    *
    * On bit-vectors, this is SMT-LIB's `bvsrem` for signed bit-vectors, whose result has the sign of
    * the dividend, and `bvurem` for unsigned ones, so that `Division(x, y) * y + Remainder(x, y) == x`.
    * The remainder of a division by zero is the dividend.
    *
    * On integers, this is the remainder of the euclidean [[Expressions.Division]], so that the same
    * identity holds: it is SMT-LIB's `mod`, like [[Expressions.Modulo]], and is never negative.
    */
  sealed case class Remainder(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `... mod  ...`
    *
    * On integers, this is SMT-LIB's `mod`, which never returns a negative number. On bit-vectors, it is
    * SMT-LIB's `bvsmod` for signed ones, whose result has the sign of the divisor, and `bvurem` for
    * unsigned ones. As in SMT-LIB, the modulo of a bit-vector by zero is the dividend.
    *
    * @see [[Expressions.Division]]
    */
  sealed case class Modulo(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      getIntegerType(lhs, rhs) `orElse` getBVType(lhs, rhs)
  }

  /** $encodingof `... < ...`*/
  sealed case class LessThan(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = if (
      getIntegerType(lhs, rhs).isTyped ||
      getRealType(lhs, rhs).isTyped ||
      getBVType(lhs, rhs).isTyped ||
      getCharType(lhs, rhs).isTyped
    ) BooleanType() else Untyped
  }

  /** $encodingof `... > ...`*/
  sealed case class GreaterThan(lhs: Expr, rhs: Expr) extends Expr with CachingTyped{
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = if (
      getIntegerType(lhs, rhs).isTyped ||
      getRealType(lhs, rhs).isTyped ||
      getBVType(lhs, rhs).isTyped ||
      getCharType(lhs, rhs).isTyped
    ) BooleanType() else Untyped
  }

  /** $encodingof `... <= ...`*/
  sealed case class LessEquals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = if (
      getIntegerType(lhs, rhs).isTyped ||
      getRealType(lhs, rhs).isTyped ||
      getBVType(lhs, rhs).isTyped ||
      getCharType(lhs, rhs).isTyped
    ) BooleanType() else Untyped
  }

  /** $encodingof `... >= ...`*/
  sealed case class GreaterEquals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = if (
      getIntegerType(lhs, rhs).isTyped ||
      getRealType(lhs, rhs).isTyped ||
      getBVType(lhs, rhs).isTyped ||
      getCharType(lhs, rhs).isTyped
    ) BooleanType() else Untyped
  }


  /* Bit-vector operations */

  /** $encodingof `~...` $noteBitvector */
  sealed case class BVNot(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(e)
  }

  /** $encodingof `... & ...` $noteBitvector */
  sealed case class BVAnd(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... | ...` $noteBitvector */
  sealed case class BVOr(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... ^ ...` $noteBitvector */
  sealed case class BVXor(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... << ...` $noteBitvector */
  sealed case class BVShiftLeft(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... >> ...` $noteBitvector (arithmetic shift, sign-preserving) */
  sealed case class BVAShiftRight(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... >>> ...` $noteBitvector (logical shift) */
  sealed case class BVLShiftRight(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs)
  }

  /** $encodingof `... .toByte` and other narrowing casts */
  sealed case class BVNarrowingCast(expr: Expr, newType: BVType) extends Expr with CachingTyped {
    // The expression is well typed iff `expr` is well typed and the BVTypes' size match a narrowing cast.
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = cast match {
      case Some((from, to)) => newType
      case _ => Untyped
    }

    // Returns the pair of sizes from -> to
    def cast(using s: Symbols): Option[(Int, Int)] = getBVType(expr) match {
      case BVType(s, from) if s == newType.signed && from > newType.size => Some(from -> newType.size)
      case _ => None
    }
  }

  /** $encodingof `... .toInt` and other widening casts */
  sealed case class BVWideningCast(expr: Expr, newType: BVType) extends Expr with CachingTyped {
    // The expression is well typed iff `expr` is well typed and the BVTypes' size match a widening cast.
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = cast match {
      case Some((from, to)) => newType
      case _ => Untyped
    }

    // Returns the pair of sizes from -> to
    def cast(using s: Symbols): Option[(Int, Int)] = getBVType(expr) match {
      case BVType(s, from) if s == newType.signed && from < newType.size => Some(from -> newType.size)
      case _ => None
    }
  }

  /** Bitvector conversion from unsigned to signed */
  sealed case class BVUnsignedToSigned(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(expr) match {
      case BVType(false, size) => BVType(true, size)
      case _ => Untyped
    }
  }

  /** Bitvector conversion from signed to unsigned */
  sealed case class BVSignedToUnsigned(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(expr) match {
      case BVType(true, size) => BVType(false, size)
      case _ => Untyped
    }
  }

  /** Bitvector conversion to an integer */
  sealed case class BVToInt(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(expr) match {
      case _: BVType => IntegerType()
      case _ => Untyped
    }
  }

  /** Integer conversion to a bitvector, modulo 2^size */
  sealed case class IntToBV(size: Int, signed: Boolean, expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if size > 0 && getIntegerType(expr).isTyped then BVType(signed, size) else Untyped
  }

  /* FP operations */

  sealed case class FPEquals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(lhs, rhs).isTyped then BooleanType() else Untyped
  }

  sealed case class FPAdd(rm: Expr, lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(lhs, rhs) else Untyped
  }

  sealed case class FPSub(rm: Expr, lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(lhs, rhs) else Untyped
  }

  /** $encodingof `- ...` for FP*/
  sealed case class FPUMinus(expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getFPType(expr)
  }

  sealed case class FPFMA(rm: Expr, e1: Expr, e2: Expr, e3: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(e1, e2, e3) else Untyped
  }

  sealed case class FPMul(rm: Expr, lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(lhs, rhs) else Untyped
  }

  sealed case class FPDiv(rm: Expr, lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(lhs, rhs) else Untyped
  }

  sealed case class FPAbs(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getFPType(e)
  }

  sealed case class FPMax(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getFPType(lhs, rhs)
  }

  sealed case class FPMin(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getFPType(lhs, rhs)
  }

  sealed case class FPRound(rm: Expr, e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(e) else Untyped
  }


  sealed case class Sqrt(rm: Expr, e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped then getFPType(e) else Untyped
  }

  object ToFloat {
    def apply(expr: Expr): Expr = FPCast(8, 24, RoundNearestTiesToEven, expr)
    def unapply(e: Expr): Option[Expr] = e match {
      case FPCast(8, 24, RoundNearestTiesToEven, e) => Some(e)
      case _ => None
    }
  }

  object ToDouble {
    def apply(expr: Expr): Expr = FPCast(11, 53, RoundNearestTiesToEven, expr)
    def unapply(e: Expr): Option[Expr] = e match {
      case FPCast(11, 53, RoundNearestTiesToEven, e) => Some(e)
      case _ => None
    }
  }

  sealed case class FPCast(newExponent: Int, newSignificand: Int, rm: Expr, expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped &&
        (getFPType(expr).isTyped ||
         getBVType(expr).isTyped ||
         getRealType(expr).isTyped)
      then
        FPType(newExponent, newSignificand)
      else Untyped
  }

  sealed case class FPFromBinary(newExponent: Int, newSignificand: Int, expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getBVType(expr).isTyped then FPType(newExponent, newSignificand) else Untyped
  }

  sealed case class FPToBV(size: Int, signed: Boolean, rm: Expr, expr: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getRoundingMode(rm).isTyped && getFPType(expr).isTyped then BVType(signed, size) else Untyped
  }

  object FPToBinary {
    def apply(exponent: Int, significand: Int, expr: Expr): Expr =
      val newVar = Variable.fresh(f"toBinary", BVType(true, exponent + significand), true)
      Assume(
        Equals(FPFromBinary(exponent, significand, newVar), expr),
        newVar
      )
  }


  sealed case class FPToReal(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then RealType() else Untyped
  }

  /** $encodingof `... < ...` for FP */
  sealed case class FPLessThan(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(lhs, rhs).isTyped then BooleanType() else Untyped
  }

  /** $encodingof `... > ...` for FP */
  sealed case class FPGreaterThan(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(lhs, rhs).isTyped then BooleanType() else Untyped
  }

  /** $encodingof `... <= ...` for FP */
  sealed case class FPLessEquals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(lhs, rhs).isTyped then BooleanType() else Untyped
  }

  /** $encodingof `... >= ...` for FP */
  sealed case class FPGreaterEquals(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(lhs, rhs).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsZero(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsInfinite(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsNaN(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsNegative(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsPositive(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsNormal(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }

  sealed case class FPIsSubnormal(e: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      if getFPType(e).isTyped then BooleanType() else Untyped
  }


  /* Rounding modes */
  object RoundTowardZero extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = RoundingMode
  }

  object RoundTowardPositive extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = RoundingMode
  }

  object RoundTowardNegative extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = RoundingMode
  }

  object RoundNearestTiesToEven extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = RoundingMode
  }

  object RoundNearestTiesToAway extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = RoundingMode
  }


  /* Tuple operations */

  /** $encodingof `(..., ....)` (tuple)
    *
    * [[exprs]] should always contain at least 2 elements.
    * If you are not sure about this requirement, you should use
    * [[Constructors.tupleWrap the tupleWrap constructor]]
    *
    * @param exprs The expressions in the tuple
    */
  sealed case class Tuple(exprs: Seq[Expr]) extends Expr with CachingTyped {
    require(exprs.size >= 2)

    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = 
      TupleType(exprs.map(_.getTpe(stripRefinements))).getTpe(stripRefinements)
  }

  /** $encodingof `(tuple)._i`
    *
    * Index is 1-based, first element of tuple is 1.
    * If you are not sure that [[tuple]] is indeed of a TupleType, you should use one of the
    * [[SymbolOps.tupleSelect(t:SymbolOps\.this\.trees\.Expr,index:Int,originalSize:Int)*]]
    * [[SymbolOps.tupleSelect(t:SymbolOps\.this\.trees\.Expr,index:Int,isTuple:Boolean)*]]
    * constructors
    */
  sealed case class TupleSelect(tuple: Expr, index: Int) extends Expr with CachingTyped {
    require(index >= 1)

    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      val tupleType = if stripRefinements then getTupleType(tuple) else tuple.getTpe(stripRefinements).stripToplevelRefinement
      tupleType match {
        case tp @ TupleType(ts) if index <= ts.size => ts(index - 1)
        case _ => Untyped
      }
  }


  /* Set operations */

  /** $encodingof `Set[base](elements)` */
  sealed case class FiniteSet(elements: Seq[Expr], base: Type) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamTypes(elements.map(_.getType), List.fill(elements.size)(base), SetType(base))
  }

  /** $encodingof `set + elem` */
  sealed case class SetAdd(set: Expr, elem: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getSetType(set)(stripRefinements) match {
      case st @ SetType(base) => checkParamType(elem, base.getType, st)
      case _ => Untyped
    }
  }

  /** $encodingof `set.contains(element)` or `set(element)` */
  sealed case class ElementOfSet(element: Expr, set: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols) = getSetType(set)(stripRefinements) match {
      case SetType(base) => checkParamType(element, base.getType, BooleanType())
      case _ => Untyped
    }
  }

  /** $encodingof `set.subsetOf(set2)` */
  sealed case class SubsetOf(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getSetType(lhs, rhs)(stripRefinements) match {
      case st: SetType => BooleanType()
      case _ => Untyped
    }
  }

  /** $encodingof `set & set2` */
  sealed case class SetIntersection(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getSetType(lhs, rhs)(stripRefinements)
  }

  /** $encodingof `set ++ set2` */
  sealed case class SetUnion(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getSetType(lhs, rhs)(stripRefinements)
  }

  /** $encodingof `set -- set2` */
  sealed case class SetDifference(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getSetType(lhs, rhs)(stripRefinements)
  }


  /* Bag operations */

  /** $encodingof `Bag[base](elements)` */
  sealed case class FiniteBag(elements: Seq[(Expr, Expr)], base: Type) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamTypes(
        elements.map(_._1.getType) ++ elements.map(_._2.getType),
        List.fill(elements.size)(base) ++ List.fill(elements.size)(IntegerType()),
        BagType(base)
      )
  }

  /** $encodingof `bag + elem` */
  sealed case class BagAdd(bag: Expr, elem: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBagType(bag, BagType(elem.getTpe(stripRefinements)))(stripRefinements)
  }

  /** $encodingof `bag.get(element)` or `bag(element)` */
  sealed case class MultiplicityInBag(element: Expr, bag: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBagType(bag)(stripRefinements) match {
      case BagType(base) => checkParamType(element, base.getType, IntegerType())
      case _ => Untyped
    }
  }

  /** $encodingof `lhs & rhs` */
  sealed case class BagIntersection(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBagType(lhs, rhs)(stripRefinements)
  }

  /** $encodingof `lhs ++ rhs` */
  sealed case class BagUnion(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBagType(lhs, rhs)(stripRefinements)
  }

  /** $encodingof `lhs -- rhs` */
  sealed case class BagDifference(lhs: Expr, rhs: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBagType(lhs, rhs)(stripRefinements)
  }


  /* Total map operations */

  /** $encodingof `Map[keyType, valueType](key1 -> value1, key2 -> value2 ...)` */
  sealed case class FiniteMap(pairs: Seq[(Expr, Expr)], default: Expr, keyType: Type, valueType: Type)
    extends Expr with CachingTyped {

    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = checkParamTypes(
      pairs.map(_._1.getType) ++ pairs.map(_._2.getType) :+ default.getType,
      List.fill(pairs.size)(keyType) ++ List.fill(pairs.size + 1)(valueType),
      MapType(keyType, valueType)
    )
  }

  /** $encodingof `map.apply(key)` (or `map(key)`) */
  sealed case class MapApply(map: Expr, key: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getMapType(map)(stripRefinements) match {
      case MapType(from, to) => checkParamType(key, from.getType, to)
      case _ => Untyped
    }
  }

  /** $encodingof `map.updated(key, value)` (or `map + (key -> value)`) */
  sealed case class MapUpdated(map: Expr, key: Expr, value: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getMapType(map)(stripRefinements) match {
      case mt @ MapType(from, to) => checkParamType(key, from.getType, getMapType(mt, MapType(from, value.getTpe(stripRefinements)))(stripRefinements))
      case _ => Untyped
    }
  }

  /**
   * Special operation that merges two maps using a set.
   * The resulting map is a map that contains the key-value pairs of map1 for all keys that are in the mask,
   * and the key-value pairs of map2 for all keys that are not in the mask.
   */
  case class MapMerge(mask: Expr, map1: Expr, map2: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = (getMapType(map1, map2)(stripRefinements), getSetType(mask)(stripRefinements)) match {
      case (mt @ MapType(from, to), SetType(mask)) => checkParamType(mask, from.getType, mt)
      case _ => Untyped
    }
  }
}
