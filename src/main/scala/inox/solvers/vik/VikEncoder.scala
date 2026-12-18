/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package solvers
package vik

import ch.epfl.lara.vik.smtlib.{ArithOp, BvCmpOp, BvOp, CmpOp, Command, Formula, Sort, Term}
import inox.collections.*

/** Translates the first-order clauses of Inox's unrolling solver into Vik's surface AST.
  * The session lowers these trees, including bit-vectors and arrays, as they are asserted.
  */
private[vik] final class VikEncoder[P <: Program](val program: P, val context: Context)(emit: Command => Unit)
  extends ADTManagers {
  import context.given
  import program.trees.*
  import program.symbols.{given, *}

  // Persistent maps share their outer entries across scopes. Saving a scope does not walk its terms.
  private case class Scope(
    var terms: LookupMap[Expr, Term] = LookupMap.empty,
    var sorts: LookupMap[Type, Sort] = LookupMap.empty,
    var constructors: LookupMap[ConsType, String] = LookupMap.empty,
    var consByName: LookupMap[String, ConsType] = LookupMap.empty,
    var selectors: LookupMap[(ConsType, Int), String] = LookupMap.empty,
    var vars: OrderedMap[Variable, String] = OrderedMap.empty,
    var dispatch: LookupMap[FunctionType, String] = LookupMap.empty,
    var functions: LookupMap[TypedFunDef, String] = LookupMap.empty,
    var calls: OrderedMap[(Identifier, Seq[Type]), (FunctionType, String)] = OrderedMap.empty,
  )

  private var scopes = List(Scope())
  private def current = scopes.head
  private val names = new SymbolNames
  private val adts = new ADTManager

  def push(): Unit = {
    scopes = current.copy() :: scopes
    adts.push()
  }

  def pop(): Unit = {
    scopes = scopes.tail
    adts.pop()
  }

  def variables: Iterable[(Variable, String)] = current.vars
  def constructor(name: String): Option[ConsType] = current.consByName.get(name)
  def dispatcher(tpe: FunctionType): Option[String] = current.dispatch.get(tpe)
  def calls: Iterable[((Identifier, Seq[Type]), (FunctionType, String))] = current.calls
  def cachedTerms: Int = current.terms.size

  protected def unsupported(t: Tree, reason: String): Nothing =
    throw new UnsupportedTree(t, s"is unsupported by Vik. $reason")

  private def fresh(base: String): String =
    names.fresh("v_" + base.replaceAll("[^a-zA-Z0-9_]", "_"))

  private def declareSort(tpe: Type): Sort = current.sorts.getOrElse(tpe, {
    val sort = tpe match {
      case BooleanType() => Sort.Bool
      case IntegerType() | _: FunctionType => Sort.Int // Closure identities are opaque integers.
      case RealType() => Sort.Real
      case BVType(_, w) if w > 0 => Sort.BitVec(w)
      case CharType() => Sort.BitVec(16)
      case SetType(base) => Sort.Array(declareSort(base), Sort.Bool)
      case BagType(base) => Sort.Array(declareSort(base), Sort.Int)
      case MapType(from, to) => Sort.Array(declareSort(from), declareSort(to))
      case _: ADTType | _: TupleType | _: TypeParameter | UnitType() =>
        adts.declareADTs(tpe, declareDatatypes)
        current.sorts(tpe)
      case _ => unsupported(tpe, "No corresponding sort.")
    }
    current.sorts += tpe -> sort
    sort
  })

  private def declareDatatypes(group: Seq[(Type, DataType)]): Unit = {
    import ch.epfl.lara.vik.smtlib.{Constructor as VikConstructor, Datatype}
    val named = group.toList.map { case (tpe, data) =>
      val name = fresh(data.sym.name)
      current.sorts += tpe -> Sort.Named(name)
      name -> data
    }
    val datatypes = named.map { case (name, data) =>
      Datatype(name, data.cases.toList.map { c =>
        val cons = fresh(c.sym.name)
        current.constructors += c.tpe -> cons
        current.consByName += cons -> c.tpe
        val fields = c.fields.toList.zipWithIndex.map { case ((id, tpe), i) =>
          val selector = fresh(id.name)
          current.selectors += (c.tpe, i) -> selector
          selector -> declareSort(tpe)
        }
        VikConstructor(cons, fields)
      })
    }
    emit(Command.DeclareDatatypes(datatypes))
  }

  private def declareFunction(base: String, from: Seq[Type], to: Type): String = {
    val name = fresh(base)
    emit(Command.DeclareFun(name, from.toList.map(declareSort), declareSort(to)))
    name
  }

  private def application(name: String, args: List[Term]): Term =
    if (args.isEmpty) Term.Const(name) else Term.App(Term.Const(name), args)

  private def cons(tpe: ConsType, args: List[Term]): Term = {
    declareSort(tpe.getType)
    application(current.constructors(tpe), args)
  }

  private def select(tpe: ConsType, index: Int, arg: Term): Term = {
    declareSort(tpe.getType)
    application(current.selectors((tpe, index)), List(arg))
  }

  private def variable(v: Variable): Term = {
    val name = current.vars.getOrElse(v, {
      val name = declareFunction(v.id.name, Nil, v.getType)
      current.vars += v -> name
      name
    })
    Term.Const(name)
  }

  private class Bindings(val names: LookupMap[Identifier, Term]) {
    val terms = MutableOrderedMap.empty[Expr, Term]
  }

  def assertion(e: Expr): Formula = {
    if (e.getType != BooleanType()) unsupported(e, "An assertion must be a well-typed Boolean.")
    asFormula(term(e)(using None))
  }

  private def asFormula(t: Term): Formula = t match {
    case Term.Bool(f) => f
    case _ => Formula.Pred(t)
  }

  private def bool(value: Boolean): Term = Term.Bool(if (value) Formula.True else Formula.False)

  private def formula(e: Expr)(using Option[Bindings]): Formula = asFormula(term(e))

  private def term(e: Expr)(using bindings: Option[Bindings]): Term = bindings match {
    case Some(_) if e.isInstanceOf[Literal[?]] => term(e)(using None)
    case Some(local) => local.terms.getOrElseUpdate(e, translate(e))
    case None => current.terms.getOrElse(e, {
      val translated = translate(e)
      current.terms += e -> translated
      translated
    })
  }

  private def arith(e: Expr, op: ArithOp, bv: BvOp, args: Expr*)(using Option[Bindings]): Term = {
    val ts = args.toList.map(term)
    e.getType match {
      case _: BVType => Term.BvApp(bv, ts)
      case _ => Term.ArithApp(op, ts)
    }
  }

  private def divOrMod(a: Expr, b: Expr, op: ArithOp, signed: BvOp, unsigned: BvOp)
                      (using Option[Bindings]): Term = a.getType match {
    case BVType(s, _) => Term.BvApp(if (s) signed else unsigned, List(term(a), term(b)))
    case RealType() => Term.ArithApp(ArithOp.Div, List(term(a), term(b)))
    case IntegerType() => Term.ArithApp(op, List(term(a), term(b)))
    case _ => unsupported(a, "Expected a numeric operand.")
  }

  private def compare(a: Expr, b: Expr, op: CmpOp, signed: BvCmpOp, unsigned: BvCmpOp)
                     (using Option[Bindings]): Term = {
    val x = term(a)
    val y = term(b)
    Term.Bool(a.getType match {
      case BVType(s, _) => Formula.BvCmp(if (s) signed else unsigned, x, y)
      case CharType() => Formula.BvCmp(unsigned, x, y)
      case _ => Formula.Cmp(op, List(x, y))
    })
  }

  private def array(tpe: Type, default: Term, writes: List[(Term, Term)]): Term =
    writes.foldLeft(Term.ConstArray(declareSort(tpe), default): Term) { case (base, (k, v)) =>
      Term.Store(base, k, v)
    }

  /** The array whose value at each index is the given operation on the input arrays' values. */
  private def pointwise(op: String, elements: List[Sort], arrays: List[Term])(body: List[Term] => Term): Term = {
    val params = elements.zipWithIndex.map { case (sort, i) => s"element_$i" -> sort }
    Term.MapArray(op, params, body(params.map(p => Term.Const(p._1))), arrays)
  }

  private def setMap(op: String, arrays: Term*)(body: List[Formula] => Formula): Term =
    pointwise(op, List.fill(arrays.size)(Sort.Bool), arrays.toList)(ts => Term.Bool(body(ts.map(asFormula))))

  private def bagDifference(a: Term, b: Term, tpe: Type): Term = {
    val elements = List(Sort.Int, Sort.Int)
    val greater = pointwise(">", elements, List(a, b))(ts => Term.Bool(Formula.Cmp(CmpOp.Gt, ts)))
    val minus = pointwise("-", elements, List(a, b))(Term.ArithApp(ArithOp.Sub, _))
    pointwise("ite", Sort.Bool :: elements, List(greater, minus, array(tpe, Term.Numeral(0), Nil))) { ts =>
      Term.Ite(asFormula(ts.head), ts(1), ts(2))
    }
  }

  private def translate(e: Expr)(using bindings: Option[Bindings]): Term = e match {
    case v: Variable => bindings.flatMap(_.names.get(v.id)).getOrElse(variable(v))
    case BooleanLiteral(b) => bool(b)
    case IntegerLiteral(n) => Term.Numeral(n)
    case FractionLiteral(n, d) => Term.ArithApp(ArithOp.Div, List(Term.Numeral(n), Term.Numeral(d)))
    case CharLiteral(c) => Term.Bits(BigInt(c.toInt), 16)
    case lit: BVLiteral if lit.size > 0 => Term.Bits(lit.toBigInt.mod(BigInt(1) << lit.size), lit.size)
    case UnitLiteral() => cons(UnitCons, Nil)
    case GenericValue(tp, n) => cons(TypeParameterCons(tp), List(Term.Numeral(BigInt(n))))

    case Let(v, value, body) =>
      val name = fresh(v.id.name)
      val bound = term(value)
      val parent = bindings.fold(LookupMap.empty[Identifier, Term])(_.names)
      val local = new Bindings(parent.updated(v.id, Term.Const(name)))
      Term.Let(List(name -> bound), term(body)(using Some(local)))

    case Not(x) => Term.Bool(Formula.Not(formula(x)))
    case And(xs) => Term.Bool(Formula.And(xs.toList.map(formula)))
    case Or(xs) => Term.Bool(Formula.Or(xs.toList.map(formula)))
    case Implies(a, b) => Term.Bool(Formula.Implies(List(formula(a), formula(b))))
    case Equals(a, b) if a.getType == BooleanType() => Term.Bool(Formula.Iff(List(formula(a), formula(b))))
    case Equals(a, b) => Term.Bool(Formula.Eq(List(term(a), term(b))))
    case IfExpr(c, a, b) if e.getType == BooleanType() => Term.Bool(Formula.Ite(formula(c), formula(a), formula(b)))
    case IfExpr(c, a, b) => Term.Ite(formula(c), term(a), term(b))

    case UMinus(a) => arith(e, ArithOp.Neg, BvOp.Neg, a)
    case Plus(a, b) => arith(e, ArithOp.Add, BvOp.Add, a, b)
    case Minus(a, b) => arith(e, ArithOp.Sub, BvOp.Sub, a, b)
    case Times(a, b) => arith(e, ArithOp.Mul, BvOp.Mul, a, b)
    case Division(a, b) => divOrMod(a, b, ArithOp.IntDiv, BvOp.Sdiv, BvOp.Udiv)
    case Remainder(a, b) => divOrMod(a, b, ArithOp.Mod, BvOp.Srem, BvOp.Urem)
    case Modulo(a, b) => divOrMod(a, b, ArithOp.Mod, BvOp.Smod, BvOp.Urem)
    case LessThan(a, b) => compare(a, b, CmpOp.Lt, BvCmpOp.Slt, BvCmpOp.Ult)
    case LessEquals(a, b) => compare(a, b, CmpOp.Le, BvCmpOp.Sle, BvCmpOp.Ule)
    case GreaterThan(a, b) => compare(a, b, CmpOp.Gt, BvCmpOp.Sgt, BvCmpOp.Ugt)
    case GreaterEquals(a, b) => compare(a, b, CmpOp.Ge, BvCmpOp.Sge, BvCmpOp.Uge)

    case BVNot(a) => Term.BvApp(BvOp.Not, List(term(a)))
    case BVAnd(a, b) => Term.BvApp(BvOp.And, List(term(a), term(b)))
    case BVOr(a, b) => Term.BvApp(BvOp.Or, List(term(a), term(b)))
    case BVXor(a, b) => Term.BvApp(BvOp.Xor, List(term(a), term(b)))
    case BVShiftLeft(a, b) => Term.BvApp(BvOp.Shl, List(term(a), term(b)))
    case BVAShiftRight(a, b) => Term.BvApp(BvOp.Ashr, List(term(a), term(b)))
    case BVLShiftRight(a, b) => Term.BvApp(BvOp.Lshr, List(term(a), term(b)))
    case BVWideningCast(a, BVType(_, to)) =>
      val BVType(signed, from) = a.getType: @unchecked
      Term.BvApp(if (signed) BvOp.SignExtend(to - from) else BvOp.ZeroExtend(to - from), List(term(a)))
    case BVNarrowingCast(a, BVType(_, to)) => Term.BvApp(BvOp.Extract(to - 1, 0), List(term(a)))
    case BVUnsignedToSigned(a) => term(a)
    case BVSignedToUnsigned(a) => term(a)
    case BVToInt(a) =>
      val BVType(signed, _) = a.getType: @unchecked
      Term.BvApp(if (signed) BvOp.SbvToInt else BvOp.UbvToInt, List(term(a)))
    case IntToBV(w, _, a) => Term.BvApp(BvOp.IntToBv(w), List(term(a)))

    case ADT(id, tps, args) => cons(ADTCons(id, tps.map(_.getType)), args.toList.map(term))
    case s @ ADTSelector(value, _) =>
      val ADTType(_, tps) = value.getType: @unchecked
      select(ADTCons(s.constructor.id, tps), s.selectorIndex, term(value))
    case IsConstructor(value, id) =>
      val tpe @ ADTType(_, tps) = value.getType: @unchecked
      declareSort(tpe)
      Term.Bool(Formula.IsConstructor(current.constructors(ADTCons(id, tps)), term(value)))
    case Tuple(args) => cons(TupleCons(args.map(_.getType)), args.toList.map(term))
    case TupleSelect(value, index) =>
      val TupleType(tps) = value.getType: @unchecked
      select(TupleCons(tps), index - 1, term(value))

    case FunctionInvocation(id, tps, args) =>
      val fd = getFunction(id, tps.map(_.getType))
      val name = current.functions.getOrElse(fd, {
        val name = declareFunction(id.name, fd.params.map(_.getType), fd.getType)
        current.functions += fd -> name
        name
      })
      application(name, args.toList.map(term))
    case UninterpretedCall(id, tps, args, tpe) =>
      val ft @ FunctionType(from, to) = tpe.getType: @unchecked
      val key = id -> tps.map(_.getType)
      val (signature, name) = current.calls.getOrElse(key, {
        val name = declareFunction(id.name, from, to)
        current.calls += key -> (ft -> name)
        (ft, name)
      })
      if (signature != ft) unsupported(e, "Inconsistent signatures for an uninterpreted function.")
      application(name, args.toList.map(term))
    case Application(caller, args) =>
      val ft @ FunctionType(from, to) = caller.getType: @unchecked
      val name = current.dispatch.getOrElse(ft, {
        val name = declareFunction("dynLambda", IntegerType() +: from, to)
        current.dispatch += ft -> name
        name
      })
      application(name, term(caller) :: args.toList.map(term))

    case FiniteMap(pairs, default, _, _) =>
      array(e.getType, term(default), pairs.toList.map { case (k, v) => term(k) -> term(v) })
    case MapUpdated(a, k, v) => Term.Store(term(a), term(k), term(v))
    case MapApply(a, k) => Term.Select(term(a), term(k))
    case MapMerge(mask, a, b) =>
      val MapType(_, value) = a.getType: @unchecked
      val sort = declareSort(value)
      pointwise("ite", List(Sort.Bool, sort, sort), List(term(mask), term(a), term(b))) { ts =>
        Term.Ite(asFormula(ts.head), ts(1), ts(2))
      }

    case FiniteSet(elems, _) => array(e.getType, bool(false), elems.toList.map(term(_) -> bool(true)))
    case ElementOfSet(k, set) => Term.Select(term(set), term(k))
    case SetAdd(set, k) => Term.Store(term(set), term(k), bool(true))
    case SetUnion(a, b) => setMap("or", term(a), term(b))(Formula.Or.apply)
    case SetIntersection(a, b) => setMap("and", term(a), term(b))(Formula.And.apply)
    case SetDifference(a, b) =>
      val complement = setMap("not", term(b))(fs => Formula.Not(fs.head))
      setMap("and", term(a), complement)(Formula.And.apply)
    case SubsetOf(a, b) =>
      val implication = setMap("implies", term(a), term(b))(Formula.Implies.apply)
      Term.Bool(Formula.Eq(List(implication, array(b.getType, bool(true), Nil))))

    case FiniteBag(elems, _) =>
      val zero = Term.Numeral(0)
      val writes = elems.toList.map { case (k, m) =>
        val n = term(m)
        val positive = n match {
          case Term.Numeral(value) => Term.Numeral(value.max(0))
          case _ => Term.Ite(Formula.Cmp(CmpOp.Gt, List(n, zero)), n, zero)
        }
        term(k) -> positive
      }
      array(e.getType, zero, writes)
    case MultiplicityInBag(k, bag) => Term.Select(term(bag), term(k))
    case BagAdd(bag, k) =>
      val a = term(bag)
      val key = term(k)
      Term.Store(a, key, Term.ArithApp(ArithOp.Add, List(Term.Select(a, key), Term.Numeral(1))))
    case BagUnion(a, b) =>
      pointwise("+", List(Sort.Int, Sort.Int), List(term(a), term(b)))(Term.ArithApp(ArithOp.Add, _))
    case BagDifference(a, b) => bagDifference(term(a), term(b), e.getType)
    case BagIntersection(a, b) =>
      val lhs = term(a)
      bagDifference(lhs, bagDifference(lhs, term(b), e.getType), e.getType)
    case _ => unsupported(e, "No translation to Vik's first-order fragment.")
  }
}
