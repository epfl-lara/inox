/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package semantics

import generated.{Semantics => S}

/** Inox's trees in the semantics of `proofs/semantics.md`, as the Scala evaluator generated from
  * it has them, and that evaluator with oracles for what the semantics leaves to quantifiers. */
object Embedding {
  import inox.trees._
  given PrinterOptions = PrinterOptions()

  def list[A](xs: Seq[A]): S.List[A] = xs.foldRight(S.Nil(): S.List[A])(S.Cons(_, _))

  def bitSet(bs: scala.collection.immutable.BitSet): BigInt = bs.foldLeft(BigInt(0))((acc, i) => acc.setBit(i - 1))

  def bits(bv: BVLiteral): BigInt = bitSet(bv.value)

  def chars(s: Seq[Int]): S.List[BigInt] = list(s.map(BigInt(_)))

  /** An Inox type in the semantics, if it is in its fragment. */
  def tpe(t: Type)(using Symbols): Option[S.Type] = t match {
    case IntegerType() => Some(S.IntegerType())
    case BooleanType() => Some(S.BooleanType())
    case UnitType() => Some(S.UnitType())
    case CharType() => Some(S.CharType())
    case RealType() => Some(S.RealType())
    case StringType() => Some(S.StringType())
    case BVType(s, w) => Some(S.BVType(s, BigInt(w)))
    case FPType(e, s) => Some(S.FPType(BigInt(e), BigInt(s)))
    case RoundingMode => Some(S.RoundingModeType())
    case TypeParameter(id, _) => Some(S.TypeParameter(id))
    case TupleType(ts) => types(ts).map(S.TupleType(_))
    case SetType(b) => tpe(b).map(S.SetType(_))
    case BagType(b) => tpe(b).map(S.BagType(_))
    case MapType(f, t) => for (a <- tpe(f); b <- tpe(t)) yield S.MapType(a, b)
    case FunctionType(f, t) => for (a <- types(f); b <- tpe(t)) yield S.FunctionType(a, b)
    case ADTType(id, tps) => types(tps).map(S.ADTType(id, _))
    case RefinementType(vd, prop) => for (b <- tpe(vd.tpe); p <- expr(prop)) yield S.RefinementType(vd.id, b, p)
    case PropType() => Some(S.PropType())
    case PiType(ps, to) => for (a <- paramList(ps); b <- tpe(to)) yield S.PiType(a, b)
    case SigmaType(ps, to) => for (a <- paramList(ps); b <- tpe(to)) yield S.SigmaType(a, b)
    case _ => None
  }

  def types(ts: Seq[Type])(using Symbols): Option[S.List[S.Type]] = {
    val cs = ts.map(tpe)
    if (cs.forall(_.isDefined)) Some(list(cs.flatten)) else None
  }

  def paramList(vds: Seq[ValDef])(using Symbols): Option[S.List[S.Param]] = {
    val cs = vds.map(vd => tpe(vd.tpe).map(S.Param(vd.id, _)))
    if (cs.forall(_.isDefined)) Some(list(cs.flatten)) else None
  }

  /** Whether the values of `t` may contain functions, whose equality is a proposition. */
  def hasFunctions(t: Type)(using Symbols): Boolean = typeOps.exists {
    case _: FunctionType | _: PiType => true
    case _ => false
  }(t)

  /** Whether `e` is a proposition: a quantifier, a term of type `PropType`, a connective,
    * condition, equality or assumption of propositions, or a call of a function whose body is
    * one (apart from its own calls). The semantics has terms of their own for these, which
    * evaluation doesn't decide. */
  def isProposition(e: Expr)(using Symbols): Boolean = isProposition(e, Set.empty, propVars.value)

  /** The equality function of the sort of `t`, where it is a proposition: the equality of two
    * values of the sort is then the call of the function on them, as it is for the solver, and
    * not a comparison that evaluation makes. */
  def propEquality(t: Type)(using Symbols): Option[TypedFunDef] = propEquality(t, Set.empty)

  private def propEquality(t: Type, seen: Set[Identifier])(using symbols: Symbols): Option[TypedFunDef] = t match {
    case adt: ADTType if adt.getSort.definition.isQuotient =>
      val tfd = adt.getSort.definition.quotient.get.typed(adt.tps)
      if (!seen(tfd.id) && isProposition(tfd.fd.fullBody, seen + tfd.id, Set.empty)) Some(tfd) else None
    case _ => None
  }

  /** The variables in scope that are bound to propositions, where `expr` is in the body of
    * their `let`. */
  private val propVars = new scala.util.DynamicVariable[Set[Identifier]](Set.empty)

  private def isProposition(e: Expr, seen: Set[Identifier], vars: Set[Identifier])(using symbols: Symbols): Boolean = e match {
    case _: Forall => true
    case And(es) => es.exists(isProposition(_, seen, vars))
    case Or(es) => es.exists(isProposition(_, seen, vars))
    case Implies(l, r) => isProposition(l, seen, vars) || isProposition(r, seen, vars)
    case Not(a) => isProposition(a, seen, vars)
    case Equals(l, r) => isProposition(l, seen, vars) || isProposition(r, seen, vars) || hasFunctions(l.getType) ||
      propEquality(l.getType, seen).isDefined
    case ElementOfSet(a, _) => hasFunctions(a.getType)
    case SubsetOf(a, _) => hasFunctions(a.getType)
    case IfExpr(c, t, f) => isProposition(c, seen, vars) || isProposition(t, seen, vars) || isProposition(f, seen, vars)
    case Assume(_, b) => isProposition(b, seen, vars)
    case Let(vd, v, b) => isProposition(b, seen, if (isProposition(v, seen, vars)) vars + vd.id else vars)
    case v: Variable if vars(v.id) => true
    case FunctionInvocation(id, _, _) if e.getType == BooleanType() =>
      !seen(id) && symbols.functions.get(id).exists(fd => isProposition(fd.fullBody, seen + id, Set.empty))
    case _ => e.getType == PropType()
  }

  /** An Inox expression in the semantics, if it is in its fragment. */
  def expr(e: Expr)(using Symbols): Option[S.Expr] = {
    def all(es: Seq[Expr]): Option[S.List[S.Expr]] = {
      val cs = es.map(expr)
      if (cs.forall(_.isDefined)) Some(list(cs.flatten)) else None
    }
    def two(l: Expr, r: Expr)(f: (S.Expr, S.Expr) => S.Expr) = for (a <- expr(l); b <- expr(r)) yield f(a, b)
    def pairs(ps: Seq[(Expr, Expr)]): Option[S.List[S.ExprPair]] = {
      val cs = ps.map { case (k, v) => for (a <- expr(k); b <- expr(v)) yield S.ExprPair(a, b) }
      if (cs.forall(_.isDefined)) Some(list(cs.flatten)) else None
    }
    e match {
      case v: Variable => Some(S.Variable(v.id))
      case IntegerLiteral(i) => Some(S.IntegerLiteral(i))
      case BooleanLiteral(b) => Some(S.BooleanLiteral(b))
      case UnitLiteral() => Some(S.UnitLiteral())
      case CharLiteral(c) => Some(S.CharLiteral(BigInt(c.toInt)))
      case bv: BVLiteral => Some(S.BVLiteral(bv.signed, BigInt(bv.size), bits(bv)))
      case FPLiteral(ex, sig, bs) => Some(S.FPLiteral(BigInt(ex), BigInt(sig), bitSet(bs)))
      case RoundNearestTiesToEven => Some(S.RoundNearestTiesToEven())
      case RoundNearestTiesToAway => Some(S.RoundNearestTiesToAway())
      case RoundTowardPositive => Some(S.RoundTowardPositive())
      case RoundTowardNegative => Some(S.RoundTowardNegative())
      case RoundTowardZero => Some(S.RoundTowardZero())
      case FPEquals(a, b) => two(a, b)(S.FPEquals(_, _))
      case FPAdd(rm, a, b) => for (m <- expr(rm); x <- expr(a); y <- expr(b)) yield S.FPAdd(m, x, y)
      case FPSub(rm, a, b) => for (m <- expr(rm); x <- expr(a); y <- expr(b)) yield S.FPSub(m, x, y)
      case FPMul(rm, a, b) => for (m <- expr(rm); x <- expr(a); y <- expr(b)) yield S.FPMul(m, x, y)
      case FPDiv(rm, a, b) => for (m <- expr(rm); x <- expr(a); y <- expr(b)) yield S.FPDiv(m, x, y)
      case FPFMA(rm, a, b, c) => for (m <- expr(rm); x <- expr(a); y <- expr(b); z <- expr(c)) yield S.FPFMA(m, x, y, z)
      case FPUMinus(a) => expr(a).map(S.FPUMinus(_))
      case FPAbs(a) => expr(a).map(S.FPAbs(_))
      case FPMax(a, b) => two(a, b)(S.FPMax(_, _))
      case FPMin(a, b) => two(a, b)(S.FPMin(_, _))
      case FPRound(rm, a) => two(rm, a)(S.FPRound(_, _))
      case Sqrt(rm, a) => two(rm, a)(S.Sqrt(_, _))
      case FPCast(ex, sig, rm, a) => two(rm, a)(S.FPCast(BigInt(ex), BigInt(sig), _, _))
      case FPFromBinary(ex, sig, a) => expr(a).map(S.FPFromBinary(BigInt(ex), BigInt(sig), _))
      case FPToBV(w, sg, rm, a) => two(rm, a)(S.FPToBV(BigInt(w), sg, _, _))
      case FPToReal(a) => expr(a).map(S.FPToReal(_))
      case FPLessThan(a, b) => two(a, b)(S.FPLessThan(_, _))
      case FPGreaterThan(a, b) => two(a, b)(S.FPGreaterThan(_, _))
      case FPLessEquals(a, b) => two(a, b)(S.FPLessEquals(_, _))
      case FPGreaterEquals(a, b) => two(a, b)(S.FPGreaterEquals(_, _))
      case FPIsZero(a) => expr(a).map(S.FPIsZero(_))
      case FPIsInfinite(a) => expr(a).map(S.FPIsInfinite(_))
      case FPIsNaN(a) => expr(a).map(S.FPIsNaN(_))
      case FPIsNegative(a) => expr(a).map(S.FPIsNegative(_))
      case FPIsPositive(a) => expr(a).map(S.FPIsPositive(_))
      case FPIsNormal(a) => expr(a).map(S.FPIsNormal(_))
      case FPIsSubnormal(a) => expr(a).map(S.FPIsSubnormal(_))
      case FractionLiteral(n, d) => Some(S.FractionLiteral(n, d))
      case s: StringLiteral => Some(S.StringLiteral(chars(s.value)))
      case Lambda(params, body) => for (ps <- paramList(params); b <- expr(body)) yield S.Lambda(ps, b)
      case Forall(params, body) =>
        for (ps <- paramList(params); b <- expr(body))
          yield S.Forall(ps, b)
      case UninterpretedCall(id, tps, args, _) => for (ts <- types(tps); as <- all(args)) yield S.UninterpretedCall(id, ts, as)
      case Application(callee, args) => for (c <- expr(callee); as <- all(args)) yield S.Application(c, as)
      case Tuple(es) => all(es).map(S.Tuple(_))
      case TupleSelect(t, i) => expr(t).map(S.TupleSelect(_, BigInt(i)))
      case StringConcat(l, r) => two(l, r)(S.StringConcat(_, _))
      case SubString(a, b, c) => for (x <- expr(a); y <- expr(b); z <- expr(c)) yield S.SubString(x, y, z)
      case StringLength(a) => expr(a).map(S.StringLength(_))
      case BVNot(a) => expr(a).map(S.BVNot(_))
      case BVAnd(l, r) => two(l, r)(S.BVAnd(_, _))
      case BVOr(l, r) => two(l, r)(S.BVOr(_, _))
      case BVXor(l, r) => two(l, r)(S.BVXor(_, _))
      case BVShiftLeft(l, r) => two(l, r)(S.BVShiftLeft(_, _))
      case BVAShiftRight(l, r) => two(l, r)(S.BVAShiftRight(_, _))
      case BVLShiftRight(l, r) => two(l, r)(S.BVLShiftRight(_, _))
      case BVNarrowingCast(a, t) => expr(a).map(S.BVNarrowingCast(_, BigInt(t.size)))
      case BVWideningCast(a, t) => expr(a).map(S.BVWideningCast(_, BigInt(t.size)))
      case BVUnsignedToSigned(a) => expr(a).map(S.BVUnsignedToSigned(_))
      case BVSignedToUnsigned(a) => expr(a).map(S.BVSignedToUnsigned(_))
      case BVToInt(a) => expr(a).map(S.BVToInt(_))
      case IntToBV(size, signed, a) => expr(a).map(S.IntToBV(BigInt(size), signed, _))
      case FiniteSet(es, b) => for (xs <- all(es); t <- tpe(b)) yield S.FiniteSet(xs, t)
      case SetAdd(a, b) => two(a, b)(S.SetAdd(_, _))
      // membership of a value with functions compares them extensionally: it's a proposition
      case ElementOfSet(a, b) if hasFunctions(a.getType) => two(a, b)(S.ExtElementOfSet(_, _))
      case ElementOfSet(a, b) => two(a, b)(S.ElementOfSet(_, _))
      // so is the inclusion of sets of such values
      case SubsetOf(a, b) if hasFunctions(a.getType) => two(a, b)(S.ExtSubsetOf(_, _))
      case SubsetOf(a, b) => two(a, b)(S.SubsetOf(_, _))
      case SetIntersection(a, b) => two(a, b)(S.SetIntersection(_, _))
      case SetUnion(a, b) => two(a, b)(S.SetUnion(_, _))
      case SetDifference(a, b) => two(a, b)(S.SetDifference(_, _))
      case FiniteBag(ps, b) => for (xs <- pairs(ps); t <- tpe(b)) yield S.FiniteBag(xs, t)
      case BagAdd(a, b) => two(a, b)(S.BagAdd(_, _))
      case MultiplicityInBag(a, b) => two(a, b)(S.MultiplicityInBag(_, _))
      case BagIntersection(a, b) => two(a, b)(S.BagIntersection(_, _))
      case BagUnion(a, b) => two(a, b)(S.BagUnion(_, _))
      case BagDifference(a, b) => two(a, b)(S.BagDifference(_, _))
      case FiniteMap(ps, d, f, t) =>
        for (xs <- pairs(ps); y <- expr(d); k <- tpe(f); v <- tpe(t)) yield S.FiniteMap(xs, y, k, v)
      case MapApply(a, b) => two(a, b)(S.MapApply(_, _))
      case MapUpdated(a, b, c) => for (x <- expr(a); y <- expr(b); z <- expr(c)) yield S.MapUpdated(x, y, z)
      case MapMerge(a, b, c) => for (x <- expr(a); y <- expr(b); z <- expr(c)) yield S.MapMerge(x, y, z)
      case Let(vd, v, b) =>
        val inner = if (isProposition(v)) propVars.value + vd.id else propVars.value
        for (x <- expr(v); y <- propVars.withValue(inner)(expr(b))) yield S.Let(vd.id, x, y)
      case IfExpr(c, t, f) if isProposition(c) => for (a <- expr(c); b <- expr(t); d <- expr(f)) yield S.PropIf(a, b, d)
      case IfExpr(c, t, f) => for (a <- expr(c); b <- expr(t); d <- expr(f)) yield S.IfExpr(a, b, d)
      case Assume(p, b) if isProposition(p) => two(p, b)(S.PropAssume(_, _))
      case Assume(p, b) => two(p, b)(S.Assume(_, _))
      case Error(_, _) => Some(S.Error())
      case FunctionInvocation(id, tps, args) => for (ts <- types(tps); as <- all(args)) yield S.FunctionInvocation(id, ts, as)
      case ADT(id, tps, args) => for (ts <- types(tps); as <- all(args)) yield S.ADT(id, ts, as)
      case IsConstructor(a, id) => expr(a).map(S.IsConstructor(_, id))
      case ADTSelector(a, id) => expr(a).map(S.ADTSelector(_, id))
      case Equals(l, r) if !isProposition(l) && !isProposition(r) && propEquality(l.getType).isDefined =>
        val tfd = propEquality(l.getType).get
        // the equivalence is of the representations of the two values
        val rep = l.getType.asInstanceOf[ADTType].getSort.definition.representation.id
        for (ts <- types(tfd.tps); a <- expr(l); b <- expr(r))
          yield S.FunctionInvocation(tfd.id, ts, list(Seq(a, b).map(S.ADTSelector(_, rep))))
      case Equals(l, r) if !isProposition(l) && !isProposition(r) && hasFunctions(l.getType) =>
        two(l, r)(S.ExtEquals(_, _))
      case e @ Equals(l, r) if isProposition(e) => two(l, r)(S.PropEquals(_, _))
      case e @ And(es) if isProposition(e) => all(es).map(S.PropAnd(_))
      case e @ Or(es) if isProposition(e) => all(es).map(S.PropOr(_))
      case e @ Implies(l, r) if isProposition(e) => two(l, r)(S.PropImplies(_, _))
      case e @ Not(a) if isProposition(e) => expr(a).map(S.PropNot(_))
      case Equals(l, r) => two(l, r)(S.Equals(_, _))
      case And(es) => all(es).map(S.And(_))
      case Or(es) => all(es).map(S.Or(_))
      case Implies(l, r) => two(l, r)(S.Implies(_, _))
      case Not(a) => expr(a).map(S.Not(_))
      case Plus(l, r) => two(l, r)(S.Plus(_, _))
      case Minus(l, r) => two(l, r)(S.Minus(_, _))
      case UMinus(a) => expr(a).map(S.UMinus(_))
      case Times(l, r) => two(l, r)(S.Times(_, _))
      case Division(l, r) => two(l, r)(S.Division(_, _))
      case Remainder(l, r) => two(l, r)(S.Remainder(_, _))
      case Modulo(l, r) => two(l, r)(S.Modulo(_, _))
      case LessThan(l, r) => two(l, r)(S.LessThan(_, _))
      case GreaterThan(l, r) => two(l, r)(S.GreaterThan(_, _))
      case LessEquals(l, r) => two(l, r)(S.LessEquals(_, _))
      case GreaterEquals(l, r) => two(l, r)(S.GreaterEquals(_, _))
      case _ => None
    }
  }

  /** Whether the semantics covers the types of `e`'s subexpressions. */
  def inFragment(e: Expr)(using Symbols): Boolean = exprOps.collect[Type] {
    case e => Set(e.getType)
  }(e).forall(supported) &&
    // the uninterpreted functions of the regression files have no model to give them
    !exprOps.exists { case _: UninterpretedCall => true; case _ => false }(e)

  def supported(t: Type): Boolean = t match {
    case IntegerType() | BooleanType() | UnitType() | CharType() | RealType() | StringType() |
         _: BVType | _: FPType | RoundingMode | _: TypeParameter => true
    case ADTType(_, tps) => tps.forall(supported)
    case TupleType(ts) => ts.forall(supported)
    case FunctionType(from, to) => (from :+ to).forall(supported)
    case PropType() => true
    case PiType(ps, to) => (ps.map(_.tpe) :+ to).forall(supported)
    case SigmaType(ps, to) => (ps.map(_.tpe) :+ to).forall(supported)
    case SetType(b) => supported(b)
    case BagType(b) => supported(b)
    case MapType(f, t) => supported(f) && supported(t)
    case _ => false
  }

  /** The functions of `symbols` in the fragment, with the functions they call. */
  def coveredFunctions(using symbols: Symbols): Map[Identifier, S.FunDef] = {
    val candidates = symbols.functions.values.flatMap { fd =>
      if (!inFragment(fd.fullBody) ||
          !(fd.params.map(_.tpe) :+ fd.returnType).forall(supported)) None
      else for {
        b <- expr(fd.fullBody)
        pts <- types(fd.params.map(_.tpe))
        r <- tpe(fd.returnType)
      } yield fd.id -> S.FunDef(fd.id, list(fd.tparams.map(_.id)), list(fd.params.map(_.id)), pts, r, b)
    }.toMap
    var covered = candidates
    var changed = true
    while (changed) {
      val next = covered.filter { case (id, _) => symbols.getFunction(id).fullBody match {
        case body => exprOps.functionCallsOf(body).forall(fi => covered.contains(fi.id)) &&
          // the invariants of the sorts that the body builds
          exprOps.collect[Identifier] { case ADT(c, _, _) => symbols.getConstructor(c).getSort.invariant.map(_.id).toSet
                                       case _ => Set() }(body).forall(covered.contains)
      }}
      changed = next.size != covered.size
      covered = next
    }
    covered
  }

  def program(functions: Map[Identifier, S.FunDef])(using symbols: Symbols): S.Program = S.Program(
    list(functions.values.toSeq),
    // the types of fields only matter to quantifiers, which these tests enumerate on finite types
    list(symbols.constructors.values.toSeq.map(c => S.Constructor(c.id, c.sort,
      list(c.fields.map(vd => S.Param(vd.id, tpe(vd.tpe).getOrElse(S.UnitType()))))))),
    list(symbols.sorts.values.toSeq.map { s =>
      def option(id: scala.Option[Identifier]): S.Option[Identifier] = id match {
        case scala.Some(id) => S.Some(id)
        case scala.None => S.None()
      }
      S.Sort(s.id, list(s.tparams.map(_.id)), option(s.invariant.map(_.id)), option(s.quotient.map(_.id)))
    }),
    S.Nil(),
    S.NoFunctionEquality(),
    S.PartialFunctions())

  final class Unsupported extends Exception

  /** The generated evaluator, with oracles for the functions that quantify: here, quantifiers are
    * enumerated over small finite types only, predicates are evaluated with `fuel`, and the
    * types of functions aren't checked. */
  class Evaluator(fuel: BigInt) extends S.Evaluator {
    private def product(ds: Seq[Seq[S.Value]]): Seq[Seq[S.Value]] =
      ds.foldRight(Seq(Seq.empty[S.Value]))((d, rest) => for (v <- d; vs <- rest) yield v +: vs)
    /** Values that include those of `t`, which `has-type` then filters. */
    private def domain(t: S.Type): Seq[S.Value] = t match {
      case S.BooleanType() | S.PropType() => Seq(S.BoolV(false), S.BoolV(true))
      case S.TupleType(ts) => product(toSeq(ts).map(domain)).map(vs => S.TupleV(list(vs)))
      case S.SigmaType(ps, to) =>
        product(toSeq(ps).map { case S.Param(_, t) => domain(t) } :+ domain(to)).map(vs => S.TupleV(list(vs)))
      case S.RefinementType(_, b, _) => domain(b)
      case S.UnitType() => Seq(S.UnitV())
      case S.BVType(s, w) if w <= 4 => (BigInt(0) until BigInt(2).pow(w.toInt)).map(S.BVV(s, w, _))
      case _ => throw Unsupported()
    }
    private def toSeq[A](l: S.List[A]): Seq[A] = l match {
      case S.Nil() => Seq()
      case S.Cons(h, t) => h +: toSeq(t)
    }
    def prop_holds(P: S.Program, env: S.Env, t: S.Expr): Boolean = t match {
      case S.Forall(params, body) =>
        val inputs = product(toSeq(params).map { case S.Param(_, t) => domain(t) })
          .filter(vs => params_have_types(P, env, list(vs), params))
        inputs.forall { vs =>
          env match {
            case S.Env(tys, vars) => bind_all(param_ids(params), list(vs)) match {
              // as a function is in a pi type, an instance without a value holds
              case S.Ok(bs) => eval(P, true, fuel, S.Env(tys, append_env(bs, vars)), body) match {
                case S.Ok(r) => value_holds(P, r)
                case S.Stuck() => true
                case _ => throw Unsupported()
              }
              case _ => false
            }
          }
        }
      case S.PropAnd(es) => all_hold(P, env, es)
      case S.PropOr(es) => some_holds(P, env, es)
      case S.PropImplies(l, r) => fails(P, env, l) || (holds(P, env, l) && holds(P, env, r))
      case S.PropNot(a) => fails(P, env, a)
      case S.PropEquals(l, r) =>
        (holds(P, env, l) && holds(P, env, r)) || (fails(P, env, l) && fails(P, env, r))
      case S.ExtEquals(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(a), S.Ok(b)) => ext_equal(P, a, b)
        case _ => false
      }
      case S.ExtElementOfSet(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(a), S.Ok(S.SetV(_, xs))) => ext_member(P, xs, a)
        case _ => false
      }
      case S.ExtSubsetOf(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(S.SetV(_, xs)), S.Ok(S.SetV(_, ys))) => ext_subset(P, xs, ys)
        case _ => false
      }
      case S.PropIf(c, a, b) =>
        (holds(P, env, c) && holds(P, env, a)) || (fails(P, env, c) && holds(P, env, b))
      case _ => false
    }
    // a proposition fails when it is refuted, which is more than not holding
    def prop_fails(P: S.Program, env: S.Env, t: S.Expr): Boolean = t match {
      case S.Forall(params, body) =>
        val inputs = product(toSeq(params).map { case S.Param(_, t) => domain(t) })
          .filter(vs => params_have_types(P, env, list(vs), params))
        inputs.exists { vs =>
          env match {
            case S.Env(tys, vars) => bind_all(param_ids(params), list(vs)) match {
              case S.Ok(bs) => fails(P, S.Env(tys, append_env(bs, vars)), body)
              case _ => false
            }
          }
        }
      case S.PropAnd(es) => some_fails(P, env, es)
      case S.PropOr(es) => all_fail(P, env, es)
      case S.PropImplies(l, r) => holds(P, env, l) && fails(P, env, r)
      case S.PropNot(a) => holds(P, env, a)
      case S.PropEquals(l, r) =>
        (holds(P, env, l) && fails(P, env, r)) || (fails(P, env, l) && holds(P, env, r))
      case S.ExtEquals(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(a), S.Ok(b)) => !ext_equal(P, a, b)
        case _ => false
      }
      case S.ExtElementOfSet(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(a), S.Ok(S.SetV(_, xs))) => !ext_member(P, xs, a)
        case _ => false
      }
      case S.ExtSubsetOf(l, r) => (eval(P, true, fuel, env, l), eval(P, true, fuel, env, r)) match {
        case (S.Ok(S.SetV(_, xs)), S.Ok(S.SetV(_, ys))) => !ext_subset(P, xs, ys)
        case _ => false
      }
      case S.PropIf(c, a, b) =>
        (holds(P, env, c) && fails(P, env, a)) || (fails(P, env, c) && fails(P, env, b))
      case _ => false
    }
    // a predicate that doesn't evaluate with `fuel` doesn't fail either
    def fails(P: S.Program, env: S.Env, prop: S.Expr): Boolean = eval(P, true, fuel, env, prop) match {
      case S.Ok(v) => value_fails(P, v)
      case _ => false
    }
    // a predicate that doesn't evaluate with `fuel` doesn't hold
    def holds(P: S.Program, env: S.Env, prop: S.Expr): Boolean = eval(P, true, fuel, env, prop) match {
      case S.Ok(v) => value_holds(P, v)
      case _ => false
    }
    /** Every closure is taken to be admissible: the evaluator decides no question that only an
      * inadmissible closure would make undetermined. */
    def admits(P: S.Program, t: S.Type, v: S.Value): Boolean = true

    def assumption_holds(P: S.Program, env: S.Env, prop: S.Expr): Boolean = holds(P, env, prop)
    def assumption_fails(P: S.Program, env: S.Env, prop: S.Expr): Boolean = fails(P, env, prop)
    def invariant_holds(P: S.Program, f: Identifier, args: S.List[S.Type], tenv: S.List[S.TypeBinding], v: S.Value): Boolean =
      call(P, true, fuel, f, args, tenv, S.Cons(v, S.Nil())) == S.Ok(S.BoolV(true))
    def function_has_type(P: S.Program, env: S.Env, f: S.Value, from: S.List[S.Type], to: S.Type): Boolean = throw Unsupported()
    def pi_has_type(P: S.Program, env: S.Env, f: S.Value, ps: S.List[S.Param], to: S.Type): Boolean = throw Unsupported()
    def function_terminates(P: S.Program, env: S.Env, f: S.Value, from: S.List[S.Type]): Boolean = throw Unsupported()
    def pi_terminates(P: S.Program, env: S.Env, f: S.Value, ps: S.List[S.Param]): Boolean = throw Unsupported()
    def congruent(P: S.Program, f: S.Value): Boolean = throw Unsupported()
    def same_upto(P: S.Program, n: BigInt, a: S.Value, b: S.Value): Boolean = throw Unsupported()
    def admissible(P: S.Program, L: S.List[S.LambdaEntry], t: S.Type, v: S.Value): Boolean = throw Unsupported()
    def value_checks(P: S.Program, gt: S.List[S.Inst], L: S.List[S.LambdaEntry], t: S.Type, v: S.Value): Boolean =
      throw Unsupported()
    def lambdas(P: S.Program): S.List[S.LambdaEntry] = throw Unsupported()
    // the variables of a term: those that occur free in it are among them
    private def variables(x: Any): Set[Identifier] = x match {
      case S.Variable(id) => Set(id)
      case p: Product => p.productIterator.flatMap(variables).toSet
      case _ => Set()
    }
    def ctx_vars(ctx: S.List[S.Param], e: S.Expr): Boolean =
      variables(e).forall(z => !occurs_free(z, e) || is_some_type(ctx_type(ctx, z)))
    def eq_vars(cs: S.List[S.Constructor], ss: S.List[S.Sort], ctx: S.List[S.Param], e: S.Expr): Boolean =
      variables(e).forall(z => !occurs_free(z, e) || (ctx_type(ctx, z) match {
        case S.Some(t) => eq_type(ss, eq_sorts(cs, ss, false), false, t)
        case _ => false
      }))
    def same_subst(sub: S.List[S.Param], sub2: S.List[S.Param]): Boolean =
      (toSeq(sub) ++ toSeq(sub2)).forall { case S.Param(x, _) =>
        erase(subst_type(sub, S.TypeParameter(x))) == erase(subst_type(sub2, S.TypeParameter(x)))
      }
    def same_ctx(ctx: S.List[S.Param], ctx2: S.List[S.Param], e: S.Expr): Boolean =
      variables(e).forall(z => !occurs_free(z, e) || ((ctx_type(ctx, z), ctx_type(ctx2, z)) match {
        case (S.Some(t), S.Some(u)) => erase(t) == erase(u)
        case _ => false
      }))
    def same_types(tys: S.List[S.TypeBinding], tys2: S.List[S.TypeBinding], sub: S.List[S.Param],
        sub2: S.List[S.Param]): Boolean = throw Unsupported()
    def same_assumption(p: S.Expr, sub: S.List[S.Param], ctx: S.List[S.Param], q: S.Expr, sub2: S.List[S.Param],
        ctx2: S.List[S.Param]): Boolean = throw Unsupported()
    def some_assumption_ok(P: S.Program, gt: S.List[S.Inst], p: S.Expr, sub: S.List[S.Param], ctx: S.List[S.Param]): Boolean =
      assumption_ok(P, gt, S.Nil(), p, sub, ctx) || (throw Unsupported())
    // `has-type`, where the distinctness of the elements of a collection is decided with `fuel`
    def has_type(v_P: S.Program, env: S.Env, v: S.Value, t: S.Type): Boolean = {
      import S.*
      t match {
      case IntegerType() =>
        prim_has_type(v, t)
      case BooleanType() =>
        prim_has_type(v, t)
      case UnitType() =>
        prim_has_type(v, t)
      case CharType() =>
        prim_has_type(v, t)
      case RealType() =>
        prim_has_type(v, t)
      case StringType() =>
        prim_has_type(v, t)
      case BVType(s, w) =>
        prim_has_type(v, t)
      case FPType(e, s) =>
        prim_has_type(v, t)
      case RoundingModeType() =>
        prim_has_type(v, t)
      case TypeParameter(x) =>
        ((lookup_type(env_types(env), x)) match {
          case Some(TypeBinding(_, u, uenv)) => has_type(v_P, Env(uenv, Nil()), v, u)
          case None() => ((v) match {
              case GenericV(y, _) => x == y
              case _ => false
            })
        })
      case TupleType(ts) =>
        ((v) match {
          case TupleV(vs) => have_types(v_P, env, vs, ts)
          case _ => false
        })
      case SetType(u) =>
        ((v) match {
          case SetV(_, xs) => (all_have_type(v_P, env, xs, u) && distinct_values(v_P, fuel, xs) == Ok(true))
          case _ => false
        })
      case BagType(u) =>
        ((v) match {
          case BagV(_, xs) => (bag_has_type(v_P, env, xs, u) && distinct_values(v_P, fuel, bag_elems(xs)) == Ok(true))
          case _ => false
        })
      case MapType(u, w) =>
        ((v) match {
          case MapV(_, _, xs, d) => (has_type(v_P, env, d, w) && (map_has_type(v_P, env, xs, u, w) && distinct_values(v_P, fuel, map_keys(xs)) == Ok(true)))
          case _ => false
        })
      case FunctionType(from, to) =>
        ((v) match {
          case ClosureV(params, _, cenv) => (((erase_all(resolve_all(env_types(cenv), param_types(params))) == erase_all(resolve_all(env_types(env), from))) && function_has_type(v_P, env, v, from, to)) && (function_terminates(v_P, env, v, from) && congruent(v_P, v)))
          case _ => false
        })
      case ADTType(s, args) =>
        ((v) match {
          case ADTV(c, tps, vs) => ((v_P) match {
              case Program(_, cs, ss, _, _, _) => ((lookup_ctor(cs, c)) match {
                  case Ok(Constructor(_, s2, fields)) => ((lookup_sort(ss, s)) match {
                      case Ok(Sort(_, tparams, inv, _)) => (((s == s2) && (tps == erase_all(resolve_all(env_types(env), args)))) && (params_have_types(v_P, Env(bind_types(tparams, args, env_types(env)), Nil()), vs, fields) && ((inv) match {
                          case None() => true
                          case Some(f) => invariant_holds(v_P, f, args, env_types(env), v)
                        })))
                      case _ => false
                    })
                  case _ => false
                })
            })
          case _ => false
        })
      case RefinementType(x, u, prop) =>
        (has_type(v_P, env, v, u) && holds(v_P, env_bind(env, x, v), prop))
      case PropType() =>
        ((v) match {
          case BoolV(_) => true
          case PropV(_, _) => true
          case _ => false
        })
      case PiType(ps, to) =>
        ((v) match {
          case ClosureV(params, _, cenv) => (((erase_all(resolve_all(env_types(cenv), param_types(params))) == erase_params(resolve_params(env_types(env), ps))) && pi_has_type(v_P, env, v, ps, to)) && (pi_terminates(v_P, env, v, ps) && congruent(v_P, v)))
          case _ => false
        })
      case SigmaType(ps, to) =>
        ((v) match {
          case TupleV(vs) => sigma_has_type(v_P, env, vs, ps, to)
          case _ => false
        })
    }
    }
    def ext_equal(P: S.Program, a: S.Value, b: S.Value): Boolean = (a, b) match {
      case (_: S.ClosureV, _) | (_, _: S.ClosureV) => throw Unsupported()
      case (S.TupleV(xs), S.TupleV(ys)) => all_ext_equal(P, xs, ys)
      case _ => value_eq(P, fuel, a, b) == S.Ok(true)
    }
  }

  /** A value of Inox's evaluator in the semantics, or `None` for one that contains a function,
    * which the two evaluators represent differently. */
  def value(e: Expr)(using Symbols): scala.Option[S.Value] = {
    def all(es: Seq[Expr]) = {
      val vs = es.map(value)
      if (vs.forall(_.isDefined)) scala.Some(list(vs.flatten)) else scala.None
    }
    e match {
      case IntegerLiteral(i) => scala.Some(S.IntV(i))
      case BooleanLiteral(b) => scala.Some(S.BoolV(b))
      case UnitLiteral() => scala.Some(S.UnitV())
      case CharLiteral(c) => scala.Some(S.CharV(BigInt(c.toInt)))
      case FractionLiteral(n, d) =>
        val g = n.gcd(d) * d.signum
        scala.Some(S.RealV(n / g, d / g))
      case s: StringLiteral => scala.Some(S.StringV(chars(s.value)))
      case bv: BVLiteral => scala.Some(S.BVV(bv.signed, BigInt(bv.size), bits(bv)))
      case FPLiteral(ex, sig, bs) => scala.Some(S.FPV(BigInt(ex), BigInt(sig), bitSet(bs)))
      case GenericValue(tp, id) => scala.Some(S.GenericV(tp.id, BigInt(id)))
      case Tuple(es) => all(es).map(S.TupleV(_))
      case ADT(id, tps, args) =>
        val ts = tps.map(tpe)
        if (ts.forall(_.isDefined)) all(args).map(S.ADTV(id, list(ts.flatten), _)) else scala.None
      case FiniteSet(es, b) => for (xs <- all(es); t <- tpe(b)) yield S.SetV(t, xs)
      case FiniteBag(ps, b) =>
        val es = ps.map { case (k, IntegerLiteral(n)) => value(k).map(S.BagEntry(_, n)); case _ => scala.None }
        if (es.forall(_.isDefined)) tpe(b).map(S.BagV(_, list(es.flatten))) else scala.None
      case FiniteMap(ps, d, f, t) =>
        val es = ps.map { case (k, v) => for (a <- value(k); b <- value(v)) yield S.MapEntry(a, b) }
        if (es.forall(_.isDefined)) for (x <- value(d); k <- tpe(f); v <- tpe(t)) yield S.MapV(k, v, list(es.flatten), x)
        else scala.None
      case _: Lambda => scala.None
      case _ => throw new IllegalArgumentException(s"not a value of the semantics: $e")
    }
  }
}
