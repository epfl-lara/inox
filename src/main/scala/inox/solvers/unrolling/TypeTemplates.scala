/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package solvers
package unrolling

import inox.collections.*


import utils._
import certificates.ClauseTag

import scala.collection.immutable.ListSet
import scala.collection.mutable.{Map => MutableMap, Set => MutableSet}

/** Performs incremental ADT unfolding and enables support for ADT invariants as well
  * as support for first-class functions within ADTs.
  *
  * ADT unfolding is also used to discover fist-class functions over which a given
  * lambda will close (closures of the resulting "closure"). These are necessary to
  * support equality between input first-class functions and lambdas defined within
  * the current expression as there must exist a total order on the closure
  * definitions to avoid impossible closure creation deadlocks.
  *
  * @see [[LambdaTemplates]] for more discussions about input first-class functions
  *                          and the total ordering of closures.
  */
trait TypeTemplates { self: Templates =>
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}

  import typesManager._

  /** Determines whether a given type should be unrolled, depending on the kind of type unrolling,
    * namely free variable type unrolling (dependent types and ADT invariants), contract
    * type unrolling (dependent types), read unrolling (dependent types and ADT invariants, but not
    * what only free values need, see [[Collection]]) and capture unrolling (function closure ordering). */
  protected sealed abstract class TypeUnrolling {
    def unroll(tpe: Type): Boolean = tpe match {
      case adt: ADTType =>
        val sort = adt.getSort
        ((this == FreeUnrolling || this == ReadUnrolling) && (sort.invariant.nonEmpty || sort.definition.isQuotient)) ||
        (typeCaches.unroll.get(this -> sort) match {
          case Some(b) => b
          case None =>
            typeCaches.unroll(this -> sort) = false
            val res = sort.constructors.exists(c => c.fields.exists(vd => unroll(vd.tpe)))
            typeCaches.unroll(this -> sort) = res
            res
        })

      case (_: BagType | _: SetType) if this == FreeUnrolling || this == CaptureUnrolling => true
      case FunctionType(_, to) => this == FreeUnrolling || this == CaptureUnrolling || unroll(to)
      case PiType(_, to) => this == FreeUnrolling || this == CaptureUnrolling || unroll(to)
      case RefinementType(vd, _) => this != CaptureUnrolling || unroll(vd.tpe)
      case SigmaType(params, to) => params.exists(vd => unroll(vd.tpe)) || unroll(to)
      case tp: TypeParameter => this == FreeUnrolling
      case NAryType(tpes, _) => tpes.exists(unroll)
    }
  }

  protected case object FreeUnrolling extends TypeUnrolling
  protected case object ContractUnrolling extends TypeUnrolling
  protected case object CaptureUnrolling extends TypeUnrolling
  protected case object ReadUnrolling extends TypeUnrolling


  protected sealed abstract class TypingGenerator(unrolling: TypeUnrolling) {
    def unroll(tpe: Type): Boolean = unrolling `unroll` tpe
  }

  protected case object FreeGenerator extends TypingGenerator(FreeUnrolling)
  protected case object ContractGenerator extends TypingGenerator(ContractUnrolling)
  /** Generator for checks that must be proven rather than assumed, such as the membership of an
    * argument in the domain of a Pi type (@see [[Membership]]). */
  protected case object MembershipGenerator extends TypingGenerator(ContractUnrolling)
  /** The generator of the ordering of the values that the lambda `container` captures, which the
    * sources name by `variable` (see [[CaptureTemplate]]). */
  protected case class CaptureGenerator(container: Encoded, tpe: FunctionType, variable: Variable)
    extends TypingGenerator(CaptureUnrolling)


  /** Represents the kind of instantiator (@see [[ConstraintTemplate]] and [[CaptureTemplate]]) a given
    * template info is associated to. */
  sealed abstract class TemplateInstantiator {
    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator
  }

  /** @param inDomain whether the type check belongs to a quantifier's domain
    *                 (see `TemplateGenerator.mkTypeClauses`)
    * @param ground   whether the type check guards the instantiation of a quantifier at a fresh ground
    *                 (see `ensureGrounds`), where values of function types are checked rather than
    *                 assumed to lie in their type (see `TemplateGenerator.mkTypeClauses`) */
  case class Constraint(result: Encoded, closures: Seq[Arg], free: Boolean, inDomain: Boolean = false,
                        ground: Boolean = false, representation: Boolean = false)
    extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      Constraint(substituter(result), closures map (_.substitute(substituter, msubst)), free, inDomain, ground, representation)
  }

  /** Checks whether a value lies in a type, where the result must be exact in models and may only be
    * false in proofs if the value lies outside of the type.
    *
    * [[Constraint]] typings only check the applications of functions that appear in the formula, so
    * an unapplied function such as `x => -1` would lie in `Pi(x: BigInt). {r | r > 0}`. This is
    * sound for typings that are assumed, but not for typings that must be proven. Membership
    * typings instead check functions at fresh arguments: `f` lies in `Pi(x: A). B` iff
    * `A(x0) ==> B(f(x0))` for all `x0`, and the solver may pick `x0` as a counterexample.
    * (@see [[TemplateGenerator.mkTypeClauses]]) */
  case class Membership(result: Encoded, closures: Seq[Arg]) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      Membership(substituter(result), closures map (_.substitute(substituter, msubst)))
  }

  /** Types the reads of a free map, set or bag: the values of a map at the keys and the elements of a
    * set or bag that the formula reads (@see [[registerCollection]]), similarly to how free functions
    * are typed at their applications. The decomposition of the collection only types the elements
    * it unfolds, which don't include arbitrary reads such as `m(k)` for a free key `k`.
    *
    * Free collections (`free`) are typed at every read of their type that may read them. The
    * results of contracts are only typed at the reads of the same term, similarly to applications
    * of known lambdas, which aren't dispatched to the other functions of their type: these results
    * may be many (e.g. the contents of lists in Stainless), and pairing each of them with every read
    * of their type makes the unrolling quadratic. */
  case class Collection(result: Encoded, closures: Seq[Arg], free: Boolean) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      Collection(substituter(result), closures map (_.substitute(substituter, msubst)), free)
  }

  /** The value `abs` of a quotient, the class of the representation that is the typing's argument,
    * which is related to the other values of its type (see [[QuotientTemplates]]). */
  case class QuotientValue(abs: Encoded, built: Boolean) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientValue(substituter(abs), built)
  }

  /** Another term `abs` of a value of a quotient that is built from the representation that is the
    * typing's argument: the call of a function that returns the value. */
  case class QuotientResult(abs: Encoded) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientResult(substituter(abs))
  }

  /** The read `rep` of the representative of the value of a quotient that is the typing's argument,
    * which is the representation that the value is built from if it is known to be built (see
    * [[QuotientTemplates]]). */
  case class QuotientRead(rep: Encoded) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientRead(substituter(rep))
  }

  /** The value of a quotient that is the typing's argument is the representative of its class (see
    * [[QuotientTemplates]]). */
  case object QuotientOwn extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator = this
  }

  /** The representation `rep` that the value of a quotient that is the typing's argument, a call,
    * is built from, as a function of the arguments of the call (see
    * [[TemplateGenerator.quotientCallRepresentation]]). */
  case class QuotientTerm(rep: Encoded) extends TemplateInstantiator {
    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientTerm(substituter(rep))
  }

  /** The comparison of the value of a quotient that is the typing's argument with the value
    * `other`, whose clauses say what their equality means: both ways without a polarity, and
    * otherwise for an equality that holds (`Some(true)`) or one that doesn't. */
  case class QuotientCompared(other: Encoded, pol: Option[Boolean]) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientCompared(substituter(other), pol)
  }

  /** The fields of the representation of a value of a quotient, the typing's argument, that are
    * values of quotients themselves: a read of such a field is another term of its value. */
  case class QuotientFields(fields: Seq[(Identifier, Encoded)]) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientFields(fields.map(p => p._1 -> substituter(p._2)))
  }

  /** The fields of a construction of a datatype that is no quotient, the typing's argument, that
    * are values of quotients: a selection of such a field from the construction is another term
    * of its value, such as `Cons(v, t).head` of `v`. */
  case class QuotientHeld(fields: Seq[(Identifier, Encoded)]) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientHeld(fields.map(p => p._1 -> substituter(p._2)))
  }

  /** A term `abs` of a value of a quotient that is built from the representation that is the
    * typing's argument where the blocker of the typing holds: the result of a conditional, or
    * of a call that returns one. The branches of a `total` term all build its value. */
  case class QuotientBranch(abs: Encoded, total: Boolean) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientBranch(substituter(abs), total)
  }

  /** The values of other quotients that the representation of a value of a quotient, the
    * typing's argument, holds below its fields. */
  case class QuotientHolds(values: Seq[Encoded]) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      QuotientHolds(values.map(substituter))
  }

  case class Capture(encoded: Encoded, tpe: FunctionType) extends TemplateInstantiator {
    override def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): TemplateInstantiator =
      Capture(substituter(encoded), tpe)
  }


  /** Represents a type unfolding of a free variable (or input) in the unfolding procedure */
  case class Typing(tpe: Type, arg: Encoded, instantiator: TemplateInstantiator) extends Item {
    override def toString: String =
      tpe.asString + "(" + asString(arg) + ")" + (instantiator match {
        case Capture(f, tpe) => " in " + asString(f)
        case _ => ""
      })

    def substitute(substituter: Encoded => Encoded, msubst: Map[Encoded, Matcher]): Typing = copy(
      arg = substituter(arg),
      instantiator = instantiator.substitute(substituter, msubst)
    )

    def unroll: Boolean = instantiator match {
      case Constraint(_, _, free, inDomain, _, _) =>
        ((if (free) FreeUnrolling else ContractUnrolling) `unroll` tpe) || (inDomain && !free && holdsQuotient(tpe))
      case Membership(_, _) => ContractUnrolling `unroll` tpe
      case Collection(_, _, free) => (if (free) FreeUnrolling else ContractUnrolling) `unroll` tpe
      case Capture(_, _) => CaptureUnrolling `unroll` tpe
      case QuotientValue(_, _) => true
      case QuotientCompared(_, _) => true
      case QuotientFields(_) => true
      case QuotientHeld(_) => true
      case QuotientHolds(_) => true
      case QuotientBranch(_, _) => true
      case QuotientRead(_) => true
      case QuotientOwn => true
      case QuotientResult(_) => true
      case QuotientTerm(_) => true
    }
  }

  /** Sets up the relevant unfolding procedure for closure ordering */
  def registerClosure(start: Encoded, container: (Encoded, FunctionType), arg: (Encoded, Type)): Clauses = {
    CaptureTemplate(arg._2, container._2).instantiate(start, container._1, arg._1)
  }

  /** Orders the functions that the lambda `container` captures before it, without the clauses that
    * make them distinct (see [[canBeEqual]]).
    *
    * Unless equality is intensional, a lambda can be equal to a function that it captures:
    * `() => f()` agrees with `f` on every input. The unrolling still leaves out the clauses that
    * follow from their equality: the lambda's body for the applications of the function, and the
    * function's blockers. These clauses are only added once a model makes them equal (see
    * [[LambdaTemplates.equalCaptures]]). Leaving them out only weakens the query, so refutations
    * remain sound. Adding them upfront makes the solver consider each function equal to the lambdas
    * that capture it, such as Stainless's type predicates
    * `x => x.isInstanceOf[(A, B)] && A(x._1) && B(x._2)`, which can make some queries time out. */
  def registerCapturedFunctions(container: Encoded, functions: Seq[Encoded]): Unit = {
    if (functions.nonEmpty) addLess(container, functions)
  }

  private def instantiateTyping(blocker: Encoded, typing: Typing): Clauses = {
    // The clauses of a typing are guarded by the blocker it is instantiated under, so its result
    // is only shared under the same blocker: it would be unconstrained elsewhere, and could then be
    // set to drop an assumption, or to accept a value that doesn't belong to the type.
    def cached(tpe: Type, arg: Encoded, closures: Seq[Arg], generator: TypingGenerator, inDomain: Boolean, result: Encoded,
               ground: Boolean = false)
              (instantiate: => Clauses): Clauses = {
      val key = (tpe, arg, closures, generator, inDomain, ground, blocker)
      state.get.results.get(key) match {
        case Some(res) => Rule.Define(None, result, res).clauses
        case None =>
          state.update(s => s.copy(results = s.results.updated(key, result)))
          instantiate
      }
    }

    typing match {
      case Typing(tpe, arg, Membership(result, closures)) =>
        // Membership must be fully constrained, like the domain of a quantifier (see `inDomain`).
        cached(tpe, arg, closures, MembershipGenerator, true, result) {
          ConstraintTemplate(tpe, MembershipGenerator, true).instantiate(blocker, result, arg, closures)
        }

      case Typing(tpe, arg, Constraint(result, closures, free, inDomain, ground, representation)) =>
        val generator = if (free) FreeGenerator else ContractGenerator
        cached(tpe, arg, closures, generator, inDomain, result, ground) {
          tpe match {
            // a fresh ground of a function type is checked to lie in its type (see `mkTypeClauses`)
            case (_: FunctionType | _: PiType) if !ground =>
              registerFunction(blocker, result, tpe, arg, closures, free)
            case _ =>
              ConstraintTemplate(tpe, generator, inDomain, ground, representation).instantiate(blocker, result, arg, closures)
          }
        }

      case Typing(tpe, arg, Collection(result, closures, free)) =>
        registerCollection(blocker, result, tpe, arg, closures, free)

      case Typing(tpe, arg, Capture(container, containerType)) =>
        CaptureTemplate(tpe, containerType).instantiate(blocker, container, arg)

      // `instantiateType` registers these directly
      case Typing(tpe, arg, QuotientValue(abs, built)) =>
        registerQuotientValue(blocker, tpe, arg, abs, built)
      case Typing(tpe, arg, QuotientCompared(other, pol)) =>
        registerQuotientComparison(blocker, tpe, arg, other, pol)
      case Typing(tpe, arg, QuotientFields(fields)) =>
        registerQuotientFields(blocker, tpe, arg, fields)
      case Typing(tpe, arg, QuotientHeld(fields)) =>
        registerQuotientHeld(tpe, arg, fields)
      case Typing(tpe, arg, QuotientHolds(values)) =>
        registerQuotientHolds(values)
      case Typing(tpe, arg, QuotientBranch(abs, total)) =>
        registerQuotientBranch(blocker, tpe, arg, abs, total)
      case Typing(tpe, arg, QuotientRead(rep)) =>
        registerQuotientRead(blocker, tpe, arg, rep)
      case Typing(tpe, arg, QuotientOwn) =>
        registerQuotientOwn(blocker, tpe, arg)
      case Typing(tpe, arg, QuotientResult(abs)) =>
        registerQuotientResult(blocker, tpe, arg, abs)
      case Typing(tpe, arg, QuotientTerm(rep)) =>
        registerQuotientTerm(blocker, tpe, arg, rep)
    }
  }

  /** The element type of a collection, and the read of the collection at `key` as the condition under
    * which the read is defined and the value it reads. */
  private def collectionRead(tpe: Type, collection: Encoded, key: Encoded): (Type, Encoded, Encoded) = {
    val c = Variable.fresh("c", tpe.getType, true)
    tpe match {
      case MapType(from, to) =>
        val k = Variable.fresh("k", from.getType, true)
        val encoder = mkEncoder(OrderedMap(c -> collection, k -> key))
        (to, trueT, encoder(MapApply(c, k)))
      case SetType(base) =>
        val k = Variable.fresh("k", base.getType, true)
        (base, mkEncoder(OrderedMap(c -> collection, k -> key))(ElementOfSet(k, c)), key)
      case BagType(base) =>
        val k = Variable.fresh("k", base.getType, true)
        val encoder = mkEncoder(OrderedMap(c -> collection, k -> key))
        (base, encoder(GreaterThan(MultiplicityInBag(k, c), IntegerLiteral(0))), key)
      case _ => throw new InternalSolverError("Unexpected collection type: " + tpe.asString)
    }
  }

  /** Adds the typing of the read of `collection` at `key` to the reads typing of `collection`
    * (@see [[Collection]]): the read lies in the element type when `readBlocker` holds and the
    * collection equals the read one. As for the applications of free functions, the typing
    * result is a conjunction over the reads, which is extended with every new read. */
  private def typeRead(info: CollectionInfo, readBlocker: Encoded, read: Encoded, key: Encoded): Clauses = {
    val CollectionInfo(blocker, tpe, collection, closures, typing, free) = info
    if (state.get.readTypings((blocker, collection, read, key))) Seq.empty else {
      val (elemTpe, cond, value) = collectionRead(tpe, collection, key)
      val guard = mkAnd(readBlocker, mkEquals(collection, read), cond)
      val typeBlocker = encodeSymbol(Variable.fresh("rb", BooleanType(), true))
      val result = encodeSymbol(Variable.fresh("result", BooleanType(), true))
      val reads = state.get.readsTypings(typing)
      val next = reads.next
      state.update(s => s.copy(
        readTypings = s.readTypings + ((blocker, collection, read, key)),
        readsTypings = s.readsTypings.updated(typing, next)))

      val subst: Map[Variable, Arg] = (typeOps.variablesOf(tpe).toSeq.sortBy(_.id) zip closures).toOrderedMap
      val elemClosures = typeOps.variablesOf(elemTpe).toSeq.sortBy(_.id).map(subst)

      registerImplication(blocker, typeBlocker)
      enables(mkAnd(blocker, guard), typeBlocker) ++
        reads.link(next, Seq(mkImplies(guard, result)), Some(blocker)) ++
        instantiateType(typeBlocker, Typing(elemTpe, value, Constraint(result, elemClosures, free)))
    }
  }

  /** Registers the collection `collection` of type `tpe`, whose reads are typed when the
    * collection may equal the read collection, if it is free, and when the read collection is
    * `collection` itself otherwise (@see [[Collection]]). */
  def registerCollection(blocker: Encoded, result: Encoded, tpe: Type, collection: Encoded, closures: Seq[Arg],
                         free: Boolean): Clauses = {
    val ct = tpe.getType
    val info = CollectionInfo(blocker, tpe, collection, closures, result, free)
    if (!state.get.readsTypings.contains(result)) {
      val reads = OpenAnd("r_and", AssumedComplete.Always, result)
      state.update(s => s.copy(readsTypings = s.readsTypings.updated(result, reads)))
    }
    if (free) {
      state.update(s => s.copy(collections = s.collections.updated(ct, s.collections.getOrElse(ct, ListSet.empty) + info)))
      state.get.reads.getOrElse(ct, ListSet.empty).toSeq.flatMap { case (readBlocker, read, key) =>
        typeRead(info, readBlocker, read, key)
      }
    } else {
      state.update(s => s.copy(boundCollections =
        s.boundCollections.updated(collection, s.boundCollections.getOrElse(collection, ListSet.empty) + info)))
      state.get.readsOf.getOrElse(collection, ListSet.empty).toSeq.flatMap { case (readBlocker, key) =>
        typeRead(info, readBlocker, collection, key)
      }
    }
  }

  /** Instantiates a read of a collection under `blocker` (@see [[Read]]). Every read is
    * registered once, under its own read blocker, and typed for the free collections it may equal
    * (@see [[registerCollection]]). */
  def instantiateRead(blocker: Encoded, read: Read): Clauses = {
    val Read(tpe, collection, key) = read
    val ct = tpe.getType
    val (readBlocker, readClauses) = state.get.readBlockers.get((collection, key)) match {
      case Some(readBlocker) => (readBlocker, Seq.empty)
      case None =>
        val readBlocker = encodeSymbol(Variable.fresh("rd", BooleanType(), true))
        state.update(s => s.copy(
          readBlockers = s.readBlockers.updated((collection, key), readBlocker),
          reads = s.reads.updated(ct, s.reads.getOrElse(ct, ListSet.empty) + ((readBlocker, collection, key))),
          readsOf = s.readsOf.updated(collection, s.readsOf.getOrElse(collection, ListSet.empty) + (readBlocker -> key))))
        val infos = state.get.collections.getOrElse(ct, ListSet.empty).toSeq ++
          state.get.boundCollections.getOrElse(collection, ListSet.empty)
        (readBlocker, infos.flatMap(info => typeRead(info, readBlocker, collection, key)))
    }

    registerImplication(blocker, readBlocker)
    readClauses ++ enables(blocker, readBlocker)
  }

  /** A collection, whose reads typing is the conjunction that its `typing` result stands for (see
    * [[TypesState.readsTypings]]). */
  private case class CollectionInfo(blocker: Encoded, tpe: Type, collection: Encoded, closures: Seq[Arg], typing: Encoded,
                                    free: Boolean)

  def instantiateType(blocker: Encoded, typing: Typing): Clauses = typing.instantiator match {
    case QuotientValue(abs, built) => registerQuotientValue(blocker, typing.tpe, typing.arg, abs, built)
    case QuotientCompared(other, pol) => registerQuotientComparison(blocker, typing.tpe, typing.arg, other, pol)
    case QuotientFields(fields) => registerQuotientFields(blocker, typing.tpe, typing.arg, fields)
    case QuotientHeld(fields) => registerQuotientHeld(typing.tpe, typing.arg, fields)
    case QuotientHolds(values) => registerQuotientHolds(values)
    case QuotientBranch(abs, total) => registerQuotientBranch(blocker, typing.tpe, typing.arg, abs, total)
    case QuotientRead(rep) => registerQuotientRead(blocker, typing.tpe, typing.arg, rep)
    case QuotientOwn => registerQuotientOwn(blocker, typing.tpe, typing.arg)
    case QuotientResult(abs) => registerQuotientResult(blocker, typing.tpe, typing.arg, abs)
    case QuotientTerm(rep) => registerQuotientTerm(blocker, typing.tpe, typing.arg, rep)
    case _ => instantiateTypeConstraint(blocker, typing)
  }

  private def instantiateTypeConstraint(blocker: Encoded, typing: Typing): Clauses = {
    typed(typing)
    typing.instantiator match {
      // the typing of a quantified variable guards the quantifier
      case Constraint(_, _, true, true, _, _) => unfoldTypeParameters(typing.tpe)
      case _ =>
    }

    // the result of the typing is open until a rule defines it, which unrolling the typing does
    typing.instantiator match {
      case Constraint(res, _, _, _, _, _) => leftOpen(res)
      case Membership(res, _) => leftOpen(res)
      case Collection(res, _, _) => leftOpen(res)
      case _ =>
    }

    def holds: Clauses = typing.instantiator match {
      case Constraint(res, _, _, _, _, _) => Rule.Define(Some(blocker), res, trueT).clauses
      case Membership(res, _) => Rule.Define(Some(blocker), res, trueT).clauses
      case Collection(res, _, _) => Rule.Define(Some(blocker), res, trueT).clauses
      case _ => Seq.empty
    }

    typing.tpe match {
      // If no unrolling is necessary, we don't need to register this typing
      case _ if !typing.unroll => holds

      // The typing holds as long as type parameters are inhabited (see `deferredTypings`)
      case _ if deferTyping(typing) =>
        trackWitnessDepth(blocker)
        state.update(s => s.copy(deferredTypings = s.deferredTypings :+ (blocker -> typing)))
        val Constraint(result, _, _, _, _, _) = typing.instantiator: @unchecked
        Rule.Typed(blocker, result).clauses

      // In certain non-recursive cases, we want to instantiate the typing
      // immediately to improve unrolling performance
      case (_: FunctionType | _: PiType) => instantiateTyping(blocker, typing)
      case _ if typing.instantiator.isInstanceOf[Collection] => instantiateTyping(blocker, typing)
      case (_: TypeParameter) => instantiateTyping(blocker, typing)
      case adt: ADTType if !adt.getSort.definition.isInductive => instantiateTyping(blocker, typing)

      // In the default case, we simply register the typing for unrolling at
      // a later generation.
      case _ =>
        trackWitnessDepth(blocker)
        registerTyping(blocker, typing)
        Seq.empty
    }
  }

  // keep track of the witness depth until the typing is unrolled (see [[LambdaTemplates]])
  private def trackWitnessDepth(blocker: Encoded): Unit =
    if (witnessDepth > 0) state.update(s =>
      s.copy(typeDepths = s.typeDepths.updated(blocker, witnessDepth max s.typeDepths.getOrElse(blocker, 0))))

  /** Template used to unfold free symbols in the input expression. */
  class ConstraintTemplate private[TypeTemplates] (val contents: TemplateContents) extends Template {
    def instantiate(blocker: Encoded, result: Encoded, arg: Encoded, closures: Seq[Arg]): Clauses = {
      Rule.Unfold(this, blocker, Seq(Left(result), Left(arg)) ++ closures, None).clauses
    }
  }

  /** Generator for [[ConstraintTemplate]] instances. */
  object ConstraintTemplate {
    def apply(tpe: Type, generator: TypingGenerator, inDomain: Boolean, ground: Boolean = false,
              representation: Boolean = false): ConstraintTemplate =
      typeCaches.constraints.getOrElse((tpe, generator, inDomain, ground, representation), {
      val v = Variable.fresh("x", tpe.getType, true)
      val pathVar = Variable.fresh("b", BooleanType(), true)
      val result = Variable.fresh("result", BooleanType(), true)
      val (idT, pathVarT, resultT) = (encodeSymbol(v), encodeSymbol(pathVar), encodeSymbol(result))

      val arguments = typeOps.variablesOf(tpe).toSeq.sortBy(_.id).map(v => v -> encodeSymbol(v))

      val substMap = OrderedMap(v -> idT, pathVar -> pathVarT) ++ arguments

      val (p, tmplClauses) = mkTypeClauses(pathVar, tpe, v, substMap, inDomain, ground, representation)(using generator)
      val (contents, _) = Template.contents(
        pathVar -> pathVarT, Seq(result -> resultT, v -> idT) ++ arguments,
        tmplClauses + (pathVar -> Equals(result, p), ClauseTag("typing", "result")),
        source = Some((None, Equals(result, typingMarker(typingMode(generator, inDomain, ground), tpe, v)))))

      val res = new ConstraintTemplate(contents)
      typeCaches.constraints((tpe, generator, inDomain, ground, representation)) = res
      res
    })
  }

  /** Template used to unfold ADT closures that may contain functions. */
  class CaptureTemplate private[TypeTemplates](
    val contents: TemplateContents, val functions: Set[Encoded]) extends Template {

    val Seq((_, container), _) = contents.arguments

    def instantiate(blocker: Encoded, container: Encoded, arg: Encoded): Clauses = {
      Rule.Unfold(this, blocker, Seq(Left(container), Left(arg)), None).clauses
    }

    override protected def instantiate(instantiation: Instantiation): Clauses = {
      val sc = instantiation.substituter(container)
      val sfuns = functions.map(instantiation.substituter)

      addLess(sc, sfuns)

      super.instantiate(instantiation)
    }
  }

  /** The function that orders the values of `tpe` that lambdas capture (see [[CaptureTemplate]]):
    * a first-order uninterpreted function from the values of `tpe` to the integers. It is no value
    * of the program, so the query has no variable for it, and no dispatcher applies it: a model
    * chooses it, such as the size of the values, which a lambda value is larger than the values it
    * captures. */
  private[unrolling] def orderFunction(tpe: FunctionType): Function =
    typeCaches.orders.getOrElseUpdate(tpe, mkFunction("order", Seq(tpe), IntegerType()))

  /** The lambda that the instance of `contents` with the values `subst` of its parameters orders
    * the captures of, when `contents` are those of a [[CaptureTemplate]]. */
  private[unrolling] def orderedLambda(contents: TemplateContents, subst: Map[Encoded, Encoded]): Option[Encoded] =
    typeCaches.captures.values.find(_.contents eq contents).map(t => subst.getOrElse(t.container, t.container))

  /** Template generator for [[CaptureTemplate]] instances. */
  object CaptureTemplate {

    private val lessThan: (Encoded, Encoded) => Encoded = {
      val l = Variable.fresh("left", IntegerType())
      val r = Variable.fresh("right", IntegerType())
      val (lT, rT) = (encodeSymbol(l), encodeSymbol(r))

      val encoded = mkEncoder(OrderedMap(l -> lT, r -> rT))(LessThan(l, r))
      (nl: Encoded, nr: Encoded) => mkSubstituter(OrderedMap(lT -> nl, rT -> nr))(encoded)
    }

    private def order(tpe: FunctionType): Encoded => Encoded = arg => mkFunApp(orderFunction(tpe), Seq(arg))

    def apply(tpe: Type, containerType: FunctionType): CaptureTemplate = typeCaches.captures.getOrElse(tpe -> containerType, {
      val v = Variable.fresh("x", tpe.getType, true)
      val pathVar = Variable.fresh("b", BooleanType(), true)
      val (idT, pathVarT) = (encodeSymbol(v), encodeSymbol(pathVar))

      val substMap = OrderedMap(v -> idT, pathVar -> pathVarT)

      val container = Variable.fresh("container", containerType, true)
      val containerT = encodeSymbol(container)

      given generator: CaptureGenerator = CaptureGenerator(containerT, containerType, container)
      val (p, tmplClauses) = mkTypeClauses(pathVar, tpe, v, substMap)
      import tmplClauses.{condVars, exprVars, types}
      assert(tmplClauses.lambdas.isEmpty && tmplClauses.quantifications.isEmpty,
        "Unexpected complex template clauses in capture template")

      val fullSubst = substMap ++ condVars ++ exprVars

      val encoder: Expr => Encoded = mkEncoder(fullSubst)

      var typeBlockers: Types = OrderedMap.empty
      var funClauses: Clauses = Seq.empty
      var functions: Set[Encoded] = ListSet.empty

      for ((b, tps) <- types; tp <- tps) tp match {
        case Typing(t @ (_: FunctionType | _: PiType), arg, Capture(containerT, containerType)) =>
          val ft = t.getType.asInstanceOf[FunctionType]
          funClauses ++= Rule.Decreases(b, lessThan(order(ft)(arg), order(containerType)(containerT)), None).clauses
          functions += arg
        case _ => typeBlockers = typeBlockers `merge` (b -> tp)
      }

      // the typings of functions are replaced by `funClauses`, which are the assumptions of the
      // source that the functions come before the container (see `storeType`)
      val (contents, _) = Template.contents(
        pathVar -> pathVarT, Seq(container -> containerT, v -> idT), tmplClauses.copy(types = typeBlockers) + (pathVar -> p, ClauseTag("capture", "holds")),
        source = Some((None, typingSource(generator, tpe, v, false, false))))

      val res = new CaptureTemplate(contents.copy(clauses = contents.clauses ++ funClauses), functions)

      typeCaches.captures(tpe -> containerType) = res
      res
    })
  }

  /** Whether the functions `f1` and `f2` can be equal: neither captures the other (see
    * [[CaptureTemplate]]), unless their capture was related (see [[relateCaptured]]). */
  private[unrolling] def canBeEqual(f1: Encoded, f2: Encoded): Boolean = {
    val TypesState(_, lessOrder, relatedCaptures, _, _, _, _, _, _, _, _, _, _) = state.get
    relatedCaptures(f1 -> f2) || relatedCaptures(f2 -> f1) || {
      def less(f: Encoded): Set[Encoded] = lessOrder.getOrElse(f, OrderedSet.empty)
      def transitiveLess(l: Encoded, r: Encoded): Boolean = {
        val fs = fixpoint((fs: Set[Encoded]) => fs ++ fs.flatMap(less))(less(l))
        fs(r)
      }

      !transitiveLess(f1, f2) && !transitiveLess(f2, f1)
    }
  }

  /** Lets the lambda `lambda` equal the function `f` that it captures (see [[LambdaTemplates.relateCapture]]). */
  private[unrolling] def relateCaptured(lambda: Encoded, f: Encoded): Unit =
    state.update(s => s.copy(relatedCaptures = s.relatedCaptures + (lambda -> f)))

  /** Orders the functions `functions` before `container` (see [[canBeEqual]]). */
  private def addLess(container: Encoded, functions: Iterable[Encoded]): Unit =
    state.update(s => s.copy(lessOrder = s.lessOrder.updated(container, s.lessOrder.getOrElse(container, OrderedSet.empty) ++ functions)))

  /** The caches of the types manager, which survive a pop: each maps its key to a value that only
    * depends on the key and the program, or to a fresh symbol that stands for the same thing
    * wherever it is used. */
  private[unrolling] object typeCaches {
    /** Whether each kind of unrolling unrolls the values of each sort (see [[TypeUnrolling]]). */
    val unroll: MutableMap[(TypeUnrolling, TypedADTSort), Boolean] = MutableOrderedMap.empty
    /** The template of each typing (see [[ConstraintTemplate]]). */
    val constraints: MutableMap[(Type, TypingGenerator, Boolean, Boolean, Boolean), ConstraintTemplate] = MutableOrderedMap.empty
    /** The template of each capture, and the order of the functions of each type (see [[CaptureTemplate]]). */
    val captures: MutableMap[(Type, FunctionType), CaptureTemplate] = MutableOrderedMap.empty
    val orders: MutableMap[FunctionType, Function] = MutableOrderedMap.empty
    /** The flag `tp_is_empty` of each type parameter, and its encoding (see [[typesManager.storeTypeParameter]]). */
    val tpSyms: MutableMap[TypeParameter, Variable] = MutableOrderedMap.empty
    val tpSubst: MutableMap[Variable, Encoded] = MutableOrderedMap.empty
    /** The negation of each blocker of typings (see [[typesManager.satisfactionAssumptions]]). */
    val negations: MutableMap[Encoded, Encoded] = MutableOrderedMap.empty
  }

  /** The state of [[typesManager]], which push saves and pop restores as a whole.
    *
    * @param typings the typings that each blocker guards, which are unfolded with it
    * @param lessOrder the functions that each lambda captures (see [[registerCapturedFunctions]])
    * @param relatedCaptures the lambdas and the functions they capture that a model made equal (see
    *                        [[relateCaptured]])
    * @param results the result of each typing that was instantiated, which the same typing under the
    *                same blocker shares (see [[instantiateTyping]])
    * @param typeDepths the witness depth of the blockers of the typings, until they are unrolled
    * @param deferredTypings the typings that were assumed to hold, under the blocker they were
    *                        instantiated with (see [[typesManager.deferTyping]])
    * @param collections the free collections of each type, whose reads are typed (see [[registerCollection]])
    * @param boundCollections the collections that aren't free, by their term
    * @param reads the reads of the collections of each type, under their read blocker (see [[instantiateRead]])
    * @param readsOf the reads of each collection, under their read blocker
    * @param readBlockers the read blocker of each read, by its collection and key
    * @param readTypings the reads that were typed, by the blocker and the term of the typed collection
    *                    and the read collection and key (see [[typeRead]])
    * @param readsTypings the reads typing of each collection, keyed by its typing result: the
    *                     conjunction of the typings of the reads found so far, which defines the
    *                     typing result (see [[typeRead]]). It is extended with each new read, and is
    *                     assumed complete in every check: the typing holds when the reads unrolled
    *                     so far are typed. */
  private case class TypesState(
    typings: Pending[Encoded, Typing],
    lessOrder: Map[Encoded, Set[Encoded]],
    relatedCaptures: Set[(Encoded, Encoded)],
    results: Map[(Type, Encoded, Seq[Arg], TypingGenerator, Boolean, Boolean, Encoded), Encoded],
    typeDepths: Map[Encoded, Int],
    deferredTypings: Vector[(Encoded, Typing)],
    collections: Map[Type, Set[CollectionInfo]],
    boundCollections: Map[Encoded, Set[CollectionInfo]],
    reads: Map[Type, Set[(Encoded, Encoded, Encoded)]],
    readsOf: Map[Encoded, Set[(Encoded, Encoded)]],
    readBlockers: Map[(Encoded, Encoded), Encoded],
    readTypings: Set[(Encoded, Encoded, Encoded, Encoded)],
    readsTypings: Map[Encoded, OpenAnd])

  private object TypesState {
    // The maps and the sets that are iterated keep their insertion order, so that the clauses and the
    // assumptions don't depend on hash codes (see [[Items]]), while those only looked up are hashed
    val empty: TypesState = TypesState(Pending.empty, OrderedMap.empty, OrderedSet.empty, OrderedMap.empty, OrderedMap.empty, Vector.empty,
      OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, OrderedSet.empty, OrderedMap.empty)
  }

  private[unrolling] object typesManager extends Manager {
    private[TypeTemplates] val state = new Snapshots(TypesState.empty)

    /* Deferred typings of type parameters
     * -----------------------------------
     *
     * A type parameter may be empty, so the typing of a value of a type parameter `T` is the flag
     * `tp_is_empty` of `T` (@see [[storeTypeParameter]]), which holds iff `T` has values. The
     * typing of a free value such as `xs: List[T]` is unfolded down to the values of `T` it holds
     * for this reason alone: it states that `xs` holds no value of `T` if `T` is empty.
     *
     * The typings of free values are assumptions, and those that only depend on type parameters
     * (@see [[isParameterTyping]]) hold as soon as the flags do. The solver therefore has no use
     * for an empty type parameter, unless the typing of some bound variable is a guard: a
     * quantifier holds if its variable has no value, and so does a membership check at a witness
     * argument that has no value.
     *
     * Until such a guard appears (@see [[unfoldTypeParameters]]), these typings are deferred:
     * they are assumed to hold without being unfolded (@see [[deferTyping]]), which spares most
     * queries an unfolding as deep as their free values. Once a guard appears, the deferred typings
     * are registered for unfolding like any other, and no typing is deferred anymore. */

    /** Whether a guard has appeared, so that free values are unfolded down to their values of type
      * parameters. Unlike [[state]], this is never reset by a pop: guards may remain in cached
      * templates after they are popped. */
    private var unfoldingTypeParameters: Boolean = false

    /** Whether values of type `tpe` are only unfolded to reach their values of type parameters. */
    private[unrolling] def isParameterTyping(tpe: Type): Boolean = !unfoldingTypeParameters && {
      val tparams = typeOps.typeParamsOf(tpe)
      tparams.nonEmpty && !FreeUnrolling.unroll(typeOps.instantiateType(tpe, tparams.map(_ -> UnitType()).toOrderedMap))
    }

    private[TypeTemplates] def deferTyping(typing: Typing): Boolean = typing.instantiator match {
      case Constraint(_, _, free, inDomain, _, _) => free && !inDomain && isParameterTyping(typing.tpe)
      case _ => false
    }

    /** Unfolds free values down to their values of type parameters from now on, if `tpe` mentions
      * a type parameter. This is called when the typing of a bound variable of type `tpe` is a
      * guard, which gives the solver a use for the type parameters of `tpe` being empty. */
    private[unrolling] def unfoldTypeParameters(tpe: Type): Unit =
      if (!unfoldingTypeParameters && typeOps.typeParamsOf(tpe).nonEmpty) {
        unfoldingTypeParameters = true
        unfoldDeferredTypings()
      }

    /** Registers the deferred typings for unfolding, as [[instantiateType]] would have. */
    private def unfoldDeferredTypings(): Unit = {
      val deferred = state.get.deferredTypings
      state.update(_.copy(deferredTypings = Vector.empty))
      for ((blocker, typing) <- deferred) registerTyping(blocker, typing)
    }

    private[TypeTemplates] def registerTyping(blocker: Encoded, typing: Typing): Unit =
      state.update(s => s.copy(typings = s.typings.register(blocker, nextGeneration(currentGeneration), OrderedSet(typing))))

    val incrementals: Seq[IncrementalState] = Seq(state)

    // a pop restores the typings that were deferred before the push, even if a guard has appeared since
    override def pop(): Unit = {
      super.pop()
      if (unfoldingTypeParameters) unfoldDeferredTypings()
    }

    private[unrolling] def storeTypeParameter(tp: TypeParameter): Variable =
      typeCaches.tpSyms.getOrElse(tp, {
        val v = Variable.fresh("tp_is_empty", BooleanType(), true)
        typeCaches.tpSubst(v) = encodeSymbol(v)
        leftOpen(typeCaches.tpSubst(v))
        typeCaches.tpSyms(tp) = v
        v
      })

    /** The type parameters of the query, with their flags (@see [[storeTypeParameter]]) */
    private[unrolling] def typeParameterFlags: Seq[(TypeParameter, Encoded)] =
      typeCaches.tpSyms.toSeq.map { case (tp, v) => tp -> typeCaches.tpSubst(v) }

    def unrollGeneration: Option[Int] = state.get.typings.generation

    /** The reads typings of the collections, which are assumed complete as the reads that are yet to come
      * extend them (@see [[registerCollection]]), similarly to the typings of the application
      * results of free functions in [[LambdaTemplates]]. */
    private def readsJunctions: Seq[OpenJunction[?]] = {
      val s = state.get
      (s.collections.toSeq ++ s.boundCollections.toSeq).flatMap(_._2.map(info => s.readsTypings(info.typing)))
    }

    /** The flags of the type parameters are assumed to hold until a guard appears: no model needs
      * an empty type parameter before, and nothing prevents a deferred typing from holding values
      * of a type parameter whose flag is off. Once a guard has appeared, the typings are unfolded,
      * and those that reach values of a type parameter imply its flag, while the typings that
      * remain to be unfolded are blocked. A model check may then leave type parameters empty. */
    def satisfactionAssumptions: Seq[Encoded] =
      state.get.typings.keys.toSeq.map(b => typeCaches.negations.getOrElseUpdate(b, mkNot(b))) ++
        (if (unfoldingTypeParameters) Seq.empty else typeCaches.tpSubst.values) ++
        completenessAssumptions(readsJunctions, refuting = false)

    def refutationAssumptions: Seq[Encoded] = completenessAssumptions(readsJunctions, refuting = true)

    def promoteBlocker(b: Encoded): Boolean = state.get.typings.promote(b) match {
      case Some(typings) =>
        state.update(_.copy(typings = typings))
        true
      case None =>
        false
    }

    def unroll(focus: Set[Encoded]): Clauses = if (state.get.typings.isEmpty) Seq.empty else {
      val newClauses = new scala.collection.mutable.ListBuffer[Encoded]

      val (due, rest) = state.get.typings.dequeue(focus, identity)
      state.update(_.copy(typings = rest))
      for ((blocker, _, tps) <- due; tp <- tps) {
        newClauses ++= withWitnessDepth(state.get.typeDepths.getOrElse(blocker, 0))(instantiateTyping(blocker, tp))
      }

      reporter.debug("Unrolling types (" + newClauses.size + ")")
      for (cl <- newClauses) {
        reporter.debug("  . " + cl)
      }

      newClauses.toSeq
    }
  }
}
